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
private def s23936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7822176171160722800656) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 138550008840312) (lf 1433647) (lf 1433647)) (node (lf 1990851) (lf 74772965195784) (lf 1990851) (lf 1990851)) (node (lf 3391803) (lf 1098979471933341752) (lf 3391803) (lf 3391803))) (node (node (lf 1171471) (lf 837761893560287256) (lf 1171471) (lf 1171471)) (node (lf 67624059232283) (lf 9298167937122211463254) (lf 67624059232283) (lf 67624059232283)) (node (lf 16175194343) (lf 81368424153108) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 1044953874899468370) (lf 3285391) (lf 3285391))) (node (node (lf 10330428896601853558792) (lf 927836091707932700) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 13893165199) (lf 115455096930340) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710259515448) (lf 4966449188) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 131954482479128)) (node (node (lf 6509830169) (lf 7822257249148155150376) (lf 6509830169) (lf 6509830169)) (node (lf 123709622509781) (lf 14497079370) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249050865) (lf 118758664699946) (lf 17249050865) (lf 17249050865)) (lf 927848738104918074))) (node (node (node (lf 1597587) (lf 1135001673762045968) (lf 1597587) (lf 1597587)) (node (lf 3288670225) (lf 8855419035764380090414) (lf 3288670225) (lf 3288670225)) (node (lf 6912794663) (lf 9002956938666584981512) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 14496071740) (lf 3162439) (lf 3162439))) (node (node (lf 26939175854093) (lf 138550008840216) (lf 26939175854093) (lf 26939175854093)) (node (lf 68723570860061) (lf 74773166784520) (lf 68723570860061) (lf 68723570860061)) (node (lf 1657395039200673840) (lf 1098959680723877908) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3187075)) (node (node (lf 14698373275) (lf 7600896313666168111132) (lf 14698373275) (lf 14698373275)) (node (lf 102158438020456222141603906) (lf 134148203995174) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 127550328635428) (lf 16846250203) (lf 16846250203)) (lf 94569275613224)) (node (node (lf 10773348921001831055364) (lf 981877085797302312) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 68725987057755) (lf 127550328922204) (lf 68725987057755) (lf 68725987057755)) (node (lf 3326221) (lf 945857082320945200) (lf 3326221) (lf 3326221)) (lf 963886881576763476))) (node (node (node (lf 4765048839) (lf 8264979093723850162192) (lf 4765048839) (lf 4765048839)) (node (lf 16443138197) (lf 1080963974181027894) (lf 16443138197) (lf 16443138197)) (node (lf 131957033582760) (lf 4026826764) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457359) (lf 118760543928388) (lf 3457359) (lf 3457359))) (node (node (lf 12013723795) (lf 1135009369000722456) (lf 12013723795) (lf 12013723795)) (node (lf 1630403) (lf 115455096930316) (lf 1630403) (lf 1630403)) (node (lf 16577880275) (lf 945837291111743508) (lf 16577880275) (lf 16577880275)) (lf 89619861536784)) (node (node (lf 10738704532) (lf 8855419025868775440412) (lf 10738704532) (lf 10738704532)) (node (lf 64327135158341) (lf 134153237332016) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056887) (lf 14496268324) (lf 1056887) (lf 1056887)) (lf 117660831809622)) (node (node (lf 57728185999399) (lf 954863188104085558) (lf 57728185999399) (lf 57728185999399)) (node (lf 778319) (lf 74769341120520) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 6174572592) (lf 3490077) (lf 3490077)) (lf 1080987068958376032))) (node (node (node (lf 92368641532038) (lf 1080943083460100112) (lf 92368641532038) (lf 92368641532038)) (node (lf 1107989974287310998) (lf 8855401038958056620110) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1974501) (lf 101159633616908) (lf 1974501) (lf 1974501)) (node (lf 3244381) (lf 1044943972181033030) (lf 3244381) (lf 3244381))) (node (node (lf 14295474325) (lf 1135030259721961496) (lf 14295474325) (lf 14295474325)) (node (lf 7046995977) (lf 945837291984273428) (lf 7046995977) (lf 7046995977)) (node (lf 1135041812513980628) (lf 1044916484390486036) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1080971122617221136)) (node (node (lf 1269903) (lf 1080958479844114472) (lf 1269903) (lf 1269903)) (node (lf 1761367) (lf 6375948356) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 108856349261862) (lf 2023663) (lf 2023663)) (lf 1080971124630487086)) (node (node (lf 127555698237576) (lf 981901278542774356) (lf 127555698237576) (lf 127555698237576)) (node (lf 942181) (lf 945830694041813000) (lf 942181) (lf 942181)) (node (lf 3326247) (lf 134148203970608) (lf 3326247) (lf 3326247)) (lf 981863889643962384)))) (node (node (node (node (lf 1106053) (lf 8855193839290336739344) (lf 1106053) (lf 1106053)) (node (lf 61026049810471) (lf 819750797746552878) (lf 61026049810471) (lf 61026049810471)) (node (lf 7852597349) (lf 118756383162376) (lf 7852597349) (lf 7852597349)) (node (lf 3375425) (lf 118759604437048) (lf 3375425) (lf 3375425))) (node (node (lf 5301723143) (lf 1080956277062172696) (lf 5301723143) (lf 5301723143)) (node (lf 11585104750433446281242) (lf 1135026961187274842) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 16040943791) (lf 81367887298580) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 9003056058540317540434) (lf 3482023) (lf 3482023))) (node (node (lf 1946378259) (lf 1008900885000749084) (lf 1946378259) (lf 1946378259)) (node (lf 1695889) (lf 14966030372) (lf 1695889) (lf 1695889)) (node (lf 2056315) (lf 127550328537124) (lf 2056315) (lf 2056315)) (lf 94568940011548)) (node (node (lf 10805813393) (lf 7896134297435675148328) (lf 10805813393) (lf 10805813393)) (node (lf 15034163414) (lf 127550328922186) (lf 15034163414) (lf 15034163414)) (node (lf 3162371) (lf 93463454908458) (lf 3162371) (lf 3162371)) (lf 1080971125435793466))) (node (node (node (lf 1409359877) (lf 7822203192758487072784) (lf 1409359877) (lf 1409359877)) (node (lf 11216124826914795094032) (lf 9298167915131978907694) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16040911047) (lf 1044909887320719368) (lf 16040911047) (lf 16040911047)) (node (lf 3375433) (lf 118760543928380) (lf 3375433) (lf 3375433))) (node (node (lf 10035244966473436856328) (lf 954858784151683096) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1564855) (lf 6375653388) (lf 1564855) (lf 1564855)) (node (lf 1974505) (lf 828743700263141396) (lf 1974505) (lf 1974505)) (lf 3416479)) (node (node (lf 51129505521677) (lf 837755300651417628) (lf 51129505521677) (lf 51129505521677)) (node (lf 120410953392339) (lf 12818284592) (lf 120410953392339) (lf 120410953392339)) (node (lf 2072701) (lf 14496071716) (lf 2072701) (lf 2072701)) (lf 963862690173468712)) (node (node (lf 56628540203047) (lf 9298167911833444024360) (lf 56628540203047) (lf 56628540203047)) (node (lf 68725718605853) (lf 74769206706184) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490065) (lf 4563894320) (lf 3490065) (lf 3490065)) (lf 116561319755860))) (node (node (node (lf 13355835527) (lf 8855364976076177129488) (lf 13355835527) (lf 13355835527)) (node (lf 134152768077972) (lf 9298113878533520130106) (lf 134152768077972) (lf 134152768077972)) (node (lf 7181262891) (lf 6174310412) (lf 7181262891) (lf 7181262891)) (node (lf 3227987) (lf 6174621764) (lf 3227987) (lf 3227987))) (node (node (lf 14161436819) (lf 113257751363608) (lf 14161436819) (lf 14161436819)) (node (lf 1630279) (lf 14966030348) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 1098959680724041748) (lf 16309182643) (lf 16309182643)) (lf 107213927612432)) (node (node (lf 221199) (lf 9298167905236374257692) (lf 221199) (lf 221199)) (node (lf 51132995510293) (lf 891817741928415288) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007727) (lf 1099005860212703268) (lf 1007727) (lf 1007727)) (lf 123156845822019)) (node (node (lf 57727649128485) (lf 100067101835318) (lf 57727649128485) (lf 57727649128485)) (node (lf 1827023) (lf 118756382900232) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 118760543928368) (lf 3490079) (lf 3490079)) (lf 131954482544752))) (node (node (node (lf 5033271307) (lf 94568469200920) (lf 5033271307) (lf 5033271307)) (node (lf 3825655833) (lf 8265105231896812109908) (lf 3825655833) (lf 3825655833)) (node (lf 2072805) (lf 4563894284) (lf 2072805) (lf 2072805)) (node (lf 3375457) (lf 118760544108614) (lf 3375457) (lf 3375457))) (node (node (lf 3691192343) (lf 774711505353768988) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519692063694914) (lf 1044916484390510612) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986667575) (lf 101158828163108) (lf 7986667575) (lf 7986667575)) (lf 107212852920344)) (node (node (lf 1564823) (lf 6862972514117985091624) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248573974) (lf 14967046212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445859000902036996286) (lf 115454224400422) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 927841589735833654)) (node (node (lf 10994736881380117200906) (lf 1008923975818674262) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1892581) (lf 1098953083654111240) (lf 1892581) (lf 1892581)) (node (lf 3309867) (lf 118759201734706) (lf 3309867) (lf 3309867)) (lf 1134986279256260624)))) (node (node (node (node (lf 1597573) (lf 819749699845537808) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 8855364992568851546158) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852564517) (lf 891787497976676360) (lf 7852564517) (lf 7852564517)) (node (lf 3506497) (lf 118759604584504) (lf 3506497) (lf 3506497))) (node (node (lf 11745239183) (lf 100067101294616) (lf 11745239183) (lf 11745239183)) (node (lf 138001260044443) (lf 1135039055815180400) (lf 138001260044443) (lf 138001260044443)) (node (lf 8855513644349823500462) (lf 765693304540315668) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 1099005860212703324) (lf 3277173) (lf 3277173))) (node (node (lf 10537361555) (lf 7600842270470639566876) (lf 10537361555) (lf 10537361555)) (node (lf 1974497) (lf 105015708942374) (lf 1974497) (lf 1974497)) (node (lf 8255266907) (lf 101159633616932) (lf 8255266907) (lf 8255266907)) (lf 927831143905607708)) (node (node (lf 303139) (lf 8265096200508301541416) (lf 303139) (lf 303139)) (node (lf 104576584825608357357961242) (lf 115455097012306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3285391) (lf 1044928579018244138) (lf 3285391) (lf 3285391)) (lf 954876383787122766))) (node (node (node (lf 4630618117) (lf 8855220860888101011472) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 9297996782744185028662) (lf 12282388627) (lf 12282388627)) (node (lf 8121098345) (lf 828743699054886924) (lf 8121098345) (lf 8121098345)) (node (lf 3162443) (lf 14496120892) (lf 3162443) (lf 3162443))) (node (node (lf 3422724115) (lf 1080959575597105176) (lf 3422724115) (lf 3422724115)) (node (lf 1441222253529727008) (lf 97862910623756) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852679251) (lf 81368424349716) (lf 7852679251) (lf 7852679251)) (lf 3383707)) (node (node (lf 51131384569869) (lf 8043735265026314502172) (lf 51131384569869) (lf 51131384569869)) (node (lf 8043744303020015894674) (lf 108864469516336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 14020102025499227619420) (lf 118760543928356) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 107214062059566)) (node (node (lf 26940786663461) (lf 819750801236213806) (lf 26940786663461) (lf 26940786663461)) (node (lf 68725718556701) (lf 74772964802568) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293461) (lf 14496006192) (lf 3293461) (lf 3293461)) (lf 1080981569252753494))) (node (node (node (lf 1677860873) (lf 9298113855443775946768) (lf 1677860873) (lf 1677860873)) (node (lf 1499191) (lf 9298167921729048674362) (lf 1499191) (lf 1499191)) (node (lf 16040943787) (lf 4026925068) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1098993765584617540) (lf 3359063) (lf 3359063))) (node (node (lf 46731190542357) (lf 1080980466318344216) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023109831) (lf 81370236092436) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867109) (lf 118757188517908) (lf 68727597867109) (lf 68727597867109)) (lf 927831143100301328)) (node (node (lf 778255) (lf 783720904437121064) (lf 778255) (lf 778255)) (node (lf 134704738771155) (lf 12818350140) (lf 134704738771155) (lf 134704738771155)) (node (lf 14093889000144529899614) (lf 14495907878) (lf 14093889000144529899614) (lf 14093889000144529899614)) (lf 131952938975299)) (node (node (lf 31339370061833) (lf 1080966176693944378) (lf 31339370061833) (lf 31339370061833)) (node (lf 12987084341976450695200) (lf 74770817531912) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227941) (lf 14496120880) (lf 3227941) (lf 3227941)) (lf 756683904919994384))) (node (node (node (lf 11476885643) (lf 981870486713761816) (lf 11476885643) (lf 11476885643)) (node (lf 3825541145) (lf 9298140914424935563348) (lf 3825541145) (lf 3825541145)) (node (lf 1135039063198040236) (lf 14496071692) (lf 1135039063198040236) (lf 1135039063198040236)) (node (lf 3490145) (lf 1098987168514932806) (lf 3490145) (lf 3490145))) (node (node (lf 14429642899) (lf 7895963154052764991516) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 12818186276) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781943) (lf 14495825956) (lf 16577781943) (lf 16577781943)) (lf 107214866432024)) (node (node (lf 8191210140627507527822) (lf 8264925063722461151272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119311441649815) (lf 127556167467076) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067553) (lf 1098987168514752550) (lf 8658067553) (lf 8658067553)) (lf 981884785264377910)) (node (node (lf 102815948431499) (lf 1008926174841929818) (lf 102815948431499) (lf 102815948431499)) (node (lf 1876131) (lf 7748461248061741924360) (lf 1876131) (lf 1876131)) (node (lf 3162419) (lf 1044936275599523896) (lf 3162419) (lf 3162419)) (lf 6862891436130552741904)))) (node (node (node (node (lf 1597575) (lf 963864887921655824) (lf 1597575) (lf 1597575)) (node (lf 62125695688745) (lf 8855392014166615818286) (lf 62125695688745) (lf 62125695688745)) (node (lf 2007269) (lf 118756383211528) (lf 2007269) (lf 2007269)) (node (lf 3227973) (lf 1098979471933538360) (lf 3227973) (lf 3227973))) (node (node (lf 13892706439) (lf 117659287601176) (lf 13892706439) (lf 13892706439)) (node (lf 1126004372998013082) (lf 105012487651336) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13577380161132323209264) (lf 81368424251412) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3424633)) (node (node (lf 12550627475) (lf 783712105122873372) (lf 12550627475) (lf 12550627475)) (node (lf 131956429406352) (lf 14967046182) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980599003) (lf 4563894308) (lf 16980599003) (lf 16980599003)) (lf 981891931620196380)) (node (node (lf 1400995) (lf 8855401018067335692328) (lf 1400995) (lf 1400995)) (node (lf 122060489244826) (lf 14496292956) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 1044932977064558640) (lf 3178765) (lf 3178765)) (lf 1008919579315667022))) (node (node (node (lf 10000343173) (lf 8264961079325340647440) (lf 10000343173) (lf 10000343173)) (node (lf 133603213631667) (lf 8855392018564662329398) (lf 133603213631667) (lf 133603213631667)) (node (lf 108807751488355205487820840) (lf 1044916484389896204) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293515) (lf 14496268348) (lf 3293515) (lf 3293515))) (node (node (lf 10134659219) (lf 1008906378532012056) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 12818350092) (lf 565315) (lf 565315)) (node (lf 16577896691) (lf 118757188403220) (lf 16577896691) (lf 16577896691)) (lf 3539327)) (node (node (lf 87971467575444) (lf 9298113862040845713436) (lf 87971467575444) (lf 87971467575444)) (node (lf 1744981) (lf 12818546736) (lf 1744981) (lf 1744981)) (node (lf 16980599029) (lf 14496120868) (lf 16980599029) (lf 16980599029)) (lf 113261241720910)) (node (node (lf 31339370061863) (lf 1008901985586118702) (lf 31339370061863) (lf 31339370061863)) (node (lf 12839492374438441811996) (lf 666607516205088776) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 3473689) (lf 108856349327408) (lf 3473689) (lf 3473689)) (lf 1008926176385433690))) (node (node (node (lf 92918464454789) (lf 8265123208911926280208) (lf 92918464454789) (lf 92918464454789)) (node (lf 11437512781245968597014) (lf 8265096221399022469198) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 2072811) (lf 14495907852) (lf 2072811) (lf 2072811)) (node (lf 3359067) (lf 127550328897604) (lf 3359067) (lf 3359067))) (node (node (lf 117108525670547) (lf 119854821228568) (lf 117108525670547) (lf 117108525670547)) (node (lf 1035945575395639430) (lf 81370236354580) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13724936101522781798484) (lf 9002956945263654748180) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 963877532305375248)) (node (node (lf 1319055) (lf 954857690277511208) (lf 1319055) (lf 1319055)) (node (lf 134154915848402) (lf 6376095804) (lf 134154915848402) (lf 134154915848402)) (node (lf 2105535) (lf 101159633616934) (lf 2105535) (lf 2105535)) (lf 138550009159804)) (node (node (lf 128105521160329) (lf 1008919577772163150) (lf 128105521160329) (lf 128105521160329)) (node (lf 141302345441441) (lf 828737101985349640) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162407) (lf 14496268336) (lf 3162407) (lf 3162407)) (lf 837748699420622864))) (node (node (node (lf 1206973497100812292) (lf 1134992876326060056) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416639145) (lf 9298239993616737894484) (lf 12416639145) (lf 12416639145)) (node (lf 7449960495) (lf 14496268300) (lf 7449960495) (lf 7449960495)) (node (lf 3195235) (lf 127550328897610) (lf 3195235) (lf 3195235))) (node (node (lf 963870385950048390) (lf 756690507358601244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 61028197523471) (lf 6375833636) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926621122665) (lf 97859890708516) (lf 70926621122665) (lf 70926621122665)) (lf 117660831105048)) (node (node (lf 270365) (lf 8264961092519480180776) (lf 270365) (lf 270365)) (node (lf 8191327264458147414166) (lf 108858027098182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056889) (lf 1099005860212703270) (lf 1056889) (lf 1056889)) (lf 1080971125167358006)) (node (node (lf 8633859947400709554314) (lf 123156846018656) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 945857082321043512) (lf 3359031) (lf 3359031)) (lf 702640714760290320))))) (node (node (node (node (node (lf 90119) (lf 7895963147455695224848) (lf 90119) (lf 90119)) (node (lf 26941189349415) (lf 7822239238048180518958) (lf 26941189349415) (lf 26941189349415)) (node (lf 1990819) (lf 1044909887320457224) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 972886383511781432) (lf 3522875) (lf 3522875))) (node (node (lf 3154255887) (lf 927833887449874456) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 8855446081551400173658) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175194319) (lf 945837291111481364) (lf 16175194319) (lf 16175194319)) (node (lf 3375473) (lf 1098997070428012626) (lf 3375473) (lf 3375473))) (node (node (lf 10330428900450345598984) (lf 954857689472204828) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071978770998018190) (lf 14497079332) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872496543863466164280) (lf 115454224236580) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 10939727896)) (node (node (lf 270353) (lf 8855274917277769089064) (lf 270353) (lf 270353)) (node (lf 123159866687700) (lf 14496292938) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249050849) (lf 1044928579018031146) (lf 17249050849) (lf 17249050849)) (lf 954870335869190202))) (node (node (node (lf 7158066364012550996100) (lf 6715398548333900709904) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583703081) (lf 981880384332185646) (lf 7583703081) (lf 7583703081)) (node (lf 16040927463) (lf 118756383358984) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 6174572604) (lf 3211591) (lf 3211591))) (node (node (lf 26939175837705) (lf 819750793317302296) (lf 26939175837705) (lf 26939175837705)) (node (lf 8389107741) (lf 1098953083654496264) (lf 8389107741) (lf 8389107741)) (node (lf 16175194345) (lf 828743699323617300) (lf 16175194345) (lf 16175194345)) (lf 3219847)) (node (node (lf 1286173) (lf 7822257242551085383708) (lf 1286173) (lf 1286173)) (node (lf 102157552558725185994768402) (lf 105014769352746) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846250171) (lf 108856349327396) (lf 16846250171) (lf 16846250171)) (lf 819747502097350696)) (node (node (lf 10773348921001831055364) (lf 9298140890235679752232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53332555816989) (lf 134148203995228) (lf 53332555816989) (lf 53332555816989)) (node (lf 3375377) (lf 118759604289584) (lf 3375377) (lf 3375377)) (lf 981901280086278228))) (node (node (node (lf 9597689991) (lf 8855274904083629555728) (lf 9597689991) (lf 9597689991)) (node (lf 16443187349) (lf 9298239977124063477814) (lf 16443187349) (lf 16443187349)) (node (lf 131957033566376) (lf 4563697676) (lf 131957033566376) (lf 131957033566376)) (node (lf 3490127) (lf 108857825738820) (lf 3490127) (lf 3490127))) (node (node (lf 14161207443) (lf 963883575726948376) (lf 14161207443) (lf 14161207443)) (node (lf 1728707) (lf 14497079308) (lf 1728707) (lf 1728707)) (node (lf 16577880243) (lf 118757188468756) (lf 16577880243) (lf 16577880243)) (lf 107212047581200)) (node (node (lf 270359) (lf 981870488727535644) (lf 270359) (lf 270359)) (node (lf 46734814781461) (lf 118759201955890) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056879) (lf 127557845188644) (lf 1056879) (lf 1056879)) (lf 119858311487578)) (node (node (lf 57727112241161) (lf 963870387358842934) (lf 57727112241161) (lf 57727112241161)) (node (lf 1843423) (lf 74770012209160) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 127550328700976) (lf 3522845) (lf 3522845)) (lf 123158389522528))) (node (node (node (lf 92368641532036) (lf 9298239956233342550032) (lf 92368641532036) (lf 92368641532036)) (node (lf 1107989974220161174) (lf 8265123242996786741326) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2072817) (lf 118759604289548) (lf 2072817) (lf 2072817)) (node (lf 3277149) (lf 972892981521170502) (lf 3277149) (lf 3277149))) (node (node (lf 14295408773) (lf 131949449314328) (lf 14295408773) (lf 14295408773)) (node (lf 180326886850568) (lf 118757188689940) (lf 180326886850568) (lf 180326886850568)) (node (lf 2023543) (lf 1098959680724238356) (lf 2023543) (lf 2023543)) (lf 89619862323216)) (node (node (lf 1564827) (lf 94569275260968) (lf 1564827) (lf 1564827)) (node (lf 65426781003847) (lf 115455096930372) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023615) (lf 127550328635430) (lf 2023615) (lf 2023615)) (lf 95668451344430)) (node (node (lf 127555698237576) (lf 1008922876307046484) (lf 127555698237576) (lf 127555698237576)) (node (lf 876647) (lf 118756382998536) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 1099005860212703280) (lf 3162411) (lf 3162411)) (lf 1008885487810838544)))) (node (node (node (node (lf 1138821) (lf 756683910288834576) (lf 1138821) (lf 1138821)) (node (lf 11142328842871013457934) (lf 8855274920576303972398) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 7047258181) (lf 74772965261320) (lf 7047258181) (lf 7047258181)) (node (lf 3408193) (lf 972892980581646392) (lf 3408193) (lf 3408193))) (node (node (lf 5301985295) (lf 92367030124568) (lf 5301985295) (lf 5301985295)) (node (lf 11585104750433446215706) (lf 1080987063925211232) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16040911055) (lf 81368424169492) (lf 16040911055) (lf 16040911055)) (node (lf 3506545) (lf 127557845188700) (lf 3506545) (lf 3506545))) (node (node (lf 3959660571) (lf 1080958479038808092) (lf 3959660571) (lf 3959660571)) (node (lf 16175079631) (lf 127556167467044) (lf 16175079631) (lf 16175079631)) (node (lf 8389615723) (lf 134148203610148) (lf 8389615723) (lf 8389615723)) (lf 819744752848519196)) (node (node (lf 15100813469) (lf 8043708250025619996712) (lf 15100813469) (lf 15100813469)) (node (lf 15034163412) (lf 134148203995210) (lf 15034163412) (lf 15034163412)) (node (lf 3187075) (lf 93463454973994) (lf 3187075) (lf 3187075)) (lf 107214866939962))) (node (node (node (lf 2483101701) (lf 7895990169053459496976) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1080959576134516782) (lf 1466419) (lf 1466419)) (node (lf 16577781959) (lf 1098953083654471688) (lf 16577781959) (lf 16577781959)) (node (lf 3424585) (lf 108857825738812) (lf 3424585) (lf 3424585))) (node (node (lf 9731956873) (lf 963865983540641816) (lf 9731956873) (lf 9731956873)) (node (lf 1564847) (lf 105014769303564) (lf 1564847) (lf 1564847)) (node (lf 2105585) (lf 828743701471100948) (lf 2105585) (lf 2105585)) (lf 3506557)) (node (node (lf 33537050976269) (lf 8265069172313467502620) (lf 33537050976269) (lf 33537050976269)) (node (lf 133605092925651) (lf 6375833648) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727732084829) (lf 6174572580) (lf 68727732084829) (lf 68727732084829)) (lf 1080956280485314600)) (node (node (lf 88859811084653856798556166) (lf 1080956277599633448) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 68725987057749) (lf 74770012012552) (lf 68725987057749) (lf 68725987057749)) (node (lf 3522833) (lf 108856349261872) (lf 3522833) (lf 3522833)) (lf 1135023667417153620))) (node (node (node (lf 13355901063) (lf 9298086833846011674640) (lf 13355901063) (lf 13355901063)) (node (lf 134152768077972) (lf 8265105217603160948794) (lf 134152768077972) (lf 134152768077972)) (node (lf 1958123) (lf 4563714060) (lf 1958123) (lf 1958123)) (node (lf 3277139) (lf 118761349333060) (lf 3277139) (lf 3277139))) (node (node (lf 1220629) (lf 1135020364117164056) (lf 1220629) (lf 1220629)) (node (lf 5839118407) (lf 127556167467020) (lf 5839118407) (lf 5839118407)) (node (lf 9224480056519836713138) (lf 7748524305053594992660) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878297594512916496)) (node (node (lf 778267) (lf 1080949680529866780) (lf 778267) (lf 778267)) (node (lf 64327672045589) (lf 101161445703736) (lf 64327672045589) (lf 64327672045589)) (node (lf 1007711) (lf 93463454760998) (lf 1007711) (lf 1007711)) (lf 123158389948512)) (node (node (lf 31338833158153) (lf 1135007173199233078) (lf 31338833158153) (lf 31338833158153)) (node (lf 1843297) (lf 1044909887320260616) (lf 1843297) (lf 1843297)) (node (lf 3522847) (lf 108857825738800) (lf 3522847) (lf 3522847)) (lf 1135039060579942512))) (node (node (node (lf 5033385995) (lf 783712100156669976) (lf 5033385995) (lf 5033385995)) (node (lf 8120639543) (lf 8265123246295321624660) (lf 8120639543) (lf 8120639543)) (node (lf 16980418733) (lf 14496006156) (lf 16980418733) (lf 16980418733)) (node (lf 3408225) (lf 1044953874094161990) (lf 3408225) (lf 3408225))) (node (node (lf 5838675991) (lf 6420223628153316507676) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 1099000914557960212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577880279) (lf 4026843172) (lf 16577880279) (lf 16577880279)) (lf 11544059928)) (node (node (lf 1826967) (lf 7600842277067709333544) (lf 1826967) (lf 1826967)) (node (lf 119311441748167) (lf 12818546756) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105473) (lf 6174572582) (lf 2105473) (lf 2105473)) (lf 927848737836482614)) (node (node (lf 102816082665643) (lf 1080981569856733270) (lf 102816082665643) (lf 102816082665643)) (node (lf 1925349) (lf 828737102253850632) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 101159633649720) (lf 3359023) (lf 3359023)) (lf 6198808649475800924176)))) (node (node (node (node (lf 1138823) (lf 837764098355052560) (lf 1138823) (lf 1138823)) (node (lf 130854635823246) (lf 927837188803641390) (lf 130854635823246) (lf 130854635823246)) (node (lf 6778560549) (lf 7748524298456525225992) (lf 6778560549) (lf 6778560549)) (node (lf 3522881) (lf 1044953873154637880) (lf 3522881) (lf 3522881))) (node (node (lf 13892722831) (lf 102266124582936) (lf 13892722831) (lf 13892722831)) (node (lf 855786745484361882) (lf 74773166129160) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1974385) (lf 765693305479839764) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 10537361547) (lf 7822203199355556839452) (lf 10537361547) (lf 10537361547)) (node (lf 1843345) (lf 12818284582) (lf 1843345) (lf 1843345)) (node (lf 8255135803) (lf 118759604289572) (lf 8255135803) (lf 8255135803)) (lf 927848736091652124)) (node (node (lf 319523) (lf 8855392010868080934952) (lf 319523) (lf 319523)) (node (lf 104576584825608357357895706) (lf 1098993765584724050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293443) (lf 97860561813552) (lf 3293443) (lf 3293443)) (lf 963883583041880142))) (node (node (node (lf 2483200005) (lf 783705508053106704) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 7896134305132256542774) (lf 16308953267) (lf 16308953267)) (node (lf 66528037642281) (lf 81367887151116) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195211) (lf 127550328750140) (lf 3195211) (lf 3195211))) (node (node (lf 5570207763) (lf 95665565057048) (lf 5570207763) (lf 5570207763)) (node (lf 1441222253529661472) (lf 105015708942348) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 7852679219) (lf 891794094777925652) (lf 7852679219) (lf 7852679219)) (lf 3441023)) (node (node (lf 85837127663781805736280084) (lf 8265096193911231774748) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8929188018558074372242) (lf 12818399280) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 14020102025499227619388) (lf 108857825738788) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 100067102187574)) (node (node (lf 31338833174565) (lf 837765199745728558) (lf 31338833174565) (lf 31338833174565)) (node (lf 12839492374438441861204) (lf 666607514057605128) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3375385) (lf 6174507056) (lf 3375385) (lf 3375385)) (lf 1080981571400237142))) (node (node (node (lf 2751602697) (lf 8265105194513416765456) (lf 2751602697) (lf 2751602697)) (node (lf 30239992635415) (lf 9298239979323086733370) (lf 30239992635415) (lf 30239992635415)) (node (lf 16846250155) (lf 4563795980) (lf 16846250155) (lf 16846250155)) (node (lf 3408215) (lf 14496268356) (lf 3408215) (lf 3408215))) (node (node (lf 10182981044251920580612) (lf 116556286296088) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1035945575865442498) (lf 105013292875796) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727597867093) (lf 972892978165727252) (lf 68727597867093) (lf 68727597867093)) (lf 927848735286345744)) (node (node (lf 10551960966120767406094) (lf 819749701456150568) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 119311307530389) (lf 6375899196) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 127550328537126) (lf 2105595) (lf 2105595)) (lf 131954482970736)) (node (node (lf 57728186064937) (lf 102266125090874) (lf 57728186064937) (lf 57728186064937)) (node (lf 1585337444088922144) (lf 118756382916616) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3260709) (lf 127550328750128) (lf 3260709) (lf 3260709)) (lf 94567663861776))) (node (node (node (lf 93468824289419) (lf 1008892084880637976) (lf 93468824289419) (lf 93468824289419)) (node (lf 8120639529) (lf 8855446078252865290324) (lf 8120639529) (lf 8120639529)) (node (lf 1957999) (lf 6174572556) (lf 1957999) (lf 1957999)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))) (node (node (lf 12282159239) (lf 8043537106642709839900) (lf 12282159239) (lf 12282159239)) (node (lf 1695823) (lf 6375735332) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 127550328455204) (lf 16577650871) (lf 16577650871)) (lf 113262784528408)) (node (node (lf 1318945) (lf 8855220874082240544808) (lf 1318945) (lf 1318945)) (node (lf 135804116164807) (lf 127550328922180) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056893) (lf 1098993765584617510) (lf 1056893) (lf 1056893)) (lf 981891933365026870)) (node (node (lf 129205167038635) (lf 1080983768879988826) (lf 129205167038635) (lf 129205167038635)) (node (lf 1925351) (lf 972878683709046792) (lf 1925351) (lf 1925351)) (node (lf 3195187) (lf 1098979471933276216) (lf 3195187) (lf 3195187)) (lf 7822122127965194256400)))) (node (node (node (node (lf 1204363) (lf 1008900884195442704) (lf 1204363) (lf 1204363)) (node (lf 3288719377) (lf 954858786567913518) (lf 3288719377) (lf 3288719377)) (node (lf 1892455) (lf 1044909887320571912) (lf 1892455) (lf 1892455)) (node (lf 3260741) (lf 108856349327420) (lf 3260741) (lf 3260741))) (node (node (lf 13892968591) (lf 123156845821976) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 74773166522376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1657386792662138928) (lf 118757188304916) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 3449251)) (node (node (lf 14698111123) (lf 7822239228152575868956) (lf 14698111123) (lf 14698111123)) (node (lf 1728595) (lf 12818546726) (lf 1728595) (lf 1728595)) (node (lf 16980598971) (lf 108856349261860) (lf 16980598971) (lf 16980598971)) (lf 1008913529384468508)) (node (node (lf 1466531) (lf 9298122875837170237480) (lf 1466531) (lf 1466531)) (node (lf 1126021967331868826) (lf 14967046236) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244301) (lf 101159096746032) (lf 3244301) (lf 3244301)) (lf 1080977173353726030))) (node (node (node (lf 9933226117) (lf 8855256889685120040976) (lf 9933226117) (lf 9933226117)) (node (lf 8929061901273685835922) (lf 8265123229802647207990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131957033582820) (lf 1098959680723648524) (lf 131957033582820) (lf 131957033582820)) (node (lf 3342667) (lf 127557845188668) (lf 3342667) (lf 3342667))) (node (node (lf 10403094675) (lf 1080963973643681816) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 6375899148) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 81370034962452) (lf 16846332147) (lf 16846332147)) (lf 116561319460899)) (node (node (lf 87971467575444) (lf 8265105201110486532124) (lf 87971467575444) (lf 87971467575444)) (node (lf 51132995625029) (lf 6376095792) (lf 51132995625029) (lf 51132995625029)) (node (lf 17249050869) (lf 118761349333028) (lf 17249050869) (lf 17249050869)) (lf 113262785298510)) (node (node (lf 26940786663433) (lf 1080959579624177710) (lf 26940786663433) (lf 26940786663433)) (node (lf 794719) (lf 7748299118475156291592) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 4966613040) (lf 3490073) (lf 3490073)) (lf 1080983770423492698))) (node (node (node (lf 756683911430455428) (lf 8855446040869469945872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855785096552530070) (lf 9298113889528636407886) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 16980467885) (lf 6174408716) (lf 16980467885) (lf 16980467885)) (node (lf 3391835) (lf 134148203970628) (lf 3391835) (lf 3391835))) (node (node (lf 14295408787) (lf 1135026961187029016) (lf 14295408787) (lf 14295408787)) (node (lf 7047012421) (lf 122605479165972) (lf 7047012421) (lf 7047012421)) (node (lf 16980549875) (lf 118757188665364) (lf 16980549875) (lf 16980549875)) (lf 981891930814890000)) (node (node (lf 1564833) (lf 963864889532268584) (lf 1564833) (lf 1564833)) (node (lf 118761551708308) (lf 127556167467068) (lf 118761551708308) (lf 118761551708308)) (node (lf 2056439) (lf 118759604289574) (lf 2056439) (lf 2056439)) (lf 138551552737404)) (node (node (lf 12349415560) (lf 1080977171810222158) (lf 12349415560) (lf 12349415560)) (node (lf 1153045214564909216) (lf 74770817613832) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211559) (lf 127557845188656) (lf 3211559) (lf 3211559)) (lf 927820693310210064))) (node (node (node (lf 1206980094371930122) (lf 94569274605592) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12416630952) (lf 1135023662652391508) (lf 12416630952) (lf 12416630952)) (node (lf 7449927759) (lf 127557845188620) (lf 7449927759) (lf 7449927759)) (node (lf 3260771) (lf 134148203970634) (lf 3260771) (lf 3260771))) (node (node (lf 84626873552489231146975240) (lf 9297915703657241051164) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12322920488879339945998) (lf 12818350116) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926621122617) (lf 101158828245028) (lf 70926621122617) (lf 70926621122617)) (lf 119859854393368)) (node (node (lf 6509830173) (lf 8855256902879259574312) (lf 6509830173) (lf 6509830173)) (node (lf 9076798002144061571222) (lf 108858027245638) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8657969249) (lf 828755793683021866) (lf 8657969249) (lf 8657969249)) (lf 107214598504502)) (node (node (lf 8633913990596238000266) (lf 1135030262943416416) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1990891) (lf 74771354583048) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 118759604387896) (lf 3424567) (lf 3424567)) (lf 774711504548462608))))) (node (node (node (node (node (lf 155659) (lf 8043537100045640073232) (lf 155659) (lf 155659)) (node (lf 26941189316623) (lf 8264961095818015064110) (lf 26941189316623) (lf 26941189316623)) (node (lf 8929278100447367282850) (lf 1098953083654209544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277117) (lf 891813887463702584) (lf 3277117) (lf 3277117))) (node (node (lf 5301739535) (lf 954855485616750616) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 1008926171352268890) (lf 67623924949035) (lf 67623924949035)) (node (lf 16175194287) (lf 81370034765844) (lf 16175194287) (lf 16175194287)) (node (lf 3441009) (lf 1044950569250947154) (lf 3441009) (lf 3441009))) (node (node (lf 10330428900450345582600) (lf 963864888726962204) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1843407) (lf 14967046180) (lf 1843407) (lf 1843407)) (node (lf 13872528070710259417144) (lf 14495907876) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 13087211544)) (node (node (lf 6509830161) (lf 837761897721184296) (lf 6509830161) (lf 6509830161)) (node (lf 123159866687700) (lf 6376095818) (lf 123159866687700) (lf 123159866687700)) (node (lf 17248952545) (lf 801734196187250730) (lf 17248952545) (lf 17248952545)) (lf 1008913531397734458))) (node (node (node (lf 1089541) (lf 6862972500923845558288) (lf 1089541) (lf 1089541)) (node (lf 62125695639569) (lf 8855446057362144362542) (lf 62125695639569) (lf 62125695639569)) (node (lf 16577798375) (lf 1044953869933412360) (lf 16577798375) (lf 16577798375)) (node (lf 3293511) (lf 127550328700988) (lf 3293511) (lf 3293511))) (node (node (lf 10035172900632860393480) (lf 837765192095219736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1423205656064114716) (lf 81370235961356) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1974511) (lf 828743699860488212) (lf 1974511) (lf 1974511)) (lf 3375485)) (node (node (lf 33537051025429) (lf 8264979100320919928860) (lf 33537051025429) (lf 33537051025429)) (node (lf 102158438020455122562727954) (lf 860288695306485802) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846119099) (lf 4966613028) (lf 16846119099) (lf 16846119099)) (lf 837761900606865448)) (node (node (lf 1315106069256880132) (lf 8855446054063609479208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 68725718605909) (lf 1099005860212703327) (lf 68725718605909) (lf 68725718605909)) (node (lf 3440913) (lf 101161244229680) (lf 3440913) (lf 3440913)) (lf 1008922877850550356))) (node (node (node (lf 10134560903) (lf 7896134284241535614992) (lf 10134560903) (lf 10134560903)) (node (lf 12349489300) (lf 1135007169977974838) (lf 12349489300) (lf 12349489300)) (node (lf 7449960523) (lf 108856349065228) (lf 7449960523) (lf 7449960523)) (node (lf 3539279) (lf 1044943972181000260) (lf 3539279) (lf 3539279))) (node (node (lf 12013756563) (lf 981897974504865816) (lf 12013756563) (lf 12013756563)) (node (lf 5704818693) (lf 14496292876) (lf 5704818693) (lf 5704818693)) (node (lf 16846315731) (lf 81370035027988) (lf 16846315731) (lf 16846315731)) (lf 878287698908119056)) (node (node (lf 778273) (lf 8855446047466539712540) (lf 778273) (lf 778273)) (node (lf 64327135158293) (lf 101161445589048) (lf 64327135158293) (lf 64327135158293)) (node (lf 1056863) (lf 127550328897572) (lf 1056863) (lf 1056863)) (lf 123156845821987)) (node (node (lf 31339370061861) (lf 1008906383632629814) (lf 31339370061861) (lf 31339370061861)) (node (lf 1827035) (lf 828737101985251336) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 134148203774000) (lf 3359007) (lf 3359007)) (lf 1135030264486920288))) (node (node (node (lf 1138699) (lf 1134986279257047056) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 8855419053356566134862) (lf 1515577) (lf 1515577)) (node (lf 16980517037) (lf 101161244229644) (lf 16980517037) (lf 16980517037)) (node (lf 3293533) (lf 945864779573641286) (lf 3293533) (lf 3293533))) (node (node (lf 954848892909928580) (lf 1135039055815114776) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 180326886834184) (lf 122610043224084) (lf 180326886834184) (lf 180326886834184)) (node (lf 8121147479) (lf 9003056024455457079316) (lf 8121147479) (lf 8121147479)) (lf 107212048367632)) (node (node (lf 1826971) (lf 1135001675372658728) (lf 1826971) (lf 1826971)) (node (lf 47834326425623) (lf 122609640030276) (lf 47834326425623) (lf 47834326425623)) (node (lf 1958111) (lf 108856349327398) (lf 1958111) (lf 1958111)) (lf 107214061633582)) (node (node (lf 1400875) (lf 1080980470345105492) (lf 1400875) (lf 1400875)) (node (lf 942187) (lf 74772965097480) (lf 942187) (lf 942187)) (node (lf 3195179) (lf 1044932977064640562) (lf 3195179) (lf 3195179)) (lf 1080943082922508304)))) (node (node (node (node (lf 1204357) (lf 9297915697060171284496) (lf 1204357) (lf 1204357)) (node (lf 104465350082702) (lf 837765196256067630) (lf 104465350082702) (lf 104465350082702)) (node (lf 7047258149) (lf 1044909887320522760) (lf 7047258149) (lf 7047258149)) (node (lf 3440961) (lf 945857082992246840) (lf 3440961) (lf 3440961))) (node (node (lf 9731956875) (lf 1134999473395925016) (lf 9731956875) (lf 9731956875)) (node (lf 102816351084699) (lf 9298240000213807661152) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911023) (lf 945837291111497748) (lf 16040911023) (lf 16040911023)) (node (lf 3539313) (lf 134154915053660) (lf 3539313) (lf 3539313))) (node (node (lf 6107144219) (lf 94568469954588) (lf 6107144219) (lf 6107144219)) (node (lf 15101190289) (lf 134148203995172) (lf 15101190289) (lf 15101190289)) (node (lf 8389615707) (lf 1044932977064558628) (lf 8389615707) (lf 8389615707)) (lf 878301993364799516)) (node (node (lf 15100813457) (lf 8855364989270316662824) (lf 15100813457) (lf 15100813457)) (node (lf 1794139) (lf 118761349439570) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 118758664863786) (lf 3219847) (lf 3219847)) (lf 1135014320964337722))) (node (node (node (lf 1409392645) (lf 8043564121643404345360) (lf 1409392645) (lf 1409392645)) (node (lf 11289920815357025861650) (lf 9298239972726016966702) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108016365787996358) (lf 81366276538380) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3457353) (lf 1044943972181000252) (lf 3457353) (lf 3457353))) (node (node (lf 10805715081) (lf 981880382318559256) (lf 10805715081) (lf 10805715081)) (node (lf 4094107697) (lf 93464864047116) (lf 4094107697) (lf 4094107697)) (node (lf 17248952553) (lf 8560117993903508357140) (lf 17248952553) (lf 17248952553)) (lf 3539325)) (node (node (lf 51129237020685) (lf 8855364982673246896156) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211795902611) (lf 12818350128) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727732084797) (lf 127550328700964) (lf 68727732084797) (lf 68727732084797)) (lf 92369916461096)) (node (node (lf 88859811120682653817520134) (lf 9298239969427482083368) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53332555767837) (lf 74771354189832) (lf 53332555767837) (lf 53332555767837)) (node (lf 3178773) (lf 4966547504) (lf 3178773) (lf 3178773)) (lf 981902379597906006))) (node (node (node (lf 891795199122014343) (lf 8043735258429244735504) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 16376021140) (lf 8855419042361449857082) (lf 16376021140) (lf 16376021140)) (node (lf 2056427) (lf 93463454760972) (lf 2056427) (lf 2056427)) (node (lf 3342675) (lf 115454895603780) (lf 3342675) (lf 3342675))) (node (node (lf 15944596496403) (lf 981901273039798296) (lf 15944596496403) (lf 15944596496403)) (node (lf 6912860231) (lf 127550328922124) (lf 6912860231) (lf 6912860231)) (node (lf 2007157) (lf 891794096254402580) (lf 2007157) (lf 2007157)) (lf 819744752043212816)) (node (node (lf 188431) (lf 9298239962830412316700) (lf 188431) (lf 188431)) (node (lf 64327135043605) (lf 118760075100216) (lf 64327135043605) (lf 64327135043605)) (node (lf 974959) (lf 101158828245030) (lf 974959) (lf 974959)) (lf 131952938975267)) (node (node (lf 57728185999397) (lf 927843789363068986) (lf 57728185999397) (lf 57728185999397)) (node (lf 1585337444088922204) (lf 74770012225544) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3178789) (lf 1044943972181000240) (lf 3178789) (lf 3178789)) (lf 138551552344184))) (node (node (node (lf 5033517067) (lf 837755296490422296) (lf 5033517067) (lf 5033517067)) (node (lf 66524279136297) (lf 8855419056655101018196) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876141) (lf 127550328635404) (lf 1876141) (lf 1876141)) (node (lf 3440993) (lf 1098997069622706246) (lf 3440993) (lf 3440993))) (node (node (lf 5838921751) (lf 6862945485923151052828) (lf 5838921751) (lf 5838921751)) (node (lf 12175328513094792527882) (lf 12818104356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577880247) (lf 4563714084) (lf 16577880247) (lf 16577880247)) (lf 13087637528)) (node (node (lf 1564815) (lf 7822203205952626606120) (lf 1564815) (lf 1564815)) (node (lf 135804250415315) (lf 6376095812) (lf 135804250415315) (lf 135804250415315)) (node (lf 8658067577) (lf 134148203773990) (lf 8658067577) (lf 8658067577)) (lf 954863187500105782)) (node (node (lf 96218878664843) (lf 117659287879766) (lf 96218878664843) (lf 96218878664843)) (node (lf 1990885) (lf 828737102790721544) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 118759604322360) (lf 3506479) (lf 3506479)) (lf 774704907478597648)))) (node (node (node (node (lf 1204359) (lf 927836090902626320) (lf 1204359) (lf 1204359)) (node (lf 3288719401) (lf 7896161322331974303790) (lf 3288719401) (lf 3288719401)) (node (lf 1908965) (lf 972886380290555912) (lf 1908965) (lf 1908965)) (node (lf 3547567) (lf 1098997068683182136) (lf 3547567) (lf 3547567))) (node (node (lf 11745222795) (lf 113261241024536) (lf 11745222795) (lf 11745222795)) (node (lf 1126004372998078634) (lf 666607518017028104) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 62129856913457) (lf 828743699055116308) (lf 62129856913457) (lf 62129856913457)) (lf 3252619)) (node (node (lf 12550643867) (lf 8264925057125391384604) (lf 12550643867) (lf 12550643867)) (node (lf 1974417) (lf 12818350118) (lf 1974417) (lf 1974417)) (node (lf 16980599027) (lf 101161244229668) (lf 16980599027) (lf 16980599027)) (lf 954870333855924252)) (node (node (lf 352291) (lf 954855488033030184) (lf 352291) (lf 352291)) (node (lf 138003407855771) (lf 1099000918718709842) (lf 138003407855771) (lf 138003407855771)) (node (lf 3318163) (lf 97861098684464) (lf 3318163) (lf 3318163)) (lf 981897979403911246))) (node (node (node (lf 4630683653) (lf 9297942718657935556624) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 8043708257722201391158) (lf 12550824083) (lf 12550824083)) (node (lf 7584161833) (lf 81368424022028) (lf 7584161833) (lf 7584161833)) (node (lf 3244363) (lf 1044950569250865212) (lf 3244363) (lf 3244363))) (node (node (lf 3422773267) (lf 1135002771930857496) (lf 3422773267) (lf 3422773267)) (node (lf 1441222253261226016) (lf 101161445556236) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 8255332403) (lf 81368827002900) (lf 8255332403) (lf 8255332403)) (lf 3473791)) (node (node (lf 85837127663781805736280076) (lf 8855392004271011168284) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8929206032956583854226) (lf 14497079344) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 114852675792889672658288700) (lf 1044943972181000228) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 107214598930486)) (node (node (lf 22542605918217) (lf 954858790057574446) (lf 22542605918217) (lf 22542605918217)) (node (lf 12839366271999406669852) (lf 6789068426640514777096) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3408153) (lf 127550328635440) (lf 3408153) (lf 3408153)) (lf 117660831383638))) (node (node (node (lf 2751668233) (lf 8855401004873196158992) (lf 2751668233) (lf 2751668233)) (node (lf 65424633258023) (lf 1135009369001230394) (lf 65424633258023) (lf 65424633258023)) (node (lf 16980517099) (lf 108856349163532) (lf 16980517099) (lf 16980517099)) (node (lf 3424599) (lf 127557845188676) (lf 3424599) (lf 3424599))) (node (node (lf 10182981046450943836164) (lf 1135023662652096536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 963883583311200390) (lf 105013292957716) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727329300565) (lf 945837291782946836) (lf 68727329300565) (lf 68727329300565)) (lf 954870333050617872)) (node (node (lf 1319067) (lf 837764099965665320) (lf 1319067) (lf 1319067)) (node (lf 134704470319253) (lf 6375948348) (lf 134704470319253) (lf 134704470319253)) (node (lf 2105591) (lf 97860561813542) (lf 2105591) (lf 2105591)) (lf 11544060024)) (node (node (lf 57727649128457) (lf 1135009372222488634) (lf 57727649128457) (lf 57727649128457)) (node (lf 17248821465) (lf 1044909887320277000) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 118761349333040) (lf 3309861) (lf 3309861)) (lf 783705503086870544))) (node (node (node (lf 15944059559941) (lf 1080949679992307736) (lf 15944059559941) (lf 15944059559941)) (node (lf 8120639513) (lf 1008922872817385556) (lf 8120639513) (lf 8120639513)) (node (lf 7584211023) (lf 118760543928332) (lf 7584211023) (lf 7584211023)) (node (lf 3539297) (lf 115454895603786) (lf 3539297) (lf 3539297))) (node (node (lf 14429642887) (lf 8264898035527627112476) (lf 14429642887) (lf 14429642887)) (node (lf 61028197556295) (lf 105015708942372) (lf 61028197556295) (lf 61028197556295)) (node (lf 1112522164304265398) (lf 93463454760996) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 116561319460888)) (node (node (lf 2214830105) (lf 783718702192640040) (lf 2214830105) (lf 2214830105)) (node (lf 118211661586583) (lf 134148203995204) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658034801) (lf 127557845188646) (lf 8658034801) (lf 8658034801)) (lf 1008913531129298998)) (node (node (lf 6862972516324592599178) (lf 1135026964408533082) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1990887) (lf 828737104401334280) (lf 1990887) (lf 1990887)) (node (lf 3227955) (lf 891813885987291192) (lf 3227955) (lf 3227955)) (lf 8264843985735028801552)))) (node (node (node (node (lf 1597579) (lf 1080958478233501712) (lf 1597579) (lf 1597579)) (node (lf 7583703087) (lf 8855401021365870575662) (lf 7583703087) (lf 7583703087)) (node (lf 7047274567) (lf 945830694713180168) (lf 7047274567) (lf 7047274567)) (node (lf 3293509) (lf 4966613052) (lf 3293509) (lf 3293509))) (node (node (lf 7600842263877932630150) (lf 131952938975256) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094124061) (lf 74773166587912) (lf 4094124061) (lf 4094124061)) (node (lf 1657395039200722992) (lf 81370034864148) (lf 1657395039200722992) (lf 1657395039200722992)) (lf 3506553)) (node (node (lf 12550627467) (lf 8855256896282189807644) (lf 12550627467) (lf 12550627467)) (node (lf 50033618231379) (lf 14966030374) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315739) (lf 14496006180) (lf 16846315739) (lf 16846315739)) (lf 107212853674012)) (node (node (lf 1315073083908046852) (lf 8265123222106065813544) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 137453853434010) (lf 134154915053663) (lf 137453853434010) (lf 137453853434010)) (node (lf 3260685) (lf 101159633616944) (lf 3260685) (lf 3260685)) (lf 113262784872526))) (node (node (node (lf 1105927) (lf 819734305072136208) (lf 1105927) (lf 1105927)) (node (lf 12416606357) (lf 8855446061760190873654) (lf 12416606357) (lf 12416606357)) (node (lf 1080992019110461608) (lf 3221520396) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359055) (lf 127550328897596) (lf 3359055) (lf 3359055))) (node (node (lf 12013707411) (lf 100063611633688) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 108858027065356) (lf 614467) (lf 614467)) (node (lf 16443662547) (lf 1044916484390223892) (lf 16443662547) (lf 16443662547)) (lf 123158389325859)) (node (node (lf 10738704538) (lf 8855401011470265925660) (lf 10738704538) (lf 10738704538)) (node (lf 64327672045651) (lf 14966030384) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754468946164) (lf 115454895603748) (lf 140754468946164) (lf 140754468946164)) (lf 116561320181844)) (node (node (lf 57727649128487) (lf 95669055324206) (lf 57727649128487) (lf 57727649128487)) (node (lf 778331) (lf 666607517815701512) (lf 778331) (lf 778331)) (node (lf 3522841) (lf 115454224400432) (lf 3522841) (lf 3522841)) (lf 119859854639194))) (node (node (node (lf 79174032212100) (lf 1008885489422041104) (lf 79174032212100) (lf 79174032212100)) (node (lf 1107989974287311026) (lf 8043744299713359953998) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1925293) (lf 127550328537100) (lf 1925293) (lf 1925293)) (node (lf 3490139) (lf 1099005860212703300) (lf 3490139) (lf 3490139))) (node (node (lf 10537312389) (lf 1080987063388209176) (lf 10537312389) (lf 10537312389)) (node (lf 4765294601) (lf 891794096455729172) (lf 4765294601) (lf 4765294601)) (node (lf 16443662549) (lf 1044953870738718740) (lf 16443662549) (lf 16443662549)) (lf 1008913528579162128)) (node (node (lf 1826977) (lf 981879288041783336) (lf 1826977) (lf 1826977)) (node (lf 134154714497172) (lf 108858027065412) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056431) (lf 1044936275599491110) (lf 2056431) (lf 2056431)) (lf 954870335063883822)) (node (node (lf 15570763945) (lf 113261241368654) (lf 15570763945) (lf 15570763945)) (node (lf 843877) (lf 74771354484744) (lf 843877) (lf 843877)) (node (lf 3260711) (lf 134154915053616) (lf 3260711) (lf 3260711)) (lf 954842291477086224))) (node (node (node (lf 1206980094170578948) (lf 783718697226534936) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1531963) (lf 8265123247394833252438) (lf 1531963) (lf 1531963)) (node (lf 7449731119) (lf 828743699055018004) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 1099005860212703306) (lf 3342691) (lf 3342691))) (node (node (lf 10330320810210796666888) (lf 783720903631814684) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12322920488879339913230) (lf 6375899172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077753) (lf 4026925092) (lf 66528306077753) (lf 66528306077753)) (lf 123158389325848)) (node (node (lf 2214797329) (lf 819747499211669544) (lf 2214797329) (lf 2214797329)) (node (lf 9076798002144061472918) (lf 1098987168514957382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056881) (lf 93462515286058) (lf 1056881) (lf 1056881)) (lf 1135014320695902262)) (node (node (lf 8633913991695749628042) (lf 131952939040880) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1925315) (lf 891787497708158984) (lf 1925315) (lf 1925315)) (node (lf 3522871) (lf 101161244327992) (lf 3522871) (lf 3522871)) (lf 6420223621556246741008))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264898028930557345808) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841409253391) (lf 8855256906177794457646) (lf 25841409253391) (lf 25841409253391)) (node (lf 1876069) (lf 945830694041976840) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 8560181064089500958776) (lf 3350935) (lf 3350935))) (node (node (lf 5301723147) (lf 1008898681950502936) (lf 5301723147) (lf 5301723147)) (node (lf 67623924949019) (lf 9298239996915272777818) (lf 67623924949019) (lf 67623924949019)) (node (lf 16040943823) (lf 1098959680723779604) (lf 16040943823) (lf 16040943823)) (node (lf 3457393) (lf 1098993765584699474) (lf 3457393) (lf 3457393))) (node (node (lf 1269787) (lf 981879287236476956) (lf 1269787) (lf 1269787)) (node (lf 1974479) (lf 6376095780) (lf 1974479) (lf 1974479)) (node (lf 13872528070710125199416) (lf 6174408740) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 138551552344088)) (node (node (lf 794657) (lf 9297996775047603634216) (lf 794657) (lf 794657)) (node (lf 14564376788) (lf 127556167467082) (lf 14564376788) (lf 14564376788)) (node (lf 141304157569248) (lf 828755793951522858) (lf 141304157569248) (lf 141304157569248)) (lf 1080966176089964602))) (node (node (node (lf 872488965) (lf 7600842263873569800208) (lf 872488965) (lf 872488965)) (node (lf 7583703057) (lf 1008901982096457774) (lf 7583703057) (lf 7583703057)) (node (lf 15638257863) (lf 1098997065461956616) (lf 15638257863) (lf 15638257863)) (node (lf 3342663) (lf 134148203774012) (lf 3342663) (lf 3342663))) (node (node (lf 10035244966473436872712) (lf 927837185984806936) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1564859) (lf 6375637004) (lf 1564859) (lf 1564859)) (node (lf 16175194345) (lf 7305739396888977145876) (lf 16175194345) (lf 16175194345)) (lf 3391869)) (node (node (lf 51131384569883) (lf 8855274910680699322396) (lf 51131384569883) (lf 51131384569883)) (node (lf 102158438020456222074355730) (lf 105014769565738) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9298289549712696230074) (lf 115454224400420) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 927833893154439208)) (node (node (lf 30239724216359) (lf 1008898683561574440) (lf 30239724216359) (lf 30239724216359)) (node (lf 51133398294557) (lf 666607512983797768) (lf 51133398294557) (lf 51133398294557)) (node (lf 3457297) (lf 1044936275599491120) (lf 3457297) (lf 3457297)) (lf 1080980471888609364))) (node (node (node (lf 13355786375) (lf 8043708236831480463376) (lf 13355786375) (lf 13355786375)) (node (lf 16376070322) (lf 9298086856935755857978) (lf 16376070322) (lf 16376070322)) (node (lf 8255266891) (lf 14495809548) (lf 8255266891) (lf 8255266891)) (node (lf 3162451) (lf 14496120900) (lf 3162451) (lf 3162451))) (node (node (lf 14161240211) (lf 1008919572671741976) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 6376095756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846315699) (lf 1044916484390289428) (lf 16846315699) (lf 16846315699)) (lf 94568939913232)) (node (node (lf 221207) (lf 1008892086491807772) (lf 221207) (lf 221207)) (node (lf 64327672045637) (lf 101161445654584) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007735) (lf 134148203970596) (lf 1007735) (lf 1007735)) (lf 123156846370912)) (node (node (lf 26940786647049) (lf 1080963977670688822) (lf 26940786647049) (lf 26940786647049)) (node (lf 1827031) (lf 74770817515528) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 108856617779248) (lf 3440927) (lf 3440927)) (lf 131952335061104))) (node (node (node (lf 2885787659) (lf 756690501989793816) (lf 2885787659) (lf 2885787659)) (node (lf 3825655849) (lf 9298167932724164952142) (lf 3825655849) (lf 3825655849)) (node (lf 1974445) (lf 1098979471933243404) (lf 1974445) (lf 1974445)) (node (lf 3318163) (lf 8560235114981610897478) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 138546787581976) (lf 1237015) (lf 1237015)) (node (lf 58829979639883) (lf 81370236551188) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147447) (lf 3221536804) (lf 8121147447) (lf 8121147447)) (lf 1135014318145765392)) (node (node (lf 1237135) (lf 6715398561528040243240) (lf 1237135) (lf 1237135)) (node (lf 12618104422856248672278) (lf 14496292932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 4966613030) (lf 1958079) (lf 1958079)) (lf 1135014320159031342)) (node (node (lf 10994736874783047434250) (lf 116559776251988) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 106994141370981130044981282) (lf 1044909887320358920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 945853783786160178) (lf 3244331) (lf 3244331)) (lf 79172890460176)))) (node (node (node (node (lf 1335429) (lf 783720902826508304) (lf 1335429) (lf 1335429)) (node (lf 130854635823274) (lf 7822347324439237607470) (lf 130854635823274) (lf 130854635823274)) (node (lf 7852564549) (lf 1098953083654275080) (lf 7852564549) (lf 7852564549)) (node (lf 3473729) (lf 9002956965054864048184) (lf 3473729) (lf 3473729))) (node (node (lf 9731956871) (lf 95669054717976) (lf 9731956871) (lf 9731956871)) (node (lf 138001260109995) (lf 1135030259722158176) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040714415) (lf 1098959680723795988) (lf 16040714415) (lf 16040714415)) (node (lf 3178869) (lf 1099005866923688040) (lf 3178869) (lf 3178869))) (node (node (lf 6107389979) (lf 1135001674567352348) (lf 6107389979) (lf 6107389979)) (node (lf 16174932113) (lf 12818186278) (lf 16174932113) (lf 16174932113)) (node (lf 8389615675) (lf 101159096746020) (lf 8389615675) (lf 8389615675)) (lf 878304192388087836)) (node (node (lf 123156108116112) (lf 927833890268758056) (lf 123156108116112) (lf 123156108116112)) (node (lf 51133398278219) (lf 122610043732050) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 891806189674348586) (lf 3260675) (lf 3260675)) (lf 954876381639639118))) (node (node (node (lf 2483134469) (lf 8264925050528321617936) (lf 2483134469) (lf 2483134469)) (node (lf 12550856883) (lf 1135002771931463726) (lf 12550856883) (lf 12550856883)) (node (lf 1908841) (lf 81367081844748) (lf 1908841) (lf 1908841)) (node (lf 3539273) (lf 1098987168514752572) (lf 3539273) (lf 3539273))) (node (node (lf 87970662170760) (lf 1008901980485435416) (lf 87970662170760) (lf 87970662170760)) (node (lf 1441222253529727024) (lf 12818186252) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 1990771) (lf 9002839851673342902292) (lf 1990771) (lf 1990771)) (lf 3359103)) (node (node (lf 51131384569877) (lf 9298086840443081441308) (lf 51131384569877) (lf 51131384569877)) (node (lf 8929206034056162730178) (lf 6375899184) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727329235005) (lf 134148203773988) (lf 68727329235005) (lf 68727329235005)) (lf 95669055676462)) (node (node (lf 1384489) (lf 1134999473396580392) (lf 1384489) (lf 1384489)) (node (lf 68725987057693) (lf 118756382703624) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277077) (lf 115454224334896) (lf 3277077) (lf 3277077)) (lf 1008923977362178134))) (node (node (node (lf 1122313) (lf 8855391997673941401616) (lf 1122313) (lf 1122313)) (node (lf 16376070292) (lf 981886981401952314) (lf 16376070292) (lf 16376070292)) (node (lf 1925291) (lf 101158828245004) (lf 1925291) (lf 1925291)) (node (lf 3391829) (lf 1044950569250865220) (lf 3391829) (lf 3391829))) (node (node (lf 15944596496389) (lf 1008922871206674456) (lf 15944596496389) (lf 15944596496389)) (node (lf 98531217821735768159698950) (lf 134148203995148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727597867123) (lf 9002902902068126203924) (lf 68727597867123) (lf 68727597867123)) (lf 878304191582781456)) (node (node (lf 778263) (lf 1134992876326813724) (lf 778263) (lf 778263)) (node (lf 12544308438262509764628) (lf 122610043519032) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 909407) (lf 4026925094) (lf 909407) (lf 909407)) (lf 131952939393136)) (node (node (lf 57727112224777) (lf 1008908582655885370) (lf 57727112224777) (lf 57727112224777)) (node (lf 12987084341976450695200) (lf 828737101985267720) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3195173) (lf 1098987168514752560) (lf 3195173) (lf 3195173)) (lf 702640708586242064))) (node (node (node (lf 11476787339) (lf 954848888546885656) (lf 11476787339) (lf 11476787339)) (node (lf 66524279136281) (lf 981901275053113428) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072749) (lf 108856349327372) (lf 2072749) (lf 2072749)) (node (lf 3473761) (lf 1044943972181180486) (lf 3473761) (lf 3473761))) (node (node (lf 12282159251) (lf 7822176177757792567324) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519691862294538) (lf 105014769303588) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577781975) (lf 108856349081636) (lf 16577781975) (lf 16577781975)) (lf 107214597963800)) (node (node (lf 1826959) (lf 7895990182247599030312) (lf 1826959) (lf 1826959)) (node (lf 135804250415303) (lf 14966030404) (lf 135804250415303) (lf 135804250415303)) (node (lf 8658067569) (lf 108857825738790) (lf 8658067569) (lf 8658067569)) (lf 954870335600754742)) (node (node (lf 129204361732267) (lf 1135024765385277526) (lf 129204361732267) (lf 129204361732267)) (node (lf 1876163) (lf 7305739390291907379208) (lf 1876163) (lf 1876163)) (node (lf 3178801) (lf 101161244262456) (lf 3178801) (lf 3178801)) (lf 6420169578360718196752)))) (node (node (node (node (lf 1335431) (lf 954857688666898448) (lf 1335431) (lf 1335431)) (node (lf 26941189333009) (lf 8265096203806836424750) (lf 26941189333009) (lf 26941189333009)) (node (lf 16443580645) (lf 891787499184635912) (lf 16443580645) (lf 16443580645)) (node (lf 3178821) (lf 1044936275599786040) (lf 3178821) (lf 3178821))) (node (node (lf 11745222791) (lf 116559775957016) (lf 11745222791) (lf 11745222791)) (node (lf 1126004372998078618) (lf 105012487553032) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1657395039200723048) (lf 81367887380500) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375481)) (node (node (lf 14698127515) (lf 8855220867485170778140) (lf 14698127515) (lf 14698127515)) (node (lf 16175079569) (lf 6375899174) (lf 16175079569) (lf 16175079569)) (node (lf 16980599019) (lf 1044936275599491108) (lf 16980599019) (lf 16980599019)) (lf 963877533110681628)) (node (node (lf 417827) (lf 9298113868637915480104) (lf 417827) (lf 417827)) (node (lf 137453853434066) (lf 14497079388) (lf 137453853434066) (lf 137453853434066)) (node (lf 3350935) (lf 118759201587248) (lf 3350935) (lf 3350935)) (lf 981897981551394894))) (node (node (node (lf 4630814725) (lf 7822239221555506102288) (lf 4630814725) (lf 4630814725)) (node (lf 16308986035) (lf 927841586850152502) (lf 16308986035) (lf 16308986035)) (node (lf 8121032745) (lf 118757188075532) (lf 8121032745) (lf 8121032745)) (node (lf 3260747) (lf 1098993765584617532) (lf 3260747) (lf 3260747))) (node (node (lf 5570453523) (lf 927841584031383576) (lf 5570453523) (lf 5570453523)) (node (lf 1597507) (lf 6375833612) (lf 1597507) (lf 1597507)) (node (lf 7718199347) (lf 945837291111677972) (lf 7718199347) (lf 7718199347)) (lf 3506559)) (node (node (lf 87971467575444) (lf 954848890963263516) (lf 87971467575444) (lf 87971467575444)) (node (lf 8929206034056095482002) (lf 14967046192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 14020102025499227422780) (lf 1098987168514752548) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 102266125443130)) (node (node (lf 57727112241189) (lf 963865989312331822) (lf 57727112241189) (lf 57727112241189)) (node (lf 12839492374438441861148) (lf 666607515668217864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3424537) (lf 134148203708464) (lf 3424537) (lf 3424537)) (lf 1135024766928781398))) (node (node (node (lf 92918464454791) (lf 9298122862643030704144) (lf 92918464454791) (lf 92918464454791)) (node (lf 11437512781245968695318) (lf 8043735292514105196622) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1974507) (lf 115454224236556) (lf 1974507) (lf 1974507)) (node (lf 3490135) (lf 134154915053636) (lf 3490135) (lf 3490135))) (node (node (lf 10537312403) (lf 1008926169741606936) (lf 10537312403) (lf 10537312403)) (node (lf 1035941177349128326) (lf 81370236289044) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13724918087124272316500) (lf 8560235087493820203028) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 963859940119330832)) (node (node (lf 1319063) (lf 927836092513239080) (lf 1319063) (lf 1319063)) (node (lf 134704738771093) (lf 14497079356) (lf 134704738771093) (lf 134704738771093)) (node (lf 2105583) (lf 101159096746022) (lf 2105583) (lf 2105583)) (lf 13087637624)) (node (node (lf 57728185999369) (lf 954876382243618894) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101272225) (lf 765686708410073096) (lf 15101272225) (lf 15101272225)) (node (lf 3326245) (lf 1044950569250865200) (lf 3326245) (lf 3326245)) (lf 819734300642705424))) (node (node (node (lf 9887580933094851559428) (lf 85769960259608) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 66524279021593) (lf 9298167936022699835476) (lf 66524279021593) (lf 66524279021593)) (node (lf 7584210991) (lf 118761349333004) (lf 7584210991) (lf 7584210991)) (node (lf 3162467) (lf 14496268362) (lf 3162467) (lf 3162467))) (node (node (lf 14429905047) (lf 8855193845887406506012) (lf 14429905047) (lf 14429905047)) (node (lf 43435743043599) (lf 12818284580) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393785) (lf 118758664650788) (lf 66528440393785) (lf 66528440393785)) (lf 117658683621400)) (node (node (lf 2214830097) (lf 9297942731852075089960) (lf 2214830097) (lf 2214830097)) (node (lf 9076798002144061571270) (lf 134155384815684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658034785) (lf 127550328897574) (lf 8658034785) (lf 8658034785)) (lf 1080963977066709046)) (node (node (lf 8633913991695816810658) (lf 1080987067414872160) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547)) (node (lf 3326259) (lf 101160036368440) (lf 3326259) (lf 3326259)) (lf 8855139796094808195088)))) (node (node (node (node (lf 1335443) (lf 94567664648208) (lf 1335443) (lf 1335443)) (node (lf 62125695688721) (lf 963865985822670894) (lf 62125695688721) (lf 62125695688721)) (node (lf 7047274535) (lf 8560235080896750436360) (lf 7047274535) (lf 7047274535)) (node (lf 3342661) (lf 115454224400444) (lf 3342661) (lf 3342661))) (node (node (lf 1187857) (lf 11543707672) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 74773166637064) (lf 8389107771) (lf 8389107771)) (node (lf 13577380161132323209264) (lf 1044916484390125588) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3539321)) (node (node (lf 14698111115) (lf 9297978754052024352796) (lf 14698111115) (lf 14698111115)) (node (lf 63228026216531) (lf 134153237332006) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315707) (lf 6174507044) (lf 16846315707) (lf 16846315707)) (lf 1135014318951071772)) (node (node (lf 1315106069458231330) (lf 8855419032465845207080) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 53332555817045) (lf 127556167467100) (lf 53332555817045) (lf 53332555817045)) (node (lf 3293453) (lf 101160036270128) (lf 3293453) (lf 3293453)) (lf 1135020368882270286))) (node (node (node (lf 2617319431) (lf 9297978747454954586128) (lf 2617319431) (lf 2617319431)) (node (lf 16443187379) (lf 1008906380142968886) (lf 16443187379) (lf 16443187379)) (node (lf 1080992019110461608) (lf 101158828146700) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3440975) (lf 108856617779268) (lf 3440975) (lf 3440975))) (node (node (lf 14161191059) (lf 102262634922008) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 6375948300) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 1098959680723976212) (lf 16443662515) (lf 16443662515)) (lf 131954482479139)) (node (node (lf 10537353364) (lf 8265123215508996046876) (lf 10537353364) (lf 10537353364)) (node (lf 51132995624981) (lf 127556167467056) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056891) (lf 1098993765584617508) (lf 1056891) (lf 1056891)) (lf 117659288232022)) (node (node (lf 31338833174537) (lf 1135002775152721966) (lf 31338833174537) (lf 31338833174537)) (node (lf 778327) (lf 9002677715489687502856) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 14496071728) (lf 3391773) (lf 3391773)) (lf 1135026965952036954))) (node (node (node (lf 92368171745412) (lf 9298167898639304491024) (lf 92368171745412) (lf 92368171745412)) (node (lf 9076653869361651925142) (lf 8265105228598277226574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980517093) (lf 101159096745996) (lf 16980517093) (lf 16980517093)) (node (lf 3178845) (lf 108857825771590) (lf 3178845) (lf 3178845))) (node (node (lf 117108525670533) (lf 123153356161048) (lf 117108525670533) (lf 117108525670533)) (node (lf 7047012361) (lf 81370236403732) (lf 7047012361) (lf 7047012361)) (node (lf 16980549845) (lf 1098997066267262996) (lf 16980549845) (lf 16980549845)) (lf 1080953530431176720)) (node (node (lf 1269911) (lf 1008900885806055464) (lf 1269911) (lf 1269911)) (node (lf 134154915848340) (lf 12818399300) (lf 134154915848340) (lf 134154915848340)) (node (lf 2056383) (lf 4563894310) (lf 2056383) (lf 2056383)) (lf 1008913530592428078)) (node (node (lf 15570641032) (lf 1135020367338766414) (lf 15570641032) (lf 15570641032)) (node (lf 876645) (lf 891787497708060680) (lf 876645) (lf 876645)) (node (lf 3309863) (lf 127550328897584) (lf 3309863) (lf 3309863)) (lf 963849490866044944))) (node (node (node (lf 1206980094371930116) (lf 819747494782369816) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33539064487979) (lf 8855446079352376918102) (lf 33539064487979) (lf 33539064487979)) (node (lf 16175194347) (lf 81367887282196) (lf 16175194347) (lf 16175194347)) (node (lf 3211625) (lf 118761349414994) (lf 3211625) (lf 3211625))) (node (node (lf 10330428900450345598996) (lf 819749700650844188) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16040714439) (lf 6375948324) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259515496) (lf 4563796004) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 131952334995480)) (node (node (lf 270361) (lf 9297978760649094119464) (lf 270361) (lf 270361)) (node (lf 9076798001593970114710) (lf 115455096930378) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056865) (lf 93463454810154) (lf 1056865) (lf 1056865)) (lf 927843788759089210)) (node (node (lf 1417386) (lf 1135039059036438640) (lf 1417386) (lf 1417386)) (node (lf 1925283) (lf 118756383096840) (lf 1925283) (lf 1925283)) (node (lf 3359035) (lf 1044936275599589432) (lf 3359035) (lf 3359035)) (lf 6862945479326081286160))))))
set_option maxRecDepth 524288 in
private def p23936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ae0c981aa858f0af4176422d832e08b215cc2b9058d0b3e15d82ce857f0afc1904327857e0c9a191c2bf06450e4e1de839285f70f0417d45c78c2a171a309c6150c25180e30a86028bfb18542fe45bd8c2a16f22d5c6150b55054e33981528b8319cc2e046438ce6190a303c6730cb916a633985a88b7719cc2dd45d78c0e175a2d0c6070b4117de30385f6800f199c00346658cce19922cfc6670b3d1a1e34486868c831a24320462d8d1218b232ac69b0ca918ae34d862a8d231aa4353465b8d52196a327c6a90c9d180635486008cf31ac433c45938d62164a32cc6b10cb1194635886508c7b1ac431e45ff8d6217fa2fcc6b10bf11a0634086908cc71a0433146058d021812330c6950cc118d634a86348b371a542cd45cb8d42172a2c4c6a10b11191e35086468aa31ad42a846af8d72154233ec6b70aa119ee35985508cf31abc2a843e78cf60f9a33bc67907cd172e33b83e68b9319f41f341538b92054a2e3c5cb02a517162e381528b2717140a940078b26001a2c7c58f000d16262c4800687230ef41c84367877e0d9a1b4c3bf06d10bf61e082fc85d70af417542ef857a0bba174c2bd05d10c9615f83249e270eec1e743cd87760f32788c1871e053a1e1538e8680c70f140314ee7854e3b9a779c2c31de50f460c283d09d8715fc76141e9889207a2765c4c91d953abe15c8eae9e1f062c0a04eb9808e3ae2351c2ab0d45192e153864a841f0aac107430387920c0a0fac19903e907e60cc81f883ef06640fb4397878a0e5a12ec2a904b90986154826084c70aa4131432f85860cba14dc2a705350a56153829485270a9c14941fb833207ea19bc2c3066d0cc6161833085b30b0416c437f878e0dfa1bec3c706f90dee1e3837a84b70aa412d425f8552097a11dc19b047507f60cc81fc85af0b0416b42d385820b4a16ac2c105a90cd6161833486ef0f1c1bb4379878e0de21cdc3c507350e661e28398873b0f141ce4eed85863bb2755c3c71d553ad61548eb49e1b03fc785c66d0b6f1a6c2db46578ce6195a2fdc69b0bf5323e0f582929917322c64746938b621a4a784c45508be1012783c19b0a36145411d4f05812e02540114f03877615fc1e74f01993a36cc0958c5a9d9315fc1d680d11ada3b2477f4d699ad20d141a08cc29ad3334c1a68e4a991b146429e433385860cca645cc8b191a0d346b44c8b868a0d046454eff82f20a7408581329dfb0d147264efb869a0d147274ef9811a05c277bc577077e3bd418e86590cb61ac435486690ca60f3c0a183668b8718542e149d3830e274a77ac10f0a260c741c84e878a360a521e9c3bb07a5337672a8cdd06923a2a240c48108fe10126b9c66d0d331a6c34c4d6d877605ec1d683ce90ff09cc13a826b10fd2ec65d8812f02622e9a5d8cbbd02562ec245ecce31cb60d0c743433389920cca133c8bd04cd25f64be890c991f323c6b983431ad938de65f8e370686389a199c0c90665274e1dd857f079e3b14159497d853a274a14bc2a7052d22f6138826912f9099e45e826711153bce05f83349de334ec19d8d289ddf0f1c1e183849ddb0f141e3832e9dd707ac14a4ee9858602fc1994ee78a360a5a772c2c306653b8e01c805e9dc30b0421382d69dbf062476d4299854e0a6276ec2a70a360a6276dc1150279084e15582129db3083c76bc48d09121012735ce6b1caa0b7c7204e6b85c20b7473541e9832a01b40f4461d8cce18722d8c6670b6130ae60e8c2b0682302a76ac3f307ea149a769c57b08ee19bc344868709393b4623b821f0106082a767c57305610f461dd857b07a13b3603681e68be31a842f84ecb81920cda2f5c6b10bd53b2633585bf8d5216fa28bc5170a2a1012763c10d07253b1630886718ce619c2761c18705690f6e289810f051105061e183da827f04fc0aa8140834710340d14ec180e20fe41fb83f303fa04640114ebf8a3615a275ec6510d6216ca75dc1c903413ae61f783e905ad067e0c8819e9d6706447594eb785b637ea2cac5951bf53ad627980f704bd165675c84071d6a18742ca85d51d6d3ae60188c629d6b3ad420c8e149d6b0ae42038eb5058d3ade68981a58322069275ac3471c2118c631886a10c2d3ace01781a49d63004c005805c9d5f103c01a834d058d3ab61a280b301a93aae27980f706f53aa60bd8153079e171435886688b5f1a042d74ea78c621a842cc4ea581d61394751c1031d43141474fc5bb0ce61a7274ec15902ae084c2b082608d471214109467f8bf21ac434b40638a320e6a030c06300120182325c523052902e605d80b902e1084615582108bc30f2424783028b2f165c2f046258cce1892311c551093e1abc35886828c431a84318458b8b1618822f1c6a10bc516462c8864a8b1b163433f45f58b1a188a2f9c6350d2a19222edc5db0d4617ca2f4c5f50bd118e635185da841b0aac10645f58b2a18e22f2c5db0d4617922ecc6a10bb1179e2fa86950bcd3a6e33785a78d12169a078c0f101ea008a74cc0f301de008a74bc0830436029a74ac05700b2008a705cdfb0676382a707c15702be04f2616c15902c204f260ac3470676383a3b0c2db05c230520d0c19103411b2e365876104361b82365c21d044e1b2a5d9c21d044e20ca5d4cba91766009c0158c2c97672ea45d9802f174d2ea6014802d00662ea2749c1870561) (q (ReplayFast.packedGroup 6 0xe5a820c06900f140fe08b839a9f5b107c7d64bad89e63f2a015c02f00562eb281ec1f1023a0a4a2f8c0b7045a17c40d24ebb9d760ae281dc1b1034140e631c85cea06f00dc20982b8a06b15e415885f70a0117c62f885cca06302dc8185033882600dc0d25031896e0c92817cb0f0cf92c7e01b8b1e8bef184c34f45c9845a17dc2e449d585462752816c0bf01c940ae1f5902987f613822cbc5970c3d409e2ec81aaa00b00dc8025025882a406a451c26b04ea228a802c1a1200a1752177c069071e0bba5cfc131173d408e15382ab203940861fd81fca03f105421d501d83fe113c0fe501b895210ea5b8cb71081a102c57d4b7196e2104c58550198436254280bc0bd0475405674f80fea00f12f405f83551dc92c6e0338078962b17340cf4b0f8782022c0a94aed84d61f5a569cb151636401c5698aed068e2c3a576caed202700dc2098b1f8572187c2eb81a496233e040994b0f963e090c5878b10a02301a4801500f86d6403602382d8a01701b422482eea01301a403e5007a00e2c6c1a48b14a00f2bb40198b150826401c2ea81a4a00f2bb42098033200b187415c50038baa167c03e5001897a13827ffc0c9099208ea7fec19d1627166c03c4b0f96260ab45874ffb84d227227fcc2a705563d6a2e8c06700f9166e2cd85d09fef0dac7744ff58d02174a7f9c4bd1de53fc628786789fdf17e43044f698332083a263c4c71ed13fb627284fe9fd7062409e4f3d82423cf2685c5711a153fa60c080511edd3f9e046808f00453c8e79182b48513042c28782889fcb13c41314fe38afe3f860c283d29fbf13a407682589fbb0ebc09a4fdb81d613941b34dcd9b9a0b746e14fd9845613341264fd7875e265a7eac1cb1a113f4e2df866b1e253f467e88fd31a2e071c6d34fd383aa073c67d4fd197b22fdc0e48bc48bfb06042fe4fcf8cda19bc34c86870a0a153424b45fd87a63a2c2fe86749f9b09bc7df4e8b84de03a427382589cd310c44d24c379cd2394c16d8e8a93eb04bc0988c36920f241c4fa83a3121d241e1d083af120d3ade21889ae9c07384c75b8e029f9703dc1bf4fc9874221e27e3c50d1d393f160c081029f8713942804fc181d203ac4e14fbf81d23eda063c111026d030e06380c302e13ef607081369f7704f476d811303f53ee6005801300bd3ede2bb8f4b83023d2a526c50f0a1a29327dac11505313e8e0288f7691b3239c1d088d89e933d247d180229f2703b47c946018c02182a7d9c44f03f13c860c38f209ee7062c76d4ed183063b442be85eb0c120ad20facf53024207d414c44438cf23dca220c44107d2110a7d8c09704253ebe194837a81f717142db80fa9f5b00fc0d64f95891e3e527d5c20d02ce098a7d4c05102053e9e28685369f4b00e402e4fa38222036409c4fa1875606046854f9f81ee0df2685cf131a1614d27cec33706b93a762b88e9c9f373c141094f9985860e627cbc55d04253e5604d82128277045409d4f9389d2095a7a9c11f073919167a9863e8b8f171c3224ed99db2029a527c50f0a1a293a2e1c5c302693e462db85c49f1f170c29a4f8b841e08342b08f8a9f1b084c7c5c16704c13b3604d8ecc9f13123c18c4f87809e3e1621781e09ed70a9c7b54f8380721ae40114f0b8b6e183415a46ad82f603447858d6c83eb1ab40fa4f818b821842799c55d1e653dfe328866907a53df61c583769ef704440898e948517042c1454f798222044c011428b85420a2a7bbc0e902053dd608b813c9ee71a0c24e4f71886a014c7634f6f87a63c2e78581049edb13ac2b44f6b8a3e0a5c7b4c4c30ad13d9e3088f658ce20f4a7aec1151eb9148e29182989dbb07ac79981611db93d8e151857305653d8631582e29ebf05dc3588e9785423a5a769c21f1da53d760f58f330aba0a62145c50f05153d6e22781f69eb30acc29b8f578d22182a316c62d0cdd3d5613081670d453d4e32a83689ea301440534f4f819603f27a6c18500a23d2e1e98f0b02053d2606f81389e6315f47984f47809e077a7a2c20d042612240fd4f438b6e1692054c05101523a6c1e94f1785623c5c0814f419d32098279fc08b05f93cf6292839a9e77034407f4f39859613a407683689d2f143c1d785711d2d3cde04282fd05be127a79ac477043a3cc2799c1eb04213cc67938f1909391ab6090839c8b87170c3564f2f821e144c1454f2d822e0e721c9c50d07251aae30386aa9e570484292839c9e53034409945438ac20df2250c28b03ca084224dc4a10a86126a793c1791e4b15f41594f238b521842790c57f05653c7e343849e9e3b14641ce4f1b88ea0b2c17e4f198c261a3278bc5bb0c213c5616582e29def0434286831d07213bd67898eeb8ce21a2a2d5c5ab014d3b6631e85a29d9b123c1084ec7814e16ac24f4ebb8b22186a754c50d07213a767898e978a6e342e348866a991f070c68446b9808601140b8443d882a10f235bc1530cf916ae2d5868c8cbb143432e46b5810a029a359ccff081e342a358c571075e3c4a354c485041d180e30186748d4f0eec75446a189ca3bda34dc2ab1db10f3e2bb83ce8d2b0a9c6474689877a3bd2339c2ab1dd5099e43f82668ccf1124766465d877a3b1a30ac15b1d39068e20881a4832306440d14321881a3aea0cec1910339079e0ca81e685e30af417842ed83063a5a0d6c1930359) (ReplayFast.packedGroup 6 0x98a8b8c0e9211145be8ac822312be11cc8b590cea2db08ac844516b8862061c85851698aee17f28b3c2cb22cb13941b451638af60f4a8b0c0e901fd457e21890b08127024c86c890b054611a44ff515d819608ac126515b8546272a884c14d05f939ae7359108a2b310540ef513ba19644ea894d12921b608544dd5157911e087444e5155817203e28a9c4e704de1412858c57b21620f4a8a8c57f1e953a8e27380e91d45453e74f8102a29b15ec7a5514b99be0d1c66d51498b5e359a8a3c38b06520e228a2c21d1371450e21082cea28315dc89fc103227b3a7c280513b903a44e610d89ba962b2c542d75137806e0682813d0270b9944d600a805ca267134c28345af884216ba898c227102144be0bc82a31d9d44b632d860aa25708bc1315129a1b6258258ac5d91629449601791251635449e0178001224b166c0d045c3821a170c7d35123861a257a0a1c3811e1d0416283869d0b7604060828143020108660a38132842f08644b0881d042e26ea861d0c312c2088440e512185ae025c106411982323a5288fc1d3037233ca88ec5791e2d446e444826912f52f060e881b91781446618983889e2f05fc78b5117808a0dfa37cc38b0df20e2288ac577119d444e5e081bd179544465e481bb19e1443e2fb82b09d43139c7508fa29fdf15e40bf8feea21b0ac42fb8504a217139c1e75109984a1d846044c2b80a230aa883c32906b14416663907b19c9024e0c48092a2073ee40fc510189ce03a435b50ff9a8606f467850fda1a2227287dc05f21f3011413150f78aee43d60c083d2843343d410c8225101d17960748f4a835717940d550f58ff6087c4a850f380a201543fd4f618ff601543e9463f9ec218fa878c21d111d43be5e48d2905ba34c2876c2cb1e2a0da432886289fdf3a2c7f782b0a1d709d44f350e984d62242873c21d137918b631683d2a17715d485d50e58626257a34fc6970d3e17e4309825902860ac2868c17f21a1438e0c388cea1c33c341e950df85960da286ec2270fa5436e10e822312a143660c390d0a1af10dc4b04093812643560b380aea1a73c447628e92a1a315fc7b38e92a19f088c4b150cd844e207a865c21d044e203a864c2271041233e46783d2a18f03dc130409387d60fa42b390a7015e024c048849080ff0ce41c5407b89ce1412000c07f000201ea862c23d026d3b860238ee0a187089c11187faa18335cc1e950bf822a0a5a85ec06500f142ee27390b9892e141485bc6990d0942d6048820ca167208414f8812a16319bc857c687092d42b64d58275111142ae13a889c92ab259414f8954832f01a40cb50a9843a23f2853c15502c202ba852c189026d428e0758f4aa143011c16b509f85fe41f268dc2db1a3542764b0843112c5001606a800500f9426e0c480aea08b27fc14f89d0857b01c40fc4197832e0af246dc34511b517c625b85f09ddb3bb482250999dae084a7b7c1811edd02a60be80a8a12f019c83043cf8ada0f3a7e3c3a11f8d3f760bd8fdc9f4315c47d04fa382fa3e8a0fac52503e93cd62be8f34a103108c8405095805e0682849c03303413afe1538ebea12300c415c4ed1844e3b4277bc3a71ded3fde07982608df313cc37c4fad83863eb2015c03700550a2615082889eeb0d4c7fb4f6382f23d8a358c18b1ee9199e0bd86b0832b06543334e938afe3a4a7f9c3551fe5423e10a8720963f104c1a48b1ea11b3f440e281d317953e7e2798f9ea117108c2128568a113139c12b508783d63f22842c3f707de10ea841c04b05a942062258415080941fe0ec8060a0fb10a416b4fd583a2075c7ea507b868e0d346705079883e06aa1e4cad3036a06c454c40938792024c0b84fcb82fe03fa37ccfcb01ee0d441be46f78dee1be4202507782f2060c0bf87cea0eb19843245073830e05fc46f5071875a336a79bc475010a184430785a90c861a1c79b80a6890f121c202506f810a11d417e506d897e1382835c51b045e0a5c0af825a8943041c0b084a0a0d305ec099506784d609a446f50658aee3f0a7bfc57703023dfc7ed43e5871e0f941774eed86a23bb226bc34509ad418e7fa81a0950f2a1c4a65061826201f2543ca8707462a32190c02f064100fe20f803f038606aa82fc44f03f541760c3857f056a3b147884a6f94de29d41d189368b8f171c17d458f9f2203f215ec2bd14e202dc2c74b8f808e3b8a1c1c38306763bbc5b443839dda0f0c1e38383171d3ace227847094ef10347594a71871e40c2470c4ff0d3219ea46dc4b10d263ab22c7c5910b1d233e6b985048b1312cc26c436581d606042b88f0d1e250d8e1e183c707110bde1e183c5127229c41d18a7681130d941b182f705ea1ada043c08701121622299cf570a6523361e183c511991a4e34984d890e321c446788d7075e236a467c3a307522382466c8cd119e0e8c437505b9d960d7282cc4630631415e78f82b49dd73bac24f4f1f9e3e183a82ac3c7078a414a776c4bd1dd9414e05f83309d970b0c7655051808e0b52827c5831e1d413627280eb0af209d415a860d0b6e195434c810320970da4824c2df0a0924c61d089309f93149409082989eb315cc2868f58879f0eec1d584d3079e35cc280487190e23f244394ebf8b023afa823c3d7015a0c62822c0c306a23b922d7c04103550f961f283248b3b16bc2ce50438a32))) (q (ReplayFast.packedGroup 6 0x121e10e89be85f70bec8a24377843a26ca17dc31304510a96211843a85031584863800704f2436a12bc21d136908a600390ca807f122c24340078126080486781af06ee001c04f82290bde1764242917d090a227424289fd0aee1d3c3a98ed7030200fc4f59131138e09bc12b403f830212144fe8577091e122424682010ac20a044e380e904de139c7a5803f0bf90a0621d91c481eb061c140403f807e233a003c48506ee024c867800701ea2272140c57f04d6095e1e989e70cd903d624289fd090a095c4fb881d091e276c3a787531dae09d407a89eb04b305f48c840f5891e12342b0838101e9095e242881d02fa1d3c3a98ed70ac227f42bb918b0cda095c4f589ed138e09bc4f34257891e12144ed881d010a11cc0be89fd231619a431e82fd05921d3c8d18f38800f12141bb881d000e279205ac237052d01d648582a313fd01ae2b684d30a01001e2428377113a12141bb89fd02fa123c242837713b602141e080930e9e1d4c76b87510e9a433c0d7820108e615840288f892262271c13784e701d23e8c2d985b90bf218f42c985a704b2095c17e82fb00d602942d78041016a177c2ee80070c0a01d42bc911d0cf20a041525131890a1d3c3a98ed7211b15844f64f898ada134c4f689c704de139c89e8fa29e7301448bf4f1584d2272a786c5670aca02e4072462b9d3e3f2a1bbc62b062643748668093091a12241bb90cf08e615844f68ffb092e44c24f6c2792119279e34c8f0d0e7713347e1462ba19e024c315889b13f210c4242848d087615f424784890ac205fc13a873b238a470c4f48741809e3a9239dc27502fe15f44e280e91e921cd634e85bb1e8e040a315c57b219e1214244848d091e024c2b0818722c619b431586990e6a1cec7a4889e8e7710ec44891c3238a225444f804f113210c478a4735830e458c33686990caa3e2487f80910af61224246848f01261cd43a08ffb0e7643640748f4b009e3d244ee91c121363ce448689ed1ada279c8e3c55d0ac20cac26e84caa383024411b91c09e9310c48bc47418126123c2468489090a10ec867856123864714027874122b23d223a0c47322d51cee239916b13911cd639d91bd080a459c218917905860b043a08bad0e6947168e180f72142098c8df8baca38709e40f045db8bb608b2846c23304b90dde113908c81eb0cac1bd837701ea0b5a7fdc2751ff5470684d897ca37f066c16184c908093e1e7e68f8700f51bb637586ed080946f63aa875708091cee39c873b080946ee3a3874b080946e6119825ea1cb190c78d50cf890a024c86190cf090a227487f87531dae0c4c242896104e201542b089f70afe3d2c07380e901d6271c4f591b906fe12f487250cf890a433a8dcc489091a123c2b082d7216a098c009823903f546de0bf919588e6457a786c4e901da15742b086550bf646526b6c18101a23c346b651b581d63dfc7e1834521c1468e5d682c306563b5a7c4c4851f11435e21890d6a1ff066485a4507a1fe0724283519586ce3e4c18d822b0995141e0d88d748a07141c2a08502a11b1b24363840483a342340e88fd0a31b468c4af4e61a32a207a71fd18d103530466088e6105c238fa8d9c29f0a1e46c62698534a35f01bc0fc51ad82be0dfa8d5c08b0c8b03b432251a981d63c5a8d3c27521a1191616584e90c8946960fc806f015d468e10a89b897ab07240d88bd4a34315c47a5519f81d24676151911ca3370a8c484519983aa06ec0e38cf29f4306041e784d30a8e3e828cbc27521a20a7c15189b311fa045414b822b045e45c44d8409388c2024a8cac21b1379464e13c9186a323014425a518f8436223a8c6c21b1371405680a8500a31715dc1e951899e1a3c0a80cd0192312085440751898ff640661109018a30f08bc75a518581ee098a8c1c0ed06cd45fe4e38fcd13f942ee4fc826f138942de7a38fcca14715dc4d54f4993f227b42bd90a28d0b1ae47a44497886242ea143c497216e141a049c0930d0a2272049c2872252123c8618685012610641f490a122fd4606117824ca2ff013c4b0831321cb09c40bf89f70afe43448a8814701d203ac4e389eb175a3e7c18d89f707a619a432c866d0d3215742ab89fd071610dc28383290a7a233c4f989ff0a8e14bc1c84ebd82aa0e6a322c64505f9290613a82691481101e0759150850f1a140498415080e439440e821b1376227424789db08e644cc14344b581d6459c166cebd02050a1e4fe82750af202141e081830ea21d344e384e701d23e8c2d985f90c7a19e42c9825705fa0bec2238287016a12d416685c8a1cb27f444e804f21ca45f618989f6a1cb09d42bc841921c945ee4ff890b22df0ebc15190d2a1cb3dbc7e680cb138e09e412746858d0a433e11190c308e6433c8b590e48d1b060485846858d1a4334346857d08e610c424b86850d3245bc898917984d601ea8bbc0e904de453c03d468d86261a3285cc575217145be20a913384f20772346c093082a013c2be847322b211a48b789f9113627ec218817f092e1a14346862b0d32184c17291330a0e0ac4809852f1a8945be2be804f22d6227c50090d11ede0a8c065813f1219456613281dc8127456486183130125459e0759166812745bc8ac89612186024c4fe5175845e3b9a049c273012627da8b9c22f22e63b9a8b7d15921860c4c8b7517382be) (q (ReplayFast.packedGroup 6 0x20ee77c883a907b20f413a8aec907b1f9c134883c9f6f061488a4f898af2438a78bc21b140d3be610e88229d1720d410e886297671a7434b85bb0bf203fc8ae9170947b128c7d548559766215441546ad947a1ab25d9c21b176528f61138a3c9767089c50e46ad8d5a216a42ac21d10a928f610d8a24945328a45d9821b145528a65d9886091bb2374113821d0fa923763f2821b11611ab610e882e8c5b02fc1ac45c581ae04da295c26b0ddd049e18a8126840b09a43bd4127800e081418981271f56001c23988dd1fba061c8af915910ea45bc23788e4824f0c4c0038127040b07fc0c48fab0aba077448a8e0f1df1049e7d581dd0d5a3f4c316804f000e11cc132827908de15e451e80e9024e25148ce8a8c824f03a427383bb03023f148a085b30b6e17e433c866d1d163c4c295894d145a447410281270b891ab631680070d5a3eac0ee4a05845e40f2356c26508de4232316c62d000e1ab40ff81891fa6013c2ae847304ca09e448a8ef901ce28147db8f88940b453478b4915822a431414b46ad800e11bc3168fd30d5a013c239826504f245ac514821d122a467c5024f89892e087450246ad9fa63eac0278f171f12422435681dc9fdf136c11982468d5b15ec2ae855704ca1ab48658feea1133c5c7c4862d04ca4222878c1f100e53be62b3856508a23e1c77c4119823a04627c3c07108a118b61848f8703b90b8e31682e2a1b7066c0628e948ec71f1c10e8762a1ab0fe41ff8490a19f15e41584a47853a291a865c4df0a790a1e2188575050d28a610e8a28947b290c48e916f147942fe2bc910c811f023c02650b384d622ea846cf171f1245bc5485089843a45bc5174fd3862a3f4a825ce3b1c420b845ff445188a207f2822c42905a540560ab90d49fbb3f744714d8787d2361a7f7c21d14353f7610e88b29fa70c247e948dd91ba08744574fd39f0e077a7d5c41505493e2648c821d1295245648a89449f0f159c2ae85650aae422c1528d8787d6124248ac21d1229355e6ab82031b0d121e1fb84869cb7396c74882db1ce13ce62188c291cde0b7472c4f1795160874513409d8012002c04e404980920b5a6b9c4e5059644241b44d6d845e3b9c587c15f04bd27b61708bae93cf006c072448184ea120240ac2750351203e1d691888ea7039c131474b875e3f4c7ee47498026025c7a2474589a603d2398c237217d049613781248cff06640cd8faa8b93005c16b42998cfe01ea114c1c717a500760bc82a31d9e17dc0354007803a0c4411480070531142e1fa83fb0921120607584e502fe15e41518ecf1e2e183432a869920950a6689c8219862620720d4c0d102fe0a8c1d88ecf0c1a18442db85c10431042683e837e81eb03a42739014803b08a400e80f5062a227207ac01d045203d418a89fc81eb007411480f5062a27da07ac01d01ea0c5411480070e9e1d4c8948feb0226044474a90a681eb03d40848ffb08c615dc114890b0e9a279a084c46304ea15840038577045244a4485827902121d344f241099d9235b44e880e713d903d61148007012611cc2b080f513ee1d1c3a5918d13f6120c2bc827502fe12044ec83c102120a644e7829f056218247f884e709ca27144f4827901ee46e2084c3c1095e05fc13a857913f626e43a2874908e6242415182b10c1a184430485fb0d3242344e280e909ce3fbc8448b0f1fe219e40d481090a161724268850081eb09d407a801d04521cc40c480e102760c544ff89d1053e469a398c01d04520c548bd42bd852a0af414b4299822a0a6207ac22901ea0c5400e4249823a07e207ac1810aba27fc4f2827522de3e841e7890b208a139c4db89c6803b08a40038093203238fc730823901ea092440e8275003a2044092c181231635cc79c401d901e120c40a808b04ea1b1c36484810aba155c2b090d9024a1fb400e90b308ff136c29e412584ea049407391b88493001c730823901ea38fc1248ffb08fd0926003823904ea15843028007047238fc0c082292272462c33685fb0aee024c2ae821b0e62465c4df8481237208cc26d80e70492032c8704239a31e1f4a07ac265000e38fc80c8229012608e440e86c90d8e120413c881109ce3e1c40b80e90302462c07a866d103217ec8b691c6824b15dc0c083bb231643648708669024a164a7c3c181079e118c4104239800e38fc132823908ff086c0c0918b0cda16dc7d189b08473001c13c9018803b11fc2ae81151f6a0a5c0cc81f90472007279cc5771f0d0a6623f855d052e0a640cd823703f2007600e848093db08bc12f49e793ca271c0748d6c8453001c11490f0890f0ff424842fb83020f3a114c00721ce08a47fd89e705f6139c2ba80070aba155c0c089ed090e462c33686990a02133429e49ed8302001c2ae918b0cda17ec10e919693cf08744d84281889611c2114c22906ee0a024dbc1150ea308bc14b437781c204fa114c2290626001c85490e70502451413a800706ee121c3a6c4df091118160cd825c86ef001c249912904f205d42ba82290ac20ebc789866d0cd216dc2ff837704be039c0ab81670206013c0574377845608bc14483768bdf35cc28144898aba155c29e4219843203fa140c281000e08a42f780070912095c873857503020f4c33686990bfb09d48da45ef862645122eec6a50a6916e62dd869d08621412244c21d136d) (ReplayFast.packedGroup 6 0x23da476c29f11d947460968131192d470616091c0a39f0a7c4a64a8d95062a341d48944a32b26a41d488f4a0d34654834449b886a126a8e6c21d12e91a861cf86a0a2e309bc8b84f3f88fa3cfa8e5c5191e59431e27990c681130f0404445c78782171a88bc047222d354e6a981b31a1147261bf8388a38f06dc6a651c188521012860c00d002a017a093c31508de049a786c00f002e017a093c309024d395666e847fa0263952093cf0d024e430423f91c1238b011c83e51c1800e21d28dcc1ed03fd46de6828ddb036e3542786c489062641c2330c0391e190e6e0af839a8c330ecc33086189ac73a241a18ce49907320c6b18c8699070d041a68c82a347468c6da4c99a36e32841a38c98a36f0d2c1a48dc4a36b08541118a18a34733f40db8d4ea33f377c6e582db1b8111fe252847ea33b09cc46f5199812202ba8cbd17303f907566d18e1303aa2fca8cac2150446289277ac57b1dea1272647cbd5191d11fe237847ea323222410e887c92cf259c10e897aa31b3c64871518b845e3a1a8c4c87b04ea258a5e9cc2517a606dc5e4517f92a6257c43d8fcd12c545ee074880f82f60344407447f824e43040038bdf089615742ab82c108520bfc83e801708d211fc202449188520bfc248516d9e323c928aecda71b3a0b845ec514fa1b2257a826c17f209941c626f838a9e333c648384c21868e0cec6105113868e404a5ead19917aa444a8a1c96d043a264a8a0c40f1a912f360e58bcca27b404c5ee4a51849e2944123512586a640b2359c6b30822104c6e25115a22a2ee45dd8341177d445688a834d0686308288acc0f068a301a6b1c3431a7d326e6ee834d1935323e6478be71ac62f0a647d115191e339a88ac1cf036a354a885cbe7039a2f0a6b1c1cf036e2f3226cc4b109b133ae6758c03178e06dc5e84ceb9ac634840e18cea9ac706d40e78d629903349c64083451a5d43a65f18d51036a341286ac4330bed4306211843ca0d3269410e89709fbb2eb41c44dcd9b86404c6844db984c609ea5efcdb917ce2f7c16d8bdc9b73373416f82e11b7137265f18dbf05ba372245bc26b116d310e62182dd188913262648fdc9ffb019c7fe4f278b36067278fc57d1e3e3c9a7fdcffb21d2227a2fbc5790bee0ad2833d0c112153eae8b184311dd528fe218849e9173419c51f82751171049e189846308de049c246848f20d242842ae8557000e3eac29e84df071621d2102c52b0409335666a8341198941a62318fab03bd121e08683a320d1049e09384631fd60c240898111214e121c86a8e9490eb376c6e482db1b7d049e23784630626155c225855d0612142c24390d521020774093827910ea092411f853ca1db31646ed8d051b02103489250e38afa0ad2295c2750a5541c62be849c9ecf05fc07e4f659ece3b0a528c0bd01c922ee068907090eb252443a89490ac229444fc86110afe3d9243ac4730af221d445d86111eca438a449c1870afe0f4c7628f2090eb15e415a82b304ea224c43a50e388e627e42bc82b50c1e1a1c24e89f69f873f0c48450cb9e323c92860c29d13a13f0e14e89ce9f6b09e41304fa184f2431a45dc27504d622ea124ce8704923b9a528c94914a209947d08d6d12fa3c847928a8a9f433fec44f4a51856a15f44fe4893853a224a43ac87322be21d245dc8b922be22ea4a4c18702fe05e4439492592920a7c15189249293294414e89489f0f0e2c19683889e2f07ac7da4a5582fe05e443b460384760932145c6670c060a2a51fd067147d081610287049253295414f82a3125129564a7829d14a93a4e2bb90c120c9245616e8c709087089c88a473189a60eac68545f78bee140a365c19903fd03d607a8467000d03d6003846f01e914b6075914f1f8503d607a852d0316049c48a80068a5b049c51488dd04ea001c07a81ff024e1ab451488dd10863e843658f87222a05f42b0852d107609e470782608a5b15dc2ae8473221614b478983a1027e0e740708a6c8a5b139c2bb83bb0cda19a433a86990cf2184c280852d1d251b2e00380f503fe066409388dd14521b2c2ae8731136e420478b4fa182fa4652421c00708de049c07a80071452237442186ad031624560ff81990d9624547c3813c922b157448a873121020772421ce8b0aba432c4db91b7108609d414f8fa121c5432e0c08e8b107609d488590cb21c70ddc42750cb830209d4745883b22160ddc8714f2987623ca27e9c0510862139407590ec81eb049c36580f5000e158413c81ff0c0a3f4c22581fd0016006c89990cb210144e61df84e50d6d44c60ab814081eb001c23781271452237441d80f5227205f488a821b122e0a8c85b50bf84de125a07ad13d024e1fdc46e817f145215e441d80e904de157485b82a3053a3a2c421874d109e03447e580f50b6616ec26685f90d3a45c48bc822b085e44c285bc4e704de42fc21790b6a27b049c514883b11ba44e61378473092d44c6126829703be00e405d80e4a16f03a41378f4722393c5e85b883b9e2e20ea3f8c29f05461fc239ac0e90e6a01ea886c2272219432e11990caa22b086c516510d84362862884c84f21c7087441450cb848a091c26e80e4a18b061c1e9508d88d61012844c6910a613c5e1138f16919f15dc27288ce9fbb032419a4fd38aba1584587c22f161e0a5a77cc4e704d642fa576c0412285)))) (q (q (ReplayFast.packedGroup 6 0x10dc171511f88820c3c77050d5861241426aecd5d223e4352913c48323891136225844d0ad147f68fe9128a44b03a41378fc4a40345bc3f551fda18647ce0039060a2db088c8b651ed88da117420251e7930a0a7c4d751d18442218a8e7c1eb03fd471e76b8405089e08428c2d185111129ce49a8a7322de29e28d5c9a51326222445d88f694a7257c474916f12c9249e8d589270546294a8d5c29d239d461611087e4a2db1f441138888a2ab47b4111822110c1433686689fc909f213c110899292df266410e896e8d4704ac000409384261a8c0498280a0df113c8375141844608541108830a0db41b412250d59aba33a40de8d169abb07246ae506fa0be07dc0378212859b03ac1669164a0c302441094f619ec2014c028887a9eef13cc8c24f6d8b0605025cbc3f517030fb421d4b5784d208748c645c38752170a59ac2691eed2c0e111822710192b0e5818b35005e2b0a59acb8116ae2b4c5618b35036206742ea859f172e238e034906091bf0d1c8484685862601722b2c6850ac9234e1e38f6c8acb15943f3889f044e119c47145658aca1c1438180910422234c43b8189062a238c111888b113e07b484d8f7b0b8a3a52469c8e711a6237c2b28091042241bc44f4a5586523cf246cc4c70475234e18987e7044e0c4447148bf844e45b22b2c48511c6159446f83130fce089c34288e7117e21dc7b1848511c629542be848f1e6e232245fc48f11921214471856511be1a14473889f0afa157478b88bf053e0c4c3f3822723cd15962ae868511ce15941d788d91e5a21da2b2c48511c615ec0c38f130cea227c309868511ce159424288e30aba3c947b1829f10ee3c5c45f468588de227a2b2c56511a6239a2b2c48511c6159434250738446222a2b2c0070aca21dc85a906f83ca07ac14588be8acb001c1e5855d1e2e22fc8398565053e143c74e48d3890a238c0938685844e1f9a2b2c48511c6089c3f38091216a079446f848511c6159415587050e06089c00387e703d607b423788bf11ce236414583ab10ee234c08b909b03121a12831ca3d04253c2e52088e28c1f104c84845058aea183430786990d0e471c2824a9795a62a5c0dd8af08c9f057c14b434f9e260d3c327866a9db3060c11380851db241ba28fc4ed0466098a05ac51f016935368ef843c97b306cc0da8bd8979b2f346a64eeb843e11dc2bd8eeb23e539b6080817f1e15398e0bf91fc9c8311d43224c2fa2aa05c22f8c02f0be12e6e1fc83f108752dbe20591408b3700bc0d2859b00ed2dae13888e2864b0c947204b5f87e60fac21d4b5183320842118c23104b518ae2bc80eb0c56480259ecf79026d2cb611190d495f7028c03c4ab996a22cb455c8afb005e2b4c0d8819d0baa167c59e813116d52cf657d802f20122d7a58ec17f03061f8a584c47d23552b268e88c2f025e31422cecac91611034e2ce80d295932b2459e81b116392b265b78ac9005e104c0d085d50c3a0ae41e1833907162e6a1eec41120c61362192ce6d0682398a0f3c0b3068a12c419241ab80ce48941ef83dd0356079a912c1a1204e17341f185e303cd409e81381a096a70ebc0bd8d0a8cb747cc76291fe8ca70e94344454180a203f229fc5410a7e0c741b383910cb6194a08fc2ab091a15a208dc11f02352b5e5ac8b5306922b5a7abc5351eae433a911cf5705650076135801ca44304842928296a43f0fc420184e0a43b269c443897904de44fa7c7c3b11f1e3ca290dc41709c1046e08d80229d4309bc750521982ce0dfa90bc42706fd147628e85210809279e00589e689d710942758404a427484c57e500f9eea0fd48075215868e2e62224c12d0c6e0bc633183b480db0f041de806d08920bc200ac01501c9484e1908b2ea41f0f041de920ea4230ef41df84b1057d483e03482eaa0eb04b419190750769483609683b486470ef41df80b30645197e17586210cbd0de60ab8378a077104c81d51b798e231d416d8c7a8a0f141c8db520789de0df2262c4850d46481c10744c1898a13042b4520b89d615a4262837ea4130cf46934d3d868234f2903c09503f5481625d84b90ad114c628683a50a612d3e06b80dd1e09121e1518486969b2d3c5a68170a4070ad40a6860d0b6e3ea2846c18304d23c2c7d1445b88b64232791c1831e453b1e0c180850afa11d4763520189ca1412791cf23014d47fe11390e2a3fb03ac2728579056a18342db86550d323f2c7ed83450a01459607591649f5305f47d451f38af63f828e3c54d093d3b0e13a8ec2a21b037409f510997c6376c1708dbe92e747cc4b9821b1011354e88691088383471c6a981cd0382339a8fdc42b0ad147e6845843aa3ef076c22051f585ba37128f9c227043a1ff28f8c213091e4112744c33b068e3a228f7cf691f3547b64058227135535760d881c51ab947ae0c1916ca3d3060c15951e783063cdc1594e7d9cfa3a441c78e88947f15d451f51e5863a0b2c7325029883240a423851e3897a0cba8f0c3f50875378640b822713c9358e6b18e5c9937326c6df45c987f21722024c3f5009132761af835b09ba0cda64ccc991b8237841a68c9ca3bf0fa41f98470a38f369c8e38cfaa3bb37041708be4a3b7375c6e18343193d47660ac8161214a171406e8fe69f5715d47d551d78af23d960c38f649dff032c77f51d5884e10fa8e9c8eb043a) (q (ReplayFast.packedGroup 6 0x48fa044c1331bd2391c0448537075e15c40bd8f130cd616fc161916f04ea1ef479e878b1dfe0d7229bc3af0ae205ec789866b0d22143415185368e970b04161876b175a1e4a099cde91c8e0ebc2b8817b1e2619ac2df808902661bec286810d090e0a8c2b8817b1d021d2a099c2c31e7a1bc41ae82a10216032c0994e81875e15c40bd8f130cd61a4409585369c8f02241618e4724521ba2723c0890586391c914871c9c8f391c2db866d21ed391e04482c10586391c5d6827524520f2c38b80eb1f8a013c1c491109c8f08140c082c306ba032c07080ff01d21c32665ccc105ba332a46dc0290812236a6f4c7071aba1f340c0808907960b04161835906ba032c87b866d0b6e03fc1378fdd0ef9357616082c301d603a46ae4089899a022438387cd21ee19b434c82750aee0b04161850120ca16ae2738d5c811313342b880891bd216ac3748d3b04ea140434e8671218916ae16182a322de0ebc2d582750a1214341cb86fa9bd30b0c38e82a3075e16ac284850d072e1ef26a0c4310ef134ee16082c309ca139c9174d0b88fa40ba044c0891967032c09f408986ee0222642c7ad175a1dca5a9d0890cd5022619c81a106ae02222d5cb531a16060437440898ae20f2c16082c30b5632d46598cb719760ebc91686e91f320e5c0c0810702be05842ad85090aba0dfc181871701121c4a2d5c3cb1a7616ac6629013190934ee1618f3d053e0a8c38748bf88ea22fa0f4c4b703d134e63dc8f3d0f09127e2be821d093d34c623a847719c31e64726875e99a7021436a4b11962247a2300c179021a04ca29ac50d0ae614d2144c601051131de0b2856894e300dc2098ebb14e106e663b81c5037233c263bcd05036635422f3c413226d08b663b8d2883d302dc13f822d0bce07a263bcd3105b6350a623c2c105860c9416d8e8106823a3a193c3bf077a0c9a326c05d2221068600880192222068402e42ef882640120d0cce10586027c0d08d291a7234ec7788c47006201a403c85990b42188430f82ef21210686670911100320044161805f035e06847238e4b071e31dc669835906b609046f490310c9a175c0ce802f18e1334e16187a31cca3e648e383970f5605542a98141245531de1618e4b067a0cfc72b8cc30486382c71082ad1b7d068688880110032017c0d7809f00420b0c20980370342175430e82b906720cec1a48cd301ca048c8938c7699c335047298e77006e338404f8c7900d201e42cf85d520653386670911085df0f7c1778d40835700bc0d544218842409a888c2c11cd612a4842464f845e097412d855b0c9d08a688881b104511d9623b84750f3a39343b25241872e1efa6b4cd691cae337c1a18e829abb1df45d687b6838335740e045aba45a16ac38f523f8df63cf4378523d85820b0c07480eb24771dd491ccbad0f5d0f362bb83cca46f0b041618e6f1c8a0cec7335235a46a1f0c2bd87c8a46b15d42bb87c0a4671f2c3cf87cd0e0e3f4c3db5231858603841ad478d8f961e343cf87bf0f9a1c1c3be84750aea043c1e080850a2605f488045ab8b561f12917c70d175a1c5a2d5c3a30f7d126e24d80530b553a5e74b8666a45b48b41d483af0f7148b638d83a10e3148ae91583b1075e1e92915c71507561c6a5dccbb90e2948a6070835ca43b08bc12351cd89be0d6273fc38f183d399616190429c9b123c160809b0605338600c801100b90d161618ccd1c9a0d146624ccd85820b0c67082db1cca0d0c6664ce19d0a0d0c6704c1d9cfe394c1a08e8c97731ba400c80110d8a01740288bbb1772302c1a18bbc97730cfc19d8bb897770b0c5dd8c1d0692301a8e3c1171f3146461608e5918160b7c721458f9c560b7460041738e2a1cf43d281730dea05f418986d482e71cf43d28173020e045c3d183bd027e032c18286f506261e442f086d5010a01442c74ef7858211cc23a83030f211cf639e8173022e1e8c08a878308de1eac0c3829f1f8d196e1608083010a3bda2f0c2c1058603a4075915086cb026c2f041739f321e8c707813f027a032c0b9818903161bd436a87a523221e0c32d87ab07421cf41b282750f510d9616082c306ca1e841bf855b1e2e417410d875c8cb71e9437a91751dce146c3b7824104d214f42c0865b0f4d464609e818b0f4a05cc7cc87a32322471c7e387aaa38f11bc39e5191853e1cf423787aaa2a31dbc5d687a09def1e442f0875c87b718041ed45dd8a1a3bdc2b684d30cb21772891d18914a5128614f850f0941447e11087ec8e630a7c39850f1808e345e7ca907d042511fe23f8d4292df10648e349679a2e404c6ff430f861e011c7ca907d04260244030430f861e018231fc4c106690276180809c861f25e4233830f12f2447c7dc804f059246448e681811f9a469c4b382ad0c7e454416680e712de43c41304f3f86d60d724bcc31523f918fe21584f320190c3e02782c9061e25e41848313137227e44ec84370c7d25e61879123061e257c02782c9062e25844b189511e7e255a187c04700be00e47dc804f223e0c3c82890f1218e099c4bc8317232247344b380e909ce05fc2bc922a92f3269c44389790af205fc27380e924524872187c30d061e41a279fc4310c7f18fc79f522ba27e48a6266824ea23f3ee488f8d5d21e2414418683890a0d43c613d8f77045e407208ec11d21e147368e689aa85c7) (ReplayFast.packedGroup 6 0x21c16082c30a1e15b41fe922b07520ec418983110f460c5c36a87a71f320e5c182815f02c2156c3c8865b1dee0dfc1e0867d21ca1e821fec3fd010e1bd41fe83170542040c2b6850f0216021c0ba85e1096a1d7429b87910b720c2404186d48b731a9c18287a48a6f0f0468544b5810e17840ba81031c9a1e4413a90d319c20f043d2861102a60c4c66943fd8542040c091840107de021c1a284e10042004416184d301ca38da1a2ce6503420c4c1a283f7810e006400883870c990d160d083450a260fdc1889085021e0ef408182c105862eb41fe851108de12d2288c103010e1b543d3876f09b315d429b44b58032004402e86c9010a05f402884790ef203a41378f911f4511e616082c308623ce4606833b183d0ff61de81030e021ed42ba84750aa210c485743f783420c4c1fb83050206021c38986d3209e0c441c386f30f360d842ba84311d421d2a1fbc3450342040c043801905820fdc3c883a706221e6c84284311e7239647d28ccc87ef0c140d043e784ea05fc8ff43178206021c16082c3062d0d1608183450f7615d404387a303420b041618313060a1b6c8428797086248dc16587ad175a1dcc75086fa86f3089c8c643458622068218bc4e509ce454217cc2c1058613942738c848343021c1c581a0820706840818149810e0e2a081c311010e1ea420083ef210a040c27087cd02921ef48e3871d0762008400882c11cb603941a2414982061f3420083ef010e138484287a900320b0416183a50e0a396c1a283131f4a30ac3724103860a1e7473290850f921d9400c801105820b0c189810300ba1dec5d6814882071c1400c801105820c4c372805d00a2040c6058c1705b630a2081c3130dca05f404280e91cca1ef41de80870f520e9c38e8f730f16043c2e38593071e16cc7a78bba810f040c3ab846f010d09b60939060840b10dc1368fb68207040c231808682070b041618317175a040c17c820505820b0c5d68577218a19b434c8379099a0d7406583e70dde3d2438043e7830e0b041618bad0aee438407380e906fe35042718f8886f3140428184e71a810c7e0c090e0862f040c04382c307124732081c31107fa0fdc081808707de10042c183170dee1ecc218831f00320044342431f810e160c18b90851cca0c4c36c84b500a2306a18bc2c105860e041bc814085f3040c04382c105861c5c3d78bad0eea1bf413782f9246a1f04608871b0b721bf40ba82c105862eb43ba80e9010e03fc06584df06b90be620083ef07fa0fdc23291ba82070d8404384df1a620d84081875f010d040e60980871cca0b0c07584df02061c640ba82f90b660d74065827501fd0be632880870206137c1b08d311cca459c18287968207021c26f80eb182613941df82c11a7237a418b86c50af209d488e8103059a16cc2db85f9063e160c3a6853d0a12146c33d83e70b26020417c83030f020a7438943e7821a1c3218fc71b0dba04343b58592862f37a469c808704ea03ac27283bf0a520ce415b857902fe040c89f82cd1d4a16cc2db8409083a19447ed831f09b21a3c34085d9086210dc16d847907ce1af418b86be88f3144433d844508f245226f4cde90b6616ec34e865122ca13942bc8275209137a604384df01d60b0c13a8fcb01960d7269cc08709be0d841e58d3187120b0c1ac470d820e043c3878ee722ea08ac8b8870c9827021c608c2c309be48a2470c18923311d7e732801900220c4c188805d210a05243af46c582ea05f436245ab85820b0c27285aa8f870b0c33c8ff10a1a34e23dac40107de0ff41fb82c10586139427386f7175a1bba3c9c3af13a5124e1178244819f08947b840898e2e34c421888e0810f022406787c3010e1c6c24987c101c21f142b682c324620d7426685a38f861c5c37e923d05820b0c18a86dd071205f40288bad227e09bc3ba44938926168a38bc2c105861394273923a8b47022406780870e3603843e08d310f8a1f0c2b682c1058610c491891c706ba0e243dc84cd175a0ef428688e109ce1dd2067c313010e0064008805d22220e042d183770dd21b1438b80cf060a1c4a3afc3050de5168e04383770e3902962d180a48a6f10c4750414985820b0c0a484b5059614dc3af87b500a21b843c986e48f6b0b0416187050e021e4e2188f39071e399a3afc2c10586305c1c78c128a6f1b6c3dd86fb1fa61ef225ac40107de0ff41fb82c105861bdc3da86d90f661eb402884311cfe3ce20a4c40107de0ff41fb814905961bdc3da86d90f6601442188c1a82930b0460840cf80a205f413a84b4819b0c443e540878112021c3e283130dce0c4418281a1070248ca043c0890a6e1bf43e18de90dba021c3af83090f32022c23e8792810f37a436e856d02ea48f435e82b705820b0c7268799054609d467083c10c1a184430485b70b82181c7e580cd019e0c543e08d310f26052404385991c8e1ee479e83970f0a3e642ad8ff102be0dfc27287ae9c8f0ea432e9041026937a691e82a304ea014488e4ce184ea44ba3c9c56d02ea48f416082c30f261ee47cc8397020e057c2ad850906fe44e43d747938ada05d491e82c105860ef4286810d02a6440433e877509ca48e23b5c0850106338229bc1a107020c4c182831102f20a8c29b876b117e1f2438084810f651dae36186e509021b6229bc6f30f2612043ce41338586))) (q (q (ReplayFast.packedGroup 6 0xb0e0c1857d05851446384829d0e6d14067bb838689a315f484644cf866a35a225ac183117d121e14f91e88537026c2478b50821311f40cc820d185a11f487f8f691f2a0664354820d010205642b0867f090e059c0b0855d0806007c00b839d066a042414d86d10dbe1b3472086d6853711f47b48199041a056400b90ff1f2a1aa42ae8161213e0e7404085610cfe121c0cd829b08e612d41df84cf02ee13443b4878f0efe1e5427480ed02160e9c289853f0d6d1346201801f066a19143b8876d074e4792267c7110c8a1c2a25ac47d21fe3da47ca81990d52083404081590ac219fc243855d02c2005c0b38403003e0e7419a8109096a11bc39f44b587e20ffc0cc81ff08e104262b08108890f155c0a08473002e0fc40078381054a017464781df0e521c9c322872288fb1b2c39743cd82420f3223dc19b03323a1a23cc5791e450bf6165863d0ca20bf42a690de804300847f1440189ce03a42db85fb0d3203fc8b8850101963f621fbc475062d070e0e181cf19e10fbe5648f00879b066c0cc852505350e7e8a08972868b213c113822310010c5e2be905685eb45b48c242ed97a2358416e8d5e85bf0bb45fd82df1c490bb616e82db18050b0e79b91fe8583014479142b785be37d20d0c05d03c105262bf8f6482672fbc16d8bf682070b741708e06811312a45ef408786060c62035cbd91799008674d82ec802300440d0401988ea457a008c089010e008400c801100d61bd437881331ee60c4c18880e50dd242141d3805d199a4642035c31306220fdc00c801100ba052416082c3175a01ac7328103010e0084842851105ea3dcc07282b701a20c5c3dd86e1074e01445de4317858210c479c833b198d0bd604481030f120bd436741498112040c043801900220c4c188908500ba05247b987830f121b3c37882f580a211e20a4c3f700320044189805d0622421416082c3175a022408180870042039415b81490dea04cc38083a71e710ade010801101ca2ee20a4c51105820b0c5dd80d1199501ae0a4806b0f8a040c16082c307ee0c445d6870706261f2c3be84d90dcd01ae15b8089062e0ec423e82f5068a0c44035808902060b0416187bb07ee11d45d68133217e1dca18bc39f06890bd6081806b078215b4286840107de021c27082b709a60d141d285310d4a0f3473d82f50cf2139c746831708f50d1615b810309a615b40a4806b078210041f7808709c2022416082c30f0a1c5c79e87b9074a14c473886a50f860bd41a2447d85863cf48e3870e88f7040c1618311210a350473e43cd858239c21cfc2b70206134c20083ef010e1384160839e862f0b041618bad062d0e7e18890851cb50c5e043838682930f2c0d0406b856e040c18b806b09a61e7c1cf87c480d701ac18b82b708020fbc04384e1060e05248428c471cad0e7e72681030ece0c2418386e70f9610c4775406b862e0adc044810305861e7c3c087991e7a0eac1e687970cda19a432a86990cb201ac3a584e5063a0d9e1b381471d5101ae273826b00d50c5e15b840107de021c270808902060b0c18883050f3642143cf87810862134c79e8e7d0f2d0ade0448103010e0b0c18b87830f563cf42b687a3077a143415b87911c9a0c24183875d0daa1e9c10f84770862188a15bc103010e1eac2b682c301121e0c79e87a30a1a0adc04382c301121e0c79e87a3077a0c5c081831106261e9c36a84750862089c31142b7810e1e9415b873d0e290ade04382c301121e0c79e87a3077a040c3d5856d0f4a0e841e686690a1a0c5c33c866b0b7e196420083ef09c2197404382c301121e0c79e87a305ce0e8435d8103056e0b0423d82f51c8639c426884cf0b96121c30b8eae85f7139c17d43458586392473a83411cf50c96273826b0a010be62ad853c819b09cc59640898112021c16082c307ee0c445d68313019a144437a40cd8112033418982c105860fdc5d691c702060e7c287829f0a560be40c1817f0d850be6269856d05623d5c30683a50d320be403540cd82060e7c2b680cd010e1c5469d829f0dd209d40bf910f00d505ce16e8c04811302240668103073e1c6c043810f0e2902261cf8087238e05cc3d287b9074a02220b9c0cd010e05cc081810f073d0bee13782fa821f143c0c3873081130e7c08184d30ada143c20083ef010e0d1427082c105861c5c3dc83bd021e12d41c980890f820c1c3cc847d05ea168c192447d8ada143c33c847c8113134c2b68088896b15b432c847d8d4a46ca1cfc0cd068a040c04382c105861eac38f839f175a1edc1fb87c50d42471c3df43f786260fda1fec1870aee17f21cfc103068a033438f83fd0efa0e7c3e291c70f7e11f413e831106261e34373447d877a16ac726830b0ece1f2c23e85750d5e16f4383830d1aba09bc7d486e6873f0d14066871f07fa040c2d580870f560eec2bb85370f7e0e7c1e686690cf216e43cf8e4d096916e623a87cb08ce1d6a29bc345019a471c38f447d88fa11dc3cf830b0f9512d625a876687fb0b0c2848513207e1efa066c34507fa03343e280870f563b2438344b588fa11dc3cf83070f950336081834507fa14dc25a8575019914de16185090a26490225ac34507fa12d4182879e896b0d141fe80cd068a0ff425a83130dcd12d61e08103068a0ff42d58475021605dc04286b71aba1c1a1fec1230206) (ReplayFast.packedGroup 6 0xb6c5d591c518a9129e2708429097212ec25384ad0ad110a68f084e082bb0574214413982ba04e2226c15d089918fe0ae863e8d7b057461746bb82ba236208fc15d023d1ae60ae920a8d6f05748fc44c182ba1302357c15d24091aa60ae908a8b3b057475f44c782ba131a061c15d0185166e0ae8f6a8b13057435c40b982ba02e22b4c15d0ad105c60ae817083a309947ea81d1221510fe2b691b087cb2c4c53b43c78256166a1e2c3f507da10fa0aec15d0b390f0e00d81fa870b188432383e486c70c54030415d87860f1c1c48b0506c62c645b4841302ba0ce480281b1166d0e0e1d088f285ef10442c4416f8bae179a0b5c431086a23e20b2c40b006a0ae20aeceef05ee05bc0b5815d02ca0e0c357827516990e0e1c186a907860f1453742f785ee0f0c1e38243070a2da45728b1f1609005600480148d5f0e0c35488cc87070e0c17bc2f70d761adc82a86bd06961aba35ecaeb06922dda35dc33d06762dda35bcb95068e2d9217bc6a90d6e0bdc23789030d521adc17b846f078a1aec1d189e08d771aa435b82f7078611bc4f146b78d520f0c1e286b7126224ca35bc3c3078a0ebc1d48a6a8d5f2bac1a38ada8d5305740b2813c8bb703ac18f44e9866a12f428a853c814b05f4052436989d23e4c34f8369096e176c2d746a782fe42da352c5711e991a86151829f10d919a62dc86688d3f13a48c1469b88ae1184202468f82fe15e4751468b83ba018233fc3a90cfd16ae20a8470824304842928750827316ac09c4685860a2622135c26b219d19fe0868ea9225a44ba33dc08f00450bf62bc810b04d6139c34f40a5810a03ac02882fd014919e61c0814102ae3eba214c42923f50046008896e8cd700448f6445b8022116a334c0111f351476008851c89d70044275411b8022046a32ec0111679196e00891ee8c9b00447bc464580224762321c011169d046600881188c7b00447bd45fd80223d022f0c01121b500fe008803e8b97004484045c780223f9a2e2c011213116e60088ed68b5700447c145a380223c222c9c0110d35145e00885168a9b004474c40f1802203c229fc0111d29008e0088022880b0044202453188623fb2289c16318ed016e0c1805a8587089c16144878ae6121a271c33b14e1127e23b849e840b139c102449d83622f6223ec0372075110e1138ec687f315fc86243c987922a5a0d1c02f03450f3620788de8583104c5b74187830e2c72118c18323fd03be07782308213004410081091e090a161378734850700bc7fe427f82ea3ca2129c5791e9106fe23a868c836715cc8d941a7897a3bb20d0c26f1f45054e08885c4821715e48bc401f80d6339c67d81bf1785005e160847d002e042c084840307e20ffc1fc801f0d96054c3a7873308ee09fc2be81a10e8e0eec79086091fd6045c3a185130cf2139c8de41a18626007a0a9c1530336042c70785a282a71b2c00b810907e20fe484781a70e41007e365801e811736bc19d8da8803f005c0d9847d0212066c0cc86c70e9e020c23b821f030615f47928d7d1a9e2cac3048283050a164c129867901ce14fc39940178d96068413f819b0332054c74387370216005c7f581170e86144c18987470af60eec09f8e0f021211dc201801f06121ce42e4808b093a110c34584e30c863c6c39f837f06fa0d4c19a427f843a04220d0c6cb0e9e0c5400bc2c1002d016e10d82b4802f2e6c0848201002e003c13f805b0e061d8c37187c702fa11dc78c81a121c5016e13f8b9b00b61cb213fcb9b033606640a98e8702120804298839f00b61cac13f872480b7005c007805a84ff09fc21983cc8a6315e4084819b0a6208742a686c102fe09d4871860d0d3210043668f7704f21b5c39d82468a9b14c48ac854c834309940d0454d8212020c10e8f4708f114c62bc81090dbe1bfc041821b030609d415a860d080211e43bb804f2385144687b826f080219b202dc05b191d09fe0cd81991b3209fc6c1410b82161b2c384410b8d96042c36383130a61042e08582c188c6054a085c109043614440bb808302a6066c0cc8e8705823ddc2a687870f62042c1df85b90b2618242d545b983363ddc3d880eb0dfd16ae8f485790f8d0b0616085110a9b042410d84771e610b06084821b0eee1f1c2bc826b058114460cd819902a63a1c36585108a631b2c0cd819902a63a1c3a3851108060fc41ff83f90dd6469c8de447d833606640a98e870d961cda160c10901060b0437f429b874e18020a9c19b03321b2c3ac81530a620a8c14981150e11054e14d86cb0eb2054c20183f107fe0fe437682790e661d54132857302fe0824767429b8d961bac3ac819b0eaa09d414d8245048e0a8c90f80e10e110a6e08481991aae366a104c4010c1906ce084819b033236146c982031aa9054e3658109079a085414d840307e20ffc1fc87590e6e14c42b98d4f165633f40d982af0c2218240a9817f0dd9069e21f91a282a704240cd81991a9e35f46c981a70412081c14187331fe2054c271875285370a6c36587588537066c0cc8293022a0a6c0ff870885370a8c14d43cd8d961c8214dc19b03320a4c08a83cd0d96042484787430e120ea40bc8f58821311f40cc90b508fa0a6c084854d0631168e13c825a84a70a1412982550d6d15360cc86a88a7f138c1314537810a3c8a298c29f0e6d14ae0bf8271062d)) (q (ReplayFast.packedGroup 6 0x3272398d0d510e912564a487310f8a46ac66e849522be05ac45d90728ee7368c1878e028e7736846278d9f1b4a0e1464a45fd8e3a17f202fc3630882017a1f2c24d00721dcc3c2405f80be08b6189806080bf1cec13d8017117a07fc20c844f0e3a090c11f90f900c2027c44a830f00be0094283822d236e39541f2840d00d2449c73b8e31025e334245ec061013e1cec22e827b08da22541878899802e1c747dc90c1113200e411e90f90045226600b871d049a08bc119901d080a123421648959bb631646d88d0514ee17542cf8001026237623e0cddd1bb236fc1a387988f0b196c2b082628e7709ec154826506c6005c3e0823f112a1cec29d853909be15a40038f770a0e1e1244ac26520520ddc2838a528f83005c13d83630f821cec44a813f23fa141c1f788e88f83018404f827b04ca0d8c3e0855b0ac247f428390ed20de26dc52947c184f60d8c3e08895807208f487d47c1a3fa1f02199c339066517a60ca85e9201517462e8807d00d235fa3a6c3cb0e99224613a91a88d1f09d434747458ada1d1224dc2250935004600b8010900305fc400488f802e1972389c3150e250c962bc83248a6315d4298462b84ea18aa442c4f31f411b2600b85c48b27005c2c945218a421b2234dc0170d3521e60bb8b1090db05d47c7474584de1d12427c5751f9d200623b8b568f9b089c8f545dd874e17723e5c35120011f2611081488f8f256411088168f0f1e1c8c447c39ca6395c1a58cc28f83326c3cc47318f861f0219fc33f0e6239423e2c99504ea22123e1c27123391f064d38275110d1efe2b68f568c0b096c130819b0e3917f630285fc8f7b37f470282dd17e91e8e6fe87a31c09031606281708f7707fc80e828f04891916322909a8f731ee4151829d130d1ee647688fa8f6f04643d845338ae614cc767473d8e7a09323dac0f106f51ece02c853f01e2030c1bf47b180e207f23d7c35104991eb647882a313351cbe45e872f1dfa1b0a3d5c35b018632723d4c0c30c7d1e9e2b88b531e25168e22f85810b46145c46947a5913609d44fc47a385b6385a3d0c0ad015605c2396c72d0ad1127644d88a122de21a20ddc06b19f62f140dd8ce880d701ac24e81c7038a2f3a3cfc4bd049908a611490e88f3b34748098e208f3733f48098da88f3336fc8098d04837336d46288cfd1afa019c3c441b1837206c23cbc90d054628023cac29d13a91e460a489f88f1f052444d41cf8292073a3c6c1751e751e2e8cd89fa839f226c0e789fa83af035c06e8022838715e42b98a00836b2f4c0e18d75036a350a0e7c2a30ae60a7c4848e6d139e032c09d41cd839e073469081cb180507360e681d7178d073e6f88d0f039e2faa157c579055d1e2601783e48f0f09cc138889e8f0b258c43d895b1cc625623c1c9b9138a27a458489d88f03005c09e813f007219321c2c33f07091dfe7eb88ee8a9b057c039854c86670ccc6b4477d883213823bdc27b0476091237bc24d027608ea2c4c5890ded1de61d683ab11f507460e88fd08eef1abc270477589de101235cc6b9240e1012277c4ef08591dce2a6827a8ee30fa41fa84e08edf0aa407b84f3052305c414885688edb0b4c8418fe48ed736d45ed82e11b511da607b84f322551d9e35088788ecb2ae454c82e1167d0136026864c8ec70b74598475f8b8e426a3aeceb103b51d6e7d88fa48eb3059c10947579f2a0c62394c6af0e511d561a884a68ea701c40fd4751817214fa2a4c5490d191d3e5d7891518e91d3654383af074225023a5c427240d1d1e06d80228e87158c153816906fe0d4c7ff835104951cfe22684708e7b3ffc1ae473b88d2116438e43ff87fe0fc4238471580261c5239cc3990a4d13062608ee48e6f056c0b680ae803b139c00e47358e3a15a2399c05110111cc61a486c28e5f1b0c1a688bc8e5b234c27784048e570dd40b8472989820d72393c93714ea45bc53d472598722e9c1708c348e471c8c1a4834b1c011c8e6fe834d1c311c861a38caa8e3f0d341a58e528e3b13c427684048e372f246a182e11a511c66837820e8e2f113c2024715803603e2389c12705011c4616a90a106e23b040b8470f8a7e171c039470d941209a4459470b89fa389a383c3891e7e0e2a349ce39069232e206ac69301a91bd67c391c885bf0b7c37a8e1a8e0b31ec4f68c708e0714f42ad842d0a2d1c0685390a48dff005c0b081590c8604da37ec44d08091bee35784c704991bde07c81708deb38b41708bfc8de714ec35746f1884e4092377c30705a51bb65e382e11a411bae254913a8dd302f401146e79122223c44a8b0911311b3e078837e8a3b14741cb402d8d9e3ffa002c02d0b62167c00246e5a18e0e222f0c0710bc11b8e06080f88db71b6c022805c8dc3400c0ce46df948242cc78546dd84d228da36dc261084a10ea36cc1d90b591b5e20890928dab00bc82041b19b46344c0d88d5a872b0e5428946d393de277c4df8b09139516b62d680608da314741ce45ad862a11021c2c0b3025a00b41c285ad01a91b3e7958eca81a700b40699040804f009c57d46cd97fe0b7471446cba1ee3b1476142e38aee061402982e28d930ca41cb46c7882a475221fc3b1087d1b1614681708d871b0c3628cd9068e3302362c33b067a3322361ccd519c51b062bb91531d3e489235fc07102e112b662e8c5305c2) (ReplayFast.packedGroup 6 0x126766859300920832426c34719611d7e195866a8bef232c3f484b511c9037e52b884d096a29b206cc0d901be1d7a15ac5790bee0ad42978505129929de5728e348def1b0c522420984120ad217bc52f05ed054e0a986f6889b1134248856885ef00ac1ee8de7005610440d28ff505ed1bb680986ec8d77030435d4a5b86a608f42654a49a0b60932522d0772319290618286b88a0308fc280499785a213ba4a0ca3706f5239e49a8183231922ee03980f090ef239c151887684a309ec1c3825106d6445445d8c8b12823eb443190390349235611e850104f51cae01f842c8983107c81343958d5210f21b9c3950ac20dcc2604395889a124426083950e55134653c8a7b11aa1344282891290c70b04208840d1cb9134643188e715222914268886490c710c452188e513d2218a4c0c927086224a2428ca7914b612d442848ef926a21bc361817f231912568d68398855f29dc5208a96851308f4115826504f629241178997092a23bc4ca898105120aba392c12f02621c92572ce331bca38942718d2095b7300471182e11c792b2675b89ac950f3a2454347318e62307254bd2091a5d2a1e727833d1cb929de6a38d3d1a5528067488e5906823a124c8cc21180e0cf460747318e620d1c50047318e62395a3bfc77f132129d62aa8a4694e332342744a6f82fe11dc8c64a53822e0e62219c433109d29268c0836319d5291e2ad85610e5929061a3833b1a7d1eae16887aa946f156c2b085630e59280619e8e4a93df347c63f812d18811e7e264879f066927b613988769283358c77d8cd70682331a1e1c453051e0f0c35d459b876223d215bc2a313a507ce2cd81f3056d14967ff852509911afe5fd80a318d1148e03786be856f166c29141338fe621341d4885082070adc081813280d70c4403547d192821f424f4c5792119278e863838693bf3c5445049d5829227ea406d0bb11351ffe406829f0ffd24461478910939f0b845f5406b88ce01aa371cbe51b960b746e0406b83b6007c035451183021442035c31500d61b9437149b7900e480440647238fd60a8c40647218e4632943908cae8d3713bc34d49898292206a15bcdff056e2fb2371cf6122fd15360b3854c8d8b1b8c3624987a1d6225a4b9c35306a2093a4b7c1770fc525661d48a8487070ebc1c1494184e209cc3f341f383e6101249cc247202e093a366c6cd1c4124c610d89749183121432d47678d421d9c14e88c0837724c40dd4933886a27f2498c06b08812446229852683ab109c18141bb8f0e2fcc0ea891080d70c543c38f6117e5007e00f81bb00d62f02491c6a90809245638e82608857431c1699083085609823e8c7d104ea202a291c5230809244e0bf90e28e8f038c3a349119ec2258c18a90d70882384a476c091235d237e87182b50af22a2a349c6931c410be61fd82f891b339648098d4491a710c423f48cd9cd2269a45fcf070a7922f6269853286c70d8c151829d149122ee6418c8083df07bc38e4899823a008a397c2a3148d1b0e23b8475122103160628c73025e30d2062c13102563312060c0c101890cfe39786c306960cfa44ac419089a14e42384395872a1ea2448c84f21ed0976882889104b91ae628586ae8a87150c35c4891a20a41ec1a48e908e6b0aa439a47c587de1e8e48d886f126a2004489478598f204ac66d4215842a088c8e9428d851a408411d40f7806e03da3bdd0ad04e62daa3b9d1b522851716023909e8a3f147c2e2400582560012398c33b1d051be6440829f111917f64c0829f132d12564cb82a311dd11ae6ee8dbf068e37621f2c19901923ffc0f8802286c7248c14f893885f30fb4238428b826239da0b5c16b129610dc47b428391ee26b44d28e97130508ce47c89a7135e0a2c4c2422d8082409a07bc031187903362ad855d085901fe0988da480bf08b403f846f00be0184066807f0506099c17c830f03fe0d8c2208fb907120e2c1bb823320d240740e08a5501ee474a119d0c1002e07ac83082330ac23b8c1e3c353222d0be667d838b0672404c6ce40f78f460ebc1d189a280ff018418980cd00c2017c1b1828304ce01fc8fe8459024e027c6278cfb20c2110488181c101ed01fe133836323fa01fc6274283819a1b9402f40f7850635ea03fccfb005e35346d3840d038206442ea861d1b3a01fc15c40cd80c2017c06680f7062611b40ff844f061e09ec1b184410df2226210ad1d3042a245a12ece5d0696396207bc0cd06c647f2066c27b00c2005c06681ff089e3ee407b812708d6418438e919681ef09ec0668363088207fc22780f704862e3c236889881ef09ec0668363088207fc227801700c2017c236871d06260e2409f838b01ee0ce4895879b1b9a249c21a87b8839f08bc14b855b2255033613d806106c63ee40e7812720c23ecc8c580cd1dc6090c11e90f90373155417c40cd8882027c0dc813f12fa419c2188c9f18ba34246c1812b00ce0f1c1418869082205fc06641cfa1823ee413d8363039e005c2278eb32206417c20c822f07c9073e1b1844104ca018404f804f037202b418981ce846711b41278245097e19ac3bd85b909e210b2077c5791121017e1b1844100be03bc133877281df018402f83630ee603bc0e090c70e620c3c8fe846d08ba3c347dc85fd0e3a00e4130825d02be08cc1898405027e10b424a855d073a))))) (q (q (q (ReplayFast.packedGroup 6 0x5fc148c4e701d244fa145c85514520a2c46e411f9a0e0bbc6e0409d8002054c00b846f013a0a4408f830505a22b941c5411f863242841c08770813b1174000804702a6017401c8eb108de0a441b7836b06e20d741c583d5060a0f5c850811f013a067208fc3f50092345c08f81eb02c21ce2148c389060a41420a9c1530b8a00020b9d1b90e8d054e0a9817320c2000402f846f0486005c0ff844f0f6e0c2485090510ee20d6c1ba8ac30f41054e000805f04f205cc830846f04ca02b4055846d08ba0c4c1848587214217248288a3707ea0b340a9835f15860a446b4872711a629ca166c0ad00be01640d7804704ca07fc3c087b7059a0ce43a3835903e20dd40b687a115720bbc57b42cd93ce40b43da429181860dca145c17f059906760ff9023052240720b9c17300020c1485083f508da011c02e803900be11bc027826504f204fc0ce84cd09c20ce414582d58f320ad646e8a29107605fc27380e90af244fa145c1ff03d6073e23f89810f390676000804700ba00e402f827921420fd40068eb1031e01240f58602831f0d7c09f901d1e561e7c6b48d530f8905ce237800106320c04109804700ba00e40068eb108da005c09f818f0b0e05cc811901d0df61ddc79587ab0cd505ce18c830106be2b0c1b98d691aa61e62047cab90ec62a62002cdcf23ea2fa2000c001000900ae213901e800b0014189802b17be0014132910907120dc41b7846f0ed6005c1c580d90e6e161c0b9816d089a07fc14781df1b7100ae0ce800188de1054002844116be10ec51e81af07ea109c21283130e6e40540478017013e00041c583890b8e161c3964001a1de1d3c366802b1e4e1b541458000834b392473c82db1cbd06762378173000a09940ef827b002e19148539015039e0c4c834816d21b105ce0ef827b000a024400b901508da147a0b6c929124e1d9c49284311121025e1c49147092901be1a382ee800b06940028440804b0d643168336800b11bc0d281af02da1054217826504f22d7c21d8a3d07ea109c1828b1903fe0794012806f099a090c90d8339000a0e0404b86e307de1e6c83b82b512321fe4768894a812f28a446e883b10aa140c34e86570b76459c7d18848800b2ea4877819d202600142ea406f84ca025c1eb822d051201bc0b9428999320fbc3d1810587022342037c265012e08b437181ff002e08f4082833907020d4c03781f10e8e00f40cb8dc505ee33fa0cbd01301ee340461e8cf9032e340a037c0cb03fe40743d887671252004c03788570d7a014454c4105819604147958ef3051223bc15184d085131b8c5188991068e0b746e7422d9452237441d817f01d22ecc0854097a1de00ac0ce85d50b3e372451488dd107605fc074810b0d9a1d3c34e85bb1f461a8c07f402583fe10ec212842704f210bc13282ab0eb2084c0f5816102b2025c0128dc907aa047c76a83991ffe1d540f58017152e0934065810502e71e6c6db832f1b5104160828362804b07fc0f582ab08761094213841b04f206bc217801704ca0a241ea811f1daa0e643aa81ff03d63ffc1008017152e093481680cb004a05cc1b18865106e21440bf80e901fe16dc3068ece82e706bc08282ed02e60b5436784d5065e34641168e1a865f0d1c2c742d5907e134c35f85f7068e014460041739c4e05cc71741058ece249c494817f0aea04142ba8ea1092e1d1423a884a85130aac21383f5028243bc3a5855300560e740ce85d50512090c253833920260016366874f000a330a144c1eb152e0cbc366873106c505b60d28441034a07fc18c845d08de3e5420a801704f22a3c21d8a3d0b0e109c212830302ce05b403780990ad207f46e4828f07160e243a387af06fd094622e8afa834b0694237825103be0e7c3b5837704f64424280838711aa32643b48c8f0bf906960d2825103be0e7c8848bdf08de0a241c0827b0ed6323c3dc822f060a1db2144c27b221214041c388d51eee3264144426390863a2a024cecd0091026e8f8809701360b52128c01704a2077c236845d1c1e04fc11e827b0e3a098a128c1a5060a077c23781ff03d61c1416f849104f61c6c1c0850104a11c6e8228fb105a9094646a894d17520942382cc8f0f71124688482252095041648f87f109a6014408241a5892204fc091837704860e2c88487050e3600ac43181a50baa167c03e800100d2295a3b7d1dd1bbd124624881fe809301241f4912089231d5c237844f0b0e077c1cf8bdf0ed644242488319191e0c043dc818f04f61dbc1c4483f89a617dc353883e90af1fc431588569633062c0ff8c2d0d922baa589c2a707921ee2424c827043a2122588c3811f3922663a5901e8b8f0e241bf91471f0e0d4c293803b0b8e2262547c6ad0afe2a3a582c5390a761ada316c62d06bd2a3e3568a2911ba144441d47798ef21dfa4acc959151d2a4611b901c949326bc4d383af11f1234639e8f2b1491219646882270fb91b3e548822710c912e62709001070e12e43674afb831607fc575c13d1db61ec2572c4dd0cd52a5e0f581ed0e8e1cf253dc133075224d61138934946336f46e2833d1b81036685380d92149247e518829d123d28e61b28318906f20dc1138a3894db26a44d786cb111923d63dc88f511f63cac1c14a57814630624a6c363068a1e6a465cee920a60fd43684225924e1ee458182250fe1) (q (ReplayFast.packedGroup 6 0x122c4cb436984f2017a0cdc19b0dd10cc60cc871681db03b41b4432f84de100217bc0590e1d0bb6154874285cf105c25342d588f6116a168c9fb13e20ea448442cd80d2097a160cf2b0a323d4c82f409d813a0fb4774422d845a251c4a783a112850aee6c38286856b43244ff42978a9a2452145c897138226d440089e48513057c0b388ba83e31c740f8428789120a02142c20f026204bc618427d84261c640b08ee684bf00bc3704255829227da128c14913710926326813c845b25641d783a31511083e6518def025a317a0f9cc151c0107c62a6825e83d31c2c71241cf800e1c6489d41a586fa0cda0cfc44f04923d6a0cec1491389065e6f089e513ae11d45224193878615a20c7c007041e44ea0b9c81b044e27da0b6c583191901366168e0f009a04f20a9c149151503ee2aa8a3681eb21f413a897481e3188417540df8e3a3ed2066cb0323a226b204ed053022e232a045cbe917ca0cf45f0403d9b0236c46e88d9703d23752000c0010db2000402f80010116015c02c803d048602740c4888e813b0994000846f013a00f40458243047e10640ff844f002e0c4c06681ed03e205b406f911907160ce426e879b080a03d427740cd883207fc22783130b0e0c24055801700b2408c078901d031e1ae406640f1802e07ac36484dd0972064a066c297019a101206fc0fb0f3a32e41a48e2081170004237809d007a090c20c84cd009e099413c823f1d6207fc811813f089e022c06f831901e20ce416a8381056a0fbc37b81f281e31064270815314820f5443a40df84f2005c1828a8f0b0e21d41c5838909ba291c3958404811710640ff844f099a06bc7ca81eb1472022c19c81cf06a20e0406f80fb01e232c470e8c69070a387a06fc9290ece0b34493819702fe10c42ba8475050a28ca045c017099a1dc480084e10a3a12ec0c98173070e1cb4239819701f629dc06f808b033a1594367817f149e14ca0cec287045a293483b88bc832f24a414389268327073c349898119b9063e00b81ff089e1eda0b9c3d50b0d04ce1a5884c81f738ac71e82db1c4503c6177819d1a41037e06f885102660ea449a88e6807b03ec1bb812301e2157413c8001013a11bc132813f221a3cb411e80d7007a03d4128838b0f8100f60ff846d002e1574239856102e606bc10085b903da12bc265853f00460cc451c803d06c20f2c0c78193033e0bbc0cb82db1a12069441b419f82e609f40cf8d2f19da34642d7852f0bbe19941dc41a585de065c16d8d211a923434679852f04aa1b3c85c8a78832f34d46778c4520f2165c848419391b2064c0cb8c7283270bbc16d8d32831f05cc0c781a504fa0aec0cf8ced1a3234946968193083e16bc2ef86390c4a199433b82cf05ce34bc29783b6833f067c2e685d50bb2167c2d78d5f1ace312c01788e284fb31bc6b28d231c8a00bc26041a5858a0d1c0d282db1a9210846bc41a59ce634dc2608d70831f06940c78c731cb2065e6958e431ad600bc20e9026831f0b140c785df0bb2167c2e6819f201231220c7c18f05b616bc6bb418f9ade41e4737400d801a44d20b9c863058234bc2048d2c81f700040ff80f10896159c2b08279013a11bc23680fb049a05cc02c8057015a02ac18985e107ca03042c4835d1ef905ce12681ff002e09e40d78eb102e603d42288a91046a00fc0c78289063105ce1268017091a123c0f591bf0e7a0cfc28e836310a21e6c06f8a7b020d03ee00b856704ca08f407d8057015a02ac18980b90cc214fc19c8173207a03d40b6879a81f708f401c81ff002e15742b081af1d62017401e8015067203ec52d83530b7203d422886b3023e09f40cb40fb81f603d443a40fb8aba19cc0e740f181f604fc07841f3922e247449e8b09125903c622e846d01f609e4000809d08de005c12680f103e613bc33591bf09860d741c5837f07aa05a437d41f391a20e1a078c1ff049a005c13c804f06be0a2c0f9805900ae02b405583130f6e161c56186bb0f42047407886c483e709940f9428b83d63ffc6b483630f3908b62188a430d4e23920f9c15310e903ee13c8001013a099411e82d101f6000422e801720c207fc3db8057013e11b411e8039035e02742378265015a0c4c57583890716161c89284ef06721d1c0f9806502da041c53b819d18d21e2468c419d85de346a083ce2305de347a07dc03900ba010c0228fb1007a3ac422e846d002e032c027901d20460c0c13e8319208e0f541288171033a449400a8107146e0ce407d919f0d66065e0cb82f681f720ec46e8a29045a0a2c42a80e902fe10c416583bf01f621240418a1085a3117400b800104f20274176906100ae07fc3db81ff08ba005c01c80ad01562bac56182d10d7a0d64277875e85db000401c805d00863ec413c809d08de013c13283030632094400a833910ea098c16a879d0a5e30da168c0e513ce408c05c42cd8ece249c494817f0aea14b20a9ca2904c6354c269856d0599027600085c502a611bc04e82ed062600041c58357067244641b8836f00be418402c81af008e099405680ab0612172432e858703fe067438881f105a10bb60a9809d08de0c4c17642f799fe36546de85f118a50bb6830800100be0e2c19c911906d601640d7804704ca02b4055830906ba172411e80e10e8e07fc81e871105a32ae4177816d15ed0b3651488dd1076) (ReplayFast.packedGroup 6 0xf40c9836904ca005c049905904aa08e47ca838906e6041425285a28473064c049803d20b20954103c369009e09947588f951f6606946a88d8104a21e444c4820708f106967308e3f034a3f3411c425588ca0002104c25d04121e3c0ce86a70f2108267308e3f231e15e42f281a593620084408409383260f940498f95007a0da41328307020b44ec12a409387ca00f40c980170632115c23084ab094a024c1c4838b01f604141ae87290b8d04161e38fa481270da4049813f0a9a166c3f64093801a0da40278265002e00e47d288c1008a011c2a186d30dce3f048d08782807b064c00b803d07aa0f5c0068eb1012604e408b810506ee04fc3c084e9070e090c0dc9116820b064c01e83e506d2005c0d283050126005c0c9803d001a3ac41eb8139022e05841f281151e8a0da40828311039e0be464c8b11051504160498017032600f40068eb107ae04e408b816100c20f9408a8f45035e0f541b48fa501c2011c18881cf06660a2c27c83b91462175416d82c50b3e467c6d58dc711c63152049c30501260c4401e83d507ca099400b846908b2041412184df0a720e1c07d872d08f611cc1f78a45121504160c98093007a00341ea8369020a082445f824c84133e942448fb0820b024c0c98311007a0f541f283692276082408285c8841311a400b8fa5008e0aec38140938622064c01e83e506d2005c0d28305001a0da4132820901260a0417c81cf1e562c4419a833f1bc1024e8ef90a104ca3e9411e8039224a010c7d88093058636b46c98da91b6633f42718dae8587467c256813100ea240416187ec84130c141b4826522760824140cc99020a065a104d13b06d209947d2801506720e0437382090f3506961218280807b0c1418883e50326005c0068eb1007a0be48ef81a52142062c78781390aaa057c08a811706fa073c19b845d20521f0201ec31107ca11a47b68159007a1b2410984db050d00f623483e50622005c7b681550a16064c758800d22763ecc198823f0486137c3cf803c8663064c1f28311227611a400b8f6d02aa142c0ab84590b0600341828875008e41447d2894106be1e7a0d2c2f923be428422881a508320cc42c941a5a3be428417c800d034a21d41af81cf1bc23cac26741a5801a00e47d2865b01ca01143a4856106b23cac0d24451a27621d20dfc36b09dd064e0ef81bf08a2165c11f81928b2f077c0df83e5047e165a228c1df0b5d0a061ea8311083240a414091df070211422d7c3e5062216ba12ec811103e1a9c3e941bf84ba06fc2e284ab094a0c441c583890e0e1ca434d45c9827e32641f7891b0fe621bc4f489368b8f0dac3ba45c583be0f942d7d0c3065909761f2825c8b3721a448488ff121a01447e6451f921223fc7e6890c84bb147c12e81bf03be118c09f81b5836a448a28fc31104b9122e88f88e884bb06fc1af91091bc21f0c12e82e1091513e615785e7146106fe1f281bf0a3e077c06582651ec206d46128c2712be21ec4b187fb09f23fa2288c5770a2109563c8878f033a095426c89888a3f0c4428f459784f63ddc7b08c0917c6309480c809b0ec1147e1f281df037e430c884432d9ec213045f340c5818a25f20dfc1bf07ca077c8618f6117ca2fa45e1911317b90bf613e819e8327064c1c441bf862208f41c481df03273ddc13d40f992a6258c43d851112bd01ce0ef8073085e0c54189830916be000451e85ab214e3fac8308265062a09e411e8ee70b1e03e428284d120ce06fc26a40c58862419a046c51f05f901ce0ef8313202a0c540008701147a4184132842f0612252419785010a9a0e2c19c803b002e0cb404690a700e640942138425035e09e412681930ad60312197c3ef029225143618316818b1c0418a80f90a020cbc5d880c502620bbc621454d8a9a27d43c2454d997231ac0968e38865f0c54268850503023c4c336866f0d0e15342cb832f093e26c22cbc49f137903e64a4831521b203e2268d14513ed0cb6189838b07120d74196836b0cf50826104879681f313444e28ef913f1012e02580f88b1f099413c856689930e042644567862a06743c7817f0f2215e4288832f0c1a237a2b2c6e7041341340bf85790412270a2a6c9c713fa14444fb4533937e08744ff451f893a1e5c3c5916922b623fa28ec9f1075227ea17ec31521b20bf2285cf1d23be1b42263c4c7122215a2282c31522ad140e10e88fd053a26ca199cef30a1618fa125c333049505c64fe890d13ba05e41fb415382a605c2280d0a91215137626e83ad0756243a12bc25713c913764fd83b112111356480829d13990bf64e289f905fa13464fb843113f1132e0cf8eb28983427486b89328977156c2a98894875f10c4282428d95920a8c0b54153886e10d40a9417182922332060c17101820a32116c22d086e2b241d7816a8973241c16843af87520ebc4ce44af82ea25ba253c5470f7d125e4ae895f0742259224ac67f13e112464fb89fd113a3efc4e3448f800e084c89d448b984e0d1c611447b800e44ec155856888bb0d6c121835888a31bec27a86fc821f204c40d8821021e207a226c9bf11fa26cc74b89b8889710643bb44219aa6098c2698a28883b0eec1df83c114bd10063bc859b13510f9623380008787376461180a318f10ee65438a00876f41b4127438584ea1b72146c07105190dd62c1853c86e7))) (q (q (ReplayFast.packedGroup 6 0x22e00b91cb209e160c04583571fe611642348e0f042e1584103837f070d022e244831306223dcc8e5904f07ae160c22c808b0279084602f81d08117048c0b08753042244ec11483390f5228c401b808b035e179c2ea859f0ba2316c19d8c568117017c7b0808a845308a40d7805f1ec244f2114c2ef18a60b346dd421786ae14e43968386840f136c8e040b1804a0014058841503b906d67d2824e8233085c1878364816306ec0128060809b0ce40584025882a013401281ce81633b943984025862611a40268025083210540da8ac300e502360988028809b017c20a81dd00be01640d780ab015a013c012846108320fc4132836908d20c4c56182390172039429f833906b20c6c058811900e208342c7808d009a080c22640b186262b0c05580ad009e1e842c480e7220e00a424880b1229a1272012c02503120fc409cc13d214e18f402f4025800a10540e7841907e20fb4103818b1e1e15542a98559060a3cb475c800d1d6204e40af837d004a3b942ca8731130d081e20a846107d20c642ca8ffb040e431c806420786ca11420e7c1e30375060609f854d0051042e2c084170a72115425186f3124503561138208816327ec406849480b7089c1d78230805321a40e789090052243c2b8822900b62432042c0e90d49016e0e783150fda2424014890f00b6241413a857103020f4c12a866c80b70c543f68029121e073c484805b09e623fc074826f0d49016e0e783150fda08242cd8fa1091500a60e78909005223a402d8315010a1fb202dc90b121a073c4848181005223a48b18277086500a64868249039e24242bf805b067214a41fc866d0bf61a641038905110a23fc074810b1f9a0c948b8831f0052102425980b101a9081e2bf81811efe3a4c467840711b6176a02dc1cf121209743f683f90cea184c02d890b07ce2432042c2710f91016e486825d039e242448183f90cea184c33686990afe1fb4042870904ea0ff402d890511fa0aac22a845f14ea081a12ec1cf12120c54485857b045343d433a8613121a073c48482291d8509562db80eb1f51094602f81ba849309d448641cf839e2432114c90b010a08a20e7c1cf010a0c4448582298a02089c83087ec840f167426241cf840e073c10487ec839f0c544858475039d081e10487ed062a242c2188206841305f4028857904ea480c7914085800e2434104890b062a120c3f68901010a21a4028817d0d6a16942db86550342459c47f8905218e099423c4209921a10c4003847310d2081e0bf8275062d073e1868900833b013c132827912920c54003849d20c213442bf8f130cda16dc7e280e9136208744e3416982d215ec8514169934a15d44d3411d843a432c24f40c38822104c700409797362d7c20a901f09d6485a03bc0ab062a2e6c5af831300be07640278415203e418c21280770b56030c3db81f71ff21e8476f851b0d6e15ac08e8097161e3fea08ec0e70712431c7fd811b862a159c2688f4b0a09030e02f81d9062a2d7c03b901f084a02ac831841506123b840568b9b0626015c02c82971ff6092404b838b07120a244b9837e812f38446f68da318c604c42804077862a017c0559063015a2e5c5af805903b211bc03b877d03fe2bac5284077867201dc04b879d055a1e6204bc46f06260c542c3901f084a10541848ee1015a02ac5cd8b9716be017c0ec8389012e0bb408e407788de0c5480f842500be02ac831841506123b840568b9b172e2d7c189805903b206bc0618aeb0b0e046c19c819d02d20e2403b8af5023b1adc3d9811d0a4d01de1778076833b0ce404b81699bf60bbc689411b8efa294203bc09f1bfa37ac6fb8c6100d204c403b40c3862a407c21283091dc202b40558b9b0626017c02c81d9035e05a408d815f05120bdc1c480c31bf6344c0ce82ee8237017c189831517360c24770901f084a05a42378a3d172e2d7c02b80590f42046c08c85270b0e144a0b4c16302d22b0c37a82f680ef00bc7938076834b105c214419d9c1638420cbce111c2a14bc6f6417188021dfa082c061037503166828dbf006e2b0c06291090072017c28385e70baa21d42cf804700ba027c05680ab21da02e462c8199217a14fa062c6d91b7e341411482ef048611aa049c33b206d023e19486790282156c75e404d9b1a0bbc67b404b86e2012a002c03d095241fc00282ab000244ec8128427011d00f600283e5055600f480c805f0ec900f600283e503be013c56182a702b6058c15482ab04ca00f40d2838b165206743c787911f7a3f347e1403d800a0f94153815b02c60aac09e831122762ca40628b3e800b00f4254800506320f94220826504f23e540824005807a12a422083e5007a12a483f842f04ca005c13c8b9716be28f480f85ab084a109c18285830ad214e428d85190e32073c6e483d7009a001439e85c8809b4434026400582e21b8c00285650702065c7798347146100f60c9803d06d2013c132809304860f94128820720e201847ca8208840f09441f28193007a081a128c3e50326024c20c8243047e133401e8369009e099400b831920b2115c25584a5027e1ddc19c82550712018439685090412131491081af12921274128810704ba241c28e859a84a31e5c3c589071f9a1e9c4e54209827e06941048251131200843c5425586d209940278239827e153428f849c8127) (ReplayFast.packedGroup 6 0x2c4759401986260064176804b004a3acc00c804f1ff202d4227819904ca017c143906120de1edc28d81b90a7a45cc2b587a101ce046a00cc025003601c47f58018803702d40258eb31ff202e4039844f11da02ba00cc04b1d6602d405c8ff900e6113c476801b003202be82f81f102aa02ba00cc0b500963acc7fc80b900e601c418481f10031006e00d80b5009603647fc80b900e6130471d40d980963fe405a80b900e6110205cc04b0036076c0dd40258096006c012404b889e06642368127202a0f9448a812707ca429c7f58309202a11bc00d80b5009602e40f5801f01f2099c0cb40b9848e24e47ff83f5078a130c1bd83590e620b4c18f4097853245c200dc313017211bc04b91f3003502e622780b500360aac04b818d01b2000405c40d98b560aec8fe40b9803602e405a81eb02ae067449c83f5087a07043dc826701b106760c6801b0c2a46620c6c077012e06341b28006831b418400d40ab86de026a04bc09704da006a04bc0b9012e00044a480b5003607ac04880ab02ae017c0c6801f0f7106366d48cfd222636da0abc01b03da02d40cc824f048e02f429f81da815736cc49289271dea11cc10940978036113c2d580970ede0244878919e812f477c22785ab0036024415580b50612025c04d90f105ae0dac15d8c8f0e923cf424b4097812e099422785ab02222f7a04bc44f012e3cac3a991470731025e00d80b90666418423989492319006e05c844f0036025c7fc85ab23be07e47ad801300e23cac189830905ae055c13280ab009e440c3d080e7031a467c1998871229a0b420c6c029054a0672055c44f0b563fe405a80aa82af113c04b81f9016a006c00991df06120b5c2d58ff9022202ae15d912917bd025e0258441012e012c00080b9016a02aa07cc97f111a26b440089768157487413383130382036411480ab042a0e2c0988339066903666f78deb1be601bc68740978036113c025805f202a1cdc00080b9016a07940fe8523031a11040e087b9046607a404b8267139e37c204bc04b089e017c80a8001033211b448a404b80020bb40ed401b88de025c234844f03f23ee405a8f5b00e2006c7fc8199033e12241898389110a08dc202838900ee13bc02587a0818f0a141078c65025632aa04bc0b501723fe422791af1eb6031c06c823102ae025c28d819f0a7a15ac0ea823d03820aec07c41d5816a122405c8ff9089e46bc06380d90462055c04b8389071606641ae832b08d2171a04bc389071625242178415203e110404b81d5084e01cc1a98ffb065e140414287bc81b3063411840c79eb6113c0fc807122e902e606c8189089e3eec04882ab0312066484d81ed00be14fc05c80c681b306242278aea816b106406c8eb3016a049e03b836481b31064227819901b2136c20240d988de10641fa825d016a01dc265823f022102d606c91f70169036620c80d907ca3aca06cc0b50a7214ec39b86a9204902d606c80b508323acc11f812705f9036620c80b51d660c4c389853b0a723fe420c844f03321cb41c481ce816b11bc06c83e503c6429c1898feb038205c456d87b9016a1df206cc3e503c607940cc80d908de0c4c19c81c105063cac19c822d051a0ce446c847f11ea0d5c392422d820e1bb41168e2485070a0c3dc82330dda10c471243658002044219fc4690a2e1cb212ec0910d91023634581e0808f33240238ca1011a000412e8ce505c20b6c5df8ccf03ba0c3a12ec365177e011c046800119920b7412e8cce811b338c61d8cbf027e023219bc1af00bd011e0238bbf09520cdc6724047867e011c1b9433f867e0dce1be8cce867f332466f8373190e0bbc19c922706ca0e2c1c3830b05ae06fc19f437386ca33941b98c8686fb33241b282db19c90dce0e48ca086cb16b41b1c1d9049d0cde1708cc8807b0c54254803c866b0cd41f28d14866b404c1f28dfc803325244be84d51f86006483343338e9a2a32152c9070a39075615281d5087503ce079825a83e70ccc0f98e1886670ccc70683411bf90cce60a833d1bf10cc613a88f8863f0d8c16f431b84ce040a18bc1af00be0f22186c07703b50bde1f583fb06ee1382176c07702210b3620c810b16090b1620a91df087504de3a981368587113c29181fa857701cc0f141e983d237aa157c50320cd0ab638a852285133ccc33942818962135a056c1dd054a3e32055cc3f18c2319c0378c6480cb33d46a5828100ee36446c58d7f08fa313405680ab0baa167c02f8037081a06dc04f8b27002e36248938079025601943a88c9285032f5c14482808553105c21d428997ae0aa418a82891b22105c21d84271b1e0b746c542a9862a2c9c03982a905122f5a154c4411b210a2e035844085030a046c8828985c2362a140c315009e362c16e8d8f04bb076c3634255884e2e047ba42498072449211cc979203108c622791a48453017c8ae4217802e1912103c5ef21ed07c68ba827a8227137c1c3408b811604fa088c1dd00bd022e237808a81bb10ac5d6408ba396413c1eb813d0222022c2c1904f06a63fcc538408ba09e472c7b983d7027a044c82f846908b2058c0458313002e0c14188858301ba03840028207055e090410b81f1000e3fec67d420793ca278440b89d7112e081c028844305b63b62103cd2b1a4a0e3c693402f805e404484a408ba09e0f5c04581630279)) (q (ReplayFast.packedGroup 6 0x6f602083e5037a06dc0e08046838b103c01882b90c2e18849078b828383103c01882b90c2e18849078b4b0062103c15c86170c3e18842eb920f038a2bfa020c1bd03a612a455d80410d8e06bc0e0404183a612a455d8abd082a0f041df8441087606bc20d8aa900820b3c31385d70bce2a9a0e9c1bd15760f9455a8acd036e074c0e0c2ef154d06f602381b7037a2aec5b6834b067a2d9c56c81c116c5073e2eb8afd038b10440e2909483832d84034920f0c7616840138a9d0492017c09181af04be2bf20dec347158e2e14907863b0bae068c58341b7808e2bcc59d9113165d06161de83bb0116472c53540fd877a0eec1d94093868e0d345734047961a03f45518b7517162b3c90786210c2e0b845d284a905ba2df45d1860f0126011c5c98255173903f65ba80fd161a2e2c5d18acf241e188430b860f0126011c5c9900f173903f65be83c1077e2b3c5c5920f0c6617d45768b2080cf01440948f4301f90196033806900c902463b9834504020242058ca1b012220a445480b101aa2862058c311143622a4048882900a205f40db8a0f142e0e2c0c2857707a63f344b6866d140619548b380b1142906de50d81b7142e0c1c04888290aee3f8433a86131aa63b0c45441859436285c048882905c60b241028a03086e014c0c2857711520e2c13b8ea51f3e28520dbc1b7061628620dbc0911052286c06a88a8835b09c40a44091835a024400c820c835b02bc4da41ab871606ea0d3c279061a44ca0cec01703390696030832c833f05e4014405d9f62017201bc0370df9067601b82cc821700dc0854193806e064a039c03700e5066601b84c6832f00dc22540c1806e03020cac0370729064601b873e831b00dc25d417b806e1cb20aec03702b9058e01b86b682c300dc357415b806e1aa20acc0370ad1055e1a881a4827b3ebc194839a826b00dc17340478692011a099c89f08622272094c17d1ea1049e110822310420c544ff411982fe2cd207cc795005103de0ba916081e345c47ec832481db00dc1b581a681a706bc02f8c8e808f0d1c02340a18142119c050846301a6325c0038cb1197612a465e8c33027e32d420584b909ba42441c68f2b0c2e1884837900b1921034e18880a198fe03b464880d3014232c465d8c97062604fc65a90c3227600a40d7820105de0e9c2f440ed806e325c0698007014232c465d80170032113c86181af18fe049c1778339026632e402383d5083212ec238872d01da478a069ccb11976325c000846d08de328c63f81c5024e0bbc06983392001028607b8cb11976325c18c8c33027e32d4179806901e200a409480f905d60e8c1d3881b13ee028424d82ef18fd03e665a8069192e18ec2d085d7004e2edc08c81af0bce31fa078ccb519620bcc65d8c970002328c63f80690826071401785e705de17341d380f081ef32c464b809f003232446198cb500622c6c2cc85e3032a080c64440d3996231fc023813305dd02ce1138f6280fb0ea4286810d02f218442e086070c0204d41c983910166034a03bc1eb0526058414440598ba61a041404057870a22dc464403780ee00dc217811100fa01dc2178764806f01f403b842f0eca001402f805900ae00dc03e8aaf07ca056c121888f01f100de03e8ab900ee2abc5698af1036e00dc0c885d50c3a2d041e68b3880fb03dc155803d00fa000489d407d803201f413280f680fb01dc56981bd083e2ae4205855f054e15640ad81630ac60aac03e8aab15de2c94190803d02ae17342e780010bb2163411c847b013e14140ac81ad043a10e4353813d055d056603b80030f1101f603b8ad3037a10bc101815703ba01f45598af5061e06ac0208b4882af01dc155803d000226ec1558431137903de03b842f022201f603b842f055607840358737073d01de03e807715962e1c5ad831716162dc45cf802e80ef03dc03b82a705564074254839f00021d7207bc07705561baa03ec0f7054e0aac59f8b2300fa3d6a07cc0f9005101f65998ab9155e00c40348159024601f42cf85d515720c5c0ab415987ca2ca40ac81db08de2c4a0acc077054e0aac758901c81ef079455c831703fe05645948af101ee2abc2f385d50b3e425c59c415995a60a9c0ad81630556080c4d98159053a04f4014415985562d6c03b86ea81f303e456a41578bce2bc203bc0770e6d039600680e482ab12f47ba4127996232ec65b833b05dd046e497829f1241044e3e1871f06923a3207cc12b165103b623782c0811f0e0404740e782f612ba00cc315003103660768fde817301dc36d40b589522262057c315015d02c613c842b1f3d02be00c81fe80e309e4249401b8ada139c2a84013802611a403882870036009405740719ff2113c234819901f6160c29c8569000e006c1c0808b0032136c2dc81f91eb6067c0fa800520d6279c0388ffb0e75004e05880130136001c0128bde802702c40038025089e07e4009830520fa2f7a058c58308d2006c7fc844f033202c40fc8f5b0a361cd41eb82ac816302c404d80250b0611a40cc87028163044c00d40af8b0611a47fc844f03321cb419f84ef0a360dc41eb82c280e3132476540258b063fe405880af004a157438c40258b0602d200dc02502b2006c2c1807101623fe47cb80b588d21ada058cff91eb602be28d86a9203d01c600c804b800a073a012cf6d0037) (ReplayFast.packedGroup 6 0x77422c815b0b9600c2001c003003503ae00186228143000c2a84093800619f2015c48901d602840498c2d060600ac0ee40eb80f2118c0458318808b01147d2402b88c600aa067c81b0442257a049c093014301e400240938116093c070846f00be06aa03cc189002e04e2036c7c30226452a033c3890209019629080fa808f03fc06580f0806b09940038035008e019440d880f01d620642798ec922de204c410859d04f2430a032c03504f225e201ac26500ca00d403387d3062a088c44e406784ca019401a806710360c5411189f680cf203c0748811062a088c4e34065808e01941d68265101e03a44088315138e15ec0ba80d11e0619b42db8101009e01cc266834f13920b841034065800e206c18a906109a1011e3e98037800e4184282403590f6257c8bd89528063105c0b08404800700dc01a804700060ef41dd8031170a2b7c5c1812d069204d41da86630c3605945c484a9033a055a018c035008e000c1de83bf241e18dc31085910cc6185c0328031036e40dc1f082bf00ce12a40ce81571601019e0238035036e102c01b8ba1025e2ba2018c03107ae00dc0238003067201b4573833b15c201e457482e1152a0b6c0338adc80f30274001406d8672011c001834906862e44036809d174101b601883d7008e000c1708aa105b62dec033c36b20a20c040764065806e011c01a8b9915c60d24097403180ca00c41de83bb006e019c49f811b15ad01960238031077a0eec1e08a63061221640a281510a9e15141838a83019e0bbc01b8ad1077a0eec0338031127e00d4095812d16b100c601883c107760c1c23389d88083106429d845902ba1012018c04107820eec03383091256046c46389d9013e00dc01a80470062000c266854b0296151400c846f00ca299c03c886d0b3201b4310920f026901060238067006e00d4018854f028a05442a283bb0082046c3fa89450126033c56f8b85069200dc023803505de03f45684041806e00d45aa80a115ae01045ac411b806e00d4095813115cd019e09f80378006048c25e811b0efa000c09184bd02363ba401b806707820eec28c84190a7611bc22c801702f600fc4ec4123806e046c0019043072e154c2ae8196823700dc03380030a9e0efc1dd835506ae3cac82183970732294c2ad815f1f5e107449d8a8114960c2418382a110a61f3453f403780ce0f041de83bb14c600dc18483071506000c1de83bb10b23fcc1df8a7d06ae3aac51d88d709b22a1201bc0031fe600d408d8b83171a090401b411b80ce0e2a01bcb43241e17cc01b4067860a000c03383570196046c04783110279046e001806706ae0d541e083bd077e231452e8eab023609a451a411b87820ef42a7814506260c44423837914c9019e1888313060a032c1e083bd028a053c0a8811b118a2994423822700cd046e189830500060f0479586b1002a090c7d2816f09aa048c237811a82df011c01a8b55168a2be454d920f039605bc31d412389aa11bc397408f811e1554091413d878205140a78151077e0c141898a61108a089c03388c2826b0ef41dd8b8515be41d45bf40fd960e010457f4047962e00d407e8b7316c2483c31985f50952011c0158b5c8247154c09e40fd806a2d84907863b0bae484a049d20f1d4e402201ac035157500de25b80b7064d00d65628035154a000c20c809301fa14e429d8ac7002e0cec5609007097a3dd41b68abd006e056c09140fd8126000c01a8aa506ae04d45668ac706762b0425e8f7505b62af2049c09301fa00d45528003200e0dac55e8357026a048e16d8acc81fb024c01a8aa50006401c1b58abd06ae061412482dd1525024e0018035154a0ef456081bd0c2e191c8188241156100d600183c1077a024c19c8abb006a2afc562835115820c8c32485910c6a186c17483df0571024e0018093159a02760ce81348127024c55e82db1575024e0498a9305c22aea049cac5158e0efc1dd8abb0692059430b864706462b041b59051060a29a2036c3c1077610741948a58808f0f041df8aec808301a41e083bd0cbe04ba001c003008e048c55d920f0c76175c0d18afc80070704091804707820ef4207800300d206dc175833906820d1c31d85d701262e440208b7b1eea0dac1fa840305b2027400a404185b60b745d08aa10b5a2c1c0d785e680070704091806d0082011c5528003068e2b1a001cac707820ef41df83bb037a185c30d858b0c42191c33182eb05d248441d9800307c62b0429482cf01fa2af20e0c123008e2d9c2079215036e2b120ded037154d048e0368041008e2afc5b08adf170a0ef41dd83cd068e185c30d86470cc648441da8b7f024606f45bc82dd153e09240e241bd837a0d1c1e686170c8e48445bf8529170603f67ba836b07ea1bbc17c406d808e0ef41dd80fd00da2d841a681ce80db011c02080fd00da10240e081e100da102407e81c103a504be1de83bb241903f61de83bb15760d347578ac70c36198c1da812f156d01b60f481d515762afc566841509523abc56386170c361884331806d01fa2ab42948eb283ab07a41de83bb03aa2d840e7ceaf170a073c30d41e9869a07861a58b6c83ab074c20781b683a70ef41dd920f08922db20e7c12d05e107061a681b6837b0ef41dd83cd068e18620dbd20f0c624242020c04107ca06dc02381bd168e2d8490781cf0c75)))) (q (q (ReplayFast.packedGroup 6 0x4174788866d0b6e1a6408c80cf024a27f208cc0cf026a09e489d889d138e04640278073099a0c944fe4149a0ce274400d829f13fd051600d89fe826704cc0a28149133e20141518305096a262a0a4c08f100626643d684b50d090516478808f11e504ce4d1808f133504166f18105193d04ae133827b005d04560ce82c481cb00dc0994033867a00ca047c381011d02b67aa80ac8183122438140a996220d7a04ec0170cd1025e51488dd04c620ec2b6917680970014088804b06ae0272025c0391f4a001408884a9082a02e475880450096091c20a84a90086113c831901b03fa0304212828f02c60f641c583c70711012e0ff804a80cf28a446e883b04de025a025c04b00ce0924002803902223e9400680e5082a02e416283570372091c88b8f0706ea0e22025c0050096017a033c0e10716017c002801b03fe0c4416281dc805708bc12d402180ce00848aa802b0626269a010c12b00ce008405491e700563dcc4d340a980ce26ac2be888b02fe0acc03389ab0afa00ac4d38313060a202c79b898e80cf0454015c0a911f200ac4c2812b1d2e26ba015c0a9079604ac52489af11f2019c0108315101600ac15b4067825626bc05483cb149223e401082a3062a202c03389d2826335b427884ed05a904ae23789628153258c054880b00be085a054c131003626bc0548975025605144e940a9815226ac00d89af1da60f440a2c37707562652098c0a91356455410e897500be2382095d1e701eb1bfc7ae40a9803626bc0548377079626541d580f4822b0c444d340ff8756274a07ac9a701fe4172054c467019d019e067809f22aa121476e80210622008418a880b0056033c4d788f90546269c52490d31ebe099c4c2822f00ed00864d788f900420c4c4d582a300ce202a010c9ab11f226bc4d3888b14920a8c0bc80210a923a72010c9ab135e23e4151817f0042269c52489d3043a050c4ba8e971f8e261484389a0804326bc0108313101500864d582a30042019e25a8305131d008605481690862269c7f086750c2604c40be8051013e45540a48f250042099400d826701ea479c1178115230e1a5403340a982d210c44d38fe10cea184c33785a70cda16dc098817d00a2027c0b591551e4a02a4094812b029a3d9a098c8890862222a08ec7331111044e7b182a31f0209fa084c115045e1a52009c44f057a07da008d13b000e005c00886430425004600991df05f244ec03d819f0226004408480db0ef9044e89d800700f6044c12380bd0cb5044e00982b52276033c003807b019609e409990cd02621d146f080db0cb502ae003807b0cb602f413e4013831e44ec003875b2276033c009813503b5003e0c18f850239002e1f28009801200e4091400980f600e4007800b0012078c0e8915d0e8e075c2378bdf0ede05c4182842b04cd01ee03d80af029e02ac327814502263e542154145807201ec004800b001e053c0a580ab03ae193c80e81db028a13c424691f70859051621e8145044a0b7a0a2cfef08b5044e03d800b203902ae01c814f0012002c00787470296002405591f703c502ae22081450122099c0ab8f95022641f404d82d7063202ac0df83d502b207cc29c877082af110418d41518952078a0a7c3e500f5052e233807a828b076c1cf407b828a052c13280cf001e002c00480cb04f2075c014814f085e12a48668133026215e403d8e9f01ed053e067803903bd052e0a280cf0072090c0394145819e00e40ed412f8306089c097414393fa43348f990e6827b0c5409cd1f309a104d68f990cd23e605cc067827902661444098c131102104ce86e889c8263089c4e3412f8ae6488c29a412d802e18f47f5405980b21b5a093c4a90881048e25491f68237001400c8369009e42d400082650236048c093411b8236227a093c127025a226c34789c4825b213c1fc412793ee227436089c6824704cc08d84310921046e4fe89c9100226f2017cd13036237ec6318e091c22104c01781311bd9044e5f98dfb05c20a2c709410f87e60fac80d40a98afe02a2020c18d0a760584020409784c6237441d856d012d042e151879281db03b46568ca505c2042c5da40ed82162ed463e80ed1929042e02f81af195231f46188ca50826031c01740ed994a071c17782dd194e109c39084a90551033e4bc80cf08c6430a067c1132186070c08587fb12c625940c184d3021e017c3c3887b0a5a256c067896509a60f2c17d820701da254c2178193230d043e08590f310f5042e110810b0226049c09184e51032046c096810f000a461a096c3112185048e11087d302fe09cc86183cf019d046e02f827b003d044e08980290f0e430c08d882122de033e18880ce8237430c11083112245044e3c387c721863d8408987fb12c621ec0e18123019e0c2c08d895704b2256a091ccb31edd044e7b087870f8e042c093856d086e430c11087d302fe3a8c75288111032038408d80cf21b2081c2668112823716140a14113853e093411788128217088440f4105869a370a07fc0ff0952456207fc05f04ca01aa07ec8a30e1903ee02f8be681db25548a7404b89520c54046403380661b5c2ea85b10b9a191c1ee81e707523ab2018c885070d00ae11089308037006c237802b00f2005c02f8031009600ac0459070806314e429d810b0329006e0158079000a136c29c853b002e) (q (ReplayFast.packedGroup 6 0x4c41a410b802620ba084c013104d041e00987da81f3004c3f440f780262172078c01310b503ae009880681d3004c41c40e5802620aa06ec0130fa9036600988328193004c3f140bf80261f7a05dc0130fad02de00987e6815f004c3fb40ab80261f3a04fc01310c1026e0098830811b004c42f40898026216203fc0130fc101e605b89a30706267203ac8671ee61be2030c01300120182039c03d00d901ae0098fa4804f009c0008df0804f01ac13281cd1a4238942098c0318da42542ea859f1c6601a40138db480d70994088406780ea09c4198405980b212a4036405988ce00040a880cf01120004035830700be0c5477080010119013609f80c70051011e2088058806b00048fb4013800201fc009831320e202aa009c001049e02bc009804d0376033c189838b06a60c4c1c583390712004c18a830901ba099c04d401380fe11bc03c8313129200d418a801306261e9409c8066806b02ec18983f9006a0e2433686990bf616dc18a801300f2252486c806701ca47cc10e82af137a464c02389b0806b01e4014831500260c4c4a4807f009a027c05d802f00ce01cc01a91f309be095a05dc1a71ff501fe0578315002602ec03f8079019e0c4c3c5830913b211d44af84350a563c7c43940bb80fe033c05d8965035a228205dc07f019e01e4085802880ff0c4c05d813d00fe01e401486670cea184c18a80e519c2050a05dc1a7062602ec4ef89d4817701e401483150026069c1898f630c1a184434c86710cce271412989f8816f0e348ca8383074623ea055c04d03b6013405781ba814b10c421a8020813711040a98966812f13dc27d84fd01d502167ca8ee080ff0c548f98532808f05fc074804680ef01340da406d80020442033d0e3075e1e42032c6ab0a69013600082ec807f366c03f8c4e807b00240934019809a1cc405f806c800b04440ed4001807a001401f80010032046c039401987ca00fc033800108320f9403b8019007e06bc1ff91df05f211c413c823f0c9640ac2c380f90672064408384f500ca12e203bc00100360f94096807308320bdc2384067a0e2090c0c0403f86260012000c005062a000418a803e80c7017c5ef403f8882006413290b501a60124067887b14de2542006c03f010d00260ce84a9204a477c057877106ee0ce42118077082e10bc8fb804f001a018c1ad8009017200dc83b80970f31018e0ce84a9002e40948ef841700ee47dc0578771001a3ac419c8423085e0d54122822b00c63ffc8e780670f31018e0318493203900360ce9025082e01dc3b8835706a212a48ef824503fe47dc0578427084a108c1fa8eb1001a02141ea815b03323cac3dd80ad047502161c49219010d01de2548001022901d64f688668093004c024809b010a264c03a89a507561dec86940758092029447b8077130602ac3bd809b00ea2024444817d010a264c767860b0d2206cc01040ab813602144c983a50d62267a024c0a511ee026c042899300ea0a7c4c18049021204841cf899f074a3dcc4d2905d04ca193a03bc0a51ee623da024c88912f603a488d809b053e260c2b980a511ee021403a88091f5242342d9839f043617e432880771eba07ac78b80b70a4a059c024855b06fe2662052c09b111202144c988150041026e4d6888900ea02144c9801b11ee1dec010857901a2026c05289ac813704747364085815602144d6809b134a1dec8b740ab86ee23da04dc0751012026c44480210412029623780ce813701d404d89ad06ee23dc1d4813306ee23dc44484810041028e89684868137028c1bb88f7014a033c237809a814b01d41cf80a380ea017c08e8be4813726b4151857300ea20240bb80a3133e170c03a8809060a263404d89990702017c1e1409b86c2026a051c0751012023c1828999131a029404dc09b0596372c051805f182d0296182898d011e266403a8809014a2222042c46f12c101d6057896080c73e340f78f8a80bb03241264037a0c20172011c4252049004e44e802313ee27f400986ca8047004c4fe82090431004e4fe8013019e09e444e827502fe15e489990c7085e27ac3a081da802700dc4fb8063011600a40118265138e27f403a851b113a03a404289e50f1a16cc2dd85f90d3a45c4078822b0156004c14a408589be0dd203ac03713ee018c0459067138e033c4fe86a71139018e01b89f700c6062c067889d13fa271c3538edb0291018e4e380cf113a27f403a86a6804722740428029138e005c13480d913ca034407680f70352279c00a807b205a066c2da89ff004616fc05d80631dce27cc833829a81b300dc4fb826901b227ac1c0802e81b300dc4fb89fd062609a440e913b04b23e544ed4085810a00dc8be4085806e27dc89d881d138e2274134817f003627fc2b9818b000e27f404289e501c204ec4e88149056218242ff818f0942079409b8f2f08a60e744f94085913a09a40bf801b13fe15cc2698051052100de4fe90ab0796036408c89e5010a00a41d189f3006e47cc0928a5520ce43f201bc0d9010a00a41d189f3227600dc86881f50291021600d89ff074227cc08b80851fd644ea042c01b13fe0f2c09a91f3103a049486389c7010a2272092c09b147104661d683ab028a00a206cc3cb20ba3c44869866d029216dc34c811901b2193c4e340d9824a227205bcf930d3e02dc06c41258796) (ReplayFast.packedGroup 6 0x78c02c803f00da00fc6ef8d090002074402a8dc305de2f7c19d81551bad01566f1806f1b8500fe000804b024500ee36591d711260994133827300ce0a8c14e8a6d02622202018c05300aa004a014c02719d6016200bc017012100360068696802f005c06180cd102a02b200ec13f04ca038413389e3024e017c0758161044e442200dc3051425004e00980f90012000a009c0b7012e15f400d8179003a01fc05582a3024a00c40098f6304d644bc04c80bb04ca3e548638f8b020e02fc0f5847500520472018c01b01560a8c00e807f0a1a02dc0bc803109a617743df808b017d00c600e807f003602ac1d183a90192002407c401d824a025c01880f9003a037400d80ab05463cd2018c01b0156002407380c9012e007406e8477016e02647d5401d803a11bc07c401d812e00c40648305020e11d42b780b7003a02fc01f802989ca143c05080930c82195c6b9401d816e00c4064801b0156023c09e83b109a6421c0bc86a1003a00a401d80ba807f421c08e4031803602ac8438e970239006e00d80f900020ddc09e803100061ac401f807f074a020c6f7403f807e047401880bf016e134c03286b100fd01961d280650d1100fe01f812481170994041d0c702a100fe07a8f73013200c407f80c88063000c14f8f73023900a62539034801b0c74328865906cd0026237845908d20034045800100523fec0638009007d0036008800d0b06037c01891308023033c008405d886e0162006c4df001a036c02e835c801b020c2c1816d0a7a0004234851b0a2a02a407180c1127211a422c8001001a05aa041c3050b0614f4000851b0a2a10ac49c400f9ee6099c7fd80e901fa11dc0a88083043e0994237800f0416079407b400f82f211dc041821f0bda17ac2d486830252029c51f804f10ee003a07bc1ff1ff5035e0c5800b01ae196c2ab814080b30294024c0590091003602c800c819b0164066401180b20042078c059172d03b602c816e81d701643bd409180b20242074c0590dbd02e602c80b8818701640af40af80b20572056c05902b5027e02c8152813701640a7409980b2053204bc0590275023602c88b081130164508408780b22872042c0591455020602c809e80fb016404d407980b2282a03bc059144901a602c891680c70164503404d80b228b2020c0591441005e00b805904460884057401780b2005a019c00300c6010401980731c020c4402685ad1b3a01a403b40339a22010403180730186380418883051dc237d42178dfd0b5a36740d78d59005e0e0417286290c5e19442de803304022c52019c14d0292053c08080331fb501de237817a80d334440618d59035e08040428b151be901366ce80090099018e6ce806300b237fc21881dd02bd018e02c8dff1a2207240ee804880832fb45e2901300822fd41a3833b17f200bc5f8802502aa040a020cbc517da03b458f8bf480770994863400d88de003201ac05905890096000812280270a8c03e4011888205ca006c0250005002602c8010800700240018059058a00040ee800300020944001800100be033c372826722b9002600680590002004c3788a3d0012050c043809900ee016401a801380020774006c0590882034c02c84410006050c0248021019e0bcc0008059014a018c6d38dc31bbe374c62e82ff00d201046f183cd0c2e18841638445088e025a001c46f001a000c03c80590882034c010804900260e2c43f80e100b605a2006c46f0002093c12284bf0832000c03c80590882017c3e583b70672020479e8235007604fc006809d02590206001805900f211040698049027e1ee40ab40798002015e0ed81dd00960024127401380060004372400d81a6077403c811e8007000400981dd02e210bc0068059000200bc00188b90dbe3bac85880fd08ea3e5402b4013825600360008013001a04447354013801a000421581dd00be44247ca812c801b000420a86f1021e28f430281670025000e20a842f00060164000800d016e027c22080230d1a054423b80ad01b1004e02c8086801b000c13a8059027611040048a3d004600040a8916b03b622147c68ff708ee01ac1af824b0161000e0018001005e03dc13a80c88007000c02c80130295000e02c80f101ee10c42ba8001028611b4237808d01d62e5c01186f11f2a0034085808102ce11dc130849901d21a0c34380030bd61434287820b011204840f28fc881d70164237846d01d606bc07880f7086200040ed8d090096370c1778339020a40048ed40eb80b21104000821101d5055e0528026825b01640ab40178092089c096401380261d5a006c013002e00320bdc0130841012e009804a8023004c0084041802e0102043c013010d0116009804482f3004c83b4175802e075a066c0130199030600b80c082e7004c0d241718026061a0b7c013091d039e00980e682d7005c14b40df802e037a0b4c013136d0596009872282c7004c3ff416180261f420afc01322a90576009913a82b7004c17a4159802e190a0abc013073d054e0098d5282a3004c41e414f802621520a6c01311b9052e00986ac8293004c514414580263ac20a1c013063104f600987dc8277004c3f241398026209209bc0130ff504d600988028267004c3fe412d80261faa092c0130fa504860098840823b004c3ec411b802620b208cc0130fdd045e0098822822b))) (q (q (ReplayFast.packedGroup 5 0x84008801700ba049c0b280268027004c010827502fe012409683af21c5005e010801301aa0122008c46f0021004e00b888700260124056887b0042016c00e803a802f01240098017096a0c144414017801222341518074801b003400d8017115d003600d8029001a00dc00d80130082002402888b48053006c459400d80360104006805b0025003607e80b10052134c00d8041002610c401f886b0d6222b41d2806d115613940068530807f15f405982a309a6183430586990d2213fc2a3843e8053002445a801b8082006c0338009022a0354517401b802e010403280410afa0134113801b005202cc15183a9021a184409788790c0e03541d4850d021a0e4406582a3007e011c4f740298052010402680d506ee246200dc041009a012c02680410166089c0bf857d01aa3cdc00d402980820134113817f0162018c0588041009a00a4025c0d512321ac4511402980820134113857d00d22464014908d141100a64de8041044e00fc014827900da287c037804b00a901be051865280db00fc01482790082089c8c98eb500aa08ac14f83db090d01a602080d5009b05fc06c8275009a02c440a84d302321ac408d850d074a1efc14f8f730271013606c8275008201a4489860b0d220ddc08c806d09020132036c37702320a8c020857d07523e9a034c0d906ee0464151806901b209d401f80290d4e00bc13c811680d30e04240809a80cf010400b806580ca03540854065802e289a031c0b301a2044c30681470b6e1502028c2a3096a01b2026c0e5011e046a020c041009a0024033404180a201a41bb806700a201a4046807d030602c4042827509a63dcc02a850f053e1efc1d286b100810146046805100c609a4897860d0b6e01f40d0808480a301bc00b80770546023402880b1102a0212028c08d00fa0144042827501de0194017406f807e09e4014406d860a229a033c01700ed01961c0808680ab229409c807901aa2832025c22f140a01c40798174807f06bc014803f009610d400b810b025a004c0bf8271060a0fdc084404b807e00a421a8053025a049c07d403f802e01dc004804d0ae600a403e8053025a023413883050a6e022201bc37710d500a601b88eb005225c40048977026601247b9830512d225ac14f84b4806f04cc0bb8049005225c400489770ade04b47b183051e6e25aa014c12d00421b2c43e40178796000a007c00f1271001e01f8055002e02bc00380cf00f600dc0ef4017809600040ed800300aa049c02f8bd500aa030c096805d019602b4315805f024e002403281350702005c0ac8f5d02c600a2032c221044e012202ac03f0002044401f800103a2) (ReplayFast.packedGroup 3 0x1c00b4029804e00f4013802506c6009e00081dc802b017c00a400d813a0032010c201015d007e100809e803b3e2c006401b812a0032001c0031a11005e0018d04802b000c5e1401380062f2a008c0310021003e093801280070004001800f0006076a007c01f0021002602e80c28007005c003800f00d6010c07680c5001e0cdc0088003001200d40ee400f802e051400180150002003a00ac0071ee6035c80e400f802e01ac0888337000601cc07880430072013c00a833905de00cc20a90630172003a00bc00102220cdc00881d900c2093a009c0d30023004401080170026049c02e801b026e03d40b180268037)) (q (ReplayFast.packedGroup 2 0x43c003400980ae005a003c003004203b400e8167003600ac0fd40038006001c093800b0019000e0038009000e049c001800700b20174052808100a60052006c0110025002e02f8007804e00f40138025004e03c40188029000e002c36c8045048e02f40118415016a09840068019005a0d6400f40318052) (ReplayFast.packedGroup 0 0x3c000800500ae002401780031ff6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23936 : (runProg 6 (evenMask 217) (s23936,get4 s23936 0) p23936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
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
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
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
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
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
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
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
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h32 h36 h44 h76 h82 h83 h88 h90 h94 h96 h100 h102 h104 h110 h118 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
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
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u101 := (R u118 (R u104 (R u102 Z1953 102) 104) 118)
  have u98 := (R u118 (R u104 (R u102 Z1962 102) 104) 118)
  have u70 := (R u118 (R u104 (R u102 Z1966 102) 104) 118)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s23936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4777,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1129,(R (R Z5417 u22 22) u124 124),Z1129,Z1129⟩,⟨(R u113 Z2537 113),(R (R Z6835 u94 94) u110 110),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3591,(R Z7651 u98 98),Z3591,Z3591⟩⟩,⟨⟨Z300,(R Z4925 u76 76),Z300,Z300⟩,⟨Z1457,Z5859,Z1457,Z1457⟩,⟨(R u127 Z2837 127),(R (R Z7043 u82 82) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3823,(R Z7834 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R Z589 u44 44),(R Z5080 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u104 Z2010 104),(R Z6211 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3094 u44 44),(R (R (R Z7207 u82 82) u88 88) u101 101),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4112 u76 76)⟩,⟨⟨(R u15 Z765 15),Z5251,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2269,(R (R Z6610 u44 44) u101 101),Z2269,Z2269⟩,⟨(R u127 Z3292 127),(R (R Z7406 u44 44) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4484⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4798 u22 22),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1199 32),Z5500,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u49 Z2610 49),Z6873,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3642,(R (R (R Z7692 u44 44) u94 94) u98 98),Z3642,Z3642⟩⟩,⟨⟨Z356,(R (R Z4951 u22 22) u76 76),Z356,Z356⟩,⟨Z1510,(R Z6015 u110 110),Z1510,Z1510⟩,⟨(R (R Z2885 u40 40) u54 54),(R Z7094 u88 88),(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩,Z3866⟩,⟨⟨(R u79 Z660 79),Z5130,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2104,(R Z6291 u83 83),Z2104,Z2104⟩,⟨(R u127 Z3164 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4190 u22 22)⟩,⟨⟨(R Z887 u22 22),(R Z5305 u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2351,(R Z6691 u110 110),Z2351,Z2351⟩,⟨Z3380,(R Z7506 u88 88),Z3380,Z3380⟩,Z4652⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4845,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1324 90),(R Z5650 u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R (R Z6906 u70 70) u82 82) u94 94),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3684,(R (R Z7736 u44 44) u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z446 65),(R Z5001 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6079 u70 70),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2952 113),(R Z7131 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3974 u76 76)⟩,⟨⟨(R (R (R Z723 u70 70) u94 94) u110 110),Z5184,(R (R (R Z723 u70 70) u94 94) u110 110),(R (R (R Z723 u70 70) u94 94) u110 110)⟩,⟨Z2144,(R Z6398 u88 88),Z2144,Z2144⟩,⟨(R u63 Z3233 63),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4292 u22 22)⟩,⟨⟨Z979,(R Z5345 u22 22),Z979,Z979⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6748 u82 82) u83 83),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,(R (R (R Z7527 u88 88) u98 98) u110 110),Z3456,Z3456⟩,Z4712⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z4901 u124 124),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1392 u83 83),Z5825,(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R (R Z6972 u70 70) u98 98),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩,⟨Z3745,(R Z7773 u101 101),Z3745,Z3745⟩⟩,⟨⟨(R u90 Z504 90),(R Z5053 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u36 Z1834 36),Z6147,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z3012 u124 124),(R Z7167 u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩,Z4040⟩,⟨⟨(R u79 Z748 79),(R Z5205 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2189,(R (R Z6539 u98 98) u101 101),Z2189,Z2189⟩,⟨(R u127 Z3257 127),(R (R Z7344 u83 83) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4360⟩,⟨⟨(R (R Z1021 u83 83) u88 88),(R Z5398 u22 22),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u49 Z2511 49),(R Z6800 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3506,(R (R Z7563 u88 88) u110 110),Z3506,Z3506⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4781,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1142,(R Z5441 u124 124),Z1142,Z1142⟩,⟨(R u49 Z2543 49),(R (R Z6843 u44 44) u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3614,(R (R Z7662 u44 44) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z318 15),(R Z4934 u76 76),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1470 u31 31),(R Z5868 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u127 Z2847 127),(R (R Z7057 u83 83) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3830,Z7841,Z3830,Z3830⟩⟩,⟨⟨(R u15 Z619 15),(R Z5084 u22 22),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z6220 u82 82) u110 110),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3124,(R (R Z7212 u82 82) u88 88),Z3124,Z3124⟩,(R Z4126 u22 22)⟩,⟨⟨(R u79 Z786 79),Z5286,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6619 u101 101),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3317,(R (R Z7436 u94 94) u101 101),Z3317,Z3317⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1205 u22 22),Z5505,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u113 Z2632 113),(R Z6878 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3652,(R (R Z7700 u44 44) u94 94),Z3652,Z3652⟩⟩,⟨⟨(R Z379 u40 40),(R Z4959 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6039 u70 70) u83 83),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u104 Z2897 104) 118),(R Z7110 u101 101),(R u118 (R u104 Z2897 104) 118),(R u118 (R u104 Z2897 104) 118)⟩,Z3875⟩,⟨⟨Z686,(R Z5136 u124 124),Z686,Z686⟩,⟨Z2110,(R (R Z6358 u88 88) u94 94),Z2110,Z2110⟩,⟨Z3177,(R (R (R Z7252 u44 44) u82 82) u98 98),Z3177,Z3177⟩,Z4230⟩,⟨⟨Z935,Z5309,Z935,Z935⟩,⟨Z2358,(R (R Z6714 u70 70) u82 82),Z2358,Z2358⟩,⟨Z3397,(R (R (R Z7512 u88 88) u94 94) u98 98),Z3397,Z3397⟩,(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4880,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z5692,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R u49 Z2719 49),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3701,(R (R (R Z7744 u98 98) u101 101) u110 110),Z3701,Z3701⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5034 u76 76) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1765,(R (R Z6088 u70 70) u110 110),Z1765,Z1765⟩,⟨(R u113 Z2958 113),(R Z7136 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z3988 u22 22)⟩,⟨⟨(R u15 Z732 15),Z5189,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2154,Z6458,Z2154,Z2154⟩,⟨(R u63 Z3238 63),(R Z7291 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4299 u22 22)⟩,⟨⟨Z983,(R (R Z5350 u22 22) u124 124),Z983,Z983⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6759 u44 44) u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,(R (R Z7534 u44 44) u88 88),Z3465,Z3465⟩,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4905 u22 22) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1400 32),Z5839,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩,⟨Z3758,(R (R Z7787 u44 44) u110 110),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z518 15),(R Z5057 u22 22),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1892 u38 38),Z6159,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3037 63),(R (R Z7176 u82 82) u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z752 79),Z5210,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2214 u44 44),(R (R Z6552 u44 44) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3263 127),(R (R Z7356 u83 83) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩,Z4438⟩,⟨⟨(R Z1048 u22 22),(R Z5404 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u113 Z2525 113),(R Z6805 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3524,(R (R Z7592 u44 44) u98 98),Z3524,Z3524⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4786 u22 22),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1179 u88 88),Z5485,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2550 49),(R Z6848 u101 101),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3618,(R (R Z7678 u44 44) u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4939 u22 22) u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1493,(R Z5872 u124 124),Z1493,Z1493⟩,⟨Z2855,(R Z7071 u94 94),Z2855,Z2855⟩,⟨Z3847,(R Z7850 u110 110),Z3847,Z3847⟩⟩,⟨⟨(R u79 Z645 79),Z5094,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z6246 u83 83),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3138 63),(R (R Z7228 u82 82) u98 98),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4158⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5294,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2318,(R Z6659 u110 110),Z2318,Z2318⟩,⟨Z3324,(R Z7465 u101 101),Z3324,Z3324⟩,Z4624⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4810,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1264 90),Z5597,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u36 Z2664 36),(R Z6889 u70 70),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3661,(R (R (R Z7707 u44 44) u94 94) u101 101),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z414 1),(R Z4963 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z6051 u70 70),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2920 49),(R (R Z7118 u94 94) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3881⟩,⟨⟨Z691,Z5173,Z691,Z691⟩,⟨Z2131,(R Z6366 u88 88),Z2131,Z2131⟩,⟨(R Z3198 u54 54),(R (R Z7260 u44 44) u82 82),(R Z3198 u54 54),(R Z3198 u54 54)⟩,(R Z4256 u22 22)⟩,⟨⟨Z971,(R Z5314 u22 22),Z971,Z971⟩,⟨Z2367,(R (R Z6727 u70 70) u110 110),Z2367,Z2367⟩,⟨Z3418,(R (R (R Z7517 u44 44) u88 88) u94 94),Z3418,Z3418⟩,Z4682⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4888,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1341,Z5704,Z1341,Z1341⟩,⟨(R u113 Z2739 113),(R (R (R Z6948 u70 70) u88 88) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,(R Z7758 u98 98),Z3716,Z3716⟩⟩,⟨⟨Z472,(R Z5039 u76 76),Z472,Z472⟩,⟨Z1808,(R Z6103 u82 82),Z1808,Z1808⟩,⟨Z2976,(R (R Z7147 u44 44) u101 101),Z2976,Z2976⟩,Z4018⟩,⟨⟨(R u15 Z739 15),(R Z5193 u22 22),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2165,(R (R Z6494 u94 94) u98 98),Z2165,Z2165⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R (R Z7315 u44 44) u83 83) u88 88),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩,(R Z4303 u22 22)⟩,⟨⟨Z987,(R Z5360 u22 22),Z987,Z987⟩,⟨(R Z2478 u40 40),(R (R Z6768 u83 83) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3491,(R (R (R Z7541 u44 44) u88 88) u101 101),Z3491,Z3491⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4916 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1411 32),Z5846,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u118 Z2801 118),(R (R (R Z6996 u44 44) u70 70) u98 98),(R u118 Z2801 118),(R u118 Z2801 118)⟩,⟨Z3762,(R Z7793 u110 110),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z551 79),Z5067,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,(R (R Z6178 u82 82) u88 88),Z1897,Z1897⟩,⟨(R u127 Z3062 127),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u79 Z757 79),Z5218,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2224,(R Z6558 u98 98),Z2224,Z2224⟩,⟨(R u63 Z3267 63),(R Z7369 u83 83),(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4450⟩,⟨⟨Z1057,(R Z5408 u22 22),Z1057,Z1057⟩,⟨(R u113 Z2529 113),Z6823,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3553,(R Z7640 u94 94),Z3553,Z3553⟩,Z4756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4793 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1189,Z5491,Z1189,Z1189⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z6858 u44 44) u101 101),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3635,(R Z7684 u110 110),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4946 u22 22) u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1497 u94 94),(R Z5974 u88 88),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2881 u54 54),(R (R Z7085 u88 88) u98 98),(R Z2881 u54 54),(R Z2881 u54 54)⟩,Z3860⟩,⟨⟨(R u79 Z656 79),(R Z5100 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R (R Z6276 u44 44) u83 83),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3153 127),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4172⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5300,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2343 u101 101) u110 110),(R (R Z6675 u44 44) u110 110),(R (R Z2343 u101 101) u110 110),(R (R Z2343 u101 101) u110 110)⟩,⟨Z3372,(R Z7498 u88 88),Z3372,Z3372⟩,Z4636⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4834,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1274,Z5635,Z1274,Z1274⟩,⟨Z2669,(R Z6898 u70 70),Z2669,Z2669⟩,⟨Z3668,(R (R (R Z7723 u44 44) u94 94) u110 110),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z434 65),(R Z4987 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6062 u70 70) u98 98),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2940 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3886⟩,⟨⟨(R (R Z719 u70 70) u110 110),Z5177,(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨Z2136,(R (R Z6386 u88 88) u110 110),Z2136,Z2136⟩,⟨(R u118 Z3208 118),(R (R (R Z7267 u44 44) u82 82) u101 101),(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R Z4282 u22 22)⟩,⟨⟨Z975,(R Z5323 u22 22),Z975,Z975⟩,⟨(R Z2374 u38 38),(R Z6738 u98 98),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3436,(R (R Z7522 u88 88) u98 98),Z3436,Z3436⟩,Z4696⟩⟩,⟨⟨⟨Z179,Z4894,Z179,Z179⟩,⟨(R Z1366 u31 31),Z5819,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R (R (R Z6954 u44 44) u70 70) u88 88),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩,⟨Z3733,(R (R Z7763 u98 98) u110 110),Z3733,Z3733⟩⟩,⟨⟨Z492,(R (R Z5049 u76 76) u124 124),Z492,Z492⟩,⟨(R Z1815 u100 100),(R Z6131 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2990 u26 26),Z7162,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4028⟩,⟨⟨(R u79 Z744 79),(R Z5201 u22 22),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z6519 u94 94) u110 110),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨(R u127 Z3252 127),(R (R Z7333 u83 83) u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4310 u22 22)⟩,⟨⟨Z1016,(R Z5393 u22 22),Z1016,Z1016⟩,⟨Z2499,(R Z6794 u88 88),Z2499,Z2499⟩,⟨Z3498,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3498,Z3498⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z4920 u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u90 Z1422 90),Z5851,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 Z2821 63),(R (R (R Z7027 u44 44) u70 70) u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3767,(R (R Z7812 u101 101) u110 110),Z3767,Z3767⟩⟩,⟨⟨(R Z562 u76 76),(R Z5071 u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1996,(R (R Z6191 u82 82) u94 94),Z1996,Z1996⟩,⟨Z3082,(R (R Z7202 u82 82) u88 88),Z3082,Z3082⟩,(R Z4100 u76 76)⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5243,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2237,(R Z6571 u101 101),Z2237,Z2237⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7396 u83 83),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩,Z4460⟩,⟨⟨Z1072,(R (R Z5413 u22 22) u124 124),Z1072,Z1072⟩,⟨(R u113 Z2533 113),Z6828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z7646 u98 98),Z3572,Z3572⟩,(R Z4766 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1130,Z5436,Z1130,Z1130⟩,⟨(R u113 Z2538 113),(R Z6836 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3596,(R Z7655 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z308 15),(R Z4929 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,Z5863,Z1464,Z1464⟩,⟨(R u127 Z2840 127),(R Z7047 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3826,(R Z7836 u44 44),Z3826,Z3826⟩⟩,⟨⟨(R Z590 u44 44),(R Z5081 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z2029 u101 101),(R (R Z6214 u44 44) u82 82),(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R Z3095 u44 44),(R (R Z7209 u82 82) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5255,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6611 u44 44) u101 101),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3293 127),(R Z7408 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4488⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4800,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u32 Z1200 32),(R Z5501 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u113 Z2621 113),(R (R Z6874 u44 44) u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3644,(R (R (R Z7693 u94 94) u98 98) u110 110),Z3644,Z3644⟩⟩,⟨⟨Z365,(R Z4953 u76 76),Z365,Z365⟩,⟨(R u32 Z1516 32),Z6027,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u118 Z2886 118),(R Z7107 u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3868⟩,⟨⟨Z671,Z5131,Z671,Z671⟩,⟨Z2105,(R Z6294 u88 88),Z2105,Z2105⟩,⟨(R u127 Z3165 127),(R (R Z7248 u82 82) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4202⟩,⟨⟨(R Z888 u26 26),Z5306,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2352,(R Z6699 u110 110),Z2352,Z2352⟩,⟨Z3392,(R (R Z7507 u44 44) u88 88),Z3392,Z3392⟩,Z4656⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4846,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1330 90),Z5651,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z6907 u70 70) u82 82) u98 98),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3686,(R (R Z7737 u98 98) u110 110),Z3686,Z3686⟩⟩,⟨⟨(R u65 Z447 65),(R Z5030 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6082 u44 44) u70 70),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2953 113),(R (R Z7132 u44 44) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u15 Z727 15),(R Z5185 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2145,(R Z6431 u44 44),Z2145,Z2145⟩,⟨(R u63 Z3234 63),(R (R Z7284 u44 44) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4294 u22 22)⟩,⟨⟨Z980,(R Z5346 u22 22),Z980,Z980⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6750 u82 82) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,(R (R Z7528 u88 88) u98 98),Z3458,Z3458⟩,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4902,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1393 u83 83),Z5828,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R (R Z6977 u44 44) u70 70),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩,⟨Z3746,(R Z7782 u44 44),Z3746,Z3746⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z5054 u76 76) u124 124),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z6151 u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z3018,(R Z7169 u110 110),Z3018,Z3018⟩,(R Z4042 u124 124)⟩,⟨⟨(R u79 Z749 79),(R (R Z5206 u22 22) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2203,(R Z6547 u98 98),Z2203,Z2203⟩,⟨(R u127 Z3259 127),(R (R Z7350 u83 83) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R Z4362 u124 124)⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5399 u22 22),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u49 Z2514 49),(R (R Z6801 u44 44) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R Z7565 u88 88),Z3517,Z3517⟩,(R Z4747 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4782 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1153 u31 31),Z5451,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u49 Z2544 49),(R (R Z6844 u98 98) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3615,(R Z7673 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4935 u76 76) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1471 u31 31),(R Z5869 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 Z2849 127),(R (R Z7058 u83 83) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3831,(R (R Z7843 u44 44) u110 110),Z3831,Z3831⟩⟩,⟨⟨(R u15 Z621 15),(R Z5085 u22 22),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2064 104),(R Z6222 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3126 63),(R (R Z7214 u82 82) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4138⟩,⟨⟨(R u79 Z788 79),Z5287,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z6627 u101 101),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3318,(R (R Z7445 u98 98) u101 101),Z3318,Z3318⟩,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4807,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,(R Z5506 u124 124),Z1235,Z1235⟩,⟨(R u113 Z2634 113),(R Z6880 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3654,(R (R Z7701 u94 94) u110 110),Z3654,Z3654⟩⟩,⟨⟨(R u104 Z386 104),(R Z4960 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6042 u70 70),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u104 Z2899 104) 118),(R Z7114 u110 110),(R u118 (R u104 Z2899 104) 118),(R u118 (R u104 Z2899 104) 118)⟩,Z3878⟩,⟨⟨Z688,Z5168,Z688,Z688⟩,⟨Z2112,(R (R Z6359 u88 88) u94 94),Z2112,Z2112⟩,⟨Z3183,(R (R (R Z7253 u82 82) u98 98) u110 110),Z3183,Z3183⟩,Z4242⟩,⟨⟨Z940,(R Z5310 u124 124),Z940,Z940⟩,⟨Z2360,(R (R Z6717 u70 70) u88 88),Z2360,Z2360⟩,⟨Z3399,(R (R Z7513 u88 88) u94 94),Z3399,Z3399⟩,Z4672⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4882,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5694,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R (R Z6922 u70 70) u83 83) u98 98),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3703,(R (R Z7754 u44 44) u98 98),Z3703,Z3703⟩⟩,⟨⟨Z459,(R Z5035 u76 76),Z459,Z459⟩,⟨(R u36 Z1770 36),(R Z6090 u70 70),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2961,Z7139,Z2961,Z2961⟩,Z3992⟩,⟨⟨(R u15 Z734 15),(R Z5190 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2155,(R Z6463 u101 101),Z2155,Z2155⟩,⟨(R u63 Z3239 63),(R (R Z7299 u83 83) u101 101),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4300 u22 22)⟩,⟨⟨Z984,(R Z5351 u22 22),Z984,Z984⟩,⟨Z2454,(R Z6761 u82 82),Z2454,Z2454⟩,⟨Z3467,(R (R Z7535 u88 88) u110 110),Z3467,Z3467⟩,Z4728⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4906 u76 76),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1401 32),Z5843,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u118 Z2797 118),(R (R (R Z6987 u44 44) u70 70) u94 94),(R u118 Z2797 118),(R u118 Z2797 118)⟩,⟨Z3759,(R Z7788 u44 44),Z3759,Z3759⟩⟩,⟨⟨(R u15 Z519 15),Z5058,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),Z6168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z3056 127),(R (R (R Z7177 u82 82) u83 83) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4058 u22 22) u76 76)⟩,⟨⟨(R u79 Z753 79),Z5214,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2217,(R (R Z6554 u98 98) u110 110),Z2217,Z2217⟩,⟨Z3264,(R (R (R Z7358 u83 83) u98 98) u110 110),Z3264,Z3264⟩,Z4440⟩,⟨⟨Z1051,(R Z5405 u22 22),Z1051,Z1051⟩,⟨(R u113 Z2526 113),(R Z6818 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R (R Z7633 u94 94) u98 98),Z3536,Z3536⟩,Z4751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4787 u22 22),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5486 u124 124),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u49 Z2551 49),Z6850,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3619,(R Z7679 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4940 u22 22) u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1494 u94 94),(R Z5955 u70 70),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2859,(R Z7074 u101 101),Z2859,Z2859⟩,Z3848⟩,⟨⟨(R u79 Z646 79),Z5095,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R (R Z6250 u83 83) u94 94),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3140 63),(R (R Z7233 u44 44) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4160⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5295,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2319,Z6671,Z2319,Z2319⟩,⟨Z3325,(R (R Z7490 u88 88) u94 94),Z3325,Z3325⟩,Z4628⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4811 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1265 90),Z5626,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2665,(R (R Z6890 u70 70) u94 94),Z2665,Z2665⟩,⟨Z3663,(R (R Z7709 u94 94) u101 101),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4964 u76 76) u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6054 u70 70),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2921 49),(R Z7119 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3883⟩,⟨⟨Z694,Z5174,Z694,Z694⟩,⟨Z2133,(R (R Z6370 u88 88) u101 101),Z2133,Z2133⟩,⟨(R Z3199 u54 54),(R (R Z7261 u82 82) u110 110),(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R Z4262 u22 22)⟩,⟨⟨Z972,(R Z5315 u22 22),Z972,Z972⟩,⟨(R Z2369 u38 38),(R Z6731 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3432,(R (R (R Z7518 u88 88) u94 94) u110 110),Z3432,Z3432⟩,Z4684⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4890,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1355,Z5706,Z1355,Z1355⟩,⟨(R u113 Z2744 113),(R (R (R Z6949 u70 70) u88 88) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3718,(R (R (R Z7759 u44 44) u98 98) u110 110),Z3718,Z3718⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z5040 u76 76) u124 124),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1812 u100 100),(R Z6106 u83 83),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2977,(R Z7158 u44 44),Z2977,Z2977⟩,Z4020⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5195 u22 22),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2166,(R (R Z6495 u94 94) u98 98),Z2166,Z2166⟩,⟨(R u127 Z3248 127),(R (R Z7317 u83 83) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4304 u22 22)⟩,⟨⟨Z988,(R (R Z5361 u22 22) u124 124),Z988,Z988⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6774 u44 44) u83 83),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3493,(R (R Z7543 u88 88) u101 101),Z3493,Z3493⟩,(R (R Z4735 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u101 101),(R Z4917 u76 76),(R (R Z244 u70 70) u101 101),(R (R Z244 u70 70) u101 101)⟩,⟨(R u32 Z1412 32),Z5847,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2806,(R (R (R Z6997 u70 70) u98 98) u110 110),Z2806,Z2806⟩,⟨Z3763,Z7795,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z555 79),Z5068,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1977,(R (R Z6179 u82 82) u88 88),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R (R Z7185 u82 82) u83 83),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4092 u76 76)⟩,⟨⟨Z758,Z5219,Z758,Z758⟩,⟨Z2229,(R Z6559 u98 98),Z2229,Z2229⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7387 u83 83),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩,Z4452⟩,⟨⟨Z1058,(R Z5409 u22 22),Z1058,Z1058⟩,⟨(R u113 Z2530 113),(R Z6824 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3555,(R Z7642 u94 94),Z3555,Z3555⟩,Z4761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4795 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1190 32),(R Z5492 u124 124),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2594,(R Z6860 u101 101),Z2594,Z2594⟩,⟨Z3637,(R (R Z7688 u94 94) u98 98),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4948 u22 22) u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,(R Z5987 u94 94),Z1499,Z1499⟩,⟨(R (R Z2882 u40 40) u54 54),(R (R Z7090 u44 44) u88 88),(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩,Z3861⟩,⟨⟨(R u79 Z657 79),Z5120,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2083,(R (R Z6278 u83 83) u110 110),Z2083,Z2083⟩,⟨(R u127 Z3154 127),(R (R Z7239 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4176⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5302,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2344 u110 110),(R (R Z6676 u44 44) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3375,(R (R Z7501 u88 88) u94 94),Z3375,Z3375⟩,Z4640⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z4835,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1287,Z5643,Z1287,Z1287⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6900 u70 70),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3670,(R (R Z7724 u44 44) u94 94),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z437 65),(R Z4988 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6063 u70 70) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2943 113),(R (R Z7124 u94 94) u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3946⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z5179,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2141,(R (R Z6387 u88 88) u110 110),Z2141,Z2141⟩,⟨(R u118 Z3214 118),(R (R Z7278 u44 44) u82 82),(R u118 Z3214 118),(R u118 Z3214 118)⟩,(R Z4284 u22 22)⟩,⟨⟨Z976,(R Z5324 u22 22),Z976,Z976⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6742,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3437,(R (R (R Z7523 u88 88) u98 98) u101 101),Z3437,Z3437⟩,Z4700⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4898,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1388 u83 83),Z5822,(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u118 Z2788 118),(R (R (R Z6955 u70 70) u88 88) u110 110),(R u118 Z2788 118),(R u118 Z2788 118)⟩,⟨Z3735,(R (R Z7765 u98 98) u110 110),Z3735,Z3735⟩⟩,⟨⟨(R u90 Z495 90),(R Z5050 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u36 Z1821 36),(R Z6132 u98 98),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u90 Z2998 90),(R (R Z7163 u44 44) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4032⟩,⟨⟨(R u79 Z745 79),(R Z5202 u22 22),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2184 u98 98) u110 110),(R Z6522 u94 94),(R (R Z2184 u98 98) u110 110),(R (R Z2184 u98 98) u110 110)⟩,⟨(R u127 Z3253 127),(R (R Z7338 u44 44) u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4312 u22 22)⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z5394 u22 22),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R Z2503 u110 110),(R (R Z6795 u88 88) u94 94),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3500,(R (R Z7558 u44 44) u88 88),Z3500,Z3500⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4921 u22 22) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5852 u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u63 Z2823 63),(R (R Z7028 u44 44) u70 70),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3771,(R (R Z7814 u101 101) u110 110),Z3771,Z3771⟩⟩,⟨⟨Z586,Z5072,Z586,Z586⟩,⟨(R Z2001 u40 40),(R (R Z6194 u82 82) u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3084,(R (R Z7203 u82 82) u88 88),Z3084,Z3084⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z762 15),Z5244,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2238,(R Z6587 u110 110),Z2238,Z2238⟩,⟨(R u63 Z3272 63),(R Z7399 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4464 u124 124)⟩,⟨⟨Z1074,(R Z5414 u22 22),Z1074,Z1074⟩,⟨(R u113 Z2534 113),(R (R Z6829 u94 94) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,(R (R Z7647 u44 44) u98 98),Z3575,Z3575⟩,(R Z4768 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4779,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,Z5439,Z1135,Z1135⟩,⟨(R u113 Z2540 113),(R Z6838 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3602,(R Z7656 u110 110),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z309 15),(R Z4930 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R Z5864 u124 124),Z1465,Z1465⟩,⟨(R u127 Z2841 127),(R (R Z7049 u82 82) u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3828,(R Z7837 u110 110),Z3828,Z3828⟩⟩,⟨⟨(R Z591 u44 44),(R Z5082 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z6216 u44 44) u82 82),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z3096 u44 44),(R (R (R Z7210 u44 44) u82 82) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨(R u15 Z767 15),(R Z5256 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6615 u101 101) u110 110),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u127 Z3298 127),(R Z7412 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩,Z4500⟩⟩,⟨⟨⟨Z35,Z4801,Z35,Z35⟩,⟨Z1201,Z5503,Z1201,Z1201⟩,⟨(R u113 Z2622 113),(R Z6875 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3649,(R (R Z7694 u94 94) u98 98),Z3649,Z3649⟩⟩,⟨⟨(R Z375 u40 40),(R Z4954 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6031 u70 70),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u118 (R u104 Z2888 104) 118),(R Z7108 u98 98),(R u118 (R u104 Z2888 104) 118),(R u118 (R u104 Z2888 104) 118)⟩,Z3873⟩,⟨⟨Z677,Z5134,Z677,Z677⟩,⟨Z2108,Z6302,Z2108,Z2108⟩,⟨(R u127 Z3166 127),(R (R (R Z7249 u82 82) u98 98) u101 101),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4206⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5307,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2354,Z6707,Z2354,Z2354⟩,⟨Z3394,(R (R Z7508 u88 88) u110 110),Z3394,Z3394⟩,Z4660⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5652 u124 124),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨(R u49 Z2712 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3688,(R Z7738 u98 98),Z3688,Z3688⟩⟩,⟨⟨(R u65 Z449 65),(R Z5031 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1727 36),(R (R Z6083 u44 44) u70 70),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2955 113),(R (R Z7133 u98 98) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3980⟩,⟨⟨(R u15 Z730 15),Z5187,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2146,(R Z6451 u94 94),Z2146,Z2146⟩,⟨(R u63 Z3235 63),(R (R Z7287 u82 82) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4297 u22 22)⟩,⟨⟨Z981,(R Z5348 u22 22),Z981,Z981⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,(R (R Z7530 u88 88) u98 98),Z3460,Z3460⟩,Z4720⟩⟩,⟨⟨⟨Z194,(R Z4903 u124 124),Z194,Z194⟩,⟨Z1394,Z5829,Z1394,Z1394⟩,⟨(R u118 Z2794 118),(R (R Z6978 u70 70) u110 110),(R u118 Z2794 118),(R u118 Z2794 118)⟩,⟨Z3747,(R Z7783 u110 110),Z3747,Z3747⟩⟩,⟨⟨(R Z507 u76 76),(R Z5055 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6152 u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z3024 63),Z7171,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4044 u124 124)⟩,⟨⟨(R u79 Z750 79),(R Z5207 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2204,(R Z6548 u98 98),Z2204,Z2204⟩,⟨(R u127 Z3260 127),(R (R Z7353 u83 83) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4364 u124 124)⟩,⟨⟨Z1023,(R Z5400 u22 22),Z1023,Z1023⟩,⟨(R u49 Z2518 49),(R (R Z6802 u88 88) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3519,(R Z7585 u94 94),Z3519,Z3519⟩,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1176 u83 83) u88 88),(R Z5452 u124 124),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨(R u49 Z2545 49),(R Z6845 u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3616,(R Z7674 u110 110),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z328 79),(R Z4936 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1490,Z5870,Z1490,Z1490⟩,⟨(R u127 Z2850 127),(R Z7062 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3832,(R (R Z7845 u44 44) u110 110),Z3832,Z3832⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5086 u22 22) u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2065 104),(R Z6231 u82 82),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u63 Z3127 63),(R Z7224 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4140⟩,⟨⟨(R u79 Z793 79),Z5289,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2295,(R Z6655 u44 44),Z2295,Z2295⟩,⟨Z3320,(R (R Z7448 u44 44) u98 98),Z3320,Z3320⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4808,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1260 u26 26),Z5507,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2645 u83 83),(R (R Z6884 u70 70) u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3656,(R Z7702 u94 94),Z3656,Z3656⟩⟩,⟨⟨(R u104 Z397 104),(R Z4961 u76 76),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u32 Z1617 32),(R Z6043 u70 70),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u104 Z2902 104),Z7115,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3879⟩,⟨⟨Z689,Z5169,Z689,Z689⟩,⟨Z2113,(R (R Z6362 u88 88) u98 98),Z2113,Z2113⟩,⟨Z3184,(R (R Z7254 u82 82) u98 98),Z3184,Z3184⟩,(R Z4246 u124 124)⟩,⟨⟨Z941,Z5311,Z941,Z941⟩,⟨Z2361,(R (R Z6721 u70 70) u98 98),Z2361,Z2361⟩,⟨Z3412,(R (R (R Z7514 u88 88) u94 94) u101 101),Z3412,Z3412⟩,Z4676⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4884,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5699,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6938 u70 70) u101 101),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3706,(R (R Z7755 u98 98) u110 110),Z3706,Z3706⟩⟩,⟨⟨Z460,(R Z5037 u76 76),Z460,Z460⟩,⟨(R u36 Z1771 36),(R Z6091 u70 70),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2965,(R Z7141 u110 110),Z2965,Z2965⟩,Z3998⟩,⟨⟨(R u15 Z735 15),Z5191,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2156,(R Z6474 u44 44),Z2156,Z2156⟩,⟨(R u63 Z3241 63),(R (R Z7308 u83 83) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4301 u22 22)⟩,⟨⟨Z985,(R Z5355 u22 22),Z985,Z985⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6765 u83 83) u88 88),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3488,(R Z7536 u88 88),Z3488,Z3488⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4909 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1403,Z5844,Z1403,Z1403⟩,⟨(R u118 (R u102 Z2798 102) 118),(R (R Z6989 u70 70) u94 94),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩,⟨Z3760,(R Z7790 u44 44),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z531 15),Z5061,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1894 u38 38),(R (R Z6170 u82 82) u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z3057 127),(R (R (R Z7178 u82 82) u83 83) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4060 u22 22) u76 76)⟩,⟨⟨(R u79 Z754 79),Z5215,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2218,(R (R Z6555 u98 98) u110 110),Z2218,Z2218⟩,⟨(R u63 Z3265 63),(R (R Z7361 u83 83) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4442⟩,⟨⟨Z1052,(R (R Z5406 u22 22) u124 124),Z1052,Z1052⟩,⟨(R u113 Z2527 113),(R Z6819 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R (R Z7638 u44 44) u94 94),Z3542,Z3542⟩,(R Z4752 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4791 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z1187 32),Z5488,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z6851 u44 44),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3620,(R Z7681 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4944 u22 22) u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1495 u94 94),Z5959,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2866,(R Z7083 u88 88),Z2866,Z2866⟩,Z3854⟩,⟨⟨(R u79 Z647 79),Z5098,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z6254 u83 83) u98 98),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3151 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4164⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5296 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2340,Z6672,Z2340,Z2340⟩,⟨Z3326,(R (R Z7491 u88 88) u98 98),Z3326,Z3326⟩,Z4630⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4812,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1267 90),Z5627,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u36 Z2666 36),(R (R Z6891 u70 70) u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3665,(R Z7720 u94 94),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z423 1),(R Z4965 u76 76),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R Z6055 u70 70),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2930 49),(R (R Z7120 u94 94) u101 101),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3884⟩,⟨⟨Z695,Z5175,Z695,Z695⟩,⟨Z2134,(R (R Z6382 u44 44) u88 88),Z2134,Z2134⟩,⟨Z3200,(R Z7262 u82 82),Z3200,Z3200⟩,(R Z4264 u22 22)⟩,⟨⟨Z973,(R Z5320 u22 22),Z973,Z973⟩,⟨(R Z2370 u38 38),Z6736,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3433,(R (R Z7519 u88 88) u94 94),Z3433,Z3433⟩,(R Z4688 u124 124)⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4891,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1356,(R Z5707 u124 124),Z1356,Z1356⟩,⟨(R u118 Z2781 118),(R (R Z6950 u70 70) u88 88),(R u118 Z2781 118),(R u118 Z2781 118)⟩,⟨Z3719,(R (R Z7760 u44 44) u98 98),Z3719,Z3719⟩⟩,⟨⟨(R Z484 u26 26),(R Z5041 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1813 u100 100),(R Z6114 u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2982,(R Z7159 u110 110),Z2982,Z2982⟩,Z4024⟩,⟨⟨(R u79 Z742 79),(R Z5196 u22 22),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2172,(R (R Z6503 u94 94) u101 101),Z2172,Z2172⟩,⟨(R u127 Z3249 127),(R (R Z7321 u83 83) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4306 u22 22) u124 124)⟩,⟨⟨Z989,(R Z5362 u22 22),Z989,Z989⟩,⟨(R u104 Z2497 104),(R Z6776 u83 83),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3495,(R (R Z7552 u44 44) u88 88),Z3495,Z3495⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨Z258,(R Z4918 u76 76),Z258,Z258⟩,⟨(R u32 Z1413 32),(R Z5848 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u63 Z2814 63),(R (R Z7004 u44 44) u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3764,(R (R Z7804 u101 101) u110 110),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z556 79),Z5069,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1989,(R Z6186 u82 82),Z1989,Z1989⟩,⟨(R Z3068 u124 124),(R (R Z7194 u82 82) u101 101),(R Z3068 u124 124),(R Z3068 u124 124)⟩,(R Z4096 u76 76)⟩,⟨⟨(R u15 Z759 15),(R Z5220 u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2230,(R Z6567 u98 98),Z2230,Z2230⟩,⟨(R u63 Z3269 63),(R (R Z7389 u44 44) u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4456⟩,⟨⟨Z1070,(R Z5411 u22 22),Z1070,Z1070⟩,⟨(R u113 Z2531 113),(R Z6825 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3557,(R Z7643 u98 98),Z3557,Z3557⟩,Z4764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4796 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1191 32),Z5496,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u49 Z2597 49),(R Z6870 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3639,(R (R (R Z7689 u94 94) u98 98) u101 101),Z3639,Z3639⟩⟩,⟨⟨Z349,(R (R Z4949 u22 22) u76 76),Z349,Z349⟩,⟨(R u32 Z1503 32),(R Z5991 u98 98),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R (R Z2883 u40 40) u54 54),(R (R Z7091 u88 88) u110 110),(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩,Z3863⟩,⟨⟨(R u79 Z658 79),Z5124,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2084,(R (R Z6280 u83 83) u110 110),Z2084,Z2084⟩,⟨(R u127 Z3162 127),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4184 u124 124)⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5303,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z2345 u101 101) u110 110),(R Z6687 u44 44),(R (R Z2345 u101 101) u110 110),(R (R Z2345 u101 101) u110 110)⟩,⟨Z3376,(R (R Z7502 u88 88) u98 98),Z3376,Z3376⟩,(R Z4644 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4836 u124 124),Z88,Z88⟩,⟨(R u90 Z1317 90),Z5647,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2695 u124 124),(R (R (R Z6903 u70 70) u82 82) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3680,(R (R Z7727 u94 94) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4989 u76 76) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6067 u70 70),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2946 113),(R Z7125 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3958⟩,⟨⟨(R (R (R Z721 u70 70) u94 94) u110 110),Z5180,(R (R (R Z721 u70 70) u94 94) u110 110),(R (R (R Z721 u70 70) u94 94) u110 110)⟩,⟨Z2142,(R (R Z6388 u88 88) u110 110),Z2142,Z2142⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7279 u82 82) u110 110),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩,(R Z4288 u22 22)⟩,⟨⟨Z977,(R (R Z5325 u22 22) u124 124),Z977,Z977⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6744 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3439,(R (R Z7525 u88 88) u98 98),Z3439,Z3439⟩,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4899 u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1389 u83 83),Z5823,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R (R Z6956 u70 70) u88 88),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩,⟨Z3739,(R Z7767 u98 98),Z3739,Z3739⟩⟩,⟨⟨(R u90 Z502 90),(R Z5051 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u36 Z1822 36),Z6135,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u90 Z3001 90),(R Z7164 u44 44),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z4036⟩,⟨⟨(R u79 Z746 79),(R Z5203 u22 22),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2187 u98 98) u110 110),(R Z6535 u98 98),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨(R u127 Z3254 127),(R Z7340 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4344⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R Z5395 u22 22) u124 124),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u49 Z2509 49),(R (R Z6796 u88 88) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3503,(R (R Z7560 u44 44) u88 88),Z3503,Z3503⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z4922 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1447,Z5853,Z1447,Z1447⟩,⟨(R u63 Z2826 63),(R Z7041 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,(R Z7816 u101 101),Z3774,Z3774⟩⟩,⟨⟨(R Z587 u44 44),(R Z5073 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z2002 u40 40),(R (R Z6195 u82 82) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3086,(R (R (R Z7204 u82 82) u88 88) u94 94),Z3086,Z3086⟩,(R Z4108 u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z5245 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2240,Z6599,Z2240,Z2240⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7400 u88 88) u94 94),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩,Z4468⟩,⟨⟨Z1075,(R (R Z5415 u22 22) u124 124),Z1075,Z1075⟩,⟨(R u113 Z2535 113),(R Z6830 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3579,(R (R Z7648 u98 98) u110 110),Z3579,Z3579⟩,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1141,Z5440,Z1141,Z1141⟩,⟨Z2541,(R Z6842 u98 98),Z2541,Z2541⟩,⟨Z3613,Z7657,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z315 15),(R Z4933 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1466,Z5867,Z1466,Z1466⟩,⟨(R u127 Z2846 127),(R Z7052 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3829,(R Z7839 u110 110),Z3829,Z3829⟩⟩,⟨⟨Z618,(R Z5083 u22 22),Z618,Z618⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z6219 u82 82) u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R Z3097 u44 44),(R (R (R Z7211 u82 82) u88 88) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5257,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R Z6618 u101 101),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7423 u94 94),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1202 32),(R Z5504 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u113 Z2623 113),(R Z6877 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3651,(R (R Z7696 u94 94) u98 98),Z3651,Z3651⟩⟩,⟨⟨(R Z378 u40 40),(R Z4958 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6035 u70 70) u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2891 104),Z7109,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3874⟩,⟨⟨Z681,Z5135,Z681,Z681⟩,⟨Z2109,(R Z6318 u101 101),Z2109,Z2109⟩,⟨Z3175,(R (R Z7251 u82 82) u98 98),Z3175,Z3175⟩,Z4222⟩,⟨⟨Z922,(R Z5308 u124 124),Z922,Z922⟩,⟨Z2355,(R Z6713 u70 70),Z2355,Z2355⟩,⟨Z3395,(R Z7509 u88 88),Z3395,Z3395⟩,Z4664⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4878,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5686,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u49 Z2717 49),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3697,(R (R (R Z7743 u44 44) u98 98) u101 101),Z3697,Z3697⟩⟩,⟨⟨(R u65 Z450 65),(R Z5032 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),(R (R Z6087 u70 70) u110 110),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7134 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3986 u22 22)⟩,⟨⟨(R u15 Z731 15),(R Z5188 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2153,(R Z6455 u98 98),Z2153,Z2153⟩,⟨(R u63 Z3237 63),(R (R Z7289 u82 82) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4298 u22 22)⟩,⟨⟨Z982,(R Z5349 u22 22),Z982,Z982⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6753 u82 82) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,(R (R Z7531 u88 88) u101 101),Z3463,Z3463⟩,(R Z4722 u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4904 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1399 32),Z5834,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6981 u70 70),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩,⟨Z3756,Z7784,Z3756,Z3756⟩⟩,⟨⟨Z512,(R (R Z5056 u76 76) u124 124),Z512,Z512⟩,⟨Z1885,(R Z6155 u110 110),Z1885,Z1885⟩,⟨(R u63 Z3025 63),(R (R (R Z7174 u82 82) u83 83) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4048⟩,⟨⟨(R u79 Z751 79),Z5209,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2212 u44 44),(R (R Z6551 u44 44) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),(R (R (R Z7354 u83 83) u98 98) u101 101),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4368⟩,⟨⟨(R Z1046 u22 22),(R (R Z5401 u22 22) u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u49 Z2524 49),(R Z6803 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z7591 u98 98),Z3521,Z3521⟩,(R (R Z4749 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4784 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5481,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u49 Z2549 49),(R Z6847 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3617,Z7677,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4937 u22 22) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1491,(R Z5871 u124 124),Z1491,Z1491⟩,⟨(R u127 Z2852 127),(R Z7067 u83 83),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3842,(R Z7847 u44 44),Z3842,Z3842⟩⟩,⟨⟨(R u15 Z634 15),(R Z5087 u22 22),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2066 104),(R (R Z6238 u83 83) u88 88),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3128 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4144⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5290 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2300,(R Z6656 u44 44),Z2300,Z2300⟩,⟨Z3323,(R Z7453 u101 101),Z3323,Z3323⟩,Z4622⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4809,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1262 90),(R Z5508 u124 124),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2647,(R (R Z6887 u70 70) u88 88),Z2647,Z2647⟩,⟨Z3660,(R Z7704 u94 94),Z3660,Z3660⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R Z4962 u76 76),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u32 (R Z1628 u31 31) 32),(R (R Z6046 u70 70) u88 88),(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨Z2912,Z7117,Z2912,Z2912⟩,Z3880⟩,⟨⟨Z690,Z5171,Z690,Z690⟩,⟨Z2130,(R (R Z6363 u88 88) u98 98),Z2130,Z2130⟩,⟨Z3196,(R (R Z7256 u82 82) u98 98),Z3196,Z3196⟩,(R Z4254 u22 22)⟩,⟨⟨Z970,(R Z5312 u124 124),Z970,Z970⟩,⟨Z2364,(R (R Z6726 u44 44) u70 70),Z2364,Z2364⟩,⟨Z3417,(R (R Z7516 u88 88) u94 94),Z3417,Z3417⟩,Z4680⟩⟩,⟨⟨⟨Z141,Z4886,Z141,Z141⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z5700 u124 124),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6947 u70 70) u88 88),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,⟨Z3708,(R Z7756 u98 98),Z3708,Z3708⟩⟩,⟨⟨Z470,(R Z5038 u76 76),Z470,Z470⟩,⟨Z1791,(R Z6099 u70 70),Z1791,Z1791⟩,⟨Z2966,Z7144,Z2966,Z2966⟩,Z4004⟩,⟨⟨(R u15 Z737 15),(R Z5192 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2162 u44 44),(R Z6476 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3244 63),(R (R (R Z7309 u83 83) u88 88) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4302 u22 22)⟩,⟨⟨Z986,(R Z5359 u22 22),Z986,Z986⟩,⟨(R Z2477 u44 44),(R Z6767 u83 83),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3489,(R Z7538 u88 88),Z3489,Z3489⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4914 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1404,(R Z5845 u124 124),Z1404,Z1404⟩,⟨(R u118 (R u102 Z2799 102) 118),(R (R Z6992 u70 70) u98 98),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩,⟨Z3761,(R Z7791 u110 110),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z550 79),Z5066,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1896 u38 38),(R Z6174 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z3061 127),(R (R Z7179 u82 82) u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4072 u76 76)⟩,⟨⟨(R u79 Z755 79),Z5216,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2223,(R (R Z6556 u98 98) u110 110),Z2223,Z2223⟩,⟨(R u63 Z3266 63),(R (R Z7366 u83 83) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4444⟩,⟨⟨Z1053,(R Z5407 u22 22),Z1053,Z1053⟩,⟨(R u113 Z2528 113),Z6820,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3545,(R (R Z7639 u94 94) u110 110),Z3545,Z3545⟩,Z4753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4792 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1188,Z5490,Z1188,Z1188⟩,⟨(R u113 Z2569 113),(R Z6852 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3632,(R Z7682 u110 110),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4945 u22 22) u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1496 u94 94),(R Z5962 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2880 u40 40) u54 54),(R (R Z7084 u88 88) u94 94),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,Z3858⟩,⟨⟨(R u79 Z648 79),Z5099,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z2076 104),(R (R Z6255 u83 83) u98 98),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3152 127),(R Z7235 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4168⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5297,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2342 u101 101) u110 110),(R (R Z6674 u44 44) u110 110),(R (R Z2342 u101 101) u110 110),(R (R Z2342 u101 101) u110 110)⟩,⟨Z3328,(R (R Z7496 u44 44) u88 88),Z3328,Z3328⟩,Z4632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4831,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1268 90),(R Z5630 u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u36 Z2667 36),(R (R Z6896 u44 44) u70 70),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3666,(R Z7722 u94 94),Z3666,Z3666⟩⟩,⟨⟨(R u1 Z426 1),(R Z4983 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1659,(R (R Z6059 u70 70) u94 94),Z1659,Z1659⟩,⟨(R u49 Z2932 49),(R Z7122 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3885⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z5176 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z2135,(R (R Z6384 u44 44) u88 88),Z2135,Z2135⟩,⟨(R Z3201 u54 54),(R Z7264 u82 82),(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R Z4266 u22 22)⟩,⟨⟨Z974,(R Z5321 u22 22),Z974,Z974⟩,⟨(R Z2372 u38 38),(R Z6737 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3434,(R (R Z7521 u88 88) u94 94),Z3434,Z3434⟩,Z4692⟩⟩,⟨⟨⟨Z173,Z4893,Z173,Z173⟩,⟨(R Z1364 u31 31),Z5818,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u118 (R u102 Z2782 102) 118),(R (R Z6953 u70 70) u88 88),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩,⟨Z3722,(R (R Z7762 u44 44) u98 98),Z3722,Z3722⟩⟩,⟨⟨(R u90 Z491 90),(R Z5047 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1814 u100 100),(R Z6127 u94 94),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2989 u26 26),Z7160,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4026⟩,⟨⟨(R u79 Z743 79),(R Z5200 u22 22),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2178,(R (R Z6514 u44 44) u94 94),Z2178,Z2178⟩,⟨(R u127 Z3250 127),(R (R Z7332 u83 83) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4308 u22 22) u124 124)⟩,⟨⟨Z990,(R Z5390 u22 22),Z990,Z990⟩,⟨(R u104 Z2498 104),(R Z6785 u101 101),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3496,(R Z7554 u88 88),Z3496,Z3496⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z4919 u76 76) u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1414,Z5849,Z1414,Z1414⟩,⟨(R u63 Z2815 63),(R (R Z7022 u44 44) u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3765,(R (R (R Z7808 u44 44) u101 101) u110 110),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z557 79),Z5070,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1990,(R (R Z6190 u82 82) u94 94),Z1990,Z1990⟩,⟨Z3075,(R (R Z7197 u44 44) u82 82),Z3075,Z3075⟩,(R Z4098 u76 76)⟩,⟨⟨(R u15 Z760 15),Z5221,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2236,(R Z6568 u98 98),Z2236,Z2236⟩,⟨(R u63 Z3270 63),(R (R Z7392 u83 83) u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4458⟩,⟨⟨Z1071,(R Z5412 u22 22),Z1071,Z1071⟩,⟨(R u113 Z2532 113),Z6826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3561,(R (R Z7644 u98 98) u101 101),Z3561,Z3561⟩,Z4765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4797 u22 22) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,(R Z5497 u124 124),Z1192,Z1192⟩,⟨(R u49 Z2598 49),Z6871,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3641,(R (R Z7691 u94 94) u98 98),Z3641,Z3641⟩⟩,⟨⟨Z353,(R (R (R Z4950 u22 22) u76 76) u124 124),Z353,Z353⟩,⟨(R u32 Z1504 32),(R Z5999 u101 101),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2884 u40 40),(R Z7092 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3864⟩,⟨⟨(R u79 Z659 79),Z5126,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2095,(R Z6290 u83 83),Z2095,Z2095⟩,⟨(R u127 Z3163 127),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4188⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5304,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2349,(R Z6690 u110 110),Z2349,Z2349⟩,⟨Z3378,(R (R Z7504 u88 88) u101 101),Z3378,Z3378⟩,Z4648⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1318 90),(R Z5648 u124 124),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2696 u100 100),(R (R Z6905 u70 70) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3683,(R (R Z7733 u98 98) u101 101),Z3683,Z3683⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5000 u76 76) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6071 u70 70) u101 101),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2947 113),(R Z7127 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3962⟩,⟨⟨(R (R (R Z722 u70 70) u94 94) u110 110),Z5183,(R (R (R Z722 u70 70) u94 94) u110 110),(R (R (R Z722 u70 70) u94 94) u110 110)⟩,⟨Z2143,(R Z6390 u88 88),Z2143,Z2143⟩,⟨(R u63 Z3232 63),(R Z7282 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4290 u22 22)⟩,⟨⟨Z978,(R Z5326 u22 22),Z978,Z978⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6747,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R (R (R Z7526 u44 44) u88 88) u98 98),Z3452,Z3452⟩,Z4708⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4900,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1390,Z5824,Z1390,Z1390⟩,⟨(R u118 Z2790 118),(R (R Z6971 u70 70) u94 94),(R u118 Z2790 118),(R u118 Z2790 118)⟩,⟨Z3742,(R (R Z7772 u101 101) u110 110),Z3742,Z3742⟩⟩,⟨⟨Z503,(R (R Z5052 u76 76) u124 124),Z503,Z503⟩,⟨(R u36 Z1828 36),(R Z6139 u101 101),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u90 Z3010 90),(R Z7166 u44 44),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z4038⟩,⟨⟨(R u79 Z747 79),(R Z5204 u22 22),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R Z6538 u98 98) u101 101),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨(R u127 Z3256 127),(R (R (R Z7343 u83 83) u94 94) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4356⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R Z5396 u22 22),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u49 Z2510 49),(R Z6797 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3505,(R (R Z7561 u88 88) u110 110),Z3505,Z3505⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z4924 u76 76),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1452,Z5857,Z1452,Z1452⟩,⟨(R u127 Z2834 127),(R (R Z7042 u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3794,(R (R Z7833 u44 44) u110 110),Z3794,Z3794⟩⟩,⟨⟨(R Z588 u44 44),(R Z5075 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u104 Z2009 104),(R (R Z6203 u82 82) u101 101),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3092 u44 44),(R (R (R Z7205 u82 82) u88 88) u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4110 u76 76)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5246,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2241,(R Z6607 u101 101),Z2241,Z2241⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7403 u88 88) u101 101),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩,Z4482⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R Z5416 u22 22),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6834 u44 44) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3589,(R Z7649 u98 98),Z3589,Z3589⟩,Z4772⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23936 ok23936)
