import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s28562 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752803) (lf 129755928952906) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116971880478670864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043744303020015894674) (lf 963869282746941492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283577) (lf 115461539381318) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944059559947) (lf 89620667432988) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303820) (lf 7822176177757792567324) (lf 129753983303820) (lf 129753983303820)) (node (lf 1585337444088922144) (lf 981902372954128470) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067569) (lf 129749620391944) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 16644513972) (lf 774711501327269928) (lf 16644513972) (lf 16644513972)) (node (lf 1941613) (lf 860280997248581652) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 9932685332) (lf 3309863) (lf 3309863))) (node (node (lf 14698373275) (lf 136352529055840) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 9150422824656682041388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577880275) (lf 1564732) (lf 16577880275) (lf 16577880275)) (node (lf 3473751) (lf 111055640952868) (lf 3473751) (lf 3473751)))) (node (node (node (lf 7158066364012550996100) (lf 107212047908880) (lf 12348604476) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1080949679992307736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 2007253) (lf 927843783054721082) (lf 2007253) (lf 2007253)) (node (lf 16846315707) (lf 1062972121699680338) (lf 16846315707) (lf 16846315707))) (node (node (lf 95117487743109) (lf 927848736896958504) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 8855220867485170778140) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1925315) (lf 76972189384712) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 76970377641996) (lf 3219847) (lf 3219847))) (node (node (lf 83417800140907063963435012) (lf 117660831105078) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078634) (lf 8855247895680004816936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135039063399416036) (lf 1062972117538930708) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277107) (lf 945857086750343188) (lf 3277107) (lf 3277107))) (node (node (lf 88521223348365) (lf 1134986279256260624) (lf 88521223348365) (lf 88521223348365)) (node (lf 129207314800843) (lf 1116987273641721900) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676557187077582389300) (lf 15839256684) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3195235) (lf 12349390886) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 107214061027352) (lf 115454224400444) (lf 2617319431)) (node (lf 90068884532266470469812234) (lf 1116988373152940056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626072694811) (lf 954876376337989696) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599029) (lf 801722100888010760) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301723143) (lf 927848737165393964) (lf 5301723143) (lf 5301723143)) (node (lf 1089973376486105250) (lf 7822257242551085383708) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 16443613413) (lf 12818366472) (lf 16443613413) (lf 16443613413)) (node (lf 3490065) (lf 101164465487884) (lf 3490065) (lf 3490065))) (node (node (lf 1677910023) (lf 1135009371618508858) (lf 1677910023) (lf 1677910023)) (node (lf 68723839311925) (lf 8855392010868080934952) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175194319) (lf 12818366500) (lf 16175194319) (lf 16175194319)) (node (lf 3440961) (lf 8707809040083765051412) (lf 3440961) (lf 3440961))) (node (node (lf 1319063) (lf 8043537100045640073232) (lf 1319063) (lf 1319063)) (node (lf 61028197556295) (lf 95663954591790) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 1099000916571226162) (lf 139104664330421) (lf 139104664330421)) (node (lf 3506545) (lf 8707773023381373927466) (lf 3506545) (lf 3506545)))) (node (node (node (lf 2885787659) (lf 136350381572120) (lf 129749620686916) (lf 2885787659)) (node (lf 59926403964965) (lf 131948912050200) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980287645) (lf 136347495694400) (lf 16980287645) (lf 16980287645)) (node (lf 2105595) (lf 1507336) (lf 2105595) (lf 2105595))) (node (node (lf 1224996691971784716) (lf 95661806960675) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 9150539909450900865052) (lf 101716973740181) (lf 101716973740181)) (node (lf 13282160193960349040680) (lf 12818939916) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490077) (lf 945832893065248780) (lf 3490077) (lf 3490077))) (node (node (lf 3959660571) (lf 113262784675918) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 8043591158634331406380) (lf 516143) (lf 516143)) (node (lf 16175194349) (lf 11409285162) (lf 16175194349) (lf 16175194349)) (node (lf 3342667) (lf 15838576676) (lf 3342667) (lf 3342667))) (node (node (lf 2214797329) (lf 783705506442493968) (lf 2214797329) (lf 2214797329)) (node (lf 63227757764691) (lf 7822257255745224917044) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130775) (lf 129749620613180) (lf 16712130775) (lf 16712130775)) (node (lf 3391869) (lf 573500) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1106053) (lf 756694357259911184) (lf 15838576744) (lf 1106053)) (node (lf 30239724216359) (lf 9150539902853831098384) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 1135006070466150452) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 129755190755398) (lf 2056315) (lf 2056315))) (node (node (lf 24740957921293) (lf 1134996726765027356) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810471) (lf 6641602571436743295004) (lf 61026049810471) (lf 61026049810471)) (node (lf 942187) (lf 1135043453861691488) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 1062960569982205960) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161240211) (lf 98960543318068) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 6641611585233067819048) (lf 1531963) (lf 1531963)) (node (lf 68727060930605) (lf 860285395295158292) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 129752305074196) (lf 3309867) (lf 3309867))) (node (node (lf 33537319477269) (lf 1117024662070427760) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027664488512300269574) (lf 981879282807078956) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16309182643) (lf 1826884) (lf 16309182643) (lf 16309182643)) (node (lf 3473755) (lf 115454224400420) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 89619862126608) (lf 12348604484) (lf 2483101701)) (node (lf 57727112241161) (lf 92365419511832) (lf 57727112241161) (lf 57727112241161)) (node (lf 1761367) (lf 1116994970222854202) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 1099008064269221996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 702640716170477700) (lf 92365419733032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1466419) (lf 810733699129049116) (lf 1466419) (lf 1466419)) (node (lf 8929278100447367282850) (lf 14965571592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 93467883945996) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 131952334995510) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738222026805) (lf 837761893963087912) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135037413930598572) (lf 516132) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3424567) (lf 81368558632980) (lf 3424567) (lf 3424567))) (node (node (lf 720662262378037388) (lf 6862891436130552741904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053955576127045770) (lf 6862999539014284247086) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028083) (lf 105015306321970) (lf 139104933028083) (lf 139104933028083)) (node (lf 3342691) (lf 11140923430) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11208351879) (lf 107214866432024) (lf 134148203790396) (lf 11208351879)) (node (lf 102815948431499) (lf 98962489376792) (lf 102815948431499) (lf 102815948431499)) (node (lf 12765696389844702937114) (lf 1135020364117164096) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249050861) (lf 1098959680723648520) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745239183) (lf 94568939520044) (lf 11745239183) (lf 11745239183)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 7986815079) (lf 122609103093768) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 101164465848332) (lf 3277077) (lf 3277077))) (node (node (lf 5838659603) (lf 119859854393408) (lf 5838659603) (lf 5838659603)) (node (lf 33538661785629) (lf 1134999473396383784) (lf 33538661785629) (lf 33538661785629)) (node (lf 16040911055) (lf 122609103093796) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 101166210138148) (lf 3547567) (lf 3547567))) (node (node (lf 1269911) (lf 9297915697060171284496) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 927837187193028654) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9150688575524852891828) (lf 12348809284) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 3277173) (lf 11945934898) (lf 3277173) (lf 3277173)))) (node (node (node (lf 5033517067) (lf 774708756574732316) (lf 1062960569982451786) (lf 5033517067)) (node (lf 33538124849165) (lf 116554675683352) (lf 33538124849165) (lf 33538124849165)) (node (lf 16913170588) (lf 1135043453861691456) (lf 16913170588) (lf 16913170588)) (node (lf 2105535) (lf 13556596744) (lf 2105535) (lf 2105535))) (node (node (lf 10805715085) (lf 927848737299611694) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918100) (lf 1116978477548699676) (lf 101167217918100) (lf 101167217918100)) (node (lf 8255266859) (lf 105012756185100) (lf 8255266859) (lf 8255266859)) (node (lf 3473695) (lf 9932406804) (lf 3473695) (lf 3473695))) (node (node (lf 3959644171) (lf 981901280086278228) (lf 3959644171) (lf 3959644171)) (node (lf 1441222253865320508) (lf 837764092583657516) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7986913395) (lf 105014769451050) (lf 7986913395) (lf 7986913395)) (node (lf 3359055) (lf 97861098684452) (lf 3359055) (lf 3359055))) (node (node (lf 6509830161) (lf 810727102059282448) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 927840484519837748) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 14965850180) (lf 2039929) (lf 2039929)) (node (lf 3539325) (lf 15838576700) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 878297594512916496) (lf 1098979476094484530) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1134986279256850448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135043605) (lf 116553870213174) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 134155384815686) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946263557) (lf 837761900606865448) (lf 1946263557) (lf 1946263557)) (node (lf 11142328850567594852366) (lf 7822194192156302082076) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990885) (lf 105014769737770) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 81373255860236) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944596496403) (lf 98966986031156) (lf 15944596496403) (lf 15944596496403)) (node (lf 32439015923739) (lf 783718700582027304) (lf 32439015923739) (lf 32439015923739)) (node (lf 110016824881924623630630956) (lf 105013293137940) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457325) (lf 801722102230433812) (lf 3457325) (lf 3457325))) (node (node (lf 10477894764999764770828) (lf 756683904919994384) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 6107553867) (lf 1135001672419377196) (lf 6107553867) (lf 6107553867)) (node (lf 66528306159701) (lf 13557555274) (lf 66528306159701) (lf 66528306159701)) (node (lf 3375457) (lf 134148203790372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4630618117) (lf 1116982327450206224) (lf 129754720993348) (lf 4630618117)) (node (lf 1384614) (lf 954857684640038936) (lf 1384614) (lf 1384614)) (node (lf 14430134423) (lf 954865382027067450) (lf 14430134423) (lf 14430134423)) (node (lf 70926889492541) (lf 9395339272) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 774704907479523460) (lf 783720904101576748) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 92484965266054652776169490) (lf 9297969746852769595420) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7047258181) (lf 1826824) (lf 7047258181) (lf 7047258181)) (node (lf 3211529) (lf 9395814412) (lf 3211529) (lf 3211529))) (node (node (lf 810733704834072708) (lf 102265520652346) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504365) (lf 954855485616947240) (lf 33539064504365) (lf 33539064504365)) (node (lf 7584211047) (lf 122607492284452) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 1062930883168206868) (lf 3391803) (lf 3391803))) (node (node (lf 778273) (lf 6420223621556246741008) (lf 778273) (lf 778273)) (node (lf 5033730061) (lf 95663954509870) (lf 5033730061) (lf 5033730061)) (node (lf 134706483601589) (lf 122607492431922) (lf 134706483601589) (lf 134706483601589)) (node (lf 3342697) (lf 1098969576328626214) (lf 3342697) (lf 3342697)))) (node (node (node (lf 22541129293831) (lf 13086752792) (lf 1098993765584617532) (lf 22541129293831)) (node (lf 6862972516324592599178) (lf 954865381221548056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16846119115) (lf 1117009263874179136) (lf 16846119115) (lf 16846119115)) (node (lf 1056879) (lf 4026826760) (lf 1056879) (lf 1056879))) (node (node (lf 11745222791) (lf 1116999921515298860) (lf 11745222791) (lf 11745222791)) (node (lf 29140480991253) (lf 85768349941788) (lf 29140480991253) (lf 29140480991253)) (node (lf 6912794663) (lf 129755190755336) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 909804095509331980) (lf 3424537) (lf 3424537))) (node (node (lf 117657878806662) (lf 131954482479168) (lf 117657878806662) (lf 117657878806662)) (node (lf 95507501207548606221221916) (lf 783720897457799212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1974385) (lf 12818645028) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 11945787428) (lf 3293509) (lf 3293509))) (node (node (lf 1237135) (lf 774698305040252944) (lf 1237135) (lf 1237135)) (node (lf 1071978770998050958) (lf 1080959575597514798) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147507) (lf 129755191378028) (lf 8121147507) (lf 8121147507)) (node (lf 3375481) (lf 1507396) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11476770955) (lf 107212853133340) (lf 11476770955) (lf 11476770955)) (node (lf 11068532865973856059428) (lf 131948912312344) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 778319) (lf 1080977167783559246) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 1098976173398310920) (lf 2023663) (lf 2023663))) (node (node (lf 5570207763) (lf 95663954444323) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 6420241649148895789096) (lf 30239992635415) (lf 30239992635415)) (node (lf 15906726091) (lf 909832137485139980) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 81368558370836) (lf 3195173) (lf 3195173))) (node (node (lf 10537361555) (lf 1080981571400237142) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 94564442882092) (lf 1597507) (lf 1597507)) (node (lf 7986896979) (lf 909820589593149482) (lf 7986896979) (lf 7986896979)) (node (lf 3162451) (lf 12348522532) (lf 3162451) (lf 3162451))) (node (node (lf 303139) (lf 954842291477331984) (lf 303139) (lf 303139)) (node (lf 102158438020455122562727954) (lf 98962489475124) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1693423836756623476) (lf 12818645060) (lf 1693423836756623476) (lf 1693423836756623476)) (node (lf 3473791) (lf 14093533252) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 837759150552727568) (lf 1098976173398458418) (lf 1204363)) (node (lf 783718705347707014) (lf 85766202163224) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14295916693) (lf 116554675683382) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 115461539561554) (lf 16980599019) (lf 16980599019))) (node (node (lf 86321394720907) (lf 92363473551400) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 9297933718055750565916) (lf 131403384971431) (lf 131403384971431)) (node (lf 1990887) (lf 12818645087) (lf 1990887) (lf 1990887)) (node (lf 141304157634800) (lf 8707529812508821061644) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 29139004497941) (lf 102265520603190) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124557991190806554) (lf 810740296198815784) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139104396091621) (lf 945837291984273428) (lf 139104396091621) (lf 139104396091621)) (node (lf 3506479) (lf 101165002358804) (lf 3506479) (lf 3506479))) (node (node (lf 10478020867438799912972) (lf 79169132363792) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 7181262859) (lf 9150539918246993887276) (lf 7181262859) (lf 7181262859)) (node (lf 68727597867061) (lf 14093639762) (lf 68727597867061) (lf 68727597867061)) (node (lf 3490145) (lf 129749620686884) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 107213658325016) (lf 1062960575082758218) (lf 10000375941)) (node (lf 1400875) (lf 1135001672419213336) (lf 1400875) (lf 1400875)) (node (lf 2040023) (lf 1116994970223116346) (lf 2040023) (lf 2040023)) (node (lf 14020102025499227619388) (lf 76972793364488) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3154255887) (lf 837764099630121004) (lf 3154255887) (lf 3154255887)) (node (lf 102816485367955) (lf 1080949679992520732) (lf 102816485367955) (lf 102816485367955)) (node (lf 7315693605) (lf 12818284552) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 129751768203276) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 107214866743354) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860077) (lf 1134999473396121640) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449960495) (lf 14965768228) (lf 7449960495) (lf 7449960495)) (node (lf 3309885) (lf 7748542319452104507412) (lf 3309885) (lf 3309885))) (node (node (lf 516119) (lf 756683906530738192) (lf 516119) (lf 516119)) (node (lf 182523896823820) (lf 8855274920576303972398) (lf 182523896823820) (lf 182523896823820)) (node (lf 136905641205941) (lf 105015306682418) (lf 136905641205941) (lf 136905641205941)) (node (lf 3408241) (lf 129753781469226) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740061028098481635332) (lf 119859854393368) (lf 134148203790404) (lf 9740061028098481635332)) (node (lf 8633913991695749628042) (lf 113254932676632) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9224371956382669815962) (lf 1080983764853276736) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 11140382728) (lf 1007711) (lf 1007711))) (node (node (lf 1187857) (lf 107214061092910) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 927827291588378652) (lf 64325524299813) (lf 64325524299813)) (node (lf 66527500754985) (lf 860268902083624972) (lf 66527500754985) (lf 66527500754985)) (node (lf 3375389) (lf 1098955282677465100) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 138549404860480) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564735) (lf 6862999537914772619308) (lf 1564735) (lf 1564735)) (node (lf 1657386792662171752) (lf 134153237332004) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3260743) (lf 573476) (lf 3260743) (lf 3260743))) (node (node (lf 2214830105) (lf 783705503623921680) (lf 2214830105) (lf 2214830105)) (node (lf 1974417) (lf 837768490630168628) (lf 1974417) (lf 1974417)) (node (lf 7986896951) (lf 14965850172) (lf 7986896951) (lf 7986896951)) (node (lf 3506553) (lf 1507432) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11476885643) (lf 107212853215260) (lf 11476885643) (lf 11476885643)) (node (lf 11611226252) (lf 6346436651858344083484) (lf 11611226252) (lf 11611226252)) (node (lf 193522637217886) (lf 1080980466318442580) (lf 193522637217886) (lf 193522637217886)) (node (lf 1958079) (lf 6979813384) (lf 1958079) (lf 1958079))) (node (node (lf 82814444134824463330082835) (lf 1080959579020197934) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11437512784544503578646) (lf 7600833269868454576168) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16846250187) (lf 1098983321835044876) (lf 16846250187) (lf 16846250187)) (node (lf 3326245) (lf 97866467393556) (lf 3326245) (lf 3326245))) (node (node (lf 12550627475) (lf 1117012567442522202) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 7600896322462261133356) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 1098983323848310826) (lf 16577896691) (lf 16577896691)) (node (lf 3424597) (lf 12348882980) (lf 3424597) (lf 3424597))) (node (node (lf 1368227) (lf 954842291477413904) (lf 1368227) (lf 1368227)) (node (lf 120410953375891) (lf 927840485727911988) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130805) (lf 134153237332036) (lf 16712130805) (lf 16712130805)) (node (lf 13086515224) (lf 14093533254) (lf 13086515224) (lf 13086515224)))))) (node (node (node (node (node (lf 155653) (lf 13087014947) (lf 134153975529546) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1134986279256588304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8929188018558074372242) (lf 981883681256456244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114361) (lf 115455096930374) (lf 16712114361) (lf 16712114361))) (node (node (lf 1140957195) (lf 107212853477404) (lf 1140957195) (lf 1140957195)) (node (lf 15839109260) (lf 756690505747988508) (lf 15839109260) (lf 15839109260)) (node (lf 843877) (lf 1080983764853325914) (lf 843877) (lf 843877)) (node (lf 8658067553) (lf 134148203773960) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 837768497676632116) (lf 12013723795) (lf 12013723795)) (node (lf 136351858458792) (lf 8855211866882985787432) (lf 136351858458792) (lf 136351858458792)) (node (lf 7584194667) (lf 12819005460) (lf 7584194667) (lf 7584194667)) (node (lf 3162411) (lf 111060607123476) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 138549404860512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 9297996777246626889772) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577880243) (lf 778300) (lf 16577880243) (lf 16577880243)) (node (lf 3490135) (lf 6979813412) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1089541) (lf 954870333050617872) (lf 115461069619260) (lf 1089541)) (node (lf 1384489) (lf 810740295393411096) (lf 1384489) (lf 1384489)) (node (lf 1745045) (lf 954865381221597242) (lf 1745045) (lf 1745045)) (node (lf 16846250203) (lf 129755190755432) (lf 16846250203) (lf 16846250203))) (node (node (lf 95118293082253) (lf 954870334661230632) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 9150368772665060474908) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1925283) (lf 81370235961352) (lf 1925283) (lf 1925283)) (node (lf 3260675) (lf 909804095509135372) (lf 3260675) (lf 3260675))) (node (node (lf 83418980840614172431630340) (lf 119859854393398) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998078618) (lf 9297969753449839362088) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9298240007368016167084) (lf 1098983322371915796) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3326259) (lf 1062950677062189076) (lf 3326259) (lf 3326259))) (node (node (lf 10805813397) (lf 6198808649475800924176) (lf 10805813397) (lf 10805813397)) (node (lf 120410416439435) (lf 1135001672419639340) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434528969722038816768052) (lf 16376127604) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3228003) (lf 11140562982) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4764803079) (lf 107214463729688) (lf 6979878972) (lf 4764803079)) (node (lf 102816082665643) (lf 837768490630152216) (lf 102816082665643) (lf 102816082665643)) (node (lf 12765696389844703002698) (lf 113256140750912) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599021) (lf 101165002031112) (lf 16980599021) (lf 16980599021))) (node (node (lf 5301985295) (lf 963877534184423468) (lf 5301985295) (lf 5301985295)) (node (lf 1089970077883973778) (lf 837755299040804892) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16376496357) (lf 14965850120) (lf 16376496357) (lf 16376496357)) (node (lf 3522833) (lf 101164465553420) (lf 3522833) (lf 3522833))) (node (node (lf 3691192343) (lf 113262784528448) (lf 3691192343) (lf 3691192343)) (node (lf 35738221912093) (lf 9298113868637915480104) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175194287) (lf 14965850148) (lf 16175194287) (lf 16175194287)) (node (lf 3473729) (lf 1062930883168501780) (lf 3473729) (lf 3473729))) (node (node (lf 1319055) (lf 756683908678221840) (lf 1319055) (lf 1319055)) (node (lf 12322920488879339946054) (lf 1080959575597252654) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9298276040563618513108) (lf 12819300412) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3539313) (lf 1062942977796407338) (lf 3539313) (lf 3539313)))) (node (node (node (lf 5033271307) (lf 136352529055768) (lf 134148204068932) (lf 5033271307)) (node (lf 33538124898317) (lf 136347495432216) (lf 33538124898317) (lf 33538124898317)) (node (lf 16913219796) (lf 138546787385408) (lf 16913219796) (lf 16913219796)) (node (lf 2105591) (lf 491528) (lf 2105591) (lf 2105591))) (node (node (lf 1224996691971784712) (lf 95668450885678) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 9298113862040845713436) (lf 134702591025331) (lf 134702591025331)) (node (lf 13282196222757368004648) (lf 9396019212) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522845) (lf 8707773006888699510796) (lf 3522845) (lf 3522845))) (node (node (lf 6107144219) (lf 1080977173353726030) (lf 6107144219) (lf 6107144219)) (node (lf 1564859) (lf 810742497369554988) (lf 1564859) (lf 1564859)) (node (lf 17248952557) (lf 14966669354) (lf 17248952557) (lf 17248952557)) (node (lf 3375437) (lf 16375513124) (lf 3375437) (lf 3375437))) (node (node (lf 4362346521) (lf 8855220860888101011472) (lf 4362346521) (lf 4362346521)) (node (lf 47834460741651) (lf 837768493180338228) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880279) (lf 134153237332028) (lf 16577880279) (lf 16577880279)) (node (lf 3416479) (lf 13556596796) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 878294295977984016) (lf 16375513192) (lf 1138821)) (node (lf 30239724199943) (lf 981863890047156240) (lf 30239724199943) (lf 30239724199943)) (node (lf 64327135158341) (lf 9298239976024551850036) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 129749620613190) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946296333) (lf 1135014318951071772) (lf 1946296333) (lf 1946296333)) (node (lf 61026049777679) (lf 6862963500321660567580) (lf 61026049777679) (lf 61026049777679)) (node (lf 106994141370981130044981282) (lf 9298276037806919712880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 1098993765584617480) (lf 8658034753) (lf 8658034753))) (node (node (lf 14161436819) (lf 107214463828020) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 783718698434543656) (lf 33539064487979) (lf 33539064487979)) (node (lf 7584194605) (lf 122605479100436) (lf 7584194605) (lf 7584194605)) (node (lf 3326251) (lf 134150351650836) (lf 3326251) (lf 3326251))) (node (node (lf 33537319477261) (lf 1135039060579942512) (lf 33537319477261) (lf 33537319477261)) (node (lf 12027736546106338197510) (lf 94564442964012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224480056519836713138) (lf 1564742) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3490139) (lf 6979878948) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 107212048171024) (lf 111063023042628) (lf 4630585349)) (node (lf 57727112224777) (lf 810742494416699416) (lf 57727112224777) (lf 57727112224777)) (node (lf 12618104422856248672278) (lf 1135009369000771642) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2072701) (lf 1099008066416705644) (lf 2072701) (lf 2072701))) (node (node (lf 774698310208405636) (lf 107213658783784) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 32439150206995) (lf 7822230220953321111580) (lf 32439150206995) (lf 32439150206995)) (node (lf 1876069) (lf 105014769303560) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 12349177868) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 131954482479158) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738222026797) (lf 7822257249148155150376) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135039063399366828) (lf 1564708) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3506487) (lf 909808493555908628) (lf 3506487) (lf 3506487))) (node (node (lf 270363) (lf 702640711002193936) (lf 270363) (lf 270363)) (node (lf 1053962173196812426) (lf 810743594733699118) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136905641320629) (lf 122607492366386) (lf 136905641320629) (lf 136905641320629)) (node (lf 3178857) (lf 129753513033766) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208417415) (lf 4295254040) (lf 111057654333500) (lf 11208417415)) (node (lf 129205167038635) (lf 1080962874132037656) (lf 129205167038635) (lf 129205167038635)) (node (lf 14698569931) (lf 981901273039798336) (lf 14698569931) (lf 14698569931)) (node (lf 16980549869) (lf 294920) (lf 16980549869) (lf 16980549869))) (node (node (lf 13892722831) (lf 107213927219244) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834789) (lf 927827290380304412) (lf 33538661834789) (lf 33538661834789)) (node (lf 7047274567) (lf 115461539381256) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 1062950676525318156) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 10939531328) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 9298239969427482083368) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040911023) (lf 115461539381284) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 91263491948580) (lf 3178821) (lf 3178821))) (node (node (lf 1269903) (lf 6641602564839673528336) (lf 1269903) (lf 1269903)) (node (lf 16040714443) (lf 954858784957300782) (lf 16040714443) (lf 16040714443)) (node (lf 9298262528114529304756) (lf 12819300422) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3309941) (lf 11946229810) (lf 3309941) (lf 3309941)))) (node (node (node (lf 80396297311661228071944203) (lf 783715955829489692) (lf 9003074068540780544074) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 1080980466318344216) (lf 59927477723173) (lf 59927477723173)) (node (lf 794719) (lf 954876377143345230) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 851976) (lf 2056439) (lf 2056439))) (node (node (lf 87970662170764) (lf 963877534318641198) (lf 87970662170764) (lf 87970662170764)) (node (lf 134152768102578) (lf 1134992876326617116) (lf 134152768102578) (lf 134152768102578)) (node (lf 7181262891) (lf 122604942229516) (lf 7181262891) (lf 7181262891)) (node (lf 3490079) (lf 801722100888141844) (lf 3490079) (lf 3490079))) (node (node (lf 6107127819) (lf 116561319559252) (lf 6107127819) (lf 6107127819)) (node (lf 11806492703664705601568) (lf 94562295398444) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255348851) (lf 105014769516586) (lf 8255348851) (lf 8255348851)) (node (lf 3408207) (lf 97861232902180) (lf 3408207) (lf 3408207))) (node (node (lf 6510092321) (lf 7896017190651223769104) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222141603906) (lf 954862082686713908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440393833) (lf 111063492804676) (lf 66528440393833) (lf 66528440393833)) (node (lf 3359103) (lf 16375513148) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 810737552788455440) (lf 97861098766386) (lf 1138823)) (node (lf 96218610196615) (lf 9298275985030361579536) (lf 96218610196615) (lf 96218610196615)) (node (lf 1531287650685304852) (lf 6442975286) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8255266907) (lf 1062960575552520266) (lf 8255266907) (lf 8255266907))) (node (node (lf 3020005381) (lf 878304193193394216) (lf 3020005381) (lf 3020005381)) (node (lf 11142328850567594819598) (lf 774704904257503260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1876163) (lf 1564767) (lf 1876163) (lf 1876163)) (node (lf 17249050873) (lf 666609714691473420) (lf 17249050873) (lf 17249050873))) (node (node (lf 46730922074131) (lf 107214464090164) (lf 46730922074131) (lf 46730922074131)) (node (lf 67623924949035) (lf 9297942731852075089960) (lf 67623924949035) (lf 67623924949035)) (node (lf 139104396091627) (lf 81370236370964) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359023) (lf 7748434233061047418900) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438799962132) (lf 774698303697911824) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 7181295691) (lf 927836087681400876) (lf 7181295691) (lf 7181295691)) (node (lf 68727329415253) (lf 13556768842) (lf 68727329415253) (lf 68727329415253)) (node (lf 3408225) (lf 1062960569982205988) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2483200005) (lf 1116999919636250640) (lf 134152767569988) (lf 2483200005)) (node (lf 12349415590) (lf 94564442800152) (lf 12349415590) (lf 12349415590)) (node (lf 16577650839) (lf 9150539925943575281722) (lf 16577650839) (lf 16577650839)) (node (lf 68727329366077) (lf 101164465094664) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 85766202376220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7047258149) (lf 105015306240008) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 111060070252556) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 107214866481210) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33539064504349) (lf 92365419708456) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584211023) (lf 12819300388) (lf 7584211023) (lf 7584211023)) (node (lf 3506491) (lf 1098959680724041748) (lf 3506491) (lf 3506491))) (node (node (lf 221207) (lf 6641584550441164013584) (lf 221207) (lf 221207)) (node (lf 7315480589) (lf 837765192497971246) (lf 7315480589) (lf 7315480589)) (node (lf 139104933028069) (lf 105015306403890) (lf 139104933028069) (lf 139104933028069)) (node (lf 3244397) (lf 12349423658) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13745036271621) (lf 113262784528408) (lf 134148204068924) (lf 13745036271621)) (node (lf 8633913991695816810658) (lf 102261024309272) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14698504347) (lf 1135023662652096576) (lf 14698504347) (lf 14698504347)) (node (lf 1056863) (lf 4563697672) (lf 1056863) (lf 1056863))) (node (node (lf 13892706439) (lf 1135001675037114412) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412517) (lf 1080949679992602652) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040911015) (lf 129749620613128) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 945832893065166860) (lf 3473689) (lf 3473689))) (node (node (lf 13745439023113) (lf 136347495432227) (lf 13745439023113) (lf 13745439023113)) (node (lf 95509714830349899919687724) (lf 783720899605282860) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 62129856946281) (lf 129755190755364) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342661) (lf 1507364) (lf 3342661) (lf 3342661))) (node (node (lf 1564815) (lf 774698307187736592) (lf 1564815) (lf 1564815)) (node (lf 1974479) (lf 1116988373153349678) (lf 1974479) (lf 1974479)) (node (lf 8121147495) (lf 12818350140) (lf 8121147495) (lf 8121147495)) (node (lf 3408249) (lf 1507398) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13624254603) (lf 837759151358033948) (lf 13624254603) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 136347495694360) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1827035) (lf 1117005965339394126) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 12348522504) (lf 2023647) (lf 2023647))) (node (node (lf 3422740499) (lf 95668451147822) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258023) (lf 6641602578033813061672) (lf 65424633258023) (lf 65424633258023)) (node (lf 15906726059) (lf 945860934504169484) (lf 15906726059) (lf 15906726059)) (node (lf 3227941) (lf 945837291111481364) (lf 3227941) (lf 3227941))) (node (node (lf 10537361547) (lf 1117010368419266646) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1116987273641377836) (lf 565315) (lf 565315)) (node (lf 7986896947) (lf 945860936517435434) (lf 7986896947) (lf 7986896947)) (node (lf 3195219) (lf 12348588068) (lf 3195219) (lf 3195219))) (node (node (lf 319523) (lf 79171280093200) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 1080962874132135988) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1693419988264583272) (lf 6980100164) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 3506559) (lf 852036) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335435) (lf 79169132453904) (lf 1098976173398474802) (lf 1335435)) (node (lf 1035923583082487970) (lf 927827290380009496) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 16443416787) (lf 1080980466318344246) (lf 16443416787) (lf 16443416787)) (node (lf 16980599003) (lf 115455701016658) (lf 16980599003) (lf 16980599003))) (node (node (lf 95117487743115) (lf 107213658521640) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384971407) (lf 6862972507520915324956) (lf 131403384971407) (lf 131403384971407)) (node (lf 1892547) (lf 129755190755423) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9395535884) (lf 3162371) (lf 3162371))) (node (node (lf 46731190542357) (lf 10939269174) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 7600869298665473605672) (lf 102816351084699) (lf 102816351084699)) (node (lf 132507057823917) (lf 105013293416468) (lf 132507057823917) (lf 132507057823917)) (node (lf 3522863) (lf 101165002424340) (lf 3522863) (lf 3522863))) (node (node (lf 86322065875085) (lf 954842291477086224) (lf 86322065875085) (lf 86322065875085)) (node (lf 50033081278475) (lf 9298113870836938735660) (lf 50033081278475) (lf 50033081278475)) (node (lf 66528305913909) (lf 1564776) (lf 66528305913909) (lf 66528305913909)) (node (lf 3514795) (lf 134148204068900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9933258885) (lf 94568939094040) (lf 1098993770148298834) (lf 9933258885)) (node (lf 32438747504683) (lf 95661806960664) (lf 32438747504683) (lf 32438747504683)) (node (lf 2040021) (lf 1135009369001033786) (lf 2040021) (lf 2040021)) (node (lf 14020102025499227553852) (lf 1062926485121237000) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5301739535) (lf 94568939257900) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 1134992876326273052) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852564549) (lf 12818350088) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 134149814779916) (lf 3375377) (lf 3375377))) (node (node (lf 954862087519248516) (lf 1080966176089964602) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 68723570860061) (lf 927833888658145320) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449731119) (lf 12818350116) (lf 7449731119) (lf 7449731119)) (node (lf 3350935) (lf 8707773011286746021908) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 7600815242275805528080) (lf 778255) (lf 778255)) (node (lf 182526178574348) (lf 9150422825756193669166) (lf 182526178574348) (lf 182526178574348)) (node (lf 136905641074869) (lf 1062947375842844722) (lf 136905641074869) (lf 136905641074869)) (node (lf 3441009) (lf 101166478819370) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 10939531288) (lf 945866977925742660) (lf 1138699)) (node (lf 1417261) (lf 116553870213144) (lf 1417261) (lf 1417261)) (node (lf 16980336853) (lf 1117012562409111616) (lf 16980336853) (lf 16980336853)) (node (lf 974959) (lf 91263491948552) (lf 974959) (lf 974959))) (node (node (lf 9346855575561) (lf 837765192095219747) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299797) (lf 9150512887853136592924) (lf 64325524299797) (lf 64325524299797)) (node (lf 62129454227497) (lf 105012755988492) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391773) (lf 76970512121868) (lf 3391773) (lf 3391773))) (node (node (lf 1261025489527685128) (lf 138551552344128) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 532543) (lf 810742495222071340) (lf 532543) (lf 532543)) (node (lf 1657395039200723052) (lf 134155384815652) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3293511) (lf 13556596772) (lf 3293511) (lf 3293511))) (node (node (lf 2214830097) (lf 6862972500923845558288) (lf 2214830097) (lf 2214830097)) (node (lf 16107815056) (lf 98960341909556) (lf 16107815056) (lf 16107815056)) (node (lf 7986667575) (lf 111057050353724) (lf 7986667575) (lf 7986667575)) (node (lf 3539321) (lf 15839199340) (lf 3539321) (lf 3539321)))) (node (node (node (lf 13624369291) (lf 927848736091652124) (lf 13624369291) (lf 13624369291)) (node (lf 15839109290) (lf 6641584557038233780252) (lf 15839109290) (lf 15839109290)) (node (lf 193520556818464) (lf 1135023662652194900) (lf 193520556818464) (lf 193520556818464)) (node (lf 9445859000902036996286) (lf 111055641018376) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10134659219) (lf 1080971124630487086) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 7822194198753371848744) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16846250155) (lf 1099000914021089292) (lf 16846250155) (lf 16846250155)) (node (lf 3162407) (lf 12349243412) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 1135026965952036954) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 7822257251347178405932) (lf 1663171) (lf 1663171)) (node (lf 16846332147) (lf 12819251250) (lf 16846332147) (lf 16846332147)) (node (lf 3359063) (lf 129754720993316) (lf 3359063) (lf 3359063))) (node (node (lf 1400995) (lf 963849490866372624) (lf 1400995) (lf 1400995)) (node (lf 133605092909203) (lf 954862083492184116) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 134155384815684) (lf 136905775554745) (lf 136905775554745)) (node (lf 107212852977692) (lf 15838576710) (lf 107212852977692) (lf 107212852977692)))))) (node (node (node (node (node (lf 155659) (lf 107212047581200) (lf 129756465823826) (lf 155659)) (node (lf 88255274414894044026257412) (lf 927820694518611984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8929206032956583854226) (lf 1080962874132398132) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 17249018041) (lf 122609640030278) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944059559941) (lf 1080953531236483100) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 8855193845887406506012) (lf 1433647) (lf 1433647)) (node (lf 942181) (lf 1117024657037197408) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 6979895304) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161207443) (lf 98960341893155) (lf 14161207443) (lf 14161207443)) (node (lf 16644513960) (lf 9150359772062875484200) (lf 16644513960) (lf 16644513960)) (node (lf 8389501035) (lf 9932890132) (lf 8389501035) (lf 8389501035)) (node (lf 3195179) (lf 115458653700116) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 138551552344160) (lf 1286173) (lf 1286173)) (node (lf 47834057990151) (lf 927836086473326636) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315731) (lf 1564740) (lf 16846315731) (lf 16846315731)) (node (lf 3359067) (lf 134148203708452) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 963877532305375248) (lf 12348883004) (lf 872488965)) (node (lf 22542605918217) (lf 92363272028184) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443416725) (lf 102261024358458) (lf 16443416725) (lf 16443416725)) (node (lf 16846250171) (lf 129749620686943) (lf 16846250171) (lf 16846250171))) (node (node (lf 95118293049477) (lf 963877533915988008) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 810733698457960476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1990851) (lf 122605478772744) (lf 1990851) (lf 1990851)) (node (lf 3285391) (lf 1062926485121433612) (lf 3285391) (lf 3285391))) (node (node (lf 83418980840616371454885892) (lf 10939531318) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998013082) (lf 92363272142888) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1080994218402152620) (lf 1099000914557960212) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3424565) (lf 1098979474081218580) (lf 3424565) (lf 3424565))) (node (node (lf 10805813389) (lf 6420169578360718196752) (lf 10805813389) (lf 10805813389)) (node (lf 1053962173398212802) (lf 9150666019036560490540) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 112434676543674628493180980) (lf 16375513183) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3260771) (lf 11140628518) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4764852231) (lf 13086670872) (lf 129749620391996) (lf 4764852231)) (node (lf 96218878664843) (lf 98960341893144) (lf 96218878664843) (lf 96218878664843)) (node (lf 12765570287405265141786) (lf 1080977167783411776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 141304224719085) (lf 81368424022024) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 9731956875) (lf 981879287706239020) (lf 9731956875) (lf 9731956875)) (node (lf 8929061900174174208146) (lf 8855274910680699322396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892455) (lf 111063492804616) (lf 1892455) (lf 1892455)) (node (lf 3358995) (lf 909828289194442764) (lf 3358995) (lf 3358995))) (node (node (lf 5838675991) (lf 116561319460928) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311917) (lf 1080956277062631464) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943823) (lf 111063492804644) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 1098959680724336660) (lf 3506497) (lf 3506497))) (node (node (lf 1564833) (lf 8855193839290336739344) (lf 1564833) (lf 1564833)) (node (lf 12322848423038629232654) (lf 1116988373153087534) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9298276040563618513076) (lf 14966784060) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3178869) (lf 12349489202) (lf 3178869) (lf 3178869)))) (node (node (node (lf 5033287691) (lf 138551552344088) (lf 1099008059235991620) (lf 5033287691)) (node (lf 59927477723179) (lf 138546787123224) (lf 59927477723179) (lf 59927477723179)) (node (lf 14631469212) (lf 1117024657037197376) (lf 14631469212) (lf 14631469212)) (node (lf 2105583) (lf 557064) (lf 2105583) (lf 2105583))) (node (node (lf 1224996691971768328) (lf 95662008434734) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 981870487116922908) (lf 134702322573461) (lf 134702322573461)) (node (lf 1925227) (lf 860285394758287372) (lf 1925227) (lf 1925227)) (node (lf 3359007) (lf 9002920912068589207564) (lf 3359007) (lf 3359007))) (node (node (lf 3959644179) (lf 1117005970372755534) (lf 3959644179) (lf 3959644179)) (node (lf 1564847) (lf 8855247897879028072492) (lf 1564847) (lf 1564847)) (node (lf 140753663541484) (lf 860285396771553322) (lf 140753663541484) (lf 140753663541484)) (node (lf 3391821) (lf 101167015542820) (lf 3391821) (lf 3391821))) (node (node (lf 6509830169) (lf 9150368766067990708240) (lf 6509830169) (lf 6509830169)) (node (lf 50033483997203) (lf 8855274923874838855732) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 134155384815676) (lf 16577781975) (lf 16577781975)) (node (lf 3441021) (lf 14093533244) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204357) (lf 774708755769425936) (lf 134156257230956) (lf 1204357)) (node (lf 56628540203047) (lf 1080943082923098128) (lf 56628540203047) (lf 56628540203047)) (node (lf 46734814781461) (lf 954865381221548086) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 129757338239046) (lf 8389615675) (lf 8389615675))) (node (node (lf 3020038157) (lf 774711505823563816) (lf 3020038157) (lf 3020038157)) (node (lf 11142112669538808283150) (lf 774704902110019612) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1892581) (lf 12818571272) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 129749620686856) (lf 8657969249) (lf 8657969249))) (node (node (lf 7748434236364146507923) (lf 927848737702264884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 7600842277067709333544) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389501029) (lf 81370236354580) (lf 8389501029) (lf 8389501029)) (node (lf 3375405) (lf 801722101559345172) (lf 3375405) (lf 3375405))) (node (node (lf 33537050976269) (lf 1135043458626453624) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736550504384708614) (lf 1080958476085624876) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007157) (lf 778310) (lf 2007157) (lf 2007157)) (node (lf 3539291) (lf 129749620391972) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 1080953530431176720) (lf 115461069619268) (lf 1409392645)) (node (lf 12349415590) (lf 837764092583575576) (lf 12349415590) (lf 12349415590)) (node (lf 12618104422856248573974) (lf 927843784262795322) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727732019261) (lf 666609712007053320) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 774704907479523466) (lf 1080956280485314600) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 63225878454323) (lf 810733701276532764) (lf 63225878454323) (lf 63225878454323)) (node (lf 7315726437) (lf 1564680) (lf 7315726437) (lf 7315726437)) (node (lf 3383707) (lf 9395732492) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 136352529055798) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738222026781) (lf 837761896110571560) (lf 35738222026781) (lf 35738222026781)) (node (lf 1957999) (lf 778276) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 945837291111743508) (lf 3522871) (lf 3522871))) (node (node (lf 270359) (lf 702640713149677584) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 810743596881182766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104664576213) (lf 105015306387506) (lf 139104664576213) (lf 139104664576213)) (node (lf 3211625) (lf 101166210383910) (lf 3211625) (lf 3211625)))) (node (node (node (lf 91269532598407) (lf 10939269144) (lf 1062960569982206012) (lf 91269532598407)) (node (lf 102816082649227) (lf 6442893336) (lf 102816082649227) (lf 102816082649227)) (node (lf 16846119123) (lf 116554675683392) (lf 16846119123) (lf 16846119123)) (node (lf 1153060609606975724) (lf 97859890610184) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11745222795) (lf 1080958479508570156) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834773) (lf 954848888547180572) (lf 33538661834773) (lf 33538661834773)) (node (lf 7047274535) (lf 115455096930312) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 1098979473544347660) (lf 3326229) (lf 3326229))) (node (node (lf 14429642899) (lf 13087014976) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 6641611587432091074604) (lf 68723570810909) (lf 68723570810909)) (node (lf 16040714415) (lf 115455096930340) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 91264163037220) (lf 3195205) (lf 3195205))) (node (node (lf 1564827) (lf 774698304369164304) (lf 1564827) (lf 1564827)) (node (lf 13893197967) (lf 8855392014166615818286) (lf 13893197967) (lf 13893197967)) (node (lf 9298276040562678857908) (lf 14966784070) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3342709) (lf 129754318340146) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9597722763) (lf 878297595318222876) (lf 1098993765584797778) (lf 9597722763)) (node (lf 59926403915789) (lf 1135023662652096536) (lf 59926403915789) (lf 59926403915789)) (node (lf 778331) (lf 9150539936938691559502) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 15838576648) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 981880387217866798) (lf 1812111379) (lf 1812111379)) (node (lf 134152566751380) (lf 9150666010240467468316) (lf 134152566751380) (lf 134152566751380)) (node (lf 16040960235) (lf 105012756250636) (lf 16040960235) (lf 16040960235)) (node (lf 3522847) (lf 81367887282196) (lf 3522847) (lf 3522847))) (node (node (lf 6107389979) (lf 981902379597906006) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 954857684640120876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852679251) (lf 105014769532970) (lf 7852679251) (lf 7852679251)) (node (lf 3457359) (lf 97863514603556) (lf 3457359) (lf 3457359))) (node (node (lf 10805813393) (lf 810727104206766096) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 963869282075672628) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 70926621122665) (lf 122609103093828) (lf 70926621122665) (lf 70926621122665)) (node (lf 3383707) (lf 573508) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 878300893047848976) (lf 909824986230259762) (lf 1204359)) (node (lf 127005338443943) (lf 756690501989793816) (lf 127005338443943) (lf 127005338443943)) (node (lf 1745107) (lf 131948912050230) (lf 1745107) (lf 1745107)) (node (lf 8255135803) (lf 1062960569982378058) (lf 8255135803) (lf 8255135803))) (node (node (lf 3020136461) (lf 92363272028195) (lf 3020136461) (lf 3020136461)) (node (lf 91277957943849737030778894) (lf 8855211860285916020764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1876131) (lf 12818571332) (lf 1876131) (lf 1876131)) (node (lf 17249050865) (lf 666609715228344332) (lf 17249050865) (lf 17249050865))) (node (node (lf 46731190509587) (lf 1080962877555081268) (lf 46731190509587) (lf 46731190509587)) (node (lf 94905178124558541550665754) (lf 810740295527727144) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132507057873069) (lf 909832138022010900) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408175) (lf 801722104512135188) (lf 3408175) (lf 3408175))) (node (node (lf 10478020867438799962124) (lf 810727101253746704) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5302214667) (lf 954857685445673004) (lf 5302214667) (lf 5302214667)) (node (lf 68727597867109) (lf 14966931530) (lf 68727597867109) (lf 68727597867109)) (node (lf 3440993) (lf 1098989367538040868) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630683653) (lf 1134996725959720976) (lf 111063023042630) (lf 4630683653)) (node (lf 12349415590) (lf 1080958476085461016) (lf 12349415590) (lf 12349415590)) (node (lf 1108007568553951382) (lf 9298113878533520130106) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 14020102025499227619436) (lf 76970377445384) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1140973579) (lf 94568939175980) (lf 1140973579) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 954848888547098652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852630117) (lf 12819300360) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 115458116829196) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248530) (lf 963877535123947578) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 68723570860085) (lf 1080956277062369320) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584210991) (lf 12348809252) (lf 7584210991) (lf 7584210991)) (node (lf 3178813) (lf 945837291111759892) (lf 3178813) (lf 3178813))) (node (node (lf 221199) (lf 756683905859649552) (lf 221199) (lf 221199)) (node (lf 7315431437) (lf 7822257252446690033710) (lf 7315431437) (lf 7315431437)) (node (lf 139104933028053) (lf 122607492448306) (lf 139104933028053) (lf 139104933028053)) (node (lf 3285391) (lf 11408998442) (lf 3285391) (lf 3285391)))) (node (node (node (lf 22541666230281) (lf 117658683621400) (lf 111055641034820) (lf 22541666230281)) (node (lf 8633859947400709554314) (lf 1116994970222805016) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16846119067) (lf 117654187327552) (lf 16846119067) (lf 16846119067)) (node (lf 1007735) (lf 4697915400) (lf 1007735) (lf 1007735))) (node (node (lf 13892968591) (lf 810743601377476654) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412501) (lf 1116978477548437532) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577781927) (lf 129757338238984) (lf 16577781927) (lf 16577781927)) (node (lf 3490073) (lf 76972793757708) (lf 3490073) (lf 3490073))) (node (node (lf 10330320810210796666888) (lf 136350381572160) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 95509714816837451367415836) (lf 9297942734051098345516) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13577380161132323242088) (lf 129749620613156) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3162439) (lf 491556) (lf 3162439) (lf 3162439))) (node (node (lf 8191210140627507527822) (lf 9150359758868735950864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1695889) (lf 1135002771931267118) (lf 1695889) (lf 1695889)) (node (lf 8121147479) (lf 6375899196) (lf 8121147479) (lf 8121147479)) (node (lf 3424633) (lf 13557497930) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11476787339) (lf 878304192388087836) (lf 11476787339) (lf 11476787339)) (node (lf 11068532865973856059404) (lf 138546787385368) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1827031) (lf 9150666037728258162766) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 12348588040) (lf 2023615) (lf 2023615))) (node (node (lf 3422773267) (lf 95663954616366) (lf 3422773267) (lf 3422773267)) (node (lf 11437260579116744491030) (lf 6862963506918730334248) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16040943819) (lf 945832893937762316) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 81370840072212) (lf 3260709) (lf 3260709))) (node (node (lf 12550643867) (lf 119859854442586) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 1135001672419295276) (lf 581699) (lf 581699)) (node (lf 8255332403) (lf 1062954526829281322) (lf 8255332403) (lf 8255332403)) (node (lf 3277139) (lf 12348604452) (lf 3277139) (lf 3277139))) (node (node (lf 352291) (lf 837748699823554576) (lf 352291) (lf 352291)) (node (lf 120410953392339) (lf 1116991671687970868) (lf 120410953392339) (lf 120410953392339)) (node (lf 1693423836756623464) (lf 129755190755396) (lf 1693423836756623464) (lf 1693423836756623464)) (node (lf 3539327) (lf 15838576708) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597579) (lf 89619861864464) (lf 1098976173398753330) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954848888546885656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916693) (lf 131948912312374) (lf 14295916693) (lf 14295916693)) (node (lf 16980598971) (lf 1062964973599031378) (lf 16980598971) (lf 16980598971))) (node (node (lf 95118293049483) (lf 927833887449874467) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 783712101364776988) (lf 131403384938639) (lf 131403384938639)) (node (lf 1892515) (lf 134153237332063) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 101164465291276) (lf 3187075) (lf 3187075))) (node (node (lf 46732801155093) (lf 13086752822) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260109995) (lf 7822230227550390878248) (lf 138001260109995) (lf 138001260109995)) (node (lf 139104396091565) (lf 1062954525352886292) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162419) (lf 101165002440724) (lf 3162419) (lf 3162419))) (node (node (lf 10537361557) (lf 79171279847440) (lf 10537361557) (lf 10537361557)) (node (lf 58829979607051) (lf 981879283209945132) (lf 58829979607051) (lf 58829979607051)) (node (lf 68727329169461) (lf 852063) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539297) (lf 93469628776486) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1105927) (lf 107213926793240) (lf 129754720993384) (lf 1105927)) (node (lf 90068884532267570048622626) (lf 954858784151683096) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16644751572) (lf 9298239979323086733370) (lf 16644751572) (lf 16644751572)) (node (lf 14020102025498824900668) (lf 81366276538376) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 3154239499) (lf 107213926957100) (lf 3154239499) (lf 3154239499)) (node (lf 133602810945683) (lf 837755296893321244) (lf 133602810945683) (lf 133602810945683)) (node (lf 7852564517) (lf 6375899144) (lf 7852564517) (lf 7852564517)) (node (lf 3440913) (lf 828760197366693900) (lf 3440913) (lf 3440913))) (node (node (lf 1237015) (lf 1116994973108994106) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 9298086847040151207976) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175194347) (lf 6375899172) (lf 16175194347) (lf 16175194347)) (node (lf 3375425) (lf 9002920916466635718676) (lf 3375425) (lf 3375425))) (node (node (lf 86441664369572614215221262) (lf 7822176171160722800656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 182526178525196) (lf 9297996778346138517550) (lf 182526178525196) (lf 182526178525196)) (node (lf 139104664461525) (lf 1062972119552196658) (lf 139104664461525) (lf 139104664461525)) (node (lf 3457393) (lf 945857088226738218) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1006739467) (lf 13087014936) (lf 1098989367538040900) (lf 1006739467)) (node (lf 33538124898341) (lf 119852807749656) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698586269) (lf 1135026961187029056) (lf 14698586269) (lf 14698586269)) (node (lf 909407) (lf 11408850952) (lf 909407) (lf 909407))) (node (node (lf 10035172900632860393480) (lf 837765199141748782) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64324987297813) (lf 954848889352650780) (lf 64324987297813) (lf 64324987297813)) (node (lf 66528037642281) (lf 122604942032908) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 1098955282677530636) (lf 3440925) (lf 3440925))) (node (node (lf 1261025489527668744) (lf 963883583041880142) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 516155) (lf 7600869300864496861228) (lf 516155) (lf 516155)) (node (lf 1657395039200723048) (lf 12819152934) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3342663) (lf 14093533220) (lf 3342663) (lf 3342663))) (node (node (lf 4362346525) (lf 783705504295010320) (lf 4362346525) (lf 4362346525)) (node (lf 1728595) (lf 98962489393204) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 12818645052) (lf 16712130803) (lf 16712130803)) (node (lf 3187075) (lf 16376070260) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 129753983303820) (lf 6862945485923151052828) (lf 129753983303820) (lf 129753983303820)) (node (lf 1585337444088922144) (lf 9150666041026793046100) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2105473) (lf 115454224400392) (lf 2105473) (lf 2105473))) (node (node (lf 10403094675) (lf 1116999921649516590) (lf 10403094675) (lf 10403094675)) (node (lf 136901614280873) (lf 7895981175048344272936) (lf 136901614280873) (lf 136901614280873)) (node (lf 15772246187) (lf 105013292859412) (lf 15772246187) (lf 15772246187)) (node (lf 3211559) (lf 9932603412) (lf 3211559) (lf 3211559))) (node (node (lf 12550627467) (lf 131952334995552) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 837764095133827116) (lf 1728707) (lf 1728707)) (node (lf 16443662547) (lf 1564856) (lf 16443662547) (lf 16443662547)) (node (lf 3408215) (lf 134152767569956) (lf 3408215) (lf 3408215))) (node (node (lf 1466531) (lf 79171280175120) (lf 1466531) (lf 1466531)) (node (lf 133605361344659) (lf 8855392017465150701620) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130745) (lf 111063492804678) (lf 16712130745) (lf 16712130745)) (node (lf 107214463729699) (lf 115462277578826) (lf 107214463729699) (lf 107214463729699)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878287698908119056) (lf 134154512400466) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 954842292282884112) (lf 1368103) (lf 1368103)) (node (lf 8929206034056095482002) (lf 1116991671688233012) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284664) (lf 12818645062) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957189) (lf 1116999920441557020) (lf 1140957189) (lf 1140957189)) (node (lf 25841409253391) (lf 9297915703657241051164) (lf 25841409253391) (lf 25841409253391)) (node (lf 942183) (lf 1135039055815114848) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 111057654333448) (lf 8658034801) (lf 8658034801))) (node (node (lf 12013756563) (lf 98966985769012) (lf 12013756563) (lf 12013756563)) (node (lf 136351858458792) (lf 9297933724652820332584) (lf 136351858458792) (lf 136351858458792)) (node (lf 8389533805) (lf 14966489108) (lf 8389533805) (lf 8389533805)) (node (lf 3244331) (lf 9932963860) (lf 3244331) (lf 3244331))) (node (node (lf 33537051025429) (lf 1117024659922944112) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027736550504854511682) (lf 954857684640202796) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846315699) (lf 778308) (lf 16846315699) (lf 16846315699)) (node (lf 3391835) (lf 111055641018404) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 981891930814890000) (lf 134152767569980) (lf 1409359877)) (node (lf 57727112241189) (lf 954855485616750616) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416725) (lf 1080966172667019322) (lf 16443416725) (lf 16443416725)) (node (lf 16846119099) (lf 134153237332072) (lf 16846119099) (lf 16846119099))) (node (node (lf 6346382602072256233604) (lf 981891932425502760) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959233624260750) (lf 6862999529118679597084) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1597603) (lf 12818087944) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 1098955282677268492) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 13087014966) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 92365419626536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135039063399415980) (lf 105014769303588) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3359031) (lf 1098959680723976212) (lf 3359031) (lf 3359031))) (node (node (lf 10537312397) (lf 702640710331105296) (lf 10537312397) (lf 10537312397)) (node (lf 981897982089117834) (lf 9298276000423524368428) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 112434676557187076642734132) (lf 105015709941810) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (node (lf 3309923) (lf 11140644902) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4765048839) (lf 102265520603160) (lf 134148203774012) (lf 4765048839)) (node (lf 129204361732267) (lf 954862082686615576) (lf 129204361732267) (lf 129204361732267)) (node (lf 12765696389844703002650) (lf 1117005965339246656) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249050869) (lf 945837291111350280) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956871) (lf 94564442800163) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376418857106) (lf 9150422815860589019164) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7449944167) (lf 111057050353672) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 945857086213472268) (lf 3178773) (lf 3178773))) (node (node (lf 3691175955) (lf 117660831105088) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311901) (lf 1116985074618466344) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943791) (lf 111057050353700) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 11140382756) (lf 3522881) (lf 3522881))) (node (node (lf 1826977) (lf 9150341744470226436112) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339945998) (lf 1135002771931004974) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298276040563618382004) (lf 12819300420) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3195253) (lf 11945869362) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2885902347) (lf 878294296783290396) (lf 945866979402203210) (lf 2885902347)) (node (lf 59926403964941) (lf 1117005965339246616) (lf 59926403964941) (lf 59926403964941)) (node (lf 16913219740) (lf 1135039055815114816) (lf 16913219740) (lf 16913219740)) (node (lf 2105567) (lf 573448) (lf 2105567) (lf 2105567))) (node (node (lf 9731956877) (lf 107214061174830) (lf 9731956877) (lf 9731956877)) (node (lf 134702591025301) (lf 1080949679992864796) (lf 134702591025301) (lf 134702591025301)) (node (lf 7315742763) (lf 105015709630476) (lf 7315742763) (lf 7315742763)) (node (lf 3440927) (lf 9003074034455920082956) (lf 3440927) (lf 3440927))) (node (node (lf 6107127827) (lf 1135020368882270286) (lf 6107127827) (lf 6107127827)) (node (lf 1441187619047702560) (lf 9297969755648862617644) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990771) (lf 105015709876266) (lf 1990771) (lf 1990771)) (node (lf 3457357) (lf 97860561813540) (lf 3457357) (lf 3457357))) (node (node (lf 4362346513) (lf 9297942718657935556624) (lf 4362346513) (lf 4362346513)) (node (lf 63228026216531) (lf 9297996781644673400884) (lf 63228026216531) (lf 63228026216531)) (node (lf 1117028513516142806) (lf 12818366532) (lf 1117028513516142806) (lf 1117028513516142806)) (node (lf 3506557) (lf 852028) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1335429) (lf 783715955024183312) (lf 101167015624754) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1116971880478933008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327135158293) (lf 1135009369000722486) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332443) (lf 134153237332038) (lf 8255332443) (lf 8255332443))) (node (node (lf 24740957888517) (lf 107213658439720) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 7600833263271384809500) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1925349) (lf 105012756471820) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 666609713080860684) (lf 8657969217) (lf 8657969217))) (node (node (lf 1220629) (lf 981891933230809140) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 7822203205952626606120) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389500973) (lf 122605479165972) (lf 8389500973) (lf 8389500973)) (node (lf 3391789) (lf 801722102096216084) (lf 3391789) (lf 3391789))) (node (node (lf 85835946946058649289785356) (lf 702640708586242064) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1663051) (lf 1116987273641459756) (lf 1663051) (lf 1663051)) (node (lf 68727597867123) (lf 1826886) (lf 68727597867123) (lf 68727597867123)) (node (lf 3318163) (lf 134148203773988) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 1080971122617221136) (lf 12348883012) (lf 2483134469)) (node (lf 12349415590) (lf 94562295316504) (lf 12349415590) (lf 12349415590)) (node (lf 16577650899) (lf 9298086856935755857978) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558077) (lf 76968229961736) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 774704907278172292) (lf 1080971124227833896) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 63225878470707) (lf 8855247889082935050268) (lf 63225878470707) (lf 63225878470707)) (node (lf 7852597349) (lf 778248) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9395798028) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 138551552344118) (lf 117110136348821) (lf 117110136348821)) (node (lf 68723839311931) (lf 8855274917277769089064) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211051) (lf 105015306240036) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 81370840334356) (lf 3359035) (lf 3359035))) (node (node (lf 270351) (lf 6346436645261274316816) (lf 270351) (lf 270351)) (node (lf 7315480645) (lf 95661807026222) (lf 7315480645) (lf 7315480645)) (node (lf 139104664576181) (lf 97862910771250) (lf 139104664576181) (lf 139104664576181)) (node (lf 3309929) (lf 91266444918822) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13745036271623) (lf 4496818200) (lf 1098989367538040892) (lf 13745036271623)) (node (lf 129205167055019) (lf 102258876825624) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569883) (lf 1080980466318344256) (lf 14698569883) (lf 14698569883)) (node (lf 1056887) (lf 12348325896) (lf 1056887) (lf 1056887))) (node (node (lf 13892706443) (lf 1116987276527599660) (lf 13892706443) (lf 13892706443)) (node (lf 64325524299827) (lf 981870486714056732) (lf 64325524299827) (lf 64325524299827)) (node (lf 7449927751) (lf 6980100104) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 76970377838604) (lf 3375385) (lf 3375385))) (node (node (lf 14429642887) (lf 131952334995520) (lf 14429642887) (lf 14429642887)) (node (lf 68723570745373) (lf 6862972516317008347180) (lf 68723570745373) (lf 68723570745373)) (node (lf 8855513644349823500462) (lf 122609640030244) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 11408850980) (lf 3260741) (lf 3260741))) (node (node (lf 1826971) (lf 6862963493724590800912) (lf 1826971) (lf 1826971)) (node (lf 16040714383) (lf 963865984212058158) (lf 16040714383) (lf 16040714383)) (node (lf 2023543) (lf 111063493705802) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 1507388) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10403029131) (lf 878300893853155356) (lf 1099008059235991656) (lf 10403029131)) (node (lf 59927477723149) (lf 119853210615832) (lf 59927477723149) (lf 59927477723149)) (node (lf 778327) (lf 981897974907617358) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 16375513096) (lf 2056383) (lf 2056383))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 134152768102548) (lf 9298239962830412316700) (lf 134152768102548) (lf 134152768102548)) (node (lf 16846266603) (lf 105012756267020) (lf 16846266603) (lf 16846266603)) (node (lf 3178789) (lf 81368424153108) (lf 3178789) (lf 3178789))) (node (node (lf 85232590957988797898440714) (lf 117660831187030) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1441222253865320480) (lf 963864884029079596) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852679219) (lf 909832139498405930) (lf 7852679219) (lf 7852679219)) (node (lf 3490127) (lf 1098976173398310948) (lf 3490127) (lf 3490127))) (node (node (lf 10805805200) (lf 79169132609552) (lf 10805805200) (lf 10805805200)) (node (lf 102158438002440724053245970) (lf 981883680853590068) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515496) (lf 122609640030276) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 3408255) (lf 13556596804) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597575) (lf 107212047826960) (lf 1098976173398392882) (lf 1597575)) (node (lf 127004935774343) (lf 774704900767711256) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443416787) (lf 138546787123254) (lf 16443416787) (lf 16443416787)) (node (lf 16980599027) (lf 1098989372571549770) (lf 16980599027) (lf 16980599027))) (node (node (lf 80999653353768227677749252) (lf 92369916002344) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 9150359765465805717532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925351) (lf 12818571334) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 7453151215494289850380) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944596496389) (lf 1135014320561684532) (lf 15944596496389) (lf 15944596496389)) (node (lf 94905178124558541550600218) (lf 6862999535715749363752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139104127639725) (lf 909808494965243924) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440943) (lf 9002812830075578630164) (lf 3440943) (lf 3440943))) (node (node (lf 10478020865789331144716) (lf 79168461275152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7181393995) (lf 8855392013067104190508) (lf 7181393995) (lf 7181393995)) (node (lf 68727597867093) (lf 14094426194) (lf 68727597867093) (lf 68727597867093)) (node (lf 3473761) (lf 1098993765584617508) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630814725) (lf 107212852920344) (lf 111063023288394) (lf 4630814725)) (node (lf 1507497) (lf 1116987273641295896) (lf 1507497) (lf 1507497)) (node (lf 1761493) (lf 1080966172667281466) (lf 1761493) (lf 1761493)) (node (lf 114852675792889672658419772) (lf 909804095508938760) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1140973575) (lf 107213926875180) (lf 1140973575) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 85768349859868) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7315693637) (lf 12348809224) (lf 7315693637) (lf 7315693637)) (node (lf 3457291) (lf 9396092940) (lf 3457291) (lf 3457291))) (node (node (lf 954862087049461892) (lf 102265520914490) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 33539064438813) (lf 1116985074618204200) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449960527) (lf 12818284580) (lf 7449960527) (lf 7449960527)) (node (lf 3277117) (lf 1098959680724058132) (lf 3277117) (lf 3277117))) (node (node (lf 188431) (lf 6862945479326081286160) (lf 188431) (lf 188431)) (node (lf 182526178574404) (lf 837765194645454894) (lf 182526178574404) (lf 182526178574404)) (node (lf 139104933028021) (lf 909824987639660594) (lf 139104933028021) (lf 139104933028021)) (node (lf 3375473) (lf 11409358890) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061023700435124228) (lf 117660831105048) (lf 129749620408388) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 1135009369000722456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 138003407855819) (lf 119853210615872) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007727) (lf 134148203511816) (lf 1007727) (lf 1007727))) (node (node (lf 7600842263877932630150) (lf 878300895061114926) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 1134992876326354972) (lf 33538661720085) (lf 33538661720085)) (node (lf 135255904018598) (lf 134153237331976) (lf 135255904018598) (lf 135255904018598)) (node (lf 3277083) (lf 1062926485121630220) (lf 3277083) (lf 3277083))) (node (node (lf 1261025489527685140) (lf 136352529055808) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 95509714830349899516968988) (lf 810742494550982700) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 13577380161132323242088) (lf 129757338239012) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 557092) (lf 3211591) (lf 3211591))) (node (node (lf 1318945) (lf 9297933711458680799248) (lf 1318945) (lf 1318945)) (node (lf 16174932113) (lf 9150666020136072118318) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 12818366524) (lf 8121147447) (lf 8121147447)) (node (lf 3449251) (lf 14094368850) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13624270987) (lf 89620667170844) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 1135039055815114776) (lf 130303739125901) (lf 130303739125901)) (node (lf 1827023) (lf 981901273442500692) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 111063023042568) (lf 1958111) (lf 1958111))) (node (node (lf 5570453523) (lf 107214061436974) (lf 5570453523) (lf 5570453523)) (node (lf 11437512784544503578662) (lf 774711499179786280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040943787) (lf 1062954524816015372) (lf 16040943787) (lf 16040943787)) (node (lf 3309861) (lf 1098959680723779604) (lf 3309861) (lf 3309861))) (node (node (lf 14698127515) (lf 1080983770423492698) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 837764092986343468) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 1062972119015325738) (lf 7718199347) (lf 7718199347)) (node (lf 3342675) (lf 111063023042596) (lf 3342675) (lf 3342675))) (node (node (lf 417827) (lf 9150422809263519252496) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 1135006070465888308) (lf 133605361377491) (lf 133605361377491)) (node (lf 1693423836756607080) (lf 129749620613188) (lf 1693423836756607080) (lf 1693423836756607080)) (node (lf 107212047671312) (lf 16375513156) (lf 107212047671312) (lf 107212047671312))))) (node (node (node (node (lf 1597587) (lf 79169334018064) (lf 12348588092) (lf 1597587)) (node (lf 1035920284480454790) (lf 85768349646872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 134704470319253) (lf 1135039055815114806) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315739) (lf 1062964968028889170) (lf 16846315739) (lf 16846315739))) (node (node (lf 86321394720901) (lf 927833887450095656) (lf 86321394720901) (lf 86321394720901)) (node (lf 855780147877691534) (lf 783712103512260636) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1990891) (lf 105012755791880) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 76969840771084) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 113262784528438) (lf 46732801187861) (lf 46732801187861)) (node (lf 855786745484361882) (lf 810740298346299432) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139104127590573) (lf 1062930883168428052) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195187) (lf 909828289731313684) (lf 3195187) (lf 3195187))) (node (node (lf 10537361549) (lf 1080943082922508304) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 1080958476085887020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434676557187077582389332) (lf 1826920) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3162467) (lf 97867675353126) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1006706695) (lf 95668450738200) (lf 111055641018428) (lf 1006706695)) (node (lf 90068884478223274941366282) (lf 95663954444312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794139) (lf 9298276008120105762874) (lf 1794139) (lf 1794139)) (node (lf 139105067245805) (lf 9932275720) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5301723147) (lf 927836092177694764) (lf 5301723147) (lf 5301723147)) (node (lf 837768498751226002) (lf 7600896313666168111132) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6778560549) (lf 14965833736) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 801717703512834060) (lf 3457297) (lf 3457297))) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1677910035) (lf 1677910035)) (node (lf 35738221977629) (lf 954855486422417448) (lf 35738221977629) (lf 35738221977629)) (node (lf 16175194343) (lf 14965833764) (lf 16175194343) (lf 16175194343)) (node (lf 3408193) (lf 945837292588253204) (lf 3408193) (lf 3408193))) (node (node (lf 1319067) (lf 7895963147455695224848) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 954858784151830574) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 1098983324385181746) (lf 139104664461493) (lf 139104664461493)) (node (lf 3482023) (lf 1098979475557613610) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1812045835) (lf 131954482479128) (lf 115455700910148) (lf 1812045835)) (node (lf 24741897609229) (lf 6442975256) (lf 24741897609229) (lf 24741897609229)) (node (lf 16980336797) (lf 131948912312384) (lf 16980336797) (lf 16980336797)) (node (lf 115457138689183988937637950) (lf 11945787400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1224988445433233416) (lf 837765192699297838) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11363716799950764670996) (lf 8855392004271011168284) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 13282196226605860044900) (lf 860280996711710732) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 909804095509413900) (lf 3473693) (lf 3473693))) (node (node (lf 1269787) (lf 981897981551394894) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 7822230229749414133804) (lf 516151) (lf 516151)) (node (lf 1657395039200706664) (lf 12819185706) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162443) (lf 852004) (lf 3162443) (lf 3162443))) (node (node (lf 6509830173) (lf 7895990169053459496976) (lf 6509830173) (lf 6509830173)) (node (lf 50033618231379) (lf 837768491032854580) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 129755190755388) (lf 16712130791) (lf 16712130791)) (node (lf 3219847) (lf 557116) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1155085) (lf 981891931620196380) (lf 1155085) (lf 1155085)) (node (lf 129753983303820) (lf 756690503600504860) (lf 129753983303820) (lf 129753983303820)) (node (lf 1585337444088922144) (lf 9298239993616737894484) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 6979878920) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 12416614568) (lf 8043555127638289121320) (lf 12416614568) (lf 12416614568)) (node (lf 9224444023324234301610) (lf 122605478903828) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227943) (lf 9932668948) (lf 3227943) (lf 3227943))) (node (node (lf 14698111115) (lf 131954482479200) (lf 14698111115) (lf 14698111115)) (node (lf 6778691653) (lf 8855274919476792344620) (lf 6778691653) (lf 6778691653)) (node (lf 16443662515) (lf 1827000) (lf 16443662515) (lf 16443662515)) (node (lf 3424599) (lf 4563894308) (lf 3424599) (lf 3424599))) (node (node (lf 88255274414894044227608610) (lf 1080943082922835984) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8929206034056162730178) (lf 9298113875234985246772) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17249018101) (lf 111057050353734) (lf 17249018101) (lf 17249018101)) (node (lf 13086670883) (lf 13556842570) (lf 13086670883) (lf 13086670883)))))))
set_option maxRecDepth 524288 in
private def p28562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdec87750f18b1243c286ac37b21a942c625c90b0a1bf0dec86f413b86ca04ea150c36505410a9e1b282a687a311dc1e8425183f6094212ac1fb04a9094e0fd8252875b0dec1d643a786f60e9a1d2c37b074917360fe85cc87ff0df41ff432786c60c9a190c36306410c7e1b1831e843f07e410f421b83f2086a110c1f90441095e0fd8256857f07f415f42c383fa0b0a203c37d080d10061be8400843307e410c443588ea10d2163c1fd058d0b060fe82c0858b07f4162425983f609621d4c37b07510eae1bd83aa880b0df4202445988e6116288ec37d2239442e0fd910a894f129c89250c583fa43128b5c15722d31e54368c7d70da1459e0da818ea2cb113c0ea5163806a0e023c1c79b0f051ca63eb8728a2c301240ea515f8a8615928aec243063d456e0ba81a8a2b3168c8abc38122ab1d443e55153884604d28a8c6cb0f95453e289851909510a7633d829d03a945360fe861d0c2e0b1a068c0d1019a00821c0c3730701452e24d801704394526235869108f94506348811b1dca43948a05147865a44e2201c37d080545161a19138a2870d94064813aa2830774196913f82c2064a82fc411081e417a89ecee52277077c3ce81930dc71d24371513983d644aa89bc16d0c2a0f7c22351358c3a0c82899c24f064112062358480a26314fc29e84a8a25f1e543eac7d70fa93b9623581df08f9219e433889b1156224c196912a97030ebc1da8ee4958f0dcc01a81230e0e0e02201c58908052a5e5c08ad5158e0cac54b512d82e602740d450518d2a147432650079e4e414420690469da73fdc785840d200d100e08584029d273b4c749840d1d9d44ae235869108fa44a686886aca22f0dec27e84a89703445c5c7832d1701449e5398b4700aa283a892c49b002e087a191c36306451c2e39d870aa2470404202512188ea10f288fc2c7004209340be8324a23b11cc23a83fea2371354269867aa233090c19042b583ee0ad288bc337068630a288ac26f1d35444e1be81010805444630e8322a1931a54864507786fa100a3afc7af0d671e3c35946738cea19cc83b47138ebe1c4a887c0b905250c961b18324a21b0d8c30e8324a21713f403e8256854b0d9415251098962138a883c54b0a8e12a2882c1f500c20902881c4b107011f3e0fa806904811d463c787508d971e3c36547078ea61b3639d86cc8dff047c0c946bf83d21a34235853506c202e418487910f2e1fb43df86e50e261fac35f87bd22020a4c07080e30ab6157411c84cd0082018401284e7095a090438487070f1e1f3c35387a30dfe001c2458211028e17640de865f02be182419251018a6a0d8405c8290a1ff1f843f187b886db1a0c1ad81eb068a0db21b5c68506d543f6235868d08fd38b6051809d1c5a012401050fb8972139c0fa8061216208fc87cc7030ddd43de87086930cf543d6034823e8e3b1f7438e50f38a16141c5d150f18216101a17cc35f05f11ac6358874ca19b0d6c86650ef80e60e9a876c4750a5600840b881d4a1d71cf4874c7ed0e25439e235847f032243963c990e38fc61b6a870c6190c2e12a2058c4f50a9d02b6056800b016108760fc821ca1bf01cc1d450dd89f20ea41d2801b0c3e12a286dc1630891436629a855ca1af14d41048292a1ab01cc1d550d388d607ac866847f21a31d143ccc79b0f31433e1af90cd83d60dba865c039212a0082864c53d0cf5431e23983630c4e19ea862c58902160b0a861c2d5082203bc09250c18966080a85fc225217b080485dc0570fbf1bc4358c7df0d6142e60f886ef0e961eac10183810b36138a85bc61d0cf542d61158200a1671a743a550b183e200bc1368204a15f07c416c825d040942b6053819b034207523d9c7cf0f6542ae16c86330b491a9635287c90b4942a620780f10249429e25e82dd040942960ef81bd08fa1b943f68790a147049437a86c98f6a1b22850c1450baa056c2fa909f8daa1e6c3ec509d884a04d209dc543054904d609d800d0269426e1bd84fd00fa0ea284cc4a90a9e15ec33d509581fa03ec0ea46fba12a1bea151c3650545425e23b854d07a138b60cd81a1013a075407d81f9015200840cd81a11c5940e60fe82e520711d6e3c7875a8ebf1fb43db47558fba1d7a34ec69d0ea942563ee87aa8ecf1efc3b347038fba1c0a3bac6a50ee91eb6265838a8eaf138c350c6a10f591c8635287208e3f1a843ab46fd8dfa1f7c38f5093805600a47ab50918fbe1bf214fc365053d423e3ee86faa11b1f3c383508b899a138a844c1e508d6015423f908781ca42163cb90838f7e1afa295c14d029e0082293c52b091e149a840c50f011a0eea356c35b06d91aae29a868d08da02e40f4847f0f221e5c35686ab0f0a1afc3de844901c20ecc2ad45cd85c203fc16145c78b9a12442e3507f9d5209b47dc507d9d363d841338f4ea0f70cc4611503981fe15fc161502ba0f640e41da902aa0f70ecc1d89030a0f30dec83c904d207f0ed481f507987660ec482246678cd2199c83bc19d03460752100c1f1040141ce0fc849904413afe75f8e9f05a63b62808cf5505a63f1a7b2d07320220b3c16c8f64a0233df41659010a0eb3d4c16c8fdca0e73dc480782d3204d3a3e0248e2d8096075209cc039027100b60168e2d004a00a47474e2d805a38f40178e2c805b009c01680331c5d41c6132826b1e9d) (ReplayFast.packedGroup 6 0x1a0c89291710f2e195c86440a78072029a929c2450545494635086e8a49f090c8bfc0d522fd1c263538708a49b1a843a6524b840e08d2924d16f0901491e0618239241d49163a0836ea48703fc09b524183020c8a91fc48f093e17228c2d185078d48f608d8190a477120491cd08523f148de3c38792a46b015407152338d5a0654918c6e10e8948be05d80e0a3b7476c1c0522d8a0e48028dec66d237948ae3bd8791090143b6121910c8e43027c87646a3828204fc15a87210d4548a60878156a44f08e48f8c16123e105c60b8817300414896280827aa3e30cec8f852238286056a3b5c7870ed548860ad91dfa3be038a90fc175221947063428345238148761218278980f08ec7da4bf5980e2fd490dc6910fe948661d88ff4a42f178c33d52158722484e29d83c6a423160c33d520f8a760a42906c20324124422905c4e324131a84378520789f60962902c6250649480e34d86ef0409480605c8535220547fe12191bd039644328fec161065a06528fdc34706d546168c280e0a38f076c86d833b238d47e605c80e0a3ef1aa43c8847aa3eb1e5c3d490830f2243a405c853521b21f8411480e2a3e719b419251f18c1a0c5a8f7c4f304a547b603f83baa3d71a148f4c6ad0c76479e3d3873ea383079c04691c0a3cb12048b4815aa2e31a348b89124a3c7081c11851e1853e0a942a38256a3bf1b4435e51dd8406476e37c8752a3b3421424051d7a1d21aea8eac615072211228e9c0c3079147463138458a39f046c0ab51cd8a3612a28e5c0a1013600821fac45907ea11a28e4c14b0859471e0b081df0f26438c0458194a33314cc8cc51c5817247028e1c0390151470635691a301c146ee29a91baa37f03248dec243054546ee8d391910ab54636283868102c6182c1c8863b231a11228dcc63b236f1b8c3f451b582da185418b51b382da11228d8c23904f946be341850f22e546b60a2815aa35714cc1e351a98c1611228c6c73b0fcd157e8c6855a8ab3157c3288558a34f07748d2c68f0d59468e3608744a3430324151519f8d221ab28cec7990e31466e0649180a33302ec1e351978f5215728cac1610329464e0ca90e5090146463a387c2a31f1a6c3a5518da30e12028c5c6d50e8946260b1860b07be111a8c3c7990f8146163b486baa307032412191818a860a8a8bfc54d054545f629d8292a2f71b34372517980fe140413e46c381c61b0c2ae51778eea1d3a8bac60b088d45ce24091718c7645be3d38792a2db44948aed08501c544de1148f5ea2671d4436d511f9fb63f441da8eaaa10f07a404690870901446635386daa22b421c892510f837a1e7a881c0e10ab61b0e36187c2a1f712ec8ac50f58c161efa873c0bb01c543767ab84bb1ec5436e3418480a1a7102c77f47338e661a0c867c799090143263d4855aa187150c15050c18216162416246bf86c61afa85fc1fd223d38b601c8e2ca17312ec85c429d86ca0a72856c0392159429623590a4a15f077c87350ab805242fa23ec68908f9429e25e90aa8feb0d6c86947f386c645723f8c46d226d1fbe1b291328fdb00ac88147eb8c3243223f1c26b22291f861b0910e8fbb0d9488c436b86b60daa3ebc26d21f51f2627590f48f7f11b486d47ad86ea1eb23dec033214d1ed625e90ae8f3707c4860478f8d22433a3c5c37b21b91d2601a90c2856307dc158436f86b60dba148c361052108f60fa823c848307d4120423f83ea08fa1cfc377073d0e1e1ba8386871b0dd41c642fb86be0bea108c1f30421083e0f9820e85270d84149428d86c20a3217bc35f05ed0bd61af82f4852b0d8414a428f86c20a3a101c1f1040507fe0f881fe840b07c410242b783ee0ada159c1f705650da61ad836886cf0d6c1b343ef86f20fba1c4c37507110e2e1ba838a87d70de41f543f386f20fca1f6c37907d911162368444889311b422443c788e20f1a221c46d08851b163a486c48e8f1d243a3472d8e921cb238dc7490e351b0e3a486c2837b1e6c0de46e18f361b823b7c79b0edd1cee3cd878a8d831e6c36046d58f361b52003c73b000d1be639d86f88d6b1cec35a47238e761c8a353c78f0d4d01ae3df806a8f531efc3de476d8f7e1db2388c7bf0e211de63eb87788e4b1f5c392477f8fae1dfa3d3c7e30fc11e1e3f187868ecb1f8c3b247318fc61cc2387c7e30e1d1bb63f686ec8d531fb435440f98fda03e23c2c7ed0f091dee3f6877a8ed31fb43b4472f8fda1cba393c7ed0e4d05be3da816e8f4b1ed43e447378f6a1cda373c7dd0dcd1a6e3ee869a8ee31f743b8465f8fe2197a3d1c7f50cbd1e863f7865e8f3f1fcc32f46ed8fd6197a245c7a509151bae3d1848a8dd31e8424546e78f3e122a372c7a909151b6e3d3848a837b1bac0de46d78dd206f2362c6ed03791ade37381bc8d531b940de416f8dae05ba07cc6c501f101ae35b806a800f1aa400346a78d4e001a351c6a3000d1a7e34f80068d371a6c003447f83be11ac23f87930fc61b6c0b081930fc2183431c87910fda1cbc16a831486330d7418c431586ba0c5218bc35d062d111e2368446885711bc215442d88de10b21e2c47107890f0e23883c2879311c41e443f186f20fc223cc46b08f111ee235847aa29307ac8a4513586c644d288bc1fb222d44461b19110a2470df4891512583d243f2866c69121991f3e27587cea1df)) (q (ReplayFast.packedGroup 6 0x88424c82c701fe086411192f905924ca464f8d411c024c8468853299aa6387468e9321806e1e6c978c40d23b5327e1b18365044212641638019098a125c10c8223059234ac1b981f1006e1e6c37786f70de235a434e87510d420ebc1c084e11b22140c1d48c9f0dce0efc1f08386a21735ec713c36306ca388e16082bf093237d600a82209bbb0d8c6fc92f11b5935161b18db325e2383a68dc3631be235447138e231b7200dc97c857f05820b9470c82c91a363774206826b2605106e20d8d9a999701c412c441b883634ac6c28da1075e36449928ccb09ce357a665c3af1b2232542b3857706ca327c11182190436004c24b8ccb19b7112c1d54c9fa64a00dc1b28cab1996098410086f70ea20e041da84092642327a64ac3af006e0dcc64e81f706c61ba4372871f0df23314111820104b6098464a910b195533161b28219043600f40098497198233141d483bf0f5932762658cc0992b19bc1b1867906ca096c64a849709fe08840098250992b0d8c1b2825b04c2094c6af441b83ee0d8c1b28c95044608ac10c821b1a7635046ac8d53007a004c24b8499098a0dcc12c8d2709ce0ebc6a283a9077e1eb438f841b0dd1325664e8d8b192a34ec6a983af1a8a132c1ba81f7264a349c2738df50db6159c20dc5771a960d941da8cdb08364c862258073080a0eac00a9185892e08826fad3251a4e139c01584cb00860dd40fb875b0ea21eb41c68381077e10a420493110896352c21e85770bd21b9c3d592da9ad300ac1da83af23093256265804306ea19e40e98359005235a464a8df526524c8437b86f11ad61acc350932500ae13841e880d90aa20f6a994c79b25d70b2c6e94ddf8052132c3a9874d0df21a843cd84e3059217a41808d7c9ad300a4265804306ea35a43f6874b0ea61d3434e86b50df21a843d6805900ae080427084e303c202ec04686870a1614cc8814d698052010c20492eb1bbe0ed41d791850f36080416582611ad1461626580430dde1bdc378869d0d661a843d6805900ae13840f080bb0aa646126efc4090052132c02193270d3a0e342148ddf0de21a8427185e90879377e3cd82cb1bbd4c9e01484cb0dde1eac3cd84e3059217a41808dd0a5d7132c1ba81f706c60d9497593251c260ec467b92df00e2096c12c820109ca125c24f86ef04421a743738015071a15dc21490771c394c961b18365264713f403e8258a5d70ed41d792eb00e201f467852eb86c60d9412c84fd1b2132761b1835906ca37e47078c9d1ab238a41b98037264235e41da83af19f2385c03992eaa643132c02181f709ce098410086ef0dee1bc434e86e70d661a843d6838d0aee15d42b9805909c2138c29992b70d0e1e0c3cf531f80520b4c3cd531d89960dd434e86e70f5a13ac27383bf0752384a928d25109c549f6393927ca637126416353198966482c3cd46ab82da18543555317897a0b4c10147df8fbe080298ac471018606f2989c71f0d3d4c461b2930f874a0e9c986c4972617004c110530989e24352983c01301514c169188192a607476c102530189960e1a97fc44b21a94bf639586d502ad4bee2be85c2a5f30d8c97bc10b0b120b1a97ac4f10a4146c603f91b08e371c6c3d152df86c60d9496f52f386c60d948f752f18afe0b02977c32d17cd4bb618584e722094bae27e8258a5d3180c1804139834e04e2973c64b0b8d4b962be864b0b954b8e21d8300a5c32aa4553832f15614b7e0388250a5bb132c021838ca5b7132c88452d98f4a1bd296bc57d22454b5629a855aa5a70d7430686eca5a31c9c39e52cf83f607e415043fb87f610d2908c6970ac9161e2c39210a59b183431d52538042034492952cb85460a9412382150951484e061921289171dd424552c98cc619c42b252c78baa0514216526383d202ec9318480a58b0514961c6892583079495fc1570da21e54240525d8d06497295ec0c5018e00828d1d1a306dd0c560b0860d06294aee0f4922ea573176c0a582faa56f05142ea842aa56b0aa4959c58d05d945c619d9170a56339847ec822b1ea54abe3ca87970faa1ea42fa865b0aa94ab60828020a557120495192a98e5a1e72953c2b90645432e03881fb21954a7e94f90f3173d4a960ef816323254a8e0a192a18bae0bea94fd0f30a1e321a94ec60b22e54a6e0f2815aa53317542f84b6f828605145b7410982864a4a082c109020a075294bc50b0a0e2e9a51aca390a0e28d294ac50f0a1629da949c68923cb07948f252918012004c057528f83c60d041b5528d86c605d40ea528b82ea0c92839d0730585167e8aa859ea5133d54756825f1f6946e60a591b8a36b0cac11d91b48e630c5c398873ea50f01c4388c4f304a91c3629a832b047609d4386871121d21d0c14881af2349467e0f5919ea50b18548d9528382ea4442940c57f0b9149fe0f391010d1e43a493ec73d06dd48b60ed8681011648b293cc08b24f149ee05d927983b649de86d9275a10a0382939c17521d949c60f491d901c549be26085c48423010410852578a9a495a936c3db24d745fc06a854d22160f42934c11903b2064a933c1df21b54996305863aa4c70f1c930c76d0f2d497e07f82bea4bb120492dd16f0c7145ce3419172a4b30344152525781aa0a9292ac1b701c546e62ed82f8a36f46dc0ca47158e621c528b8c1610c1a46e40ca50c98a12) (ReplayFast.packedGroup 6 0x455c2d24d33891e344624f85c2954b0d8c5ec8bdb065a2a92032c0651a5533c634d86c680cb0aa403284bf097a37746fc82e31b8d324e00980aa8247003400c80a880cb36146888cf11a06338409182dd00c9048e1b18da31afa15fc17182c080cb00dc97c8123040a365c64980648247096c96f8d5f04ba3602032c56d081e03c41bc814903e60d6437786f70dea1dc436587a507de0fc485481230b4616942ea81450c16058c0ec867f0bea42843ec80410e7606f434d8065089134461b1925f05c2339c07f80391a2134be1b18365199534460d38cfd884604ca678c14906c6089c6c2803719e203fc92f82c905c21e6c37b875119ce00e41c084091a8133c66818d8519e200dc0a482270f364be49788d9699e30d8c16482dd058215fc6d14cd786c60d942798cca99a309b41004cc580ae1d7c2704cbb99be4c946784cb589961382659c36306ca1e0264ec49f04b1325e01b91db04011ac601583810d62015a64ac03719f91e06141827909e6096235bc6a50eb1171624b85288b230d8c1b284e984a64c3412841498292106e20d84b3096234ea20dcdf1097e35420a4c1491b350ace39486b68293357469585c5083632543348675029217a41598607098216dc2748d3309d20d942c884c51a5d1cb624b852089d308ac65a42b39aba0acc2f4836505fa086c26284e90b2208ac3018cd68b2300dc90644e986ca357417e821b091a37e465d85b7045634ca159c5e90cd219d41b2858d0c0e0bf410d8d1b098a0acc65d8dad0456482c98f42b3806e327490641499aba34ac0f885c5083632540a48d8506e600dc64e82030dde1bdc378869d0e3a1acc3a886a1195a1fb42048411081632cc662910909c217ac2f685910dce14bc1598043194e0e2c1c68057072602ec95b83c70eda1e02159c359192e33446888d6d05c213a46d98dd70f460c2c39682b7056603cc17d4cc58996362a659c58d1966132c70092f905d532ce6e58043071a10a421e4c9d806e0dcc0f8836306ca088c11582190436346c64e8013092e32cc12c856f195635ac377869d0dce13ac6624d6b86c60d9412c8cab0f6a32e20a4cd5d1a56171420d8c9506ca05242048d6b006e0e043a986f904060814111822b04b6086c246849719ae17042944d6b9bf213042e08d33045632ea699cd5d1bce132c0f8850106ca34cc37786f70de21c0c35986a109c613842a886870a42149c24b84f109e6096c1108deb1ad600f43e48cbb0a6a00a438980569a67080c0148cba82933574695841b192a34cc0a487b10df2080c0ff803704b64bcc6b5825d1ba534ce111822b060a32d20a4c1491b09330626085c3093e14820a4cd5d1a56171420d8c95006e080c37b8751070205247078cc11a663442660c4c1081a38042be8cc08293357469580370836325410186f70ea20e04377869d06e607c41b284cb19de13842a88db9081a052401e80430442335c24684970c9614820a4c68707160e3429985d525321f643c1876f085606dc0a483c7072a1a9a6e1c64b05dd36e66ae841b192a34ac67784cb006e080c37b86b30dde1a742e28db91b86340a6efc0ff058d370e6998cd69b731a1c0218ca700ae0e340f08d65828a4a646acd09f02ad1c4e96a87130fc1354e2a884e09a8b13c486f4d33898234ca6a0c1a7026534ce1b282e70c96170c24c8d2f846e086a693c4c11983192c2e14c9f88960ffa2e2cd2b083632541b285c5193e381c6f38e0f06e600dc69385e9198208ac10186f70de21d4435087ed221210242058411098a380468882210202002409b4d278602372a64fcc9f1b3635f418085e919de088c17f4cef806e349c1014ca78086016264fcdf1193e32ea2e2c41b192a36146538cef1b3600dc32585c499df4ba46e54cd1a5e609dc9928cef076237f2653d2e91969327e265822b0052080c37886a109c617a41808dc68b8b132c260822b04061bc435084e109c615442f48521093e171264ac2c91c4e325469d92eb1b5932561648e27192a34bc64f8d59059e34da64fcc9505924ba46994c958592327c64a82cb1bc64ba46e14c959c4e36fc6a28db9192a08ac6594c95994e00dc64a8200994f096c9798d6504ba36a264ac6f70de21d44350838125b610242f492e68837106c64a8d2b193f0b2471382d31af532566c2841b194e362c6cd8c951aa6327c6684d278de21a8496d4c9f806e132c2b781f706e6010c11593271bbe1a7437383810716102c1df83931c3a384c2259310992b366c695856f06c60d9464f82230456086410d8c950026125c27382591955329e20d8ca71aa236e401b92f91a3638641118d26994f0dcc6538d411b6638240f8803725f2346c70082230ada102c10186ef0dee1bd43a887a50fda169464e8d4b8a0a1b9a653cd7b25f2346c1118ca71aa6387401b8d27881633f68ed8202994f346c11192f909960dcc1b18365193e352c2b6840b194e088424b8499058e006407f825919fa349c01a81f509ce442e8998380994f0dcc1b18365007a004c00a82c7194e127c3f682590e96349c0fa931c9a370d8c1b282190436005498d4c9f806e07c42658373040642e437b86f10ea21a841c092db09c2164428186e688370d8c1b2841b1a36442c1648d7b193e005416384990afe086c6fc8e0f19ae35647148223005635a41014c9fa21635ec6c2836306ca))) (q (q (ReplayFast.packedGroup 6 0x38321d6ccd5075a35dc25981f108e611dc69784e5074933561d68d77005e1bbc6d38cd49a5f0de438186e7220a15dc2b683091b7a34bc7154dbf808242aa6d9c3b51b11358e6ca83ad1ac535de136825f1aed36b66068d959b120ec46ca4d5f9abe1d326d4c4cd008208a41074da7896642d26c8c4b3040135e627982569a87132c6a1406b8afe109c172806a9aeb12c411584e29ae702ec9384d6f899637a26b6c0ff0589359e8c3855a9abf1a8426f4d2f8afe03fc17282c4855f12fc1574d2388e611dc8774d1d8afe36ca673c56d19ce42a2684c1e50d121204681d12f0be933ce0c28cf29a03108c2314cf98846448267bc14503ca1a0c95f4c9b8832326a648c0410d351a96352874e8b8b12342e241c7838e073c2398c90880f11d42398477074e0e9400c849f080d0eb6239847700fa13f41d64cf38c56119a676c651090133a605f80c10d35323623a84731919339e8a885a499cb16dc21e4cdf8186483a65dccbb09013366078856d223132ae655836e99af1a348928cbba30e1572655d1970e85326e23a8473191d32662be911c992306a42324c8f82021002106c56f01de0e043a587530e9e1c74366820c991b0df48784c0d88e611dc5dac4f1074918f6341863c9753189c0c08324954b1a1430591e894af3a4478183b11dfd29562f887cfa25e1202117c1f9045d1ece235859708fa44bc2f846f38d2a42da023c047041d1b5e36b82d305aa38f236bce4105ba393234fc4f30a4918c627883a88c5b13f41d545cba41208022bac46302ee11a22b9c46308d214460bb84588717132c021838a8913139c133910487ff18743264211899a08421ccc4cb09c50d66848869e856316fc32642af806e0812120c02f005238d211ec2e52501048600c80ae81eb0b9c97440bd8896448a02dcd2b00ca016c6c28421097e00dc204812101ea08f405e8da8847b12fc01b8409047a378c05ed1db017908f66818d8101de15bc25f8037047a02f207ac121097e00dc6728cd919d203d467c80ef040a15bc11ec6ef0dee1bd438e86cb041b1e9415b874906761692105cd6b0be104860908d0905ba36fa0c4c019015505be0ee923282430b4c1688d2280b7016c6c0406b8c96019e26085ca80b734ac03281c5039a01ac6768ce519b206a401b84bf059603bc07a82050dde1bdc37a86f30df21c7436587b300b60ba41768121056e159c0338cf70c06349a033c71d0e06323c03383af19750486077830b19760484092840d19e615f43018d27075e33da090c30b1976337c077837306ca0cec19683af19ee192c60b8bc7055e05240f9836306ca062202dc0ef06e62a94673812102de016c185820d19bd016e1b9814903e60d8c1b28ba904161a6c02d8cb2841b05240f9836306ca0abc1968bab0313083410586e50d36139402d825882df1d249748cf882430d8c5ac8b5b065a2a2207ac25b04ba09ac66f92f319ed01ae695806500d63612033c73701de05241ac830b09ce05bc15b82b1047a0904318862d0ae60bc4144828700ce1e7c09081bd03b203d20b7c0ef02920d6418584e7047a090415b835306aa0ac42888289050e019c2b985750d1e0624178910e80d7340417482ed1af6163403583991a0503d6185873706a2078c342836f0e8a1cf40de86ed01ea019c305816e873300dc25f82c9017a1bc435086f50e6e1bdc35986cb0dde1c74381858d02920d8c1ac80ef081a0e6412e830b05621f3c15b82f105e612242438567047a0904104828700ce0ffc30186d714aa18c4090811b06a2078c1b787410e8a1f540de85f109c63262090c2c906c604841a38a4e94ab0b241aa811b14ad1b5e0a4820904160b2431583550236062402c8c8d14a90ffe36b860307fe170a36bc48f0982384c97f8e1c87ff0b2431583550236062452a864b19350e6601b84bf059202f4377869d07324c941ff8cd71b410ffe1d78d90873310340a48d730afa180c1cc85c30c9635d41d78d6f089632ac87783ff00820efc21483891ad90e6624784c125fe35d41d78d6e817b081412d825d017901ae16484bf006e340c68e806b040a096c05ed2df1abd01ae07782c906e605240f9835906ca1bbc37b86cb024a06240c38bb5065a30445df82f1055e083410586e70d3613941cc80bd1a5e01ac64886d6976b05240f9836306b20d946068bb518460bc410582090d362cac05e82fd18661a2c8528c309a3b03bc16484bf006e05241b1836504ba0c2c1028c0d176a308c37b82f304121b2c595812505fa06246a88c329a030d8c68e8d671a120b2c5f0830b1a01359e25f803706c60b5c5f08beb06564c0a68ecd1d1a1210446df92e91b4d34766d68d01081a10446bc8d67075e34726dcc32f16b535e666b8d791ae613049724d1d9c52374470e8d750afa180c68e8d2e9acf359c9928d2f1c2e373c247849f1b67180c2e44d679af235cc6b38d6f0afa4bfc3018d1d891e172268ac6030b8d3406680932519ae34541d78d1c9b5b0b2c25f803704ba081437786f50de21cdc3508d0306160d8c5ec814906ca2ea4178828704160dcc0f980ef0d36019c6be836317b205241b28ba9041208345ef83590602290c2f481e302360d54342836f0e8a138c64c81bc9ad71d1c3ed4d5d83c60dba6a8c68b1a8317c43ed874706dd29560a4836306b20bc40de8745149e2954345836e9a77) (ReplayFast.packedGroup 6 0x1b442ea8145085a4a4c0ab8385004e015a0aec11d09ba1a1c2cd815c8be717dc32785f2a6b317542fa53578d0611e29aac32f0c1a165c31c535381ae07529a8c3dd08b14d3e03a825497132e2c5c28b8903ca11f49a6d2611e294d2e83b8458a5b72e4c5be8b9d0ed73c443b58f14a0a711640e48434a09307940a1916a9f631e4c04a90e323291bee8249053208e3ec402386fb25b54d262ce8bf4a49349249665331812a4cc29a3c34122714d1634191e49adf03c46b75343868e2a4a0cbc11b032d4b9617e92e49ab335642f84f6b82323daa8b5d16b08f54a9622c841508d13dae1a68f6aa277052c2154f9ba54a47825fecbfd1f362aba5fec11902362ff27cdc11d15bd3db689d84809de307940f089c29c0338047788f6d1f35395e02192dd1a43348402b42b18562395a9a0c11902ad3db616a82dd1ed94b5e0bc92d706454cfe1a39138a67b06cc857533b8286386299cc2a91c3146560ef833723294cde19e9138a66b31945308c5f26671a24955c1e525553bd634684789de3380477a4e059c0a3bc2998c119032d4cbe0a78220a65b132c98c532b80861d7c65a5329a12a05428eac68d23aa1202815c69123c93b2e08381d49d8b40ac7658ec3075e3b12993c33f22714c860c081790809427e0ad909f0be1499601b820289a3421406e404789a2011a7c9c7870e7d1b5e0b191b724c90ac636b8e4905a239c20ccc7851e21065e0cb81ab033106b63368665056105762fb87d90daa05660ae81ad02b13e460d981929ed7499c872819888ff1a0c23f4ef19f223bc416a8f6a80e701cc0554ea59f1a3a941d88f92a63f180c183531d8096087a952c0cd25494c6e2668da90df6138272bc6d71cad4bae34581e325d529562cc8a54a62b175c3d9531183ca175c0a1868909021e54986c6d10e521f5470c815705aa17c216fc11d0b360b7a981c67f0b3217c297cc68925e3079424052ed80861ac2975d2a325a21ab2972c6650ce216e43034ce999d21f1296cc1e322554b5e08181d4a597141c5b352a580e20a7a943c119257d4a0607f82c29be337c492fc1d101d51d7e3af8056a4a715341ed52338796426a6f8c48f091a19e483280eb1be203242a7522b8bae17d290ac2e10351483e0c08458a41b05d4191520b8a0e2c1a8fecb8d0a0e2e428eec0c9053d47563cb87a90aa93e1e14c854e9b7336e45c1cf8706820ca45c14f8796ee0cd45c84ecf9da20ebc7674ea39d463e1c1d98ea09d470ed41d78ea29daf0ec476b51c580e202aa8ddccf1024941ae1ea854ea0cb06fc0e580ea9dcf419483583b11dcd465e08182c2a2b30c94945817d015d36e65b38db916b1358e01580411b52358c02b515183da06a25a5cb030a1e2d2a899c3cb21bd44860a291e4a213123c2469108a23b032488ac1ed01d5442614c821d220b004c12a50f98922123410f8015058d38b60fc8e2ca1730dcc85c4ce7881e339a878d2cf24a543be88392ca8f6719fc3d94d69896e35a2389c5350e2533be2588ceea1af012c83950b78d1e46ea85ac1e7238911fe19a847e9bc707a46f144c989661322668c02f19a142ae25891628de70d8c37950a386c24c5280dc26525d93c5606192149e2305b48ea4e9183ce47e2726c1e9225511f6235847c9c830d8486b4e2184ce388271ec343234d369e0148da6842308a41084241806e09021fdc5e307f50c5619d83149c5707748fd47ef8c4a1fba3f6c3730fd91ef60f887bc9c5309dc943441f883e4b5a713ce271c52250419688889c530cbc1a388729c4f24c44ac833b10ed388603084e7047d38762bf82e30b9138662eb82f89c2f090c5d443c9890249841e44e138032003407481a50151384605d83c49c1f07b406381d49c1b0bf410d4e0981de35ba703c4cd041d381670282d305a23cda702cf1105ba406a700ce01203a0b7478a4e0185a60b447a24dfd829208946564df98b0e0b126f8c4770196075242bc1e302ad215642a8857095137ae6f58df117d6046452d4df1823e046c5224deb94322aa408e8acc9bd30ca41968aac9bcf13f403e845f075515162a284a89bc702e493a91249bbb02ec29983c89bb315fc2e1445380f6114c1d54dd780e2095a6e9c53319ad37460ef81929b9b077c0ca4dcb83ba47f26e3c689253136f61ba869d0dce0e4c1c542b58ade0ad26dac68903ca48ac95b4db384ee02aa6bbc2e3058535be01990a30405354e6618d7e9a871a249524cc38c0611d4210843c99370b8c18047c983e21ef487c87c899330e2c3ad86f6958f354c1ed44838906132c5638e111a860b646ec4ac7884235dc26cc6032241120e2418d6e899308ac10144838996326c2418409082210347088c991c09120e64d8035090635dc26584cd1b66384430183810ea61be4264848719862b1c6da82e317ea13641018d42958f00d41c0874b0ee21c7423a80ef158e0ad40a982fb087a1cac20b87831c0a10b41f74db3993600d46a18483090e36ca64dc4cb1aee120c2438d071a86326c66a80371c0a38442058db3a2b20e0426c91dc9b5b4b641014d95834e11926bbc4cb1b99358e84786ae9aaf127c24885289a5f01c412a4cd58c063352690c6b50eb933562129120981b069c239842308c913960f49114880f055c8c586ac875b36546068db31aae36546cf8dad1ac636cc69084e5075a101c71044e58996)) (q (ReplayFast.packedGroup 6 0x78ca194715a436320c61b8b9f17a24f4438a91b485cb4de41729282956f4ef49da4a95a7823ec2526ca4d1529023e164852d283a2a5c39e873f0e8644e4874870f0f522e84642850b011d293655b913914de3064526939516e12dfe5d4818122224ea41718013274e08ca55bd21b1a812a5690d8a6f156d02be5bf8a9506562b12007c00f003602baa1ac50b0abd4f465e88c3718e22e7c11d8cdea5cb07ac42dc1e310b5434e632850b171d1eee27690d30a8603241c287bb03da03ac9dc809f0132149424985bf0462069c10993d100411eee86987bb25ca09e414c8230a8671a3c1b747bba1a60e142a5854325ca028404d827723ba081c10982bd0a0250943dd5053a0a610f23ddc52d0f76221c43189811312255c0ec86910abd1eee29687baa5cb434c27685430a0214949728231040e50c629687bb2862318463293bd284150c6296941d24361d0c64287a9285d1eeea1893350d0e156c3dd87c10e521e6423c8a5f2546304a99ad335182950c6a0d868b24360dbc3a087430e521ea4a178a7125463072a17c68f0ab550ae21182eea1a71584a154f05a1a63c12a16cef5230f461c2ac5053a0a61192a15c4ed276241aaa14c2eb0846509e07f8132a84b199433882fd04e1508e15d937e9f632e345698fb1184d5086346855ea83f21dc2a28aca8e1b076491e45579a822b0c1958a92851f199433882718b6e181a047cbd3174232145748c390d1e155c11d870d051e09c404784cd26312dfe1a1832d16fd35061a1832d16f90c5e32a831694df1a2c2eb8d4094a728fc5198a6f236a294a9bfd13526fe4442a0ed41b06ce0dbc3478aed06862e92a0dd3bd03c6077450f5419a8320cbc1a38ac2a83330ec1968aeaa82f090c15d9134a82b01fc13c54138c16058c2235411858e0bb2a07c24304f50af6336867100424fac2d782bd05da04042c5540d8eca1e4aa05c66d0cca19340d685af220d30fe1948c3ea813090c9455407a75e4fc252ac68914a94d460af9350a80b144423147cf8d121f3c6e3540389ea0f2c1d253cf8cf219dc27b8259279e01d40ea53ff83d24ffa399c1df0e6647c292ec59724b9500678a9261a4c211ea9ffc08b23254ff60fd8278a44f12449f849ab8e5e489a4d4c9a913560cec4fa53fb8a0e4b329fcc333066a2b5a9fbc341066a30a29fac6cd0f614f5634593d4979302ec05c8bc8a7e701c413d49a9865e0d1c4d453f189da14829f7c1e908f94fb65e38bab066a2eca9f5c4ed27d3147c25453e78f4e18d2955c68923c64aaa9f2cecb0041458633c8677277e458411053e39e2a498424044d189a21202681c6891a054f860918130a7bf042c20243c98d060f2284cc6790cda19dc332867104f619340fd85af0a8a13dc84c53dd8a0e2f1a3efc7df00b14f6e1a392d8a60f002498353d9884606a29ebc127035145962189164a0a719b4338905283ff48240ff429581860a529eac67f18c54d8e9b182eca42b05d490a8322a7a7130429053d185da3b2e33c867702063b2a81ed03d1d920ed481753cf80f24eea9e6c49d0946153a9e5c68b0d594b5e33c866d0cee09ec96b93baa7932b44612833b18c54f1e0808132a78b050c17a53738cf219b433b8665046209ec0fc93729e630ec479853c38a0e45ca557caaf17e6309c1998ad2a7831a243458c5ea17b00a485e53bf80964e9a9dec1eb03be079450c53bb89ee09629dcc1ed014603aa9dbcc5f03ca298292fc1c124bd4ebe24693aea01f319c569833b184d3c668138f1905aa403a564c329067e0d0456453b594be07645684407828a101a9d9c1fb04f94ec62698230a75f123c2a752ad8d0a32225f2c6790cee19c4026843506fa4ab2557d3af155e0cb45f253af867e0ca4562537b89364dea9d3c6790cda19dc33293a6a75b13d41d453ab80de01b40ea459b80de166a9d4c4f704a94e9e88d8220a2330dfc88c53a5833602ba9d1ca1f023e29229d0c039015e4e7e00c8132a73b4d6c176539b8cfe12029cac68b272942960b190a49f633ec4240539983d24c529cbc4f704a54e561a1811b27054e4e2cb9380a39f07648e7520d85764832986c1430bae4c32681c47d0baa340a70cce190e561e6423e539184124ae29bbc68326ed4e3e3258528a71b0fdc2c5538b83d212029c4cba908c94e1e24c849f0a9d4e1608c833f27054dc62388f110c2a4dc29c1c1d90d5a3e463a087450da21b847c853818286175c6ac524185764902545ca8b15120cb45ac4a8b867e0ca4545537982ea4de29bfc17d04a94df61c1911884174a3c2cc820aa4971a24925537b8942153a9bcc66d251634bc0d446ff82c20ccc37f537783ca047495f537583ca1eca098c03902614dae2e0936a9a5f13dc697536b8cda19949b54f919f22055a9b9d11b09ee12a29b8c7870f414dbe33c8677033a04ac95e81d4a6db00a485d8da6a6d719349b4c4ed0a4915162a48544a6cf0aec19151698cfe165c2f85045823611ec8b481549daf413476b9044a6cb004400e80aea6c719e433b909502654d861a68a8c880f078c20348b7916a22dc883528782860794943440782320cfc203535f807204ca37ec6fd056d4d7633686650c994d6e0fe837d0b1212a2925d24b2555234641d883d0951193e46788d1095117de46488cb0951166e0cf80ae870b07ec0fc91dc80af079423e87950efe) (ReplayFast.packedGroup 6 0x7948b545578aae22da5f2ca7923492a169d7936894f34644a174677815e2e322afcb8715220cb45bd4001859203641ea936909564ebc142855f0bd210ec33b80008f773dfc1d88f808003358c7d480011f4e392c73387bb265919de2df848d053a023c33c866d0cee4c74884821f20ca002400a8e0f064a04cc87c82ec8abf0f542af4a1595ee486c580455fa6d24ebc2df84ab0a020a7404782c901b219b429690651be207b41828e612562157c17782eb084603fc21e81330852008c50a8299044928561928a79273a395c04a8eb08abf2854541855f1509226e15784bf006e476a14ec3d90539219e7e88fdb075e3f523e1cf1b1e4a102c79044a780d2463a172cfd909663d4a112c3051cc23e841128f52853b39a417284a7011e3a2c14e85c10b5e028c3e191b5281e44dc43388ab03d6226a3e1c27b09ee07ec33680a10146026c88387c304b24eb407380e925ae2f942329077241d39a617284a7011e3a2c269827b0532452c84c44a7853a16dc17280a10b82026c13b84a723ba46d41ea80e701d24de421e44a7811e16bc0fc84d3094e4faa14ec2e50cda19943268277053a4774734843b0142028c33686650c9a09dc2328ba9013639ac24c8549275a3d2c07380e926c53d2e163810726f539ae276906a9cd339a40478423277939a605180a1057a1f26177942705d50af60478304853b0b9433686650c9a09dc051809b0142023c06c829d087610e425385e91f06134c0fc866d0cca193412d82c927d60af42b3803d002a04cc17782ed1c1a100c142854d275a1f247258f571dd23d8c015934b21f51f263e48203005208ac8058ff31e0e3ebc87d429d85ca19b4332864d09a613b404783d50a9e129c33686650c9a13b407480e707aa134c0fc80a30136028433b867127d60af4a0b801500960a740c1845b20a51f267378e5d1cd21f2471f4e51897a40323ddcf471e9639aa172d03b21ba16dc9db87bb03da117c04c83d501ce500c17282c901b2478494182e321751eee047903b21ba4edc2db9365001e502c6978a4d1f6229e47288f47152e1eec26e8e6a94f32bdc53c8b01228e2bd29e6c4b709623e629e3c4b3097212fc83053b7811e19e433b84d3276e07b40cf80e7263a07529dbc1f926ca4a44a0592db89a6087286ed35d20773a2c9b45033899a089c98c502d805643ea7d4ce6b1ebe08947d44f83a1ba12f425f8ff69d173e0c73ec51f035939267248411081a40ea724d033081e40b2722ce7d1c8a391c2058e489cfb39f4208840d1d1539f6741840f1cf93e5e2068f96844b089496d53b58ade16927c1cf8303594e5601c8fc1883a4f1a7c1c5bf092612ac04782c901b23e0c14280c901d24ed404f8099272a069c14c82ef05da3f04182803d0bd2358e6b191379e8e39ac7a58e4a9e8f4edc89b8f46a76f08ac1128fa89ac7358c7358e4b1cca33bc7334d6384063d1c7af8d631ead4ed60478f8301d24ed49db843b084616fc9dec30505dd4bb67ac92ed1ead4ede2499291091e153486f80c9011e16fc248848d0cf219b433b821f23ba375c73c831b21960bb29dacf83091e15340648439086e414a9a5ced31f5f103c2088ff09f070f549d74121801a04827a5c22b044e39623ddc0af0f7539e69bd934b08c9396e2b685a49ca33d2c73c8e51044e396a7a5cfaf1f0608a47a54faf844a08ac7d74f899f123bbc2078f8ea1773f6c7d08e611ea6089485d53b19f4239841128f52965f2cbc1968a84a73b3edc7f3825d1ebd4e562df84910cf219dc90f81a7033e0bb40ea8103058d4e06325846526f61164099939ca6f7192c23284590202042c1765379a3ba4f345f253738cda199432681ad0b5e44c29b7cb3315060cb45964cbb8d1a32ea99acb4522722cd25f2c52b17c94b6e0208202a55713dc1299423095142ee02090baa2cb0a649d450bb8972080e01490bb04053f060fe93e49f4f010c0208fa696ff0b8c3264a958b124f7a465c4b9040522de7e08ad0811f0f6404747bb98be2b4c0ef8a94870b077c529408f8cca1eec336808f070a0a0c0d6864d014617042a3c5b721a50e16a12808f070a1eec9ae81ad0b5e441c2a5854704620a6452688b70c9e232c95588d0949b2dfc52650d381920e142a685470ce210f4232905324be10d41be83f7220d41c62df84c2a0a7119421e86790cee03a486f916520a5023ea12808e96ff41c47dc825d1ec12adea0d8ab6949b3ed47f482611ea91f0e33686650c9a06b496d408f8f76023c0f6845f07aa500c172871581460a0a172c45f26ba14b41728715272e1f0a047c2370f760f549c3937b275e4dcc1ea93af26f64e1c3dd86650cda19342c685c105ce4ec411884650162081c9d38b7f2862031c94880eb03ae023c869933514ae142c5c3811b145d023e1118a4d011d4b6e2d78544a36b0f549bd50d395aa507c5688abd153a2a34344847904761e448748cde9f83309419b8b8a96ff19b43328b7f0c992a5654a8c649f6319b43328ba90c9a17042324c458352049c9b74b89823607649c04a538d1a50d23e1c7c318c2319453190d30abf1a340f2855e8f871f0c3438a5308f21e5c3d4855b0a162d445c48a2e94a7315c6128c4317822e2c1c8850b04763f023e1cbc3188a316462f93b727824f8a38ac71524361f0ca17850b25b62d4a3e1c7b70f861cbc3a38a531a83)))) (q (q (q (ReplayFast.packedGroup 6 0xb747864f179e2e0b4416b90169e2f3c9c1658f168567050c159933a9357076c04592008db345c40ca85010db226ac13d419582c20cec0ca444783be43f491b8446a0374b8456493f91579107e225841e8e07406c16587030dde42c26a9cd5320a5485e23a9216a5af08e48bc4e7d8b0e0b1a3cdc4910a411e2673e879a8edb02540b741af872218540b68f1108921e240d7876d078d03967d98fc506163f3a06fc0df035e03927a2c6870e821d0c3ea87a91e8a17d2955c35f02861b12953c68502c605ba8d3c3910893120491b84488e630cb48d381610e614a5e0db80e0a49b49343f6525b845217d2310c62126cd490616a8f62a41f1a049fd520d8082461e25886b0a19f461c89250318d1a433a791c53519ad3926791840d20611f0e72487c2a3cf13c41d551e1a65207528edc4a3092a14a28e9ca95083e0baa80cd1b727653cce777901905a23cca8e8c4bf096640ba8e6c50b0a1e31fa5d2d297174a143c64551b78946125429042a783f60a9a8dad1310ac90d661ac820ea347078c0f3899c9b5b12f46d68e5aa32703c420791918ada0fc2086c17b0219463e259822b1b4e48241cc50d1a24a4344a19518ba29248dc3f8477d8f0e1df28a7c1df232505fe0bf914e870f1a741c3517da36e18e28bbc63923ce4f2a8b4c11917f51f963f287d522d145ae0c08627064535ae70f840d1bed17be6b585eea2af07040d4514f82f600828a5c61b08b1451e0c091d08c47187c31184a8a1af12ec86b407b80f60eaa899c00b273d448e34a864c89d711c4236806909d60e7a884c4970a4943e600a8132a1bb107489140bd883a02f286bc40b070245dc236846f0ada0faa869c47108de4c0285dc69d25b90e260218388a1431be46d3471981861c6284cc5a90b66151283fc51523993da60f08055214118b603e862c9e1f17843034189801a0622747ce8f04413bbe77782dd05a63c3a777ceef05aa3da283ec587058104ee00980cd043e04ea83dc597269141b684d9063075116062c285810cf5178e2f1867b0b0a10d2835c6312136418e06682a2a0a715ec2bc867aa097076c1a780890329410e0f383450d5940f60f3832b0d5940ee341859d0c1a496c23c4fff818645f27dcc53b04121f827d8c5df0bba12a27d7c51727d13ea617e82369f4f1a5c8a785dd0b52181a7cbc5330ab53e1e0f391a301c53e069fa81249e9b01548154f4ba31650ca7a3c51d22bd3d1632d855c888314ec1b0846d0e821d1439e877f21461bb4220842a9e4b082417d43fd87fa1162153c1f9054d3c860f386ac8e3314ec909871905251c6e23883610a761c6c1494f058faa1af2779d1a301c134462608d110a452dee7798f0516be0ca45bd4f05867a0cac5f04ef3970e41ec5f547798ef2418a76ac1c30396028c8a893d702564af2769c4f907493a7e33686610ac93a2e665827a8e331dbc38c4e87872214cc34085070c1615543e0873b0ede112473fc1b5078d39e603e9323254e008272acacb18420cec6244e41865e2bba71cd419279137c6346868318cd36f6208889a9b533fcc75b83b11ffd151e08190d689ef13dc2a34d67897e4f32668c1a72729311634493d496ff1a1c9e04b2f8c4e490253cc53b23a5132601484c88faf12e466847cd8c4248321fdc4f5226505360a683fa8f8f132c6de46a382861a8a130d07d04c241fc12f8eb88f7713d41d2479ba82e441a3bcd06d081a3d1237dc7bb1d3d169e2d38f971ded169e20584111de5104e25d80350822455c2d3428fa6963c14769400187b20002112c39107be3ce20d6c4dd2079023e3468d671de9008e06480ea800319b43328001051e19342db85c1011e06b40118225082516860618e408827104c9d8854b89a6086a209c66d0cca193414ec5b706090a3e14e800109da008c13c83d50a8e44da112c0c92772434a011c001053a0a0c047800100460a3c1ea84ed053a0b2411242e594f250ca112c0d904f2151c1728224857b1a3c9c1402380020a74141800109da0a74336906524be4ff413c83d52136151c15e85e90b6e10e421d8023236a4e1c73c81ed1889008e3368001053a09e4832851f09da1404047862b059214b4142854b0192090c07593b903ae119473c938108b2159c011803b07ba043c20986fb0b4238e473f83b11d0d168625785a10f9a1f1c37c86a10f36138c2658e548df71f5c37d936f23aa2cbc59a46fba0963b541d8904288271bec9b7847b0f2a1de42098b3115020cb459547d7895e16843e287cd0f8e423c37c86a11b521e6c1cc8f4c8a8f134c7c340b18966010c10140018a8e000416480d901622dfc85d40b18a8e000416480d921760a746f8854707aa0b242698fb31ea63aac3eb8285076602c47ea4df18a8e00047ed4b7f83f6023c2699109053246d49554261a0fa098483f454787aa0a742a38b7f1be23a2c71883b51cc93a2e7a384d301623a8c1158e6b9fe60ebc7ff4e6783be046c8b54b7f853a023c7338299226e2dfa733c285053a0b246f88e671cd33a6c1da8f569ccf399c71887d71cb9399e1158eb70fae3eda6f8c29d011e2dfe50a850b0fc64cd22a3c0010cda19942a38e671be213dc9cb8b7f26fd399e0008d639ac640226f8c001053a023c75c8a151ec2097c7dc4d639cda08ac7b04547800241c40648001053a19b433280eb03da19349b58546916f) (ReplayFast.packedGroup 6 0x239c34181e909021e443b48f151286194428383d312a12476328852310f2028c28788bc90a34d5c4a646518ca221444a8891d129a21444a886830332239c0f484810f221da478a890b87a6250a328c94d0d06148c43c865106f60df44a491471266251424091730f260ce419a87a7117a242c31a858d19da069c9b74ced833200743c04945929a21444a881e9123b0f644104851929a06644738535011d1bfe48e814310a119461bd837d0c1a4df2291c6510dfe148c1eb89508dff25340ef86830332239c1bd837d128612043c887930ed2438c3d38f15242625248a38933032a0ecc9664651929a077c34181850c560dec1be88210902119c3c9914721c6194449945238332239c91683d51041066629186ff10f2256c4a28951033233b4499860d0a0e403c4a64ced83321bfc291895b128a25449bc894310f20dec1be9147231a25220ccc9450332148c37f895b10f2124c19d834f126622f48df93f1281d251637f81990a46256c43c894506760d3c49991831179251629181990dfe21e44a681df233608e44ad837b06fa1ccc49991472306252445e860b235d1bfe0cc801d09420dec1be8ced1c2225248a386ff12a2466c28e82568dff38444a4861b06f60df422c81bf08b6251467691471266148c43c894d03be066424984a10aa243f4292879321c61bfc4858001234209dc0114e11833238441ec89509c234de44a1839119da148c43c894d03be140424984a10aa214cc34690fd0a4a06bc3c989330eca090ca0a83ba99db148c43c9379128606644a681df19da22f41ec895114a714cc5294ced929a4de44a1852310f20664a07893302c2077c1ec89510a661a3487e879321c606bc4a4845b128a077c141807f247a2142291c19903da148c05180228a4706641ec88bd26f2250c24984a112a2148c292850b06f6117c4a483912001148e9bc894312a222f424984a106f60df44ad85230a123fa480083391266451c1c8894892af03249dc49479e1a3c5a400c1e124691b0e34380bb0a66137436147678cc610d23b1c143124d14de29b89810d1a262229bc6870d1225fa26fd08525750f060f4942086ff1a1c26e8f6884df14cca1041998332150c9c14199929a20849bc8943094a124c1bd837d03d206644a49147126609bc1bf895b0d061834240879321c61e9c26f83c10a6e255c328887908ba25142e185970c6a0ebc82c46518116065229bc26f26f2250c26f83c10cb620840f4837f12b61a0c24087950efe24748e48439128d137e4109379128607a41bf895b0d0612043c8837d06f606644a49147126611c496984df128e176c48e44df89be10e44ab44df8bae24721bfc37d06f606644a4914712660d74239882103d24de44a19383017611c41b2869508be186c43c867b02c20dfc4ab8689229e3d1c45e437f8bc224744a3814b23ed09be41081e926f2250c05d826f0ca249841e3426f90424de44a180bb03d209bc1bf83bb0a0206644a4938309021e4c87184df1e66256a26fc37d06f6451c499819510f21444330915e86ff4de44a18821017607a4137819912924e0c400837b06fa022c43c845f08ba14444ad89450c121a0c24087910f261da43d38e11078e133c29b837f076a3fba1bfc55106e20dec1be83b70c6a0dfc20585970b261b9c3d584df20cd066641081e926f2250c9c180bb10020dc421f83910332140413783bb076e023404388bd0a3a256c231868321b6182c20487910f261da43c287a71c220f1c2218635099e14dc2b684bb221509be3b187670ed21e5c67683c683334de44a18391104207a49c1837b03324e5c24087910f2e4e5484188bd011a3b8c1378ed0a72f19f48af5395a6f2250c3c28f111266090c13f4199904207a49c1801d002202ac054915f26f2250c33e8661090250243c88199126509be13792baa7074de41ed52cd86764b329c0c08b09c94de62a69378a6fb24cc305937ba28e25229bcc37b01aa0f429b7c4a5003e50428ebd2bb23ae337a84bc0d5212d4dae4a2921b12d54bbe24684992369497628394209d4b07949cd92a926753a8e7518ea49edf0d1c80d4ac9a0362b249774ef7865e4972775ceeb05b23c5a775cf6f1dee0b3c7754f6f859a0b6c7b75367865e44e222bc67b08ae4d2a9b1c6490c8619ea525c4c114954d4e0f489b8a6971604202514f82c20cdc04a914ea6930cbc966500f83be45ca777c44d0c511ba677786e89f1b13b4277867a9c83050c94d4c97a7564d4a396c48d0e5931fe25f8c969497441c25484f30545047e5fe8a21023e292a61ecadf189e31e499f8c7e958b403c7208ac5068e30f2720c32d1c813e2e123827a9acf359c7c684ad1f154cd62d485b309514cb692b909aa6530d34615530185ce04d2129c4f304a537666ec82e8a5c3032c06283a8856f15bc15b4c95813a44ca3dfd3f30505061e0c380ed0249184e28e827a84a735e412980750549183e25f8c94888b192c97a43b98c964f4a060c0c9054902fe1c881630f7e025422286570c1e184c1dc819107760fa41e383c3096e00d405f80c126f9111e0b184469f1f13cc13b8dd69e671a548af47e38fc63d841348eb88dd33ccc7c744e78086132c1bc8025095a07d403084e70dd21b6c38f86a707c64b7291bc62d22fe0e9a80bc077079a0e9a793c4511da5352e25a856d1a96396a786c2d305b2)) (q (ReplayFast.packedGroup 6 0x116c46b886f099e243c40a89130d12239c85244cf84be101c437814503b2244c6da86890ffa235c01f862b08120dc41ea890d25861f3c68181170222116c2b684af121e169467490a4880f118401f425f84be0e5e42e82b3a436148a12fc1450baa00fc291868b03c6101c12f92450da21f540ab82db0be1097e0f1868b0d5a1d143cc84612292220a0dcc3492661059e0ec81e1100d00fe0b3803f122e2634432852303c624bc4c2913908fa1e5436887d502ae0b6c8b941698682467a0b3c1690372218c42e816726061f643cc867f08f106e60dc8522841721e43f641b982d20d040dc9139130106e61a085990cfe082c0f1865522ed05a6291803f2436244a0b3c5d7108903b67d98f5304be3aaa01fc03f0372220c076845d12e903b60dc803f110604bc4c2898110ba10241cb897f01da220c291885d02ce0f5c4b0839102d2028c0b5d06522a105a64c284a50926128424d837b0bee14a428783452099059e267858d08da26143b18f2110060b241b8882b041e0bb4154892726760acc395816702d61b5439d815b02ae009c0278cf102d114e617682a9124e49f499d40ed8c1611b4245867f1e4217c43e887d30dda1e9c31a850d0a0a03b4267c1e30a4503b624585f10fb21e0c3b188030592102484f8d59004e03b4263c43712dd03b61b892b7085a0fa41f384cf01d90e5e01f89810916261433f83968917175c49343978c1611b42838ed11e421bb43cf87b7056e25849bc92d511ed0ade3b7873b072239fc8d4428b90a605144ae41b9807e06e44c2420f817602e470841b9807e148c1a3868503ba061435687450e7e1b843d3820f037224e2107c37b06fa451c233403fa33600fc99f852283730cec0ca92cd0a0241e20d5c33b227d00fe8cd8683094a124c250849b007e20dc22e88590c1606e4429839108f21e443b487851e2a3c448d48841109206d40d581992356217c1078805230623441a291ae841f1a0c23c87930eca420441e8243281e09e428091ec8373218c23584a50926128424d937910820d8421b83d510aa20142ea81e909021e44376853507a6217a01fd19b007e221c22e8979037210dc4b941b983ca05140dc85db125906e634184810c161e4423581b912ca4de447e83610dda1bfc1e9898883731a0c240879d0e8e1e443c287690f2a1ca430584a50926128424d91a71e2a0e4478881b502be23f449f91ab033226241ec88332086193c3f982a905f224b201fc03f03671b443ca92f8807f00fc8cd4169824a42a40b3917481db45ec092403f83ca1a0c235840906e20df424087950f221f5401f87851c82056c43887ff027a06cc0dc8145027e11744908923086a182c8d491750b9e1bb41cb81690be217d426383ef0b2a122a01fc1e50d0611ac16483710e5200fc0b480ed0286175c99d922b2546055c2f881f701de12bc11484cd0082009c85486c7211e1c7437384811c0e083c3c8853925a503b6341803f02d21dfc0f282c908120dc43ff84810f261d9407680f1004e049436386c90d961dc43a787cb07de4b1c6e39359099642ac2ca8d4b0f8e0eda0b4c5710b1e17c2076ccf7221500fe394877f03ca0b2495b803f02ae050c885403f83ca1a0c2358409004e12043c8879d007e03b409286c70e3a05a48e4816d2216083e2eb933b056e17c20b4c37106f60df48a3845d10ea1fec438816919224a8a01fc785004e10241bd837d22ea47248a3845d10ea419c43892d30bea4cec95592a30516131c077803f0452083c09286cb0e01472621b896ca33721944c681e50d1212048c6c79d0e8e4334291492f828624ba8b9c6890be2452e2eb892ea21710dc49050678bae21c282cd3e70f25413e0cc8840a06340c43e04f6f9bc620927b4c0cb07a13c861ad8361033223da768c5330a6a38464b0937911ed33b629991d495930ec4827495b868e49a4918928e92a3451c232494d8a6a50824a4d3051e4125160458de2832707740b1819291af0d6c1b0819911ad073e0e7867a928712fc932493382ea0c7a3b0c19911f50fce237846d07e5018e0038761073d00be0f8802f00c6480a473c0bb11ce24349bc88d692173dbc56448e78172030c40a83d5121922f600091a090f342ec3a54821897e0802358c4bb0d611bfe29a853312ca4de447e46bb8cd61932291c6bb07aa2534235852312b6066447383611286030c410894908be214443c815f03be11ec3c886ff0d5120864a1894d0d7606644738f150ed21e441ec8ef512a11aee4a686bb12a220840cc88e71bc62084291895b1216252422f88bc92172084485843f0332239c35d8951104244943c890e9220208e4291895b08ca1aac90f89329217148c4ad8461117b022c43c46bb8d76242a428c37b06fa452a35dc821129a07a44a2819911ce1aec428940112912146291895b0a3a066400e84a106f60df48a388508d7720840f4819911ce0dec1be88bd011a47e48eb86bb04761da44998f1526f52516410801d002202a4291895b08be25240cc88e7129a07a4a00890a8ca307a40704523929a1a0c0cc88e70ca2208405c81e909021e5c8418523123b01fc0704651923a148e29186510a0218ac0cc801d09420dec1be84630a1e451c45e885184b209fa291c6510a4621e40cc88e708ba25242838951128a20841eb8943269a21424a2c94d0a4621e422e89490332) (ReplayFast.packedGroup 6 0xc361f4830d10be0154417430d878e0f4c18643e9908a015440b430d861a06641f48055104a20ac40881e5041211ec95492b887d3214c402885d108207a47dc919d08f50c36186921b10b90c3602a82f9a43620aa0b3c01d08760f1c1bd837d107222bc44788a5114622ac1ec835f028611bc2ed81e510160f4c45080bb08f61e543c8877f0e521aa40b382f90a46229c8959147061a224a1f3c5db02cd0f7e05d915d08f50f1e21c801c84e31a4c13843c38a6a497211ec1e5028638620d9c5d726e900fe2eb85f0803b00fc00e8523243624e201fc1b3007e124c1bd837d228e0f1c1ef864b078611949418e1d047a3f447ea83af1c910f7e1e3837d06f6451c0d9803f094a0a3c23292830b9a3f747eb840b1fa10f1e1be837b228e00fc23143c386f60df47f88ffd075e40121adc16306861db20d9c03f26d5007601f801d26d501169a4916f22910076022801d0a46038c245867f0fca4d520d7cee7170241741d98edc81c718340f58ef6803b00744c280450d1211ac00e80e3111606bc8a5835d0366259c23c87910f3a1bb43a3853b120243340cc41b3803a038c4458045130a1a2423581af22960d749bc890108f21e4437683d30a6a262a0d7c37b06fa182430a851112f5038e01f801d030a11a200ec1b301c621440af8045035e0074071906510a106ce071845f008a220c344918d08f10076071885102be117c022801d1106201c34481e909021e742cc81b308d64aac43841b3803a038c22f8836803b01140d980e310a2057c29181dd065a00740878f6d129220aa00ec32d06b60074071801108be02a41e1913910550f0e1be808b1d250d6e071885102be011401f896b10461a249ff832d0a4506ce3458522835f148c03f868b065a05ba071c0e3035e0f644ba80450a461a24413825f271506be07181b3035e148a187c1e927de023491c41afa2921e443c28f1107a61854236869506ba011448f85d7035e147489c832b118106ce071852307b2011434583d310561a5425284930942126c4b08f110ed61e3447b8747207a3d1c2fb41af8d1245243c886ed0a5a15920b3c3df2275038e0d780450366059c9bc80e312fe25dc47d882f08d605b405c81e927de1e7449592ab10bd038e0d9816726f214dc1ae804501c611b430a830f091623dc768882b0cbe1e8405c90830f521e1c2ad91b3076603840f0885c861f05b430a846d26f214dc1ae804506f611e43ce8799061e1e7c296853507a2204405981e911b24aac420430f8bae2364355881681c70d74022803f06f60df44b4897511de0d6c413846b08f202e4791853503d2378c3c88797284243a4376908307660ed4148861101c64154273905a83670efc1ed41af87aa059c0d981af0a6614ec47d41af88e214dc1ae8045035e25d44bb88ef1dea1e443cc90e906b61e7c2919139061e337a1adc5d7124506ce0cc83d502ce14dc0d981af0fea25d212fc79d0e8e43320d7c1af06ba011424593708367195c299897f12ee07ac0b691a682cf14dc1ae804512c2258c4af846b0c2a247c23c85d70f321e7c29a88e92436066205fcf3708163ca2048c001018100fe01f80458566260201fc437017e011401f84a50926128424d885502ce25c422d896d25f21e443ce87690f0a1d1c230887d012206cc9bc83d511d6251441241b392e2257478a8f1111d624d40cc940f1c7a230a048d2f90f2e1ea43c987650f221da44b881e50d1214040d9825f011602444ae8533072233b41e383c309ba06dc72b929284bf4de496a88ea83670eec1c8895d26f20f547b788ea82cf02fc250849b008a124c252885503ca00fc22d896d0d121184240887d0f22058c3b483d907a620944ae80bb0722469c32b83c6817f01142634057865a4f2a022c03f08b60dec12f8407008a210c42c883702ce1da43c2885d03be015c3c990e30eca06cc00080bf1ed2214a05fc7f9094a124c2508371093602fc7888f1511a221248df8840836720dc402808b100a116c42c883700ae1e5c84181df094a124c00e84a1093600446a180a9036623442918e91065a210490e8848836747e41a1904e82cf1e4442e80578d123b92022c407007e116c022887f03b2015c3c8845b08fa25d202bc03f08b6101c022887f04be1dec95b845b12ea18ac204868903b2051495f87cf1a0604448c884af0ee21f1472d4045808a1b443a085230d163572022c045007e133c0a2840700ae148c0b385c10d16215c087853880af011401f84cf028a101c2ea84a50926128424d837b0002148c1ad868b03c6220c1ea89610722015c1ec897f1da24dc449c91bf0bee4d9429280950a163b8a02bc8f708820dba022c03f028a097c2ea862b08121a240f2804501b206cc0ad847d0f2a1e443ce877f0faa43a43a392b7258e17c42fa83e7008612bc2b885a507b21f2c359805709ba496c8668fff0ec10116203825f007e07940a2846f08fa01143ca87290f22201c1f485950d52166605d80b910f64de4436459582be05b443a911105524cec43843e986b60d840cc886c808b079423e87950efe4adc1f483e70d12051402290a506b6148a022c1e508fa1e543bf92c70c5610242ca87f7008a07940a2840906e24b0c3e78d03022e12bc2b88ce90b4916560f2847d0f2a1dfc96380450c5602ec3e78d030ae312bc35b87ac899f0514203825f007e))) (q (q (ReplayFast.packedGroup 6 0x5be0b784e783f208c2155c1fd03f207ec7ce830b1f3d064e972894b03ca21320b7c2ab02de22ec469888d11720cbc0b181f91f46082445a416f855605bc0c984e713060cbc49b44e78326389c0fd844104f21a440f5816300fe139c197923b1031139e0b1923b1069064e2738e2682df05bc0c9887709cf252c4ac868303f609e40b1807f01462074267c0b907c307a493a8480832705bc0c9888913064ff403f869102c6028c85a883483271a141f0873f0f4e064a1f0c6ad233e216a0c9c685055607ec0c992250c75064e306819282df0aac0c28e2702de0584189c931032744e449b416f855606147138313099e05bc3a287e71c56252c0c981fb1262252c30686831b9a45e431d416f8dc20aac0c28e270626133c0fd816f129650546e6416f8dc2133c0fe81fb1c561cfc3d3816f126e37346e8807f021e0a04280863d0b1a0bb44818f0d07c23d9a267c1fd117622e446486851c5618340b087450e7a1cfc370872f0f4e374418a8639021e0b542c682ed116505be715873f0f4e1a140b081fb269245e40b743138556061471388d3128205844ac81fb13061a44a0a816e855707ec0fe831f02ea0aac23342a78a0248020b1c16303f207ec8ee82a685e713742ae42a782c60a9c26783da85e30c4c17882f3221d133e0fc81fb218512960b093fe894302ec7c3449b91020cb449b4493892621a419688b889270cac1a18872872f02ec1cb448b919a253c195893a802f137400b42a781aa153415343df8efa1fc20b1c1630925063e0fd928882c7058c45888e306560d1446e83c711fd058e47181fb031e21ac0ee816311fe1a141a3827907be01fc47682ab0db223720b1c40702c50f7e0fd827b04f2140403f86d686d701540ac41938dc60f7a0c7c49b11ba058c47181fb0882203c0f388f30d2212043c987a704f6140428e934911fd058e47988e302c621ac47c883f03c607ec86884ce82c7058c1e388dd06d6238c47c868f03fa07740b08193065a0bb408786ad0e8a1b840c7419391c6077447c868f11aa0cfc35687450f321204479416386d6238c47f848b10d60d1c0c988d509421d1439e86e10e5e058c47682ab11ba0c5425283e1821e0b541f0416391c6058c4ad883e832723fc471848b10d60d1c0ee836b03fa47ec3a286e105da043c25288dd0556064c47644a591c60d1c0ee8161031f063c03f93fc891723fc24d88dd0c1a238c19788f90d1e141c41f81e323d10dae471848b11fe0dac1a3832f10d6126c46e436b91f2122c47f858d11c61a3c0fd84a510d6126c46e85070c1a18dc3f4874706d6079c267c80f098f028c13c44a591f2122c47f858d11c61a3c0ee84c711da058c30584a4898f238c0ee88f9091623fc2c6868f055623740b0860d094b45f403f90188943238c947883e893707f40fd8932891723e4245849391c644e4479448b91c607f40fd913511ba0cb4435883f11c6078c220880f21a223ca220c0a327f9101e0fd861287d307e47d143e385aa3d9a1f0c1fd1e2e3e121efc1df0f3a436a155c18105550f1e0fe81fb22690e5e3458f86872b00443c443938d1248aa1c1c5d702861b4439487d502ae4cec2f8810f25690df60f58533002d0dee2fc85ff0cf50dc62b0856320a50c9e26684b3044e138a186c4bf09623d7a17cc5df09ad0b168088fea85670cec5fb42ad83be07740ed89fc855707f40fd8627064d089622c861b08d100767598fef076a400200bc68f195500461598523044a007421d8017094a124c250849b0bee21743b1896b03c6004441583d512c250cc3a087450da2215c087811b1106028c0f6802311ee428c0af91508023148c00e885d03c61d8c00b8011122650cc3a086d102b601547d488aa844b148c90d82248517078c7a58856844b0e5c00b8ed10a46078c28582e4841f12ec1c040bf8086461a00fc50b17c900461598017003a0f1c21d896f12d621740a2811d002220ac0f081570da21d04a1985228023007421d896b0022007c164813710ba047411283c712de200c252837106f60df41ea8961041e25d48a382c512720e4c1ca80bf1e263cfc7238f351e5a0ab415584cb00860a2a05fc225072a0e4c401801d06e20f8c1f080bf0c06390c78e8f1b00860e0c14540bf87c20f8c1be837b041e25d48a384a50592007c162880306e2391405f804307061ba4145c02b2231089600e837b06fa3ce47958f1f0816180c79e420f86f60df4112419983da4f620b3c69722bd005e00e80170446059c17e82c9003a17a47ec8fd11fa633bc7a94167803a10ec1598011003e04dc00e837d10ba25ac489828f023a180c77d4017841e059c18681990a460f1c00b849b043e0be41eb914307be249c47b820905150f7e0f590cd0e821b4439483df124246b442243df894a124c250849b244621549c88840851700741be89611ffe1c5c3688729257225bc2f0843510ba04f40f1815a833324ac0b3830d078e25c442f897f0bb6052c94d86cf0da21c9c3a082fb041223ec3c78198841f0c341f4820f07d20f1c0b3830d12e225fc42f85db02963d3494d81990d9e23ec3938f24841f0f1c1e9828b041e25bc42e814b03c24882145c1e9243606641ef88e90516214c05c91df25350f7e0f483de87d30f1c186892b1242249c422814503d24a6c36983d32106439c48f430d82ce0c341ec82b312fd) (ReplayFast.packedGroup 6 0x49da3b6c6810a0e4b523b1c50705c91d862ea93028e773c2c77c82d31dd11c86871904a8e3b01f427e82548e2f0e3c84b401f8a66007a1f1c3e31f091c0606980208dff027c8a846eda52203aa371c0a5013a126a36cd32122211b5e0f4916c8d9f01c46d946cb8c36193214ac53b05291b2603793a4856f14cc15b46c78ce2199430343e7883a444a1efc3df07cd00460088e788d6f004452546ad80224cd2351c0111f5d197e00892ee8c9f004492c46238022188a31ec011236905fe008817e8c7700443904171802205c231bc0111da918560088fa68c2700447d84611802242622f0c01120fd167600893728a8b00442a24599802243c22cac011257915c600890ee8ab7004486545398022441a295c0112395148e008913089cf004485f44d1802238b2254c01121ed128e00890e08937004429540218022008224ac0110951122e84d92370f76418a220c1452055101e9208f5087fb13747a243d78b3a18e20e7c1cd039d0116342804483fb077c0fe431383ce0dba188c347254d0c3e0a48d5285ef07ac86842f1806e2082155cdfd1a550a9e0f591a28513079ca19428782f60ff2117c6911be10346008828502c60342104c1e909a107f6341924883ef076482241bd83ee1a8a0c9c0372171063e115936c82df07647b540b1845602c20b6c32927f1006e2699160801f058c0fd816d031e301c0c9816d001e0f5c00d88c9101a07a489588ba803705bc2038192801f064c0b781fb0c2605bc00784a300360ea422f816d117e23141c88fe2832706f40c9800f088223340b688bb1192467c3a2879903d643f20dec1fb0326003c2208495094606f20c9c1fb032609ec280827902da058c0fc8fb51f460a240fe882d103a2f940f5882883fb07f40f481e7129507f60fc816d1f4607ec7da85231b0601fc0fe82090d1a1a3c4a54209929e1a444be41fd82c60a1c0c7828906220d8417891031251064e0b685230326063c0b1836103f207ec40688cd117602e429a81e70d1e3ed47d18d8306220bc445a4193831e05b40b181fb180d063e0fe81fb02de44d4189816d831e064c0fe81fb02de44d445c800f02da058c22f88c50ed60f5445f4193832615440c78495094607ec0dec5251499064e0b6818f03fa07ec0b7913507b2122a0c7c16d0882003a0b6c193054e126c10482ab06560ca417b846d02da063c0f3816301720d8444688b3045e20ec467868b06de1d140de814311690bde15382ab065605bc0c9800f08be063c46242ab8412126c153819302c6225c4a5818f11760cc4483822f061e2552104c2a702c60824155891a84130a9c195849b02c6139c86687410e8a1cf439486c121d20824748807f27fa22d2104c0b904120a343f0830b0cb60bda273c2a702c62494155c2090555126e153816f032607ec40e832b0c262032153c1fd03f605bc89a82a7127a20640c9816303f224c40c788b9067a240c1178891108e246402a82091cb10a9e0fe81fb02de44d4153884687d33aa412e8e9a854f07f40fd816f226a0a9c3458930854f07f40fd816f226a24640fe81fb02de44d440c81e112620dbc3a0930d0706240a11dc08d0a16440a0c9c23b03260a9c11d819303fa07ec0b7913502c6206449d890303ce14d419e84e711710a9e0b181fb06560ca44888813116624542b883e88477064c4a781fd03f605bc89a8931120e0cc445d881d129607a40b18535017207ec89294210f2e1404841891d0501064e11d8193054e225a11dc1fd03f605bc89a81630476126c11788611062261c49e81e10a6a0cac46784e78a7250ca24dc1fd03f605bc89a8163054e2024456889103ce14d4195855b111908ee0fe81fb02de44d427382a7101222b411d8890854f07e489b423b83ce1a2c0b181fb065608ec26e82a71119064e1178193129621344aa85711236124e97c83830f290fa60f582a7a7fa09ec03f82a6847707f40fd8fcb06163eda007c493001e0fa411d894a87d307f40fd816f226a0fa424d800f0b320cb42ca459983fa07ec0b7913507d2126c00785990926058c44285350ab709ec28082e4847707ec13d85010475124e0c7800e87d3124c1f4913912350fa624981fd03f605bc89a83e9227224c21f4c3e90ab6003c24985990a46058c143828908d605bc1b081fb06220bc430985708b3307ac0ef88768ae31a44346894e8927003c0fd8163110209ec0c78501129642dc4be423b82c6178443b418f880e05ba007c55b03fa07ec0b7913503f2003c45c8869119205840ef818f0a463e8c45a8163050e0a24235836105e21a4445d418f83fa07ec0b79135092622ea007c55b03fa07ec0b7913502c608ec439800f068624c2007c00f031d156e2b881fd03f605bc89a855b02de058c0fd827b0a0214742cc8877129617864a781df129916660b781fb04f61474280859902c617842cc81fb11020cb47da45e183d6178419688850bef14d417245e183f63ed22adc55b117516662b881fd03f605bc89a88b910e624dc2cac1df03fa07ec0b7913502c609ec280851d129a24ea2b8c1fd03f605bc89a85950ae224c22cac1fb0b2a0cdc7da459584b607f40fd816f226a156c43b457184b607f40fd816f226a156e2498fb482df05bc12d81fb23b6293229cc7430f521d14360816303f650bc8bc8e908a6f043c959422f85fa08ba291c1fd1f8d)) (q (ReplayFast.packedGroup 6 0x234e90d8ba082af2dbc0ab427184e220ba468ca39065e28b2467d343174521e6093812b0041073e3458685174d07360e681cf02ea21e2466c341067e2a62464d0251ee208ac73946158822103c82043698d160da22efc45108c509c630a85df04e116e629e853f0b721b1a462c207043611de0a48476906704ac41948c391222aa41a28ab0918305c43a748bf866e2aa245ac32b06862a9a318c62711690a1e0108631050d01ee0bf807a8e37030c38d48bb85da456c16348b996562cfc5989367168504ce2138132916b116420a90768d5b003c356864c902b08a440a48b3891a12642e148b189f60fc2457cfcf1ea609ac7ed48a5914a3b3a456c6970cbe4b242b286070a7a16e243dc363063621ea455cb4922722ce2453c31d107d22961d9903e91473d547f3822b1cc5228677e82dd1fd5225e66d828e90070d3c40148939aa6156c176425d9ea609747d94891867a0d241a58ad687d34a241f4826904c63d3a447c31d0df91f8e7e78eab04d23d4a136c7e31eaa3ab41368fe8911b10c4436488b8b2a4452444c0351dd1221e25c8e50910b050c97e92a2900b2014591487d90fa3012441c6870be91b2601c86c891030a64116463b813218ea43fc78f058521f6538811915cd21ee0ea8103101121e63e9862890ef1a542b248758b0241da439c1c503a603aa08fcbfd023e29aa438c4770cf521be6fa82c290d716440e1886a90db03a407381d490d74d3c24b867a90d3012410f486588d2119c20a914690c7048409842a586ca0fc415284d5043d21862a1828502c60d9434b861307e1217e23b821e8bcb485c2f2849490bb0f640f7485ba2722fea42cc9fd13de2804999899890af07944cc48558d5a1b1a429c623271921460829076909b3cc479d48499d2a3a641d78e96908f095c24f82c689f313e41f846018bf618041f84845823a0562421c99513d64b144f64841860220fe2fe860507e120f600784a31051035e03a80d690772b4c19b8c268cf319a433c85649073009c72b48378a52185c24a48358c26181a419c1270b2920c62f38786905f20a43358270905b179c3e9459d801e1a542ce85649057081c0a4867a905316dc413c6930c99198633586610c0d20960d2819f03a9161e2c390c708c512a6254834506862b8a26cc0c906ca027c0ba928309b21ffc24d880e9047124c60844a998a60d3c56640a780e212a4053482185720082254c0710952068402584d0901b13049c741258a321a54092863f101920766f3881987a20f6a359c037096632d43d787b10d661d4437c8ca70fda04742644817844219ec0ba9290902b01042668cc4902711dc11048118de202aa406c4770929101e40684068a7714ec931480f82060542406c2dd1e2d202e1ba83791ff120262ad82c28b432f0462185a11825201e16b82d91e15201658f8b1d27322c52401c34317ed0f8e5d48a94849b251c1f18eec82fb09340be91f305451ffe025804903a91ff6115860e883b107464747fb895e422a3fcc31b03a91d2625d91628e0f10443a48707041d1fde00c81368be713742f947f585ba36f23f9cf63201608ac737437185324eea092c12506e10dee092837a8fd7049483e47e5824a325a3e9c1251f19115e09284568f8f04949a54787824a4d8a3a7c12523c11bf60928e7c8bc704942f146f3824a37e2378c1252755160609285808cf7049474745db824a383a2c3c1250de5156e092858689b3049494644d1824a156a082c125020912a609290ac890704943f54477824a446a23ac12509a111ce09284a8884f049484a43f1824a19ea0eac12503a90eb621381a726010e762b68786838f296c536832f14a104960e38d3f073a071c66e8ca91afe136409285e90c060eb46ad87c7082240b2092c1c7195235fc1ce8cdd1b3e33e467f80250249071e1ce84d9196236241f88cf91b3e08ac3078409038d0fc601484d90bd21f4a1ceccb11afe1bc46cf86fd0906136423a8c0d0fca341c09281f1096608ac26484770dde1bdc37c8771073a10f42f49318873b0ddc2048421082a37ec6f785db01e20fc4372839d0d4d049626c84731a7e12c43f98409084210543f68d5b1a9e1d4c3a787c701e21b343d285a519e604923f9c4d908ea11cc21e84630bd2180c31584131ab51bc66918cc91bda35246cf8477897e136437e822b0406036425f84d908ee120c11584c90de21a8456347e780524c623e9cd9f090608ac98c44d98fa610843e984d91afd1f4e3f38d5b1bca0b5c3e98dc11a4a03fc164842302720eb467d47e78fce34e416e8d0b05920eb467587f1834e454a3f3c2d905b633fc1d68cdd034e1f9a181c5e906051fa600c82568fa71f4c16682cb059e356c2398d07075a109c6ca8cdc8fa71f4c16a8dc5198637923e9c2a90fa51f9e16491528fa71f9c3e98d388fcf342c66a8dc48fcb1f9401a802b19491f966878027197d1f4e3e98de5059637023e9c2d305b236aa3e5c4bd05a64ed23e3c56d0ade353c6468d308f7710ec18247a1828a4b023c7c49f0922149237ec0431b1d17760048c928bb715b42b78def191a36c2216c5df0bba19c42f09210808f176c8dc8789085a15dc37e80468f1b478c97547898bb644ea2dcc5b90b5612521f7c0f1081a0fba3c3c4bf006e102c69d478397520b1a3bec1810c4e2ea4191871d0ef743148a340898112) (ReplayFast.packedGroup 6 0x4bda474d19d1ffd20460d088108fcb06940cf87e48fd32c5c53d832d16311de63bc905f1e7e102c79744fb89f60c743f486fc915b003c45644598c461162318cba9165e426c0c0916b057218c2467c8e9119d23be4e9808b152523a64748c63069e2b42474c34506862baa044c1e9011122ae97b86271529215628785a487430e84232481589461932379c55b05d514ee07f86f2846b154411a825b276223a211ac551046a4ac47ec8fd11cc23e844748f53096600ac4918815050a02347558e29165908d664e82350a761a5c2a8856510aa4ac447788ab1fb6143c4744c9d8a760b242f48fd91fa239847d0802b20663d4a582c3cd03a92156007853d0a7e2152477cb0515e623bc57b4c979722486c5d14c939746318c1958c3a829f45ac231404d829e0132359c40b1fad14ee29d825b27621544474453b8d660f4c9d8823507b215447e88e611f423f647558fd3096200949958923050a0ec4046853a8d674ec42a88c9307b2154405693b1034e1aca649c25b11d33f447d08fd91ea60c3426688e88d673f447308fd91fa63d4c3598efa974f2e9c65a404d81a60132458d2df1162375a5fec9d12436274a03bc07707552c165fe8b39067a2c8a29dcb0515e22c044d7853b15f13246546808b13a1323e9458ba91da532362118468986b10dc21794048ff3203c3fc4c0d86720d146104b3185b62cc2603c66b09ad2ff61a58345163116f6211842105dd14ee344853a8b5b16b42de8494961b11ec8428651257602e45864ba7a1421ec2378c1ef0de202a25c0c2eb1bbe0bba5a5c12708e92d0e54f8bb7065a2f02598c63319cd060e00a81829607482c58148e388ee238a596c25d1f9d2c1e0d380ac95c704bc1774ac782060b0a561cc7f203d2ac695d908527152a9e3078e4a8307004c0c187fe95331ffc46e4a9182060b1a361c05503c21b0a358c0430d612a2e2858fda951340c42ac4a6d8a162d2a416c42108d116c666093d30e5a10dc2d8882c94a31bf491382c6949750cc1b78b7f190928e65f1832f1811287e28392cc927b287c49e8c530676308a140cc9d050126368f3898d25e928b6612833518c510068b58400943f24f41a3832d1869169e2d38f88942f2e1c4f5d21b172926ae08184e6895312a45cd8b87068e2a4213ac09504e926560e49156931b12443c1498b8a56040c17642af85ae0aba4c4d28b058d261e598921b167d245e63f8efe8b97172c774483b8042040e08189168cef0f6429340af815e20ec33b498587b2258c2934983884e04da426c781063609e2424c849109a0ecc1da8f2a930313d41d2497f9632486c58f497d89ea0eaa16acefb1fba0b547e2495f85ae257a4bdd09b0039257e1688fc6803b257c00e49799eaa25de63f8fde8ecf1d9c21e4975920211a2303c6930c0d13e67a98efb05a23f1227ac4f509f1255612d89548f174eb43c5497397f6486c5f5497188960a3a4b7c44b0801172e16d8f62864f0c9c25985ca91430a3c20184068e7722847aa44738b6611ca203c4070e7520d628f883492db189c41f496b8d2620d24b4ce9b1eae0ec47ad44fd89fa09648b5862c92bf257c90c8eb892cf426c13f478b8f160fc24afc3af12bd25962f2843c92c700043c349618d0e26aa4afc3b31d5d257618d8c9d058d23e60ba88f892b718b48b5932292b33fac77e84111fbd255638e8260929f072c151494b865e2cb24a4ca1f15ce17dc54f494796622d0c1a38a808bff17e42ff87d327a525067e88efb081a3f5a49fd09707b524f65608ae3065e2b3249dc9f92436281a49ccd79234124de2998e54926b0f1c7a8493385da24c6201828e925f1234884479b893e1e6a496cf071ebe0b447e548cd9fee400c1d88eba86b312c46af838081df03bc1ac45919faa3aac1d88fd0814f164405347e784561f9a1ebc68307ad22d633f93928d6f003c35b45f783c617da448c50b25951c1e3838a8a90d722444664707867a22d2327c29710d50f1e01a8706807f1a2c01f4395878e0e522bfd2cf0c9d15c6007857082fb15fc6bb40cd819a05f2495c5190a2624a6007849488ef081c23b406386ee018a1acc1f306b100be1bb802e924f1a1c9574925866a40ea491c229263501ee77d8fd11ea61fd47ee401189fa01ec00849219fee3d5c16e8efe923f0584934491d988a1a0c63443b7876e50342404295a1d21da414a921304720e3c27f491b849609ea48ccbe924262eaa48bc10703a924566d083b519c116560078594818b031412c49138c6e4ee2488c91112262fc41998c24922737a419f8be292232b446f48ac282f305e4295490f860a243621d846891ef23dc4329206920f2fc45248c0917c6078c19791ea920731ec618832f18992406365846488ab115423342b385662f7a0b6c16d265123fe522904917b523f684d827a8c434c8c310911691f723ec71b83af1c7523ee1da83b11d1123e603c825891ef4a9423348f38d06416424048ef86822c1a2f2c5e507e1197e34b865e91ab2d9c46a8b5a880f043c20348ed8c3a448c17185c12222060423248eb91d628ca466c8cd26c22e420fec33b03f923ae5178a39267e285a468ca2f1466234489c48e989c2239e90482f0919f233c5c548e38ffe087246ec099013e00820e6d0751f9d05de0bb81cc91b311342314833801e20cc17748d783ba0dba46ac3471511))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7ec20084a283a7425c04d827707a2074c03a87810c3a2102008c09b03f600443018645029b08c4182401187b6106c28f809b09e609dc1fb9325246618b41d183cd0c3620fc1829325107e18b40fd8231087a1794331814d264613f418d82e10c4200ec10b8010829b084c10a8571029a214c679859887ef0f6c28f84f304ee140484b83f70d6e44dc4c3883b103214b42a4858b05c24d6c147458b85da043c2c58cc4907707ec0e580750f02444415c82e100761c0235bc3db0b63425c39c44d799ee32c21fbd0970a3e09dc0fd823105fa10f426b86710a8a4e9c9df8435002616241fb87812506119226bc2070292425c1e881cb038619ec26a87868837026c67d92e3083608c43dd441b87b6147c13b81fb084600ec23082ed03de1eec20d85b109ae01d438082b90f01135e103814907b6040c40c914d09ad16c60fd8545277e0aec9e744d7840e05240fd862d0746004442687fe8837081c0a481fb052e084c122883a859b00e43788c950151026e13c841b059a028c04d8231121d026e20d8279059a028c04d84d7040e052439683d501ce03a46a286b71c1a501c34c85b105da219455746b7840e05243cd872d23421adc33282ed1d96219452844d7883609e416680a319190b3626b82cd226e08c420d809b131a180c2108cc0931b1eec58b898692c30274052802089af0b34087913704623322166c41b013609e4166820702921cb41ed917f1c1a1a642d8822105da004c00a8049260e263452888190cda4a2a166c27901361bc4166441b813609e420d823109ae258403f805b0002039c0748ca516960bb2652c103060a453441f49618136135c13c841b0462028c0508fc105c20b9c000851f001e0c142fe82f90945135e13c841b0136258489b8231001e069c3dd8987162e180c26b4b4b8c060c124b0c279083608c489b809b12c21eec4c3864b162f0bb41f1828e92c3048c4b0441b813609e400782070292191420d800101ce03a458b82ed02064534295883f001e1914176820702920c1410b89630b061a8a58bc0a3040e0524213896188464d7a20dc2790136106c90f800f0c8a0f6c8bf89608c8b18fc32285af162d258637882070292145c28f800f05da4bdc22f93090e720bf4230843d0dc632a421a46f1840e05245a5441b813609e49838123059a081c0a4800f07b645fc20d86030c8a170467c843c88370bb411093a709320b1c3c1910d2612072c40c42cd82464c1c103814900724d7c378843702a1026e65c82790136028c166872d07b645fc0d2819f10550b3613c809b01460f6c8bf8207029206940cf86430c9221c2143c2cd12be3d4204dc09b050e05b45d48466850f096c04d8469081210ec183822312f104c609893e101f603f4436409b8836026c1188307087608c41838603226e04d41438ca5051e261a143d1351dd61fa204dc41b04f2026c143830108764e247114287813644d42808960813745fc1ed809b01420a1a20dcced19d2106c65cc23105fd106e12d80d90836145c1ea83010c0a17f4321854e8837052420d8d371b7e32e2676c27919d2028404d917f23ba0a1e8d092e30a3e003c29c82ff04260a1a674c25b07b60efc64ccf551fce398c7f08ac99932369a53ec9630bfa0c1249bc08f285a14d45e284dd1615162e90d808f19d10ca61948a7c838f01540e34413a436023c4ff42878c2e0a1c232424d849a3fac77e84131fbd128e35184a30b15249e90d848114fe2b4c4938ad492173a6c63f8eae8567072c0e181a8825b04a4096888a82db0acc80d890b02d91ce610c854b00920f4237dd21b126e5082159c90b0566406a169c6fb1d7e33b41d88ac905a640521a8c22f24360edc1a883810ea21ce253ac22f243611e40478795182a31941c18a6094e729d45398a3f14e219fc389899c8a9f153c1f84701819e1c0267fc5351615258655b896099f717049714aaf82061bf24a4c9491505258655789112436508429a8bab17660ccc54e494993862d145888961168d1af655b86bd243611ec3ca87970e52420c328808b15aa2acc99d8a188d7b2adc35e80e10116252456846bd8d7a420c39487431496304c630933b14bd135e21e8cc10982145c2d7864507b619d426b4cf98982145c31f85af07b615142f24b1788ee1a8a582c4531609167e63f859f162d33ae675921b28422fca564cac91db1167e10784bb0b3d33de0d1819d03a9177e2fe83db0a9a425c41f87870bbd1fde00587f68a9f11dc2a745858c8616147774cf385c200ea411c903038e08bc90d882318a13326662921b19912c5e58b8ea689af1a8c2a284d699e31e6c21c911299db3dfc80982d3208d33ae5f88bad149217dc60248ffa43623fa674cc5f14c2412460a4ce79e8a350265fccbf18c650846334cbfa43632fa4a4d21b1291338616582d91ce208ac80e4c3b802a087a51cc581222528b651c8a2d06820ca461d4ca98cc632a251cca3917e1252e5a4894b1665337e5d48a9506420c7c2c2932099bb13742ac4cd589ba4362664ca2520922c92662cb2714522d1459981430515330e2cb88f2997f0b94643492789ba249a658c00921f132ae30e87ea995319ac33885e4994b2a545d490c0993b07a48fa4b0996422c7c4d98b090a6a0f02597c08b01bd2cb69c38892962f0ec47ca4923a18a101a33ac66b0ce219d42f243e387c6) (ReplayFast.packedGroup 6 0x149c4918e29052e153440e49238566117c04d881d220a4e9a490ca3307062dc2209c6f105da088c026878f0a4e140411889210df6104c8bf83da882714b415493a7002a177416383e9243e242c20988ee924308c4176892f0f1e0f6c8bf822100260054069878323ce2062487c2ef0de123fe38088188de31bc447bc301046d239e3bc85a704563912460cf631fd609a475d48bf82160a3a083c2c30582041c886487b972a2db49998b9890a71c1c5ef88bf16b50d6e347835a90474cb438e429b85364d3a1efc9731046486c5f18c0318020f7c5ee46f1860e07349588b1913662c8417b8b1e8d670c1c2c8458394562d8c8248b5689fb2dcc51b904917410e765b1921b16b50136008804c81a3034429c82a2809b13f41ce8583025e08dc02692b108be474c7ee8fd10d66261a026c79b073a13f42c1804d04f21bc41218b808de30e7427e8583009a214c2c8404d825e049c095800f0de20274010804d07b5214e27e872d0b060e7409781270256003c278885304f2426c03e8021046e086c0264853824e04bc095800f0de2027486f8021009b013421e458385de13f600884fc88eb081c0a4847489fb13f443d8e17039a214c08785831f9e23fc516487b90a6160c68044fd873a160c34c885307b634040d381a308ba164413c87f7246613f41e6887b2645214e12d807a8b070044007839d0b060d9428f851708c21924321843d24a6179233ac6630ce9160e11b8582909b07a44f44583839a4ac42808b08873b0e74429801105de1066958862e873b3234315858310a600442808135083210dc9f0810f039a0e72317c1cd12fd0e7655b8bf50c5e0e745bf808b124e2ab22c1c8530b06004428092b11292486c49b8b348b070d9400882eb01fe160c34c884d14a1160e00882eb03a62e042c183651177494c3c3486595863dc21cece9d1d9a3b0c1ce8ec68bef09142fb4853802208da426c0cd0486470c13c4843858e033411048418d0e155235ed28b2711104e55b8413108202e435e4841a43650845e1483b85ba392a415c23105324e9a411cbdf17de2f6c1ef8bec8ff70a5c10c477b8426166239cc31b0cf51c4e7ac8c7f1fd91bee2048b168d6f3fcc63f8f5e8ce70d8c15f417f82fe1162322c1491b0a366c6958da311ce1fea317c84317e9189e3bd82c08c4304ac24d8cf68c370b2418045f7842600822f1c9b3136e26f44e48925138515e645985c3087a4bec98e85790869177e4f89333140d124e0f284928bb72f64521933317c5167e832867a8b17087489b454982562302251c6890be11146491828e872b3ab47ef83b11fc50d4607d815083a70e548ff409ba2fe18b484b40118022074c3dd401183a6026c13b801110e613cc0fd84a306a2114488a852108c601d40658637275e1e044b68306894700444ab845188d20d460e982ff0022026c13b81d310e629f2096d065025a45420e9c4510022026c13b83d503a61cb41a890650332426c1188221002623da228c01101360f540e983510a02255c12184090446096c4bc8ab7158a1bec71c43f5981e305c1968aba86a3026c13b801103a60b3c1ea909b0e5a08c492f906510e6088400985db11ed0b3e4ab846883a7147c04d823104ee004443984f303f60f5427b81d3058b184c3c341d383a64b8c0e9809b002208c413b83d509ee21cc21b89630c92108c26a88930bcd074e04d801104ee13cc0fd83010a3e21cc21e81c392c6192433a402f858a33847a882cf1ec5004604d80110386074c017843908760d4429685010a9644dc17f89870c06332408789310b150d4621d823105fa4e9c00980150f360dc4161814e805f00bc1a887ba811f486c0478b3486a3070c0e9802f0812004404d84f304ee096c2808223046213dc4bc83cb0f364f4c1a892e3040e14b49d380150846219445d88cd03ae32fc53a862f14e60fd44fe8c5f0e262f021fac36f05ca1d0460e8383190900be18281d30386026c279801104ee096c280823109ee0f2c3cd852127a612ac1a8830109a6081c336852d0ce20b2421e93a7277e00f400a84352642101441583f503ae068c53a88cd14ae29cc228841102263d5c7f7802f1d5d0d46118878100264e9a0e9d2530387004404d84f304ee096c28081c3071e4c9497a807d0e5a1e6c9e983db0c5a12ac1df81d3264613f418481810c4e20fc34c90c7060a173442085e7046200b416484370cf6075c0f78c9912e206141a88a6908a331345e585f718f1074e04d81c30c5a00443cd872d264a074c21d84370d32179c22883f083a7026c0e18243002218b4279932504b60f6c1e683bf27a6177c23484510d3210f418083f1086619cc58281d7193225c441141c38022026c0e9893f04ee20640e581c300ea1e0425193d911ed128e23484630946456c8a38cf1060d128e23484630c4e485220dcf571fe608ac7324401880628e417641d3802208c449f81d287ef081c0a48499265e178a0e9c72d07b6206406982208023026c00881d3246618b430d93251081074e008841b03a6180c97341d387b6004484b83bf013609dc12d850103a6326439c91371612233416c896883a7026c20d83db0022074c28f81fb0a8a159c2a4852d0ce2425c315827704b614041118231060217a421c93a70012004c00a8137277600b41fb8589109a006c0eb828f19d6167c49043f78a3e)) (q (ReplayFast.packedGroup 6 0x324490d88ee858b4ccc4e942b1986a11a2150cf831c02381437482b1249a32d2047c3050c06023a12bc78f20ed094e4f4921b13d9023e04782fe82770cf45f2408f860a17f421d843904a604ec016850107b6095c4c38933021e0b8466289272436023c67f8b3484af0aac89b87870a9a152a129c31d02770bfc2b083050bd20b2409d8253001e144c28c82c482770c1416484390d2e17a4016843b0bfa04ec129c1491b0a32b46cd8d8b045233bc695413b8b8a15843e9825302760a842c382568543460443482a084a7171410d9137130e28542b08401051e158423481a70b0e094c1f44373851e25ca071c9cf13a627444eb80e313a90c760168526861f2e1c89c8b948493190c2118964842f183c49a8ee882ef0dcc1ba905481af1f4c2a7402d81ae192c01640d7842e00b406b81771afa17fa0bbc01101af05dc06b823682ef085c06b8515005a13040bb85c700ce1a5c2bd8861118a08d20bbc21701ae145401684c10b1a14040078235040e052412492b1061e1a5c30985ab0b720dec30483d308d204ac0938177040e05240d185870ffe166418e8b331692252c15391ea863b0c741539352861f08d426085788493035c10b8515005a130400782490d2e184c21c85b9061d0c76479847b167a23a4589430fa5620ba42018587128222e2124c4c11bb1035e0168603005a035c10b84c10b86158c2b091e3061d085e210802c838b21345f840d7969600b601680d70a3a01320bfc17f08c504a64da89bd138626e44e489c70bae07ac3d940d7838a092409480d70f760bba0e2c12901ae08c4124843705da071410b83d3063a18c4233431d840e052400785630ac2224c37e85e10032048c4924217825208c4103814905da071428d800f076e1f342f08523042a085c26a880f0ac60f4c1f8831d0fca09e21dbc23108ba081c0a485150ac6158444985e10c5211da124c12901ae00b49de8469005a04a421e823101ae0bb40e285150a360924455935b0ac611da166c4c51411092628d8515001e19d4124851b0a2a003c33a86e3086909264ca843481af108c23481c50252145428d802d001e049c21e86750ac6035c18282eb046a346c23a856104f2223c1f840d7801e0714094812b024e00b421e85630a36145433a850104620f4c10382cd029209e411c909b0bee15841f883f70c12178410b802101ae09241db44c58bbe266a1dbc149021e33dc09e804506920d645e483b7054e10b60f08a5e876f0edc52f888518250ede622836f119a0e5439e890321d2165c1468bd486b3486c0f488b714b6330c5324349869231846448c39065e0e521a4d21b116e298a022c859054e01146228349140e26744f988b514210d26960899b13424c544cb4045941e284c02289f685f307a41db4129805a04a417c8307038f4ac40e68a2316322c8c58f93db14f504a617c81c7005a0c1c0e2825b046a0d2403d812908e90d260e283d305f2071c016830708ba2ed42c842f9838e4b8c11b41c7838e00b418041c7838a00b411b85150a36003c2b18561256210f433a85870bc607341a441c5809a00b621d802d106a1474008402d906a188c16487eb0a2a146c00786970aea118c17c842d0c2610e42f4825b0ac20f4c2c3802d00fe351402d840108b2131432288b91276106c44d8e4b038e3d52016c697001e146c28a86130b0e11a42ba85510bd2096c0d4861f038a17841f884c51e4e1614164802d0c8a22e46d48359083519163bc88e703fe169a311c42d05fe20d217cc835085a1fac28d800f0872096c64684630aea069c0d182790ac21914337862305f2197c3ff874e8c8b17a441f82ab0c891fae00888348c3f118c2ba84690c3e06a40e2883e885b24dc41a8011001e1a5c21682fd0462081c0a4856107e2182428085870b0a1fac2038907051e205a49bc8350022003c34b842d05fa04d40d380110a36003c2b087f7046232cc1f884630b0e188c492c2150f0123fe47f83da81af0a5c06b48358bd2096c7308fd31ea6463c7ec41ff896607fc27145ff8bfe3302410c5170c9220d240bcbff17c201145f541258a260492402d09b191d1fee03c895c86970d2c5c1465f80921fea2c2c4ef0b09193e0e5864e893b127432f40478296011a26cc09909b11c061b18816824b07e409246ad8d261ab2138c00f04e11b9e29785310dcd09a61348f5689cf3104627826f18990a6e1b284fb0cda0a6c76584e682170bb401d882081a3042c2c480d08de30cac560458b9d9a409c1318fbe84d33f7c1348eae88272d4490d8b52869320145fa433186921c1c1988abc82e71fdc0b993d886970cf4198834b1855013602686f1015a1c042098925196244cc1ed892f126e162c49f4937843e495a378c4130de21c040268937034e0c142c849378f1e149c22f8936927f1c441f48a14926f18b490f8305170124c6279937f23dd1c0602686f107b6104c4978701046e08c41708927044224946584927813645ac93549258846104a380c04d0de20f6c209892f0a4e003c095812f024e1c0421e823705c24a0c118926b040e08840a480130c41248e517921b1465243e5b5921b16e1104e2098305121d1ce60c480ad243e0b1a27dc4fb07e1104e2098231009a4bcc37882ed125e1e3c29383db124602b40f7803b0e720a5c109926b0c3a26aa39cc73909d1248e1ed84f3009a) (ReplayFast.packedGroup 6 0x28c67e44758d264d74655882686b72d8c6028bf1155a0d6c60143cf891a1244437431b8f1e0b1a166c50b18cd042e60d8c7d0f1a29aa01dc10b06360b3401d83d904620f3c3c7892f10dd0f3e085803b059a08c418d830107b2149c3c78693020e0a642fe84fa863708c408582cd00760f64293878f06021a4c1ea86430bfa035c20380c925c60c6c4b981bf03da0f3c4ac431b88724b8c4288372821708c423a800105da0b3401d83d90f1e24bc08582210012004c00a8711229a0b1c8ac90650649042e11883d9125e1e3c176800f0192084c8d084fd10860b1c085831b01d221b43fc8433130913f600c82b91af111d6166867700750d660f281eb14890b3601d82a787b2004214dc59f046106be1ec890f02fe2dfc4918493035e078c5c541af82fe2dfc249838317161d04525417f91a62e3a068c3d9252900ee0bf80d105fa0b2401d80e901ce088c06c845505da02c420486fb051e10f428d888c81630b1407192ed0c1e02c47f6417f8076034407480e7046207e40bf8213131505fe068803b01d2039c11881f904f60bb408182a7009614aa068c3010c0a17f401d80e901ce08c4068809f013206140fc822307b20f5421c843b09863e0c0d78213042a00843c585b9020a05fa0d7c4fd080e0a6c2a7828e81a30b34180403b88ea0bb417e82310506088c2f083d504da41948a8925f040e07e401d84c3035e426c24580d1175215e4475828f06b225e22f0c26d24be0f5417683d9035e1c749878ba925ee15e434c8b2d058e005479388128af31b2c22d876688eb0c048329151059b181421d8974835f036416681af10923a8c23a87f500863b6c82a83b320ad135e057833704de155a19bc579066e2afc1958aca866f0cdc1a18c2086631c1c19884d710a5177e2188850844b1e1c232842f044913d627a92e08b9b4d741a444e38ebe138a0a7d283029d16562ca8cf68b871e3c49788308b73003c2618814859b23ec16645aba25e220a2ccc64b1041161e1fc82248b0b3bf47f2840d1fbd160e57b8afb16022bf457a918b15fd153e082854e8af7408c813840b203d15e65c28a8f065a2de22a7c851270e21d228dc07902060c6c42345158cea10d227ec10309f9023e435808f11a913f65639387042d135e5bb8333151913165f88b6306862ab225ec8a51dad129e25d86a486630cc44294475897a42f222ac8871acd0fd65f9921b18090f3e203832310a509d62878274878f19bc32642a783aa040c3fd4139854e04e2169c2a705a607844fe43b79fea40347e683c71e110d465a28507169104de09b92e285eb3f7c7f483b51d590b4e153813914bd04f64bd8260826f108c17687bb087610dc16980450b3a19e474f8231040e04dc05685dd101e0d4452682f502790d46327882485eb0bb4154928b11a22dbc0f082f517162e845be8b7125d60cbc64942f588f61e5439482f516d60d445ba4137808a1674169826d087604da1acc8cf152e4ccc1fa8b6b06a34d9c5b443498c9a301c40a430d83d22c32169c25b0592154420487bb04463e0c35b80e30e2632d43d787b10ea21be43f684c91ead0b367408e7b076638d2165c30d1eae12cc7f942c59ebe183c7f942a19fee183c7b1425792620fa2126c2cb1df1073e71f883b1cdd023e40188c2808b0b1416685fd087210ec04785e9039e18ac1508045005a24bc3c783db0462081c0a4878711760f3c9df8221002600548b28257058644d426b828f16f60932166c04500990b1632581ce8543073c325808f008a0bf402641cf808a0c7209cc1e910ad04de09b921b16d628bc5c78c45092504de5c582a717162e840e78b8b06de24843a04045811e011409b85fd0ac208c410381490f0d04de0168d570b8a01142fe86030872023c21d869707a60bf42a882230ac208c4103845502920fc409b818902720a8209bc231040e05246ab8223026e0b1409a85cd059a0d44103814907d2193c67b42cd821e160c2c38db905a50b161f88d570aa20a8209bc009002a04dc10b9077051e101c4b942499dfa257c7aa4045808a0c0210bc673101107d65ae8b4d16c21dac5ac4045811e011400782310ac2081c0a485190a261a54321847712560924449413d939a27541628992808b158c02240e3954e3992022c301011e00b410b8231040e07d42b083d30b8a0b9c22a8149005a10f408785610a0211a423a858701c6069c1f88585118209a43048435027a0d240228359059a102c2cb8c931fc90b36481839481c700b42008149087a158423a858709fa0fc4468858501c631140f08435110a04f41db4217842e0c02150c46311b2189c14782a112e5085e0fa808f059208c41038149005a17141e9856108aa10f46ab82231a4e118c234857508ea431c0c287d307e21614147843508020b340e081d1011a19ec5579181042e375c75744758cd60ac222ad06b09e24c2c1d4440190f628c20fac02d011e0f4c21b842303e90fde056803910210ede9608b7083eb07d4180429b842e3d5c77f8e091f91085e30782171ec507d62e28d570bce0b2420485610446108420a8f830462081c0a483f11e4e0a6c0c282ed09f607d47ab8eff1ade3fc20fac80b0c1e392c7af8ee91eb23d6c7ae8f4f00561fb402180f103ea129a14dc5c51aae179c2b0820702920fc43e980ad10ba115401d87ff0cf60bb414d83e91216))) (q (q (ReplayFast.packedGroup 6 0x11f4009806d00de10dc05681a10e9d11f601c80aa8557108c899406588fa368c0328d85081633446cb40659a5611f46d1807f00ca35ec0d38d85006e0aac98b86f50f4a1f2c3158c8c88fb03d46be4419a30a09621a5c16b24be14aa19cc34b06722fdc5b3832b17cd0ce63158db906720d145ef436398fe393c7ba86b11ef90d6e1ad8e4f1ef23dcc9068f4886b7474463f8e751b7e3eb2193c023060d0a9e0118236817f003c3218649017e11dc19386a3054e081c0a4835b046e10621adc0010de50c9e23082a7087602fc103814908b610241ec843708460c9c9b485c2864f2adc28083d901b212ac6e181cd17ea0d6c23e87970f520c9c66e80b0864f0f641fa42a7817e081c0a480230f7502fe1538461017e08b455b850107b2008c1ea836309ae360205fc43b060a102406c93b11fa63f6473080bf1fa10a9e19382a728564ec4317432787b2004411641338a9204ca0eec1d903ba28ba113c227064d18a633586631189189e8de87dc8c2f01fc14145cb8b6e1a4c48044ed8c9610844068d570b8a13b42e58d268bb70bbc1758039034e509a2e5c4c10b960dea2e6c5dd0fca02b22e5c4ef106d08f613c851d0b22256c15483b9039a2fd45118b1f047a2c522dcc4110e91167e01382dd045636b227ac4b304562e9a1fdc4b30456010c27d435987b200b2160c4f500210ace159834d068e2c62159ca7b068229fa140c73b100e172a129c97d00321f1a072c12d0c62028c072800f04b6118432082531b0a40bc73a82b3087a10a481484cb00860e343ae86f91b4e3dca129c5b901ca028c096846108be19040d3828104a6003c12d83af1b9e40dc73b82b3087a10a481a84cb00860e343ae86f91b4e167a159c5b30b520dec2918626850301fc1fd90d5247e016c1bd4253825a3f6a072c253014605ac12980a3025a117c23085d50c0e16e40f6862901ca19a40ce82b303aa04c406490c521ba4a0c14042b383a24ee2129c12d08c21754303843d01ca1a549ae800f04a604c40e886e30b99094e07286950b7204b423085d50c0e10f41ed8431218a4a0c16082d50b72039434a812d08c24d742ea86070cfa19a421e83db0862431494182c106b20acc03f88250166094c1fa80e107c2420c5f8874328650ace15985cd903a09fa160c12d08be11843fb81a7078e437406a828081cb04b4326861908be16e438a8645013a43549ae85650c9a187430b82c10c321754303800f09860f6c2e69097040e09647b28bf501ca176a322c12d0c6309fc6f38ec48c531fdc89646278a8a0f6a2dcc5b905d208dc22f84610b722a5417785af0c8e190431393b11282261a313cd1b10be231400a9273058d188e00786e31329187e09682828b7304b42dc4605801e244a096c02d014605ac3258649001e00b4489812d005a028c92f87f7001e147c28b851d002225ac4ab845f0f024a0c54a80ff026219c410b412d805a028c007812c8bef14e49dd43c799ee199c1e345e3a6ba21da2f0c0e10ca20b4a2eac6630d7516e60d382828b3f3ddc1d78f7a81f703ec4364595971602545684541867e0cf4191448d8922123461d82c2826f0f6409b4511805a0a0a239c207029207e423943918722466223cc50719b911060db927087bb05141ee868303ca12043ca877f258e1f546da85d52242340c3d08dc70f66295402984af196a03c47c043dd80aa4d121c9c6810a0e3e5a191ca9324362a32094c3d902520f744e3412987b204a44de8323086e26fa094c3d913220f4c4dd83d9081217a419183931362457c34a812887270f644e1868925e21e443b48a790d1211e43ca87d5136a04241c9883920910f761ec8323087226fa191c3d913860c8c4e486950aca457c4dc8541136245244dd87910ed2484c1c889c108be268c993859d13650c8e1ec83dd0c560c8c2b2844113210f7674f83d90d2e15948af8541136226ec2ca89c90b3e270c34184790f2a1e443bf876924263c541c789c10a220f743c489b48b3f24342cac6970af3159429e849d1d3e1ab2191c3d90a8626c41b0852d13923a7c2ca83230af2268a2cac3d90f324d5c4e14323938e175433f846f0e561e7c30689b702ea271c4da832302964ce22bcc3d913720f6471587450f32499c4e1444187b226e40f185510cfa1a5c4e189c722921e8468187cf08821e5401384af0efe4cac96340a7852e029a27dc0290fbd13d61ec8044897b3f2c72f822b1ea1124e18288a7058d109e3448492859b3a6c718822b1d6d0a6e1e8892712b506460ed808b0321094628782cc835f2cd490d8b44833729b45814131886a10f2063c0c70dd900ee1828023807606bc17e825107b2003c098857903da008c153892f053504c607380e90262066c2138a99046109460d782fd007615e40f684fb04a2209c22f861902e60eae1d5801c84a300ec0d782fd0af2165427d81ed004607b421181730c0a17f4231877d04a203ac13084f51b7212f22cac7150af306bc17e803b087604d21acc3591492078c5f841af835e0c022a7cebb076a3fda0d7c03b001e13ec0d781270256222a0d7c1af00760b8427d83d90a9e44cc65880110a4e24bc000823120ca088488889388a9f108c01d452b824e04ac2ca41af89f609b414181ae89f700ec07380e9084e003c01c823109f61b243ff802111ba1d3c21b913289f7039c07484270072) (ReplayFast.packedGroup 6 0xf64627850b14b607941ea84e682bf0f646278c4d0d1a296c0f28beb12ae2b346f590fd0f26438c0af807f20ca05bc61190ed08d105be199891e82bf05bc8578c5302be05848768c22853f0a7c1ea8c4114b60f646278c4d03ca294a14fc69f18a231345df8b8703522b3414f854d22fe46fc11c8c230d4a1ccc62946a58d4a45fa14fc69f18a22efc5c381a9053e22f4352c0790b950a7e14f8c408d471424a10429f87b2313c2998c5314b631340f2925c81830304440829e8d3f296c626842718210a4e14990eb09ad167e1c580431a41094e8048e6d1e1240147b0859f2019016e02d8252820b016c08240fd80b603f226cc05b09b1122602d84888cff016c548449180b6124233dc05b13050a9e02d82a6864f016c193434b80b60d2a2e6c05b0b9913b602d84ec8047016c011447580b611d2249c05b092500ee02d803a844b016c112451b80b6146a2efc05b0bbd17fe02d85fe8c43016c310467980b628e20e1c05b038519de02d8cf68a77016c29d467380b61f92337c05b104919b602d88e28cd7016c43a418380b6060a081c05b020509de02d82768cd3016c428466780b6258a327c05b1301179602d85e48c9b016c449464580b621b231dc05b10e118c602d885e8c03016c300412580b60492317c05b0ffd0dee02d837a8c4f016c3e9445780b6115a30ac05b0f8d17de02d87868b8b016c3a7458180b616022adc05b1aa5120e02d855a87e3016c24142a580b60fc20eac05b03a9097695885f7046a0f642ee825d0b8a087a12ec6951f9e184c12e80711f1e38a414b91650c3a0a92309d2b1142917de2fb80791f9e097450a45f78a4e3f3c50a83db04ba38a422f809a89c722bc95884e286573034617832b189117660ef926721ca0652255cee91e023c1c71f93c70955138e7a98fd11fb63f6473084e31ad23f4a2bfcf5f04d64022279c4f300f200b429440fb80b603ea00cc00b003215fa01fd33b256a00fa18bc16105f71d0439e87290e5e0c5c17d45c380b620fa2ddc5b30b5213d2062c05b018912562d785bf092905e6064800f02f115fe3bd857e8b4b0f6401692c88b3746c48f8455d8c3a22c21c6c6db0eb60e322a4c5bb15c505e612182a3053e084c336921d02f20c92295c51d0bc50c7e121831f0396189a288ce6b1f3109967ed82651f65140e2a1925289fb39ac83044e39b4e0bc473a44b180b6192c2ff40658332144202dcd7d1b0a016c43980451229016e03f805a8083010401584b1099a138a02dc06500b513ee320864708ed1366260852306f5135e34788d6841b104425d820c89a32ff402a8a14825304a44e244a7876a3f7a246c03508220ee2244c4150209110e30a9006881f1a341f043f78cb634221dcc4a7041d094e225940304a50e5625883798b4a45543f6437788761192084d2f90f2a1f5434493330bae496c084436584722ea2149c53505250bce34382f281f703ec9af40a981521efc05642bf88c2117c54a40fd839207040e88103221a0afa07dc0fd01f6048a169c2dd096a15b420791930eee1dc437c87c510aa1ef2068c0d107b228d212ac1ed04a90b0e32580be83f707ec2fb42b980ca0fda13ac34f04e90ace09c82d2842301e4367417786ee05da03cc3d900f107ce892879121d244046f187970f521a3496a86ab0912423428185350aba12b43f081f3099a1c1484880b90dae08441b0846b0f321e7c2ec83b30f0a110c1bc86ea808f011c95c4299a19a292a13bc1ed0c7509560fc84d8847b003c40a41d7885e327a0e3c2fd105d06661ec819883530f640518199850601e413c4133836a4ffa063c1e521b5031601182fe80f3031403c836507720a9a062c079018e13cc0cc8299018a0f54008906d0b2103160d484f30266031c0cc80790532032407581d7018a0f54836869f20ca1404246911109ae0e520d4c4f30266031c0cc80790532032407581d720ca0d9406283b90a020f54836892f0f1e0e5426b9111057202fc24982ef1962087a0ccc0790266024406380c5077244dc0cc80110c5d066689b88230d6610ec21c813512fe22844c340c7826601e40648365018a0ee413b80e90f1e031c4978121054e13440cc8091226e0b0c203897e83330d94153821e826701e42938243018a004423485bd02da3f3a03cc0790a4e0ee40628079002208dc23485bd038d035e1598b3916460cfc54340799c5221cc1dc80bf00f2147c27981fb01ae19d4309843c81af01e44b186490c8638a427981fb07aa004406b8237276213ec11e4079818a47bc38e893100f204cc201895082670ee405f4079877202fc97984f304aa0064498871d018a01e44b1887e80f301e43388224818b13cc0fd81ed018a04b497981991c5223e412a934f22a20754005801308461fdc4c2843302650666062812d25e60ee415380c5025a1e3c23080c925e60ee488e8f8f013e20942cd9111232e13f42ed80010925031606289570a4d03160f683b909e638a447c819903521e6c2938011277220cc0629281029d066627988f91c5206621dcc4f3077113ee008859889eb03242b84105a5fe112c24f9017080a384c08244ab8456010c01484fb040242f48c784f503c21bbc3438d6521751246278844b19b6500c00c84050f8e1244324856325e90526021931325b901261038149260e0124025882488fb126c28a406f80ca)) (q (ReplayFast.packedGroup 6 0x9ac2768df683530b5c69e4179800605e410587730e3e064e0d48cbc82f3040481c8dae8007000c2068d05036201aa001c0030e961a74109400388da11bc0bc83ed07d6000c242838082f31dcc38f821280d711b4235817900d62b942388c6f19c60f5413c406b99c6064c04a8d87076a01ac11d81bb1a3e06346f041bb8376040211dcce31b0e0ec40358d17031a376a0c9c17908e211ac56c819307aa26b20c9cce31b0e0ed4035810101b20b3c16e823b0896347c7058d6b03263892167c17908d611c41e98ad8853f10bc152417982f20404195817900d6361c671810108da11bc23583d507a60a7c64083b505ba347c1e582cf08c219043238c77054a10bc6b542cf88d611b42378c81086e118a14fc17907a60f5416e845f08ba05e41e98ce31b0e112c1da806b1b0e04042c6865d0cb2194c2358d1f1c1635ac0c98c7918f6155487f863482f301ac6c38ce308e211b42358c6f02f20ed4225845d08be31ac14f8d6b1a3d0a7e671830f020105e6236846b08e231bc6c38ce302020ec41da8e1508ba0b3c258406b9b0e338c080847108d605e414f83b1076a385403584c10c9636dc234814f1bb60cb461684f3061635c2196c1790202338c6c383b1076a3854195c64b063b0f541e9831c85bb361c671810107620ed411d8e1482f3338c0bc8101083e0b746c38ce3076a382c70f8dbb04161dcc38f81a919a50c3e27882cf27a50b7681c8100853f109408042798116282a11dc64b063906ee26081bb088905e60808425098213c416785ff0a4a05e41d283a908be44ca109d0d30352333a105c57701ee0fca0e9c57d0c9617fc69388d90ac20dea0c9c213215504066c38101032606c60d3842301f5064e0808da503a6435c1058da503a6435c0c981b1091234620d8c4110b7206c414f874a832736940e9819304f2104411d429f8d3a06a466642799a3e0ebc68b423b8326369411d8e6b1c49082e0c98da51a26380c705841103620ebc6ff41d3805600d465141b188da11ac20a844b18ed04066718d8703a606c46d283b10062064c1da8e151c1608ec20484111a3e0404225896f202e118c2328431078d074e0c983b51c4906c66d2803121ae064c1da8e1e832736940e982790362082c01890d71c3635347018ccd0996434c115869d0325082e67a90d7005632820d8c1d319c6082c238846d08d60a7c16781b107aa112c63741b1889606c2167c47108d60f640dd83d3011a281214fc2790762364a13cc47108d637cc65e8dc9008a008c1ea8b3b045634f213bc4230b0219e486e842f089a0a9212ac56126d1083e25d820f21f61d3424387568417082c016423b841e084e85990d28417074c03c827883a736940e9820b1ac234b46c18caf00521ed4377875509d6364c0bc8d448417361c1058da50426149c238846d08d60f5405f8c6f18d6117c20893a11a09082e105821387b200b41ec81d3015a360c1e9847108da11ac5c98c6f08be2ea419541d39b4a08446c38caf1a5a367401c8d050822074a105c0ad0a4e117c0d841d385ba1ff20ddc47108d60f641e9802d172506c632e846d036206ec329846b173a282c11d8c82835311c4237838882f30f540164175a53e44e4128415f91222d942878c0a81d7079c77940cd977e486c5e54021887a3f447ec8fd30852082c730401f82be0f6400f8a3d179a35043a287990d1e078c2408bca803f0334010801f01d605d445e807901924ee42e58305256105d6010815f01924ee40ba829f026a2b745fd8119067e3bf20baca69148e4c9c50e417194d245a456e40eb859e0082066c021003e057c5878b3f01924ee40668a2703c60f645a0868f225243f2066ca81067e251c1968b1d03a62caa060c3452271008601080c10a16057c06083d501221a3ca1982e50e8a14cc3cc848118d503061ec815f243631e2048c1eb03c629a2010c15f07b22e5c3478a311aba1d143cc91491729007e0af84e70122007c1ec82370462081c060854d09ee033417e80011a220082066c2370c0623da060c21504460f648d0807901820bf42fd847304aa3fa48e6897881830b2c11180d906020b240584021949a100200fc16302be139c048802102f20f641ea8ab7061e44e463c801f18d500860bc80c9004244540118f9b042607b446e8103013e05c413b85c5013212a478c885a804307b406481750182084c06681c701d61bfc0108103029d05e60bc80c1804603020bcc0c9040e0854109817903522dec2548099222912a643c802305dd06a6103821502f2084c06480cd02ea06a40e3825584aa0cf41a28bfe84ab2e6c1a08b5e838f07b443c86ff05da040c01041a98192095488a417982f20d0c4f54179895205e430e83d915be28741918ab50d1e078c19e8aab06de22f43a08079049e1ca435692a315c105e62af83430de102462738091038e05e406481a9127a0a9c18bc5bf0b5e15c20e3c2370602042e30180c48123042c04884e7054e16ec68a8236821702441808fce81830324060409189ce057c1ec817903521a7c45e8091047201e410381c7156e042c8d28317227229a218bc31725b2306218bc1430f1a30cc18b8ae08d3f057c27381a902f20f6461e8ab70d1e46943a2873f0f321e9c87e8add18f6287c61844e797960a7e90d815e82df1a048b840eb8cf600e4075415f853e2efc626815f170e) (ReplayFast.packedGroup 6 0x23e047928b067104b6344805508824a4a095c7e9025629fc1998b2882570cfc19441278c06326a083d3b106b5032e045899280eb11dc10e401b850a058c29c400d801a032c00d931f00de01d4083406f8c96003200dc01b0196049c0378075008a0972093c0cb00ea049c083c01b115e041c730412781960a74006410789a2248a037c00d0c960034320864708be01d4065826d003a01bca018a15054a18a489b40cb801a192c065400380064aaa07ec0030d5103c600186c481a7000c3d140cf8bae17c43ec87d10f321c9c24092a314bd032e065801b056601d4006858d0c8e190415285cf019e034c2db826d124605fc4878d51084e2e2a069c0cb001a190411b86010601033e0068641034a067c22f8647019e026c31d8230819f006c065887707b5032e007800d0196033c30888f6819f16bc2df8544819708dc06586650ce2117c327801c819701d4006801b08be0eb42818d2f0b9a487c1ed859d01fa02c452681f4819300cc4448f56806700dc0198efe81630924143824d1dd101d609680751bce09ea03ac0e5025a003430f809d04f601d42db85a9019249cc94191970161032600685a90b6607ec320860080eb04b413d861f013a0394006801b0192032c06782e325060c141ed807501aa0c5a03ac371083201d41e840cf86020392065c0e5025a167418040c9829a0392058c12d01ca1a4c2bc861f001a006c00786410cde180403a86110ce5029677f8f03075e3c2203ac0d307b500462f2843c801b004411b800c80df117c6f3917f0915004605280b1003601bc03a8461009a17549ae82ed057e10f409881d10c4620745268010816301d418040a58162178a03ac5fd001a01d4280801b05660bf403785f7050214b42b083f528420b945f840758d2601d426188270c3208f49ae83ff001a003c141827b199608541a44075801a0bf423a800d05fa01bc0c28407076e0e7428585e307e901be05881a7050602c40d3800d00de1a4c17e8461104e1b2c3fb8619075501be00d800d01620acc0d3810f04da08c4103802f9246243c442817e801b032c0648613019e00bc00680c9014a006c03781d105720fa403a86491af24a0c07f821680df0294064800d003603c401c81a100de19ea078c0cb0fc5033e00680c9014a006c58381a307d205cc28193a88197003417f402f814a069c00680c904da032c017839c81974d7400680a501960c1c34988270c3a14ea017c00d01960c1c941845f08c2032405281a704da10e40178582819702940d3800d019209b40e6839c814b0324052800d0195029607884610192006c0c4800d019e029422f8649080a18543c781a902020c1a078c00d05020fa446084611bce09a452b841112e5033e06784610192003406585d526ba293407886930aba209a078c5e305022fd44bf83f512e613742bf8958819f0034064826d01970a041ce40c9801a0bfc07240a585020dca006c0a501ca029400780c9025e003413885e3087a144c28c8675046a1a540d1819d0c8617dc2a1866c801b03240958127014a006c007800d05d6013434986c7090603c46f388fe801b029400692b104da2852064c2ef014b02c405282e1001a006c007828304da4d740d1819d0bc6248c50a8bfd097a44dc16680550c5e392c7368e6310f21c0c1ed80cf05363972058c01b0089029600d804505da003415f8461050609b4008c28f142d003600d8011014a00e417682ef001a011415f801b051e11843158253142e29346f383db0a1616c489b8b40801b0044006803905da4534177801b008a448a008c01b0162004402285e28023069c17681a508c202c400d80110192027413d9071019605ac413861d0cfe481c32f810682d70c140584107a4ae0f6a065c499107a0c12064d1c5149a1bec50b4011802208443c787388163069c177409f859602c200dc0c901ce026404f84610cde003c24d843d0192069c230809f001e0264073866f0936117c0f680a30196067c083816b0c8216cc2d484e305fe18041188539003505ae06285d50c0e10f2083c3d900f2190c32586bd0f1e041c20383de8197032404c809f001e039c3378461034e067c05183d902d6071c17680cb002a453403c86bd063505ae24d8ce4819703240d384610132027c00780e70cde126c0cf81c705da00548a68829087903260b5845f08c244541a58199202e0324065801d07b201e43c786430c961af46b6825703ea03147b241a98a86152c11a4193932627440a1868903ca45249618795021e1ca43ea930d007e272a0bcc68d267a399a0a5c00302960d7c3ca87910efe1aa49a887888203003c08081790b5218fc26c417986b2040426086970bf2189c294410187b20d642ee8697008a198411b8631046903c6330898880d705442e640039b1a000c6cc8d871b3a03c408084170afa132c869869d0f5601ac2e485e90c0634d46ba8cb680d705e416490d30eba1be4080841700d6132408281d31a8e0ebc6aa41798202105c035810503a6331c1d78cd281e3040420b80f1020213040358e25020a39aa078c1010982434c3ae86f901e2355403581b11bc2347c16b84c919a503c6869875d0df201ac1d780f11a8e06c46ed8d1704d60aba078c101082e04140354003800605e468680f11baa06a40c98cbd0eba1d6401386f90eea0fcc2428d3d040a04046ea800f04b6)))) (q (q (q (ReplayFast.packedGroup 6 0x181402583d9038e00347ed929f243609448fe404b84460c14020c2c1008218144864041859e01041a5809901ce07e402588790205012e025866e82070104167834b01ce07b40fc88dd02060bb4301828682eb0f640ba42cf85822432020c2c10bd20f6406c913704620b0c293804085870f640cd4041a01239b47d580411fe90b06009843b001a172a14ec3d9144228641be8a1a8527243c4918a17171205fa0bac175053a09c20bac25b02e9032e34780cb171d030e06182928573003409a42b1834e00e4a14422191660882157c0610e12388201fc1e3028648a401f429f87b209c4577834318cd0a76879850722722e4214dcad102322fc2148ceb9008a3aaa102c4b30fce121c2d1403380660812143c1a705d109fe28390ce820f02e418980eb020e1cf213cd3a302360474556426383ce07ac4e9421b808a0a0a108cc4527162cca0c9cc792436313a08fc1e3068e047c18883b31549063e022827e805b004c016411f84c638aa083d0e923620a42022c0450027004c1ec811e80270f64143872d020e0a6c0c7843b04f2004c9f88193046e1e6c12d8079043607342ba82ae831f0f64143872d020e004c9f8852109de1e6c34c85e70549041e21c83d9053609e411b828700264fc40c9872d0436148427792f504b6036434c82a5020e10241584013850e004c21b829b00f2131c234403d91b20a7a009c279053608dc24782b907b20a1c3cd91b70e5a096c01e821b2762063c21e8661042211a40f680130cd20f9c201863705aa25fa009c5750ae61f0c97083a900261712108c0d9020d063e12d843b053900f613c823704b601e406c81930d8e4ac48ee843d043e10241b18211007a40bc0c78f7285730a1c18e42afa7620a74330897f064a2e0214ec0d9087a1024083429b87b2149c143c02104f309e414380c50076190c13c80010b850a1e3258278802300042e0801084f30f64160852684ef0f645308ad302322fca138cb8d24362e7a135c00d064509a68ec8b2e81ef49549494047a3721e2407b804682670d34099416f83b6022c0b7401789ba005c1b7865b0bdd098e7c990f482671a0c099927883ef07dc0db86d684bb06dc0fb425797ea4fdc5fa8c3f18d1095683d87b30caa23ca129c1eb03d22802124cb4f16aa0cbc5a8412f87b204ba01bc02b006e392a114c68719a901061148040838f028c0e341578c4a055a0ecc68f03b1072e0e58248847b074411e424d859211420a4c375029105ee0bd8586849306fc28d423d8382177a11dc225168d02260449267036a1c843c94225a4362cda0c5c2ef03161f2210bc34f03be14243518657201d083696b85d883bb1a4c21d890082df141c0b741c787b2071a0e1c6bf224906a62a7900c83330e2c7f9418b807201920abc24b064105160d482411ca600947504121828a0a2a08fc4210961032e3458687171902fe1688e3e812b15fc7f3409389164c3a026c4fb116500d645f82ec8063022c04683228043190c324823b0042145c28f800f0b3200c416180e50a022adc21e81c30bca04d4109852d012a3bea018c02d0043003411d864b004210ec161804c8043192c01080931d9a3b243158ec3006a3b1c018856d08163bec25791531c660b241bc403581260084761823b0c92192c01a80bf009900d67608ecd0d8e3c3c13b84031df63af416a8035041902fe01080931d8208ec2808079156e337c2ab80af07aa09bc19b409384761e3c32580ad017e04840499077080a113c21886448127192c05680bf02424d7c3e181cd0bb625ca018cecd1d823b0c76382db0ada1232010c64b047619240188f0f001a01343c785010586119455b80931df60f540108285003e1f0c248842f089e0894333852d04260256172811e80430034325823b0c9200c4787804d05861e3c0498a850bee10bc3e18020812701e416186430d7a192c5c0915280630034325823d087600c40e681351df63f3c0c68198806308f432586c70c9218ac1648dc304ee024c81390230af6407c2b680310771024e324864b047a1b1c6e18277021e0b240498095064623bc0c5847b0f2a1b440ab80ca812b025404689ad134e41244c740938c9618ac03c8093012a0772049c07f0646024c2c582631f763ef42b68216847b08ec325804d058610f211dc519001e08ec291892b0bee135411a423b8c96190c828851904aa159c32586490c5616042418e611fa23f747eb8f650056085e20583b8842704d46f58efa83bb0f64006832303ba192c363819300f214047e783771752155c057894d082508467278c7f1ce9082e7358f4283eb3f8c7ef83af1fd107663458685191501d603a913683a719fc17641c7801a149a0bcc11b02f106ee111849d22be086c89b41a9806200ac01b8e2e83471a4448e41a18c82191c1524137884204da0cfc1d9268106760db8800833337ac90d8aac832701e48d0415181162862035c3d90202059c0c983d3087205440c4806a82a3064c0a88101242220ac13d419382a20f64024823082a304040b3869707b215940a8823500924b6a0a8c2ff02a204044564151887605440b9c1a701f505460a8810102ce1a5c00785650a7a180c261863d1d160aec176415187b206242ee81010d2e0f4c21c815122be17320b5c68b01d501be1ec851d00de02b20b1cc450be905364ea89cd0326274a097c00d0159) (ReplayFast.packedGroup 6 0x10bc33540018002004c00e83d50026005c4b380018002005c051801f105900060218fcf0086005c051801f08ce005c0518001003e05b40c08e1722d619142a3822d2762035a00fc02300020c0400f86030047005c07280230842007a011c0010186486c109401f87aa005c00988fd001a004c000801f03ba0c9a00fc01310cd005e00b802300260004062803b0182007c00680af08ca25c4052401f8076031404c800107b202445ca8bfb0326034400f40c1818200ee211803b1df6031404c8023002600041ec800d1fb621f4285868f16c628cc9c28322802f026490d801681a3142c29a813a802f008c00b800d000216d409a8099015e033c77e40178132005c90d83d904e202640118001180a321419e83690e8a1b8400683d904e200046028a7103722b9a00bc58d0026000406280170a160c047ed401781321a3c0008a331742078c00b88f71601033e2a084c4818b486c04c40c3826a3bec057c27902e1026604c8a5f000202bc14d83d918be2e2c009850b1e1202645c583d918be142c05785950002004c4318eb88183000415c80228133026451783d914c202bc50c83850a660f5452c4099813200040578aa916b60f645f983850a660f545f440af801a008a050c00d15a90266050800107b202bc180809918ca4c4460a40af8002042c0508023002600040068fdb22a63bec28582768143008c1ec82710d1a2dac943826a808304741454023802600041ec80410046057c7ed40238082004c01180a10a1e3f6a050c0230082004c1ec80a104a23f6a050c02307b2028499b8c868143008c020809980262a2a03cc8f30cae4972011c0410026008c7ed40438002031201dc43b0075010601d8001021500ee000830080470f641388507192d004601583808003004c0008023007616dc02083048003010404c83d50002426c9588a4d1429000603c82e9001e008c01d8099008617042db843d0b7e0004320864708ca0044152849709fe10bc0e58458813301e4011803b0b5e16dc2e085bf0086003c21e83d505d209ec84d86410c8e1194008817b04960b1a03cc079004600ec02185c101f60a0a03cc02300760b9c2db85c10082010c07d80988077008c160803b0046010417780790582004c158809984da0f641388099142901e602185bd0315015e2858a88808308c4011801300860f64153858d0b8216dc0208a4d04f609c419180cb0525010615382370046049c2d785b70b82163400981f920e20f54021909b008210f403c82830f7e01fc07480a1093619140578ccb240e10640c1844f040e010c0118ab707aa004c00083d9086a173c06080cf00ae32145748c730186318202bcb7f0be21f443ed82950e8e310c56c80571859033e51f8bd317622f045a1878c818311ec3ca87910faa128c0608295178a007c5518bbb22822902060c3d915b631d4533817918d902be3df891b0db211f203cc4e922224dfc0df9065092e1c02020c0230b5e16dc2e0858d040e07e4009804307b20a1410a84f5003e12543f7801d00fe07d40578557152e1a3455b80412436033c5594041a4361a340bc8a2f229e293a011c0230081012e30693c28083010403c804b01ce089459c8a2525f21e543ea8b251d4a175c82482a90a6e128a025c0790096010c1ec80c101a203b46338a6115a6499c3ca87290206309c121831f23ba0aa410393c51829040e0fe820d0e6503b6076913900f103b6068804b0182010c1ec8ac50026503a073d21b00f1034603c921b0026358c068804101b3141c63440d181a213740218ab700f203641fb8cba81b32adc1ea829d267e32ec2998a5881a301e402184dd156e486c65d83f714c9030603c80430182010490d868d156e12043ca87970faa1ea406880d907862f1206cc4dd02c6196c17940d198d208a45e340c1808201e402183d90182034406c933f1916042460f40d995da042455c40d198ca042460a40c187b2288453b933f14c101e602080790086008c0608681009603445998ad118c213741ea8c430a663a1c2838c5710821edc3dc90e90f4e4b346128e170b41034602180790046012c0608ab70ec62adca1986570a5a14cc29a80d117a646fc8d08c3904721cc457440d18e861ea406083d508f22cea060cb4915d6318c64483fd09ad008e11b8043105a008a03cc3d918be0f640258a7100862b9c6438e2b023e320c39e90e900260f546388079186e385c5d4924717a101e6715873d0e5e1d14370859b1b95012e1ec804b253e004c02188cf1fd1012e03c80d900860f6455b80c1042e0d3c93380e70f264514613870f00964a7413a836518b1030655b83d901822b4c92e853301a101e6021807901da486c56b407987b201e463340ed80862adc06c83d9045e12043ce87471c7a0f641ea8c4904a209ba06cc10300860c8c933879d0e8e38ac0ef83d904e2497429980d881cf07f4933879321c64654133873281b30f545c240d187aa2b2a03cc3d904e2030414f913880970f64128404387b21814025807900860034068929f03360bf45d28427243609445b5404380f2011402582c901b23d847368ff5097e080c0218ffa80f3181403c817501da039c0e3826482eb0d2c30281c707b209c40068fdb253e141c081d21b1721039e00681c702ea3f6a03cc23700f21814025800d05863f6a025c04b069502660d6817e8097)) (q (ReplayFast.packedGroup 6 0x5b4045806701ba2fcc05d840f17e1015e02b8beb00ce0efc06e845d0179015e5228bf10282117c5fb805717ea06cc5ed414180ce0efc06e80bc80cf2fa40a580dd17e62fc40e28067175614d492e819680cf05645548057948a17a40a0806702da2d6c04680dd17e6142c0e28bf10c5643f4125925d032a1e4c02a80532192015c298870f26320ce41b28272828307145f880210bd203745f9816d04b6065c283925d219e14c40a0822303fe3d820a0c1c517e203745f9850700f205b486784af21fa1e5c84187950efe1b4492e85310a5e196c522868d120a242458c8055211220040418087036e02dc0a0815519b210aa0cbc25317ed05661298bf101ba2fcc0b68bf701122d6c0b781bc8297052c5f8413f89ba04fa0a5cbf502da29140968b1917b60c04925413f99ae43f432d85aa81bb065c5f8816d148a07841df80bb01ba1a5c09f8bf721b61e443b48229045a2eac48c8f15071e2fbc5ed814b028310e45f6413f801a076a06ec1db00ce05b45228bf117ea076c0c2855101ba0f7421b8bec81bb05b452280dd009e2fc45fa81db030a1544482890917d602ec0f083dd0f66095432d85d30ba21414286838d079103765f88a4517ea4be43cb90830f2a1b44344816d0176076c0c281e1120a242406e8083010e00345fb91e502b2050409f91bb0812095483d85c7076a3a0a0edcbf103b62fd45548a4502da0f4c5f492f90f2e022c84192ba83b7094c48641bda49e2f7a0cacbf317de2fdc305816d17e207cc5d580bd22fe18b406a854d03f902f60b68bef17e62fa41c887690f2244945f84081a24a1e4c3d390e30f221cbc3ce868306ba4b3418a8161032a183439980810c7215bc0de80bd04c603f20cbc3d317d1033e19882f4806307b490d8185006228cc08d8197119e033c2ab825303b62e84138816b036e0a2a0f6d21b0275065e1918ab70236099413881971f220d9a0cbc323026a07b40cb86df210600ec1e98b8484cb0c8c55b8265026a07b40cb86dd0dbe1b448419297239d0996191811b0579098e05b82ae84a7003405786930876008448041078d1e041a057c5b7001a02ba0fdd235035d076e00681fa8077076c01d40cb8aa2032a125c683210d06ee34b81ba802719c4009423580463cca116c02322bd059e01181668453008c74f41c18382074a112c02112e907ee01088ec83f312d459841bb804606ea0e5c18103a900860168043008a00820e4d0af036a0f820cdc54d274d02be21d8603213a3bec057921b1bd502f61b080b901e101de22580bd083a127c2188cdb00ee19dc1554157852e15c2038c0710b823392083c535020d01c60068045015a09ec056815703364ba42db85af0b7e011403881fb0c82191c0e58247044a0c120abd2e90b820b8c2d785bf22221b640ab81c903f108963df827b083208c210bc9171dd1073e09b8468829b02b412d8e65039e226a000c001029901be000806e8427000413140a9800202a2108c00104a5003e0078960841b0004936404980020122101c0010bc107f6000881883f3003c28a41f580020aca09cc0010271071600081c483df003c31041ed800232420efc0010ce5077600085dc83af00045fe41cd800224ea0e5c00f0bc901ce0008072838f003c37141bf8002470a0dcc001055906260008188835b00044d4419b80024c1a0c5c00f0a89060e00091268157000405540ad800202b20c0c00103dd05ee000899e82f300044ed41758002207a0b8c001103505b600089e882c700044f6415f800226e209dc00113a504d600089d0825f00044fa412980022692093c00113b1049600089e6824700044ee411f80022782087c0011341042e00089f8820700045064101800227fa07dc001138503e600089de81ef00044f240ed80022672074c00113dd039e000898e81af00044f140d180022662062c00113f5030e00089fc8183000450040a780020f6a052c0011405028e9ee8bc280b7075c02d4075814604bc03a802310ee14fc2d283f1001a0f64091869522be003c2d6846500461efc13d823704b205f48b540a38a5604ba03ac0230d2a457c00683d9260e028c0118e9f00e9028e011869522be0f4c035823b00fe0f6405189c3179205ac59940a380460f642a8830d0251026697c8797210603da048cb8b171e4c545c3406f9716274c2508b9280cf00345fb40438046149a01dc08b245d008e1e98022806f0b2c35b84e10f5e1ec43a886f9070236447ab40238046011411b4023805a003c2768045256200b42b08235040e0f640118b0115f226bc0f480bb08f61e443cb90e921063ffc3288af100fe010a011c0452562158411a820707b2008c4e189bb006e11ec3c8879d21d21d1c7ff89b10076010e835859080770f6403789c906da26e201bc1eb1371008e02292b107b2008c59d808d017600dc0708ef103ce289201bcb3b0176023428090830f2e0a440378101169208ec8e082108047008c1648045256200b42b0823507b214040f4803b113e2274046847b061a1e443c987970e1e1d9484183bd0ca200dc05981b5036e02d405b82a3047209cc4a1860f0dde0bac177869b0552043c05380f908163aea011c045256200b41ec8023039a2bcc4d98b1b163e00ee04681e909be11ea011c0450ac6158411a855b024a019c21d926e803f04fc0a086a6802f110c77e40138cc6) (ReplayFast.packedGroup 6 0x3460218af6809700340258b38815b2ca40bd80ad02bd01ae0b0868108fe01aa056c68d094a29fa04dc23b0136094c59c409b8042064c0bd408f81a20e4a03ec139144a04fc531407b978a28ec2138bae80df0624129802100fe019c0b982ed0baa04c408282bf212e02b411280cd0cfa07342678107189900ae12982c921da01ec03e806f048a091c006821b0302019c0b980710136425c06a81d3087e0c142b3822309120034010862b008600a444b802b0d6e06541ca82171eae0b4c7f8407d88b6023a03dc04301ca008413d8867011a01f488f81bf00f5035e17484f90075005e2d38807002d034615b87c08113034404480e7037204f4076825f21f90226044800d021d02260108193027901ae035811122790206010819280d744943c990e303d2020408b81aa80af022c1f0403b80ae486c0218b6301ae058c02b868f0512022401d8bad01b203ac0da81b701762fe492b917f249e081c11c8be317ba0bec035800d12210366044816300d6022c0068aac8077058c06b805705121d14360804316c600ec93f8e91047201fc0c74089804200a201dc23700762922031d2a32676339c26680ee8077058c58f80551cc1004601d8c69018203740088ad500c648b45e24063807631a406080dd18c2004456a8089171e05bc70b8c288023117406e80c1007631a4630821121fa1e5c3d4876d178a1e4c3d3876501b20504346802118a2018c62380d50a9a425c1c783a321020be45c78e171852183490788f304ae1044205843d002207bc7a040a18e2e0eea031c0dd0076318410890fd0f2e1ea406c868d1f2d00ee05080dd18c2116c62880c1128a2f1401d8e1718523184060808b01ba084487e879321c605843868a628077030404580dd18c2084487e879721061e4c3b2868d087e254c5c780e109ca00ec0e483850a1602d405b8027022a14bc03183ba811f026c033402f83ea00ba021c25b0242010c014850f011e00a4090814a811f04840c3921b011d040e02a8102832f0e2c1df8066832b1fcc15041218042003412d8120830f142c0144121815a09b2078c11d0241034e16d81870c660ee4078856b0ad2034a0c9c5070051002e00581fa8147002c05141898016064a0bdc00b035d05de005827082db002c0ec4167801608320acc00b06a1053600582988297002c1284147801608ba0a2c00b16fd05060058698827b002c0bd413b80162f0a09bc00b14e1040e00581028203002c080411380162b4a06ec00b18c9035e0058c04819f002c62f40bd80163162057c00b17ad02ae00580d68153002c5dc40a780162f4204cc00b154102560058a608127002c633408f8016321a046c00d011a114c2108092811b02340068180811b002c05383cd011a068405781d5011e116c219843c811f0034325862d08ca09ec88685c1011d024e00583a1014d023e05680ce811b002c1e580a680ef44dc63f82310d6e3e94181822680eb002c8fe407385921fc4140406f804209ea036c00b03f901ae0058c090a0e3012033c00b014d00e6033803905b23ab4033803900520b64253406780d606a407a802925621f5c377869d00520ed40338e6480d709b41208029097238c41668eb704023abc6b48eb0807300e4732802903623abc85880698dde1a74033c00b014e3fb41df8198807306c42118039081600a41da801d00ee3ad201cc00b0052064c285889a805339b4011c00b1ec200a46b1900900463ae40538ffb077e0e2c2cf875d011a4282011c1b1201239b401c800b0dde1a7401180a680733c247b0900909920b5c7f44023877e0e2c7fd401187f210bc22b400b80160044039400b87a60044011909b04fa00e40058a15037607d40058039142a05fc0eb892300aa02645c98397171500e601c80230022098201cc3d3213500ae0a68e4a80333d847aa86331ec50046005806b060a01ac00c8409004615447308fd11fb63f647e984b700221d3435092b11969006600c807508d1006673083d31fa200ac0118fdb030a01d40b98efb1f9e219c86f81051a663f5c0fc8fdc801708dc0058075039e002c118804907a601ac03f8023003219bc0ef80b3052e08b40338a4d0cfa00041f0806d1715006600583d3004600e400c806b00ea08a40e88301087a10c42b990df100a127c69981c08073069c01c80a8803304dc11b400b8462081c0478145045a19f40b382350016008c1e98019027a00741c78093213646040598069171e2e2c09a8b6b172207a493c93150646117450b40698426486c1b7813b118e2e845b8806f17261d043a280eb01061ca43b792a1257201a41e2401987a6023c2a18023003209f412383a90039023e039838f046e008c1188955040e0f4c84d818f08261c645c2921b172501ce011801c80db01fc03a806b02d64ab40754069828e0522033c02304f5002e005802307a6402447e8e6a80170f4c011800b213602f2005c06700d608a404a80ad1fce06240d3807507a6088c011928b011e2344000806d001601a41d483a7093e1e0c1768d3308121ada034c0c902ee082c2888e6b09fa07c41788c7f1d1a41a47e186f70226013c03486a680db019c0568075046201ac04a81dd034e088c01180730156082c2888e6b09fa01b43fa8c7f230241bc2048220812b008c04a40bd9cd64022033ceb700ce0ed47f940678046402202bc0571552))) (q (q (ReplayFast.packedGroup 6 0x1d1436086e1008e078c01d833f0232047c04591670405017e0238bd280bb003402cc06117a9012e0128a3f008f012c03040258876033401c80250872016401d8047147e03c45e74059803a004417e84390072009402c8bcf0466081c5d892b925a20a2202cc025008f0bdc01c402584a6010c00e8125023e00941848439011203e406387950f3a1dfc3948747251e011c0934039a436029a012c05f004a00e402c80ab238e026202ccab7004a017402c88e111ca2a7419d806b14750166306805880bb2adc012860d035a4f0a01cc0250c1a00e4055812300ba016619793c28073009401c9367027500e60f480250c1a00e40108061003a004402c80cd224a1e4c3d3807900ea0bf405188f30b1a0bbc0b9828280f30cbc7264075804a183401d93ed07ad01660f4802526ce00943068061003a00449e193ed05fa152201cc249227200e2012c02500b201845db4059804a012c5db4025804a094c5de402581522edc0bc81e90bd2237c46d801d00220164283803b05fa497413f802500f214bc2988a9b095e1524066859324a101665db93471765015e129804b809600ec90d805900ea1a2451d92f90f2a1b440068a9d033e06dc02b4075a4362f12030c05100bf486c5e3405980b200ec091805f264e04a202fc051001a049202cc0f7024e109c044405180a2016402ec1eb024501660288059007602ac87e87950d0603dc0448383024d016605590fd0f3a1d1c0b4812280a301445e282f7015d0146028921b027501460f4804b0076295432d925c8097486c03d403980862d42012c68301a249e484980b7016a022c93d81c9026607a486d87930eca1e543bf850704fe0f0403c83bd0776195c29785b908221d2c3a9820f0d3a1d543b886b50b1e1eb41cf8059258e0fbc223401d84460072011c43b0199007600e800b014d007601080290a0e008c001801d05ee2f52011c253000600740f3868f00220dbc90d83fd17a50076001921b023d0046588800ba436000a003cc4502da068c6304005804200a40d880391cd1000e00182530021000e001843b0021000e04d807d028e001455b84810f2e420c025800315ae314c0038a6480070014001807d028e2adc24087972106012c04d800b159e312c0038a5c8017026c03e8147000a2adc00184810f2e420c025800b00460e3c00e808e8047182c22481b51002286200ecab70902044c8fa90971539002e03e8147000a2adc240809b0f2e420c3ca86d10096002c0c48a5b00aa200427281b702aa0634283929c801701f40a38005156e12043c8878521ea0e3ca09809b0f2e420c3b4804b23120f940038095109647d40058a59212e28ea005d2bb1ae6374c6ee839b010a0522003c05503ee09740054005800a00740524005800a000c03e804b008644943c887970ed21e14841801d1722001c62e839118921c5c0f48147250a30aca048a650c1220040da8448803b0204002c00300fa051c04980bd000a0e3c03e8101009600748448094803b008403f801c800b01f408081e921b61e5c84187910f0a46a40da800b0129000e03a8021004a000c08085070045000e001807500fa051c01081e900a2008c240879721060014328405180ea012c02a807d004a000c0a38ab1012a296489287930eca141c050402580ea012c052805514c9001605c80a2800701f40258003000a001e0a38093014a2f1c64e9124800b01d40108023000a141c080400580ea0084001802300fa012c02a8095028e07a424091f50145000e00180750096026c02a8150800701d4012807d0096010c00381f5011204d40528e17025e1834080817102ea06149ab850724ba4f0c3c8879d285a23cc2978531066a1cbc26d845d0216164c37386e50d721c8c04b800500ba017c0308003056a0c62003c285004a051c0f4805500a2036c24087910f2e1cbc3d48a65012a212c4278a2f1c2e293c1ae860d0a0e4974041855911e614bc29884db08ba296c2c986e50e16001c11f816501fa03cc18c407580fa0084021809b00ea05dc04993570f2e420c30b80de80eb01f404d91250f2e420c06f807f0042019403a409b814a0204080407d8022094c6318081019d004600880c3085a03140088c4d18c2010c06180ad009601f452f80551cc6026c3ec86d50d8206740ad409b94be030c02a815d06fe1b0c0a284dd0be617d42cb85d306ae1cd41c38e8480fb004452f80c500223134061804b00aa046c1b5809b0da50046025807d002204b408480e8802302b403e81e50096010c0608011171d031606a80ad009603140618a5f06fe10dc62a40c581aa07d4056804b00fa13740968d03086e031203ec0ad00fa022206ac1f5015a012c02180c1171e298c008c0550022316c630868d018244949c0879123ea1b5c56a8785178a06d405d8c47212e0e3c8d4928518d249cc61440d183d209a2056c0dd028a033c080804302ee0084025809500aa4a4c0db86170411026e8418b2e811f044c56b8acb011e2b3a03ac04300ea00a2025cb33009629fc006815f02f6026c1c78b39224a1e4c3b2802101a2141c30b83ba81372ce40bd815f224a1e5c3d4876d00ce425c585404b815a0614025812b01362c942138a24815b008406880d504f5012e068802102f6057c0f4827b01aa2ca402580d1004209ec05680d581a2096c44a889902be05ec12181c31615) (ReplayFast.packedGroup 5 0x10c0174017801a0b2411188cb05fa1ff46b483af0812103476f8ee1011a15f40a0805a802b399400682230592032403488ca80270024496400d8076001400480b0800307d40008177001a007c5b5400d82ee007c0488b908013010c004803b001a0114009858d01ea005400b88a2802b003402280090026431407a858d0076010c00a801785ae12aa00ac0430b0a25e2009c009006a00ea006c0090086001401c40098012003495882e10592010c171804508aa00cc37a87370446228c6b187f30c66005497b8309281e0d541a980310025005600692b105c60b84111828f00250036006800a80270b24009400d801208dc118804505c60854261800d057624a400d824f129e4812006c00902ce002411b82e3008a130c11882fd05c21efc13d8f8b06e2055c14b864d028200ac229806c8013003400b8025002a00240114035800a0a0200ac0050086005c006803b004a03241408077043200540be4017801a009401a82310013102401d90c5079e347400b80ff248600248394035800a010c111800d007631fc02082d71dfd0036012800d05c20b8c164801308120a3c01a83e30b12002c1828493226e134c70640138086226c20d800a801b009411182e1008a0b8c22a82c9008600cc37a87370f4a08c426182070096011c4ac82fd00860b8417182c9051e00d41f18589047a4bdc4559321002608e4184803f001a0504033818b054900fe0fa8207002206040e5863b01660504146862b007e0d4a023c0470021012e0088409008f0104021889b00520b1407182a11fda081485385ed159217ac2b5871a8083010c4bb403fa1d21cf40a64025846e009201cc03b1cc23bec16b8fe71192219408e83fb20410096958800a804744dc005c0230006078c005817b21fa1e743a394330005002e010800b02b200a2005c00d0006008c0bd825304760094730800b01f622a45418d41009e014c045816b0e821d140da80b9016a1ca4370819100c62c9a012c2530609008e001921b1451007e10982f717462e845b88b950b2e29ba00ec2fd00750046012803900a200740088fa9003e28ec00f803b00a22ebc0a19377004500e6012801f00ae2f1a012cbc1003f012c01280470072017c6a087410faa1ca4368801f007e2ec200fc061004a012c0238a9f00d6017408f8083010e00e447888f500be35043a087250da200ec02180590082033400f82df108a3d1437b8da680bb009401d834100b901ae012804b008e047c01c8d410e8a1b0410181b70083012c01d803900b201040664059804a012c023803900be018454f8d410e821f5401d8437179e1d84230805880c3009402580391a82)) (q (ReplayFast.packedGroup 4 0x96c017802703ea001c0018023006a088c2658381013e004c01b874b0ea61d340a985530d3a1b34350838b01760054004807f04350056013803901a600c2009c03d005e008c65386af0d3a065a001c1f5000600540a64011802600ea007c00f007500360068010803301bc01d400180020062020c071007500fe7d4803a807b00047af4039800234a201ac0011ead00ce0008ee8806300047aa402f8002392a015c0011ec5008e0008f58804300047ad401f850a096200dc0011eb9005e171803a802b002c90d818307fa040c09b401383ea05dc065817f121e248c2138383248a2e2a007c2fd001500261c592dd073202ec94c8f050405000601080050002002406b400180260004002800e8003005401480130002002401d800505da180c89b841b0842013403383b5124e0b340ee821c802b004c0008009000a003c01d828305da01c4301913700921084459821e80270004005400f8012004c25e822b017d000611b804500520014000400d905a019c21e8575034a425c1e68927038e0752000c00d00860024176801505fa003c21080710001003e006823100120bb400a82fd0842019c21e80710092066c0a0882d08c600f400781c70219005600a8017076a38c200bc015001a002417680c905fa086c118820700360ed400b8eb68037) (ReplayFast.packedGroup 3 0x2f0006010c005800100aa0012000c0011245001600081d6800708dc003861b000a010c301843b049a000a003c237003a000402180108007285c000c0250002000c301807300c90006002800100064ac401f800a8003000c129802d001e106c21d80330c060002001c0250c36000c00380050436010401980c9043618ac01a802b08220ee42b6843d003610c400c4007800a00b401a80030066001c141809d04f6000400b8d33001a053c00f4001805600042088c53243631ea003c4690007000c016802904f6116c01a862d075e0082001c0250c3600940028033005a00a401e84ad0812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28562 : (runProg 6 (evenMask 217) (s28562,get4 s28562 0) p28562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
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
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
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
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h40 h46 h76 h82 h88 h91 h94 h96 h100 h102 h104 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28562 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3930 u96 96),(R (R Z7544 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z887,(R Z4857 u96 96),Z887,Z887⟩,⟨Z2131,(R Z5573 u112 112),Z2131,Z2131⟩,⟨Z3110,(R Z6578 u99 99),Z3110,Z3110⟩⟩,⟨⟨Z249,(R Z4174 u112 112),Z249,Z249⟩,⟨(R (R Z1127 u82 82) u94 94),Z5066,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5853 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z6846 u68 68) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5204 u112 112),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨Z2753,Z6110,Z2753,Z2753⟩,⟨Z3505,(R (R (R Z7086 u24 24) u88 88) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z660 79),(R Z4716 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),Z5361,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2952 113),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3721,(R (R Z7240 u82 82) u94 94),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u96 96),(R (R (R Z7634 u28 28) u94 94) u99 99),(R u65 Z34 65)⟩,⟨(R Z969 u91 91),(R Z4918 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u110 (R u108 Z2174 108) 110),(R Z5655 u96 96),(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R u127 Z3163 127),Z6668,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z285,Z4224,Z285,Z285⟩,⟨(R Z1177 u88 88),Z5099,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u113 Z2535 113),(R Z5955 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3320,(R (R Z6907 u82 82) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z480,(R Z4448 u91 91),Z480,Z480⟩,⟨(R Z1495 u94 94),Z5232,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2800 u102 102),Z6164,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3559,(R Z7112 u28 28),Z3559,Z3559⟩⟩,⟨⟨Z708,(R Z4750 u76 76),Z708,Z708⟩,⟨Z1911,(R Z5413 u112 112),Z1911,Z1911⟩,⟨Z2987,(R (R Z6394 u24 24) u88 88),Z2987,Z2987⟩,⟨Z3767,(R (R (R Z7308 u24 24) u28 28) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4064 u76 76),(R (R Z7691 u94 94) u98 98),(R u1 Z91 1)⟩,⟨Z1048,(R Z4964 u76 76),Z1048,Z1048⟩,⟨Z2314,(R Z5725 u96 96),Z2314,Z2314⟩,⟨(R u110 Z3209 110),(R Z6735 u68 68),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z318 15),Z4284,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1283 u91 91),Z5131,(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨(R u113 Z2572 113),(R (R Z5994 u68 68) u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3397,(R (R Z6971 u28 28) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z517 15),Z4510,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1513,Z5295,Z1513,Z1513⟩,⟨(R u127 Z2840 127),(R (R Z6198 u82 82) u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3616,Z7161,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z743 79),Z4779,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1989,(R (R Z5460 u96 96) u112 112),Z1989,Z1989⟩,⟨Z3010,Z6448,Z3010,Z3010⟩,⟨Z3831,Z7466,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4114 u76 76),(R (R Z7766 u98 98) u116 116),(R u1 Z200 1)⟩,⟨Z1083,(R (R Z5009 u76 76) u96 96),Z1083,Z1083⟩,⟨(R u110 Z2393 110),(R (R Z5748 u96 96) u112 112),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z6794 u24 24) u28 28) u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4325 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z5176,Z1317,Z1317⟩,⟨(R Z2670 u36 36),(R (R Z6046 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3456,(R Z7003 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z621 15),(R Z4636 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5335,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u104 Z2888 104),(R (R Z6295 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3670,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z763 15),(R Z4809 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2086,Z5525,Z2086,Z2086⟩,⟨(R u127 Z3050 127),(R Z6527 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3874,(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3982,(R (R (R Z7564 u24 24) u88 88) u116 116),(R u65 Z19 65)⟩,⟨Z922,Z4887,Z922,Z922⟩,⟨Z2136,(R Z5583 u112 112),Z2136,Z2136⟩,⟨Z3124,(R Z6594 u99 99),Z3124,Z3124⟩⟩,⟨⟨Z261,Z4186,Z261,Z261⟩,⟨Z1142,Z5074,Z1142,Z1142⟩,⟨(R u49 Z2518 49),(R Z5871 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6861 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4379 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z5208,Z1447,Z1447⟩,⟨Z2768,Z6118,Z2768,Z2768⟩,⟨Z3524,(R (R Z7093 u24 24) u88 88),Z3524,Z3524⟩⟩,⟨⟨Z683,Z4724,Z683,Z683⟩,⟨(R Z1787 u36 36),(R Z5368 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2958 113),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3738,(R (R Z7251 u82 82) u98 98),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u112 112),(R (R (R Z7643 u28 28) u98 98) u99 99),(R u1 Z38 1)⟩,⟨Z980,(R (R Z4933 u76 76) u112 112),Z980,Z980⟩,⟨Z2189,(R Z5661 u96 96),Z2189,Z2189⟩,⟨Z3175,Z6710,Z3175,Z3175⟩⟩,⟨⟨(R Z295 u102 102),(R Z4239 u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1235,(R Z5104 u96 96),Z1235,Z1235⟩,⟨(R u113 Z2540 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,(R (R Z6932 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z492,(R Z4458 u91 91),Z492,Z492⟩,⟨Z1501,(R Z5247 u96 96),Z1501,Z1501⟩,⟨(R Z2804 u102 102),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3575,(R (R Z7128 u98 98) u99 99),Z3575,Z3575⟩⟩,⟨⟨(R Z718 u94 94),Z4756,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1920 u102 102),Z5419,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2992,(R Z6406 u94 94),Z2992,Z2992⟩,⟨Z3774,(R (R (R Z7317 u24 24) u88 88) u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4076 u76 76),(R (R Z7704 u94 94) u99 99),(R u65 Z126 65)⟩,⟨Z1057,(R (R Z4975 u76 76) u112 112),Z1057,Z1057⟩,⟨(R Z2319 u46 46),(R Z5731 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3217 110),(R Z6747 u68 68),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4298 u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨(R u49 Z2596 49),(R Z6000 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,(R (R Z6979 u28 28) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z525 15),(R Z4536 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1517,(R Z5309 u112 112),Z1517,Z1517⟩,⟨(R u127 Z2849 127),(R Z6204 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,(R (R Z7176 u28 28) u82 82),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z747 79),Z4783,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R Z5484 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3015,(R (R Z6455 u28 28) u98 98),Z3015,Z3015⟩,⟨Z3847,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,(R Z7815 u116 116),(R u1 Z213 1)⟩,⟨Z1093,(R (R Z5038 u76 76) u112 112),Z1093,Z1093⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R Z5752 u96 96),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u127 Z3252 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u104 Z394 104),Z4340,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5188 u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u49 Z2718 49),(R Z6058 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3464,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z632 15),Z4656,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5340 u91 91),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u49 Z2914 49),(R Z6306 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3680,(R (R Z7217 u82 82) u98 98),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z767 15),(R Z4815 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R Z5534 u96 96),Z2096,Z2096⟩,⟨Z3071,(R (R Z6536 u98 98) u99 99),Z3071,Z3071⟩,⟨Z3879,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3992,(R Z7577 u28 28),(R u65 Z23 65)⟩,⟨Z941,(R Z4900 u112 112),Z941,Z941⟩,⟨Z2156,(R (R Z5601 u91 91) u96 96),Z2156,Z2156⟩,⟨(R u63 Z3137 63),(R Z6600 u99 99),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u38 Z265 38),Z4206,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1153 u24 24),Z5081,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2527 113),Z5895,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R (R Z6887 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z460,(R Z4406 u112 112),Z460,Z460⟩,⟨Z1464,(R Z5218 u112 112),Z1464,Z1464⟩,⟨Z2775,(R Z6134 u99 99),Z2775,Z2775⟩,⟨Z3531,(R Z7098 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R Z693 u46 46),(R Z4734 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u38 Z1873 38),(R Z5372 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2968,(R (R Z6370 u24 24) u88 88),Z2968,Z2968⟩,⟨Z3758,(R (R Z7264 u82 82) u99 99),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4042,(R (R Z7650 u28 28) u98 98),(R u1 Z42 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4945 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2219 108),(R Z5689 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3192,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3192,Z3192⟩⟩,⟨⟨(R Z299 u102 102),Z4254,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1256,Z5114,Z1256,Z1256⟩,⟨(R u49 Z2544 49),(R (R (R Z5976 u24 24) u68 68) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3352,(R (R (R Z6950 u24 24) u88 88) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R Z506 u76 76),(R Z4470 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1505,(R Z5261 u96 96),Z1505,Z1505⟩,⟨(R u63 Z2811 63),(R Z6184 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,(R Z7135 u98 98),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z730 15),Z4769,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1931 38),(R (R Z5439 u91 91) u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3001,(R Z6412 u98 98),Z3001,Z3001⟩,⟨Z3800,(R Z7352 u94 94),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4080 u76 76) u96 96),(R Z7722 u94 94),Z147⟩,⟨Z1070,(R Z4995 u76 76),Z1070,Z1070⟩,⟨(R u110 Z2329 110),(R Z5736 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3234 63),(R (R (R Z6753 u68 68) u82 82) u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4308,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z5144 u96 96) u112 112),Z1296,Z1296⟩,⟨(R u49 Z2610 49),(R Z6022 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z6984 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4544 u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1521,(R Z5316 u96 96),Z1521,Z1521⟩,⟨Z2859,(R (R Z6222 u82 82) u116 116),Z2859,Z2859⟩,⟨Z3639,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z751 79),(R Z4788 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2029 u99 99),(R Z5503 u112 112),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u63 Z3019 63),(R Z6486 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3858,(R (R (R (R Z7502 u24 24) u28 28) u88 88) u98 98),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4140 u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1098 u24 24),(R (R Z5051 u76 76) u112 112),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5832 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6817 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4353 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,Z5193,Z1355,Z1355⟩,⟨(R u113 Z2732 113),Z6070,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3489,(R (R Z7044 u82 82) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z645 79),Z4684,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,(R (R Z5348 u91 91) u112 112),Z1659,Z1659⟩,⟨(R u49 Z2926 49),Z6319,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3697,(R (R (R Z7227 u28 28) u82 82) u94 94),Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4831 u91 91),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2108,(R (R Z5538 u96 96) u112 112),Z2108,Z2108⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z6558 u98 98) u116 116),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,⟨Z3884,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4002,(R Z7596 u98 98),(R u65 Z28 65)⟩,⟨(R Z964 u91 91),(R (R Z4910 u76 76) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u108 Z2166 108),(R (R Z5634 u91 91) u112 112),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3152 127),(R Z6662 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z275,(R Z4211 u96 96),Z275,Z275⟩,⟨Z1168,Z5087,Z1168,Z1168⟩,⟨(R u113 Z2531 113),(R Z5943 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6899,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z471,(R Z4422 u91 91),Z471,Z471⟩,⟨Z1473,(R Z5224 u96 96),Z1473,Z1473⟩,⟨Z2790,Z6147,Z2790,Z2790⟩,⟨Z3542,(R (R Z7107 u28 28) u94 94),Z3542,Z3542⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4740 u76 76) u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u38 Z1881 38),Z5401,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2978,(R (R Z6379 u24 24) u88 88),Z2978,Z2978⟩,⟨Z3762,(R (R Z7290 u82 82) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4056 u76 76),(R Z7665 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z4951 u76 76),Z1023,Z1023⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5703 u112 112),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3200 u46 46),(R (R Z6728 u68 68) u116 116),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z308 15),Z4266,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1267,(R Z5124 u91 91),Z1267,Z1267⟩,⟨(R u49 Z2548 49),(R (R Z5986 u68 68) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R (R Z6957 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z510,(R Z4500 u112 112),Z510,Z510⟩,⟨Z1509,(R Z5267 u96 96),Z1509,Z1509⟩,⟨(R u63 Z2821 63),(R (R Z6192 u82 82) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3603,Z7146,Z3603,Z3603⟩⟩,⟨⟨(R u15 Z736 15),(R Z4773 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z5451,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z3006,(R Z6438 u116 116),Z3006,Z3006⟩,⟨Z3827,(R (R Z7409 u24 24) u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4104 u76 76),(R (R Z7740 u98 98) u99 99),(R Z165 u36 36)⟩,⟨Z1075,(R (R Z5004 u76 76) u96 96),Z1075,Z1075⟩,⟨Z2347,(R Z5744 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z353,(R Z4320 u91 91),Z353,Z353⟩,⟨Z1306,(R Z5168 u112 112),Z1306,Z1306⟩,⟨Z2656,Z6030,Z2656,Z2656⟩,⟨Z3451,(R Z6991 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4550 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6230 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3647,(R (R (R (R Z7206 u24 24) u82 82) u88 88) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z759 15),(R Z4800 u91 91),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5509 u91 91),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3031 63),(R (R Z6500 u94 94) u99 99),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3863,(R (R (R (R Z7509 u24 24) u28 28) u88 88) u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4148 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5057,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5847 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3261 127),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z429,Z4358,Z429,Z429⟩,⟨(R Z1364 u28 28),Z5200,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2743 113),Z6098,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3496,(R (R Z7082 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z656 79),Z4704,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5355,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2940 113),Z6346,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3710,(R (R (R Z7235 u28 28) u82 82) u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4852 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2122,(R Z5562 u112 112),Z2122,Z2122⟩,⟨(R u108 Z3100 108),(R Z6566 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,⟨(R Z3898 u76 76),(R (R (R Z7533 u24 24) u88 88) u99 99),(R Z3898 u76 76),(R Z3898 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3958 u112 112),(R (R Z7545 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z888,(R Z4858 u96 96),Z888,Z888⟩,⟨Z2133,(R Z5577 u112 112),Z2133,Z2133⟩,⟨(R u108 Z3113 108),(R Z6579 u99 99),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4176 u112 112),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5069 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u49 Z2509 49),(R Z5863 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3267 63),(R (R Z6847 u68 68) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1444 u76 76) u91 91),Z5205,(R (R Z1444 u76 76) u91 91),(R (R Z1444 u76 76) u91 91)⟩,⟨(R u38 Z2756 38),(R (R Z6114 u24 24) u88 88),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3517,(R (R Z7087 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨Z669,(R Z4718 u112 112),Z669,Z669⟩,⟨Z1782,Z5362,Z1782,Z1782⟩,⟨(R u113 Z2953 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3722,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z35,Z4024,(R (R Z7637 u28 28) u94 94),Z35⟩,⟨Z970,(R Z4923 u76 76),Z970,Z970⟩,⟨(R u110 (R u108 Z2175 108) 110),(R Z5656 u96 96),(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R u127 Z3164 127),(R Z6702 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z287,Z4228,Z287,Z287⟩,⟨(R Z1179 u88 88),Z5100,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u113 Z2536 113),(R Z5959 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3323,(R Z6909 u82 82),Z3323,Z3323⟩⟩,⟨⟨Z483,(R Z4452 u91 91),Z483,Z483⟩,⟨(R Z1496 u94 94),Z5234,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2801,Z6166,Z2801,Z2801⟩,⟨Z3561,(R Z7116 u28 28),Z3561,Z3561⟩⟩,⟨⟨(R u110 Z710 110),Z4751,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1912,(R Z5414 u112 112),Z1912,Z1912⟩,⟨Z2989,(R (R Z6398 u24 24) u88 88),Z2989,Z2989⟩,⟨Z3769,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4068 u76 76),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u1 Z92 1)⟩,⟨Z1051,(R Z4967 u76 76),Z1051,Z1051⟩,⟨(R Z2316 u46 46),(R (R Z5728 u96 96) u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u110 Z3211 110),(R (R Z6736 u28 28) u68 68),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u15 Z320 15),Z4292,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1285 u91 91),(R Z5134 u112 112),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R Z5996 u68 68) u99 99),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3399,(R (R Z6972 u28 28) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z518 15),(R Z4524 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1514,Z5297,Z1514,Z1514⟩,⟨(R u127 Z2841 127),(R (R Z6200 u82 82) u99 99),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3617,(R Z7170 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z744 79),(R Z4780 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1998 u40 40),(R Z5461 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3012,(R (R Z6450 u28 28) u94 94),Z3012,Z3012⟩,⟨Z3832,(R Z7486 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4116 u76 76),(R (R Z7767 u98 98) u116 116),(R u1 Z201 1)⟩,⟨Z1084,(R (R Z5010 u76 76) u96 96),Z1084,Z1084⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z5749 u96 96) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u127 Z3249 127),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4326 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,Z5177,Z1318,Z1318⟩,⟨(R Z2671 u36 36),(R (R Z6047 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3458,Z7014,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z622 15),Z4640,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5336 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u104 Z2899 104),(R (R Z6296 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3671,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3671,Z3671⟩⟩,⟨⟨(R u15 Z764 15),Z4810,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2087,(R Z5528 u112 112),Z2087,Z2087⟩,⟨(R u127 Z3056 127),(R Z6530 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3875,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R (R (R Z7565 u24 24) u88 88) u116 116),(R u65 Z20 65)⟩,⟨Z934,(R Z4894 u112 112),Z934,Z934⟩,⟨Z2144,Z5585,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R Z6595 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u38 Z262 38),Z4188,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1148,Z5076,Z1148,Z1148⟩,⟨(R u49 Z2524 49),Z5872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z6873 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4380 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,(R Z5211 u96 96),Z1452,Z1452⟩,⟨(R u38 Z2769 38),(R Z6128 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3525,(R (R Z7094 u24 24) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z685,Z4728,Z685,Z685⟩,⟨(R Z1788 u36 36),(R (R Z5369 u96 96) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2961,(R (R (R Z6366 u24 24) u88 88) u99 99),Z2961,Z2961⟩,⟨Z3739,(R (R (R Z7254 u82 82) u98 98) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4036 u112 112),(R (R Z7644 u28 28) u98 98),(R u1 Z39 1)⟩,⟨Z986,(R Z4938 u76 76),Z986,Z986⟩,⟨(R Z2212 u44 44),(R Z5662 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3177,Z6712,Z3177,Z3177⟩⟩,⟨⟨(R Z296 u102 102),(R Z4240 u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1241,Z5108,Z1241,Z1241⟩,⟨Z2541,(R Z5970 u68 68),Z2541,Z2541⟩,⟨Z3335,(R (R (R Z6947 u24 24) u28 28) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z502,(R Z4460 u91 91),Z502,Z502⟩,⟨Z1502,Z5251,Z1502,Z1502⟩,⟨(R Z2805 u102 102),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3578,(R Z7129 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z726 15),(R Z4757 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1922 u102 102),(R Z5420 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2995,(R Z6408 u94 94),Z2995,Z2995⟩,⟨Z3793,(R (R Z7318 u24 24) u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4077 u76 76) u96 96),(R (R Z7709 u94 94) u116 116),(R u65 Z128 65)⟩,⟨Z1058,(R Z4976 u76 76),Z1058,Z1058⟩,⟨(R u110 Z2326 110),(R Z5733 u96 96),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3220 110),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4300 u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1293,(R Z5140 u96 96),Z1293,Z1293⟩,⟨(R u49 Z2597 49),(R Z6006 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,(R Z6980 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4538 u96 96) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1518,Z5311,Z1518,Z1518⟩,⟨(R u127 Z2850 127),(R Z6210 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,(R (R Z7177 u82 82) u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z748 79),Z4785,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2006 104),(R Z5490 u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3016,(R (R Z6458 u28 28) u99 99),Z3016,Z3016⟩,⟨Z3848,(R (R (R Z7498 u24 24) u88 88) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z218,Z4130,Z7817,Z218⟩,⟨Z1094,(R Z5039 u76 76),Z1094,Z1094⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5819 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4348,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5189 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2719 49),(R Z6060 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3465,(R Z7040 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z633 15),(R Z4660 u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1629 u28 28),(R (R Z5341 u91 91) u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u49 Z2917 49),(R Z6310 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3682,(R (R Z7218 u82 82) u99 99),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z768 15),Z4820,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2104,(R Z5535 u96 96),Z2104,Z2104⟩,⟨Z3073,(R Z6538 u98 98),Z3073,Z3073⟩,⟨Z3880,(R (R (R Z7521 u24 24) u88 88) u94 94),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3994,(R (R Z7578 u94 94) u98 98),(R u65 Z24 65)⟩,⟨Z949,Z4903,Z949,Z949⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z5604 u91 91) u96 96) u112 112),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u63 Z3138 63),Z6622,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u38 Z266 38),Z4208,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1154 u24 24),(R Z5084 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2528 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3291 127),(R Z6890 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z463,(R Z4408 u112 112),Z463,Z463⟩,⟨Z1465,Z5221,Z1465,Z1465⟩,⟨Z2781,(R Z6135 u99 99),Z2781,Z2781⟩,⟨Z3536,Z7101,Z3536,Z3536⟩⟩,⟨⟨(R Z694 u46 46),(R Z4735 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u38 Z1874 38),(R Z5393 u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2971,(R (R Z6371 u24 24) u88 88),Z2971,Z2971⟩,⟨Z3759,(R Z7270 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R (R Z7651 u28 28) u98 98),(R u1 Z43 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z4948 u76 76) u112 112),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u108 Z2225 108),Z5691,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3195,(R (R Z6719 u28 28) u68 68),Z3195,Z3195⟩⟩,⟨⟨Z300,Z4258,Z300,Z300⟩,⟨Z1257,(R (R Z5116 u91 91) u96 96),Z1257,Z1257⟩,⟨(R u49 Z2545 49),(R Z5978 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z6951 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z507 u76 76),(R Z4472 u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1506,(R (R Z5264 u96 96) u112 112),Z1506,Z1506⟩,⟨(R u63 Z2814 63),(R (R Z6186 u28 28) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3595,(R Z7136 u98 98),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z731 15),Z4770,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1934 38),(R Z5443 u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z3002,(R Z6414 u99 99),Z3002,Z3002⟩,⟨Z3813,(R (R (R Z7399 u24 24) u28 28) u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z152,(R Z4092 u76 76),(R (R Z7731 u94 94) u116 116),Z152⟩,⟨Z1071,(R (R Z4998 u76 76) u112 112),Z1071,Z1071⟩,⟨(R u110 Z2330 110),(R Z5737 u96 96),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3235 63),(R (R (R Z6754 u68 68) u82 82) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4310,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1297,(R Z5145 u96 96),Z1297,Z1297⟩,⟨(R u113 Z2633 113),(R Z6023 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R Z6986 u94 94),Z3436,Z3436⟩⟩,⟨⟨Z567,(R Z4545 u96 96),Z567,Z567⟩,⟨Z1522,(R Z5323 u112 112),Z1522,Z1522⟩,⟨Z2860,(R Z6226 u82 82),Z2860,Z2860⟩,⟨Z3641,(R (R (R (R Z7203 u24 24) u28 28) u82 82) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z754 79),(R Z4795 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5504 u112 112),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3023 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3859,(R (R (R (R Z7503 u24 24) u28 28) u88 88) u99 99),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4142,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1099 u24 24),(R (R Z5052 u76 76) u112 112),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5833 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z6818 u28 28) u68 68) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4354 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z5194,Z1356,Z1356⟩,⟨(R u113 Z2733 113),Z6078,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3491,(R Z7047 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z646 79),Z4688,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5350 u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2927 49),Z6326,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3699,(R (R (R Z7228 u28 28) u82 82) u98 98),Z3699,Z3699⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4834 u91 91) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,(R Z5539 u96 96),Z2109,Z2109⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6559 u98 98) u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,⟨Z3885,(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4005 u96 96),(R Z7604 u99 99),(R u65 Z29 65)⟩,⟨(R Z965 u91 91),(R Z4913 u76 76),(R Z965 u91 91),(R Z965 u91 91)⟩,⟨(R u110 Z2168 110),(R Z5635 u91 91),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3153 127),(R Z6663 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z276,(R Z4212 u96 96),Z276,Z276⟩,⟨Z1171,Z5090,Z1171,Z1171⟩,⟨(R u113 Z2532 113),Z5947,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3317,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z472,(R (R Z4426 u91 91) u96 96),Z472,Z472⟩,⟨Z1490,Z5227,Z1490,Z1490⟩,⟨Z2792,(R Z6158 u116 116),Z2792,Z2792⟩,⟨Z3543,(R (R Z7108 u28 28) u98 98),Z3543,Z3543⟩⟩,⟨⟨Z702,(R Z4744 u76 76),Z702,Z702⟩,⟨Z1886,Z5402,Z1886,Z1886⟩,⟨Z2981,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2981,Z2981⟩,⟨Z3763,(R (R Z7291 u82 82) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R Z4058 u76 76),(R Z7677 u28 28),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1025,(R (R Z4955 u76 76) u96 96),Z1025,Z1025⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5704 u112 112),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R Z3201 u46 46),(R Z6729 u68 68),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4270 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,(R Z5126 u91 91),Z1268,Z1268⟩,⟨(R u49 Z2549 49),(R (R Z5990 u68 68) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R (R Z6958 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R Z511 u76 76),Z4502,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1510,(R Z5288 u112 112),Z1510,Z1510⟩,⟨(R u63 Z2826 63),(R (R Z6194 u82 82) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3613,Z7150,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z739 15),Z4776,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z5452,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3007,Z6443,Z3007,Z3007⟩,⟨Z3828,(R (R Z7424 u28 28) u98 98),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4106 u76 76) u112 112),(R Z7742 u98 98),Z194⟩,⟨Z1076,(R (R Z5005 u76 76) u96 96),Z1076,Z1076⟩,⟨(R u110 Z2380 110),(R Z5745 u96 96),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3241 63),(R (R Z6768 u68 68) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z354,Z4321,Z354,Z354⟩,⟨Z1307,Z5170,Z1307,Z1307⟩,⟨Z2660,(R Z6034 u82 82),Z2660,Z2660⟩,⟨Z3452,(R (R Z6992 u98 98) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4552 u96 96),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5329 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6232 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3649,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z760 15),Z4801,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z5510 u91 91) u96 96),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6503 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3864,(R (R (R Z7510 u24 24) u28 28) u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5059,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5849 u112 112),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u127 Z3263 127),(R (R Z6840 u68 68) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4360,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1366 u28 28),Z5201,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2744 113),Z6100,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3498,(R (R (R Z7083 u24 24) u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z657 79),Z4708,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5356,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2943 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3716,(R (R Z7236 u28 28) u82 82),Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4853 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2125,(R Z5568 u112 112),Z2125,Z2125⟩,⟨Z3101,(R Z6568 u98 98),Z3101,Z3101⟩,⟨Z3902,(R (R (R Z7537 u24 24) u88 88) u99 99),Z3902,Z3902⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3976 u76 76),(R (R Z7555 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z889,(R Z4879 u112 112),Z889,Z889⟩,⟨Z2134,(R Z5581 u112 112),Z2134,Z2134⟩,⟨(R u108 Z3116 108),(R Z6580 u99 99),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨Z1129,Z5070,Z1129,Z1129⟩,⟨(R u49 Z2511 49),(R Z5869 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),(R (R (R Z6853 u68 68) u99 99) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4377 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1445 u76 76) u91 91) u96 96),Z5206,(R (R (R Z1445 u76 76) u91 91) u96 96),(R (R (R Z1445 u76 76) u91 91) u96 96)⟩,⟨(R u38 Z2761 38),(R (R Z6115 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3519,(R (R Z7089 u24 24) u88 88),Z3519,Z3519⟩⟩,⟨⟨Z671,(R Z4720 u112 112),Z671,Z671⟩,⟨Z1783,(R Z5365 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2955 113),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3733,(R (R Z7247 u82 82) u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4028,(R (R (R Z7640 u28 28) u94 94) u116 116),(R u1 Z36 1)⟩,⟨Z973,(R (R Z4926 u76 76) u96 96),Z973,Z973⟩,⟨(R u108 Z2178 108),(R (R Z5659 u96 96) u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3165 127),(R Z6703 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z290,Z4232,Z290,Z290⟩,⟨(R Z1180 u88 88),(R Z5102 u91 91),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2537 113),(R Z5960 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3324,(R Z6915 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z484,(R (R Z4454 u91 91) u112 112),Z484,Z484⟩,⟨(R Z1497 u94 94),(R (R Z5236 u91 91) u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2802 u102 102),Z6168,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3566,(R Z7117 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u110 Z712 110),Z4753,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1918 u102 102),Z5415,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2990,(R (R Z6399 u24 24) u88 88),Z2990,Z2990⟩,⟨Z3771,(R (R (R Z7310 u24 24) u88 88) u98 98),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4072 u76 76) u91 91),(R (R Z7695 u94 94) u98 98),(R u1 Z101 1)⟩,⟨Z1052,(R (R Z4968 u76 76) u96 96),Z1052,Z1052⟩,⟨(R Z2317 u46 46),(R Z5729 u96 96),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3214,(R (R Z6738 u68 68) u98 98),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z328 79),Z4294,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1286,Z5135,Z1286,Z1286⟩,⟨Z2594,(R Z5998 u68 68),Z2594,Z2594⟩,⟨Z3401,(R Z6974 u28 28),Z3401,Z3401⟩⟩,⟨⟨(R u15 Z519 15),(R Z4528 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1515,(R Z5307 u112 112),Z1515,Z1515⟩,⟨(R u127 Z2846 127),(R Z6202 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,(R Z7171 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z745 79),Z4781,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1999 u40 40),(R Z5462 u96 96),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3013,(R (R Z6452 u28 28) u94 94),Z3013,Z3013⟩,⟨Z3842,(R (R (R Z7489 u24 24) u28 28) u88 88),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4120 u76 76),(R Z7768 u98 98),(R u1 Z207 1)⟩,⟨Z1085,(R (R Z5011 u76 76) u96 96),Z1085,Z1085⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R Z5750 u96 96),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4327 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R Z5183 u112 112),Z1324,Z1324⟩,⟨Z2700,Z6050,Z2700,Z2700⟩,⟨Z3460,Z7015,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z630 15),Z4644,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5337,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6298,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3672,(R (R Z7215 u28 28) u82 82),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z765 15),Z4811,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2090,Z5529,Z2090,Z2090⟩,⟨(R u127 Z3061 127),(R Z6532 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3876,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3986,(R (R Z7566 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z935,(R Z4898 u112 112),Z935,Z935⟩,⟨Z2145,(R Z5591 u91 91),Z2145,Z2145⟩,⟨(R u63 Z3128 63),(R Z6596 u99 99),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u38 Z263 38),Z4190,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1150 u24 24),(R Z5077 u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2525 113),(R Z5875 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z455,Z4392,Z455,Z455⟩,⟨Z1453,Z5214,Z1453,Z1453⟩,⟨(R u38 Z2770 38),(R Z6131 u98 98),(R u38 Z2770 38),(R u38 Z2770 38)⟩,⟨Z3527,(R Z7096 u94 94),Z3527,Z3527⟩⟩,⟨⟨Z688,Z4732,Z688,Z688⟩,⟨(R Z1789 u36 36),(R Z5370 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2965,(R (R (R Z6367 u24 24) u88 88) u99 99),Z2965,Z2965⟩,⟨Z3741,(R (R Z7255 u82 82) u98 98),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4038,(R (R Z7646 u28 28) u98 98),(R u1 Z40 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4940 u76 76),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z2214 u44 44),(R Z5683 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3186,(R Z6713 u68 68),Z3186,Z3186⟩⟩,⟨⟨(R Z297 u102 102),Z4242,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1242,(R Z5111 u112 112),Z1242,Z1242⟩,⟨(R u49 Z2542 49),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3341,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z503,(R Z4464 u91 91),Z503,Z503⟩,⟨Z1503,(R Z5254 u112 112),Z1503,Z1503⟩,⟨Z2806,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2806,Z2806⟩,⟨Z3579,(R Z7131 u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z727 15),(R Z4764 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5427 u112 112),Z1923,Z1923⟩,⟨Z2997,(R Z6410 u98 98),Z2997,Z2997⟩,⟨Z3794,(R (R Z7333 u28 28) u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R (R Z4078 u76 76) u96 96),(R Z7710 u94 94),(R (R Z139 u68 68) u99 99)⟩,⟨Z1063,(R (R (R Z4987 u76 76) u91 91) u112 112),Z1063,Z1063⟩,⟨(R u110 Z2327 110),(R (R Z5734 u96 96) u112 112),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R Z3225 u94 94),(R (R Z6751 u68 68) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z340 79),Z4302,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1294,(R Z5141 u96 96),Z1294,Z1294⟩,⟨(R u49 Z2598 49),(R Z6007 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,(R Z6981 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4540 u96 96) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z5313,Z1519,Z1519⟩,⟨(R u127 Z2852 127),(R Z6211 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,(R (R Z7179 u82 82) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z749 79),(R Z4786 u91 91),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2007 104),Z5491,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3017,(R (R Z6460 u28 28) u99 99),Z3017,Z3017⟩,⟨Z3849,(R (R Z7499 u24 24) u88 88),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4132,(R Z7841 u116 116),(R u65 Z221 65)⟩,⟨Z1095,(R Z5041 u76 76),Z1095,Z1095⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5821,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4350,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5190,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2727 113),(R Z6062 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3467,(R (R Z7042 u82 82) u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z634 15),Z4676,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R Z5345 u91 91),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2920 49),(R Z6314 u99 99),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3684,(R (R Z7224 u82 82) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z786 79),(R Z4822 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,(R Z5536 u96 96),Z2105,Z2105⟩,⟨Z3082,(R Z6540 u98 98),Z3082,Z3082⟩,⟨Z3881,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R Z7580 u94 94),(R u65 Z25 65)⟩,⟨Z950,(R Z4904 u76 76),Z950,Z950⟩,⟨(R u110 (R u108 Z2163 108) 110),(R (R Z5605 u91 91) u96 96),(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u63 Z3140 63),Z6623,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4209 u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1155,Z5085,Z1155,Z1155⟩,⟨(R u113 Z2529 113),(R Z5915 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3292 127),(R Z6891 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z466,Z4410,Z466,Z466⟩,⟨Z1470,(R Z5222 u91 91),Z1470,Z1470⟩,⟨Z2783,Z6138,Z2783,Z2783⟩,⟨Z3538,(R Z7104 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R Z695 u46 46),(R Z4737 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u38 Z1875 38),(R Z5399 u112 112),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2976,(R (R Z6372 u24 24) u88 88),Z2976,Z2976⟩,⟨Z3760,(R Z7271 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R (R Z7652 u28 28) u99 99),(R u1 Z44 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4949 u76 76),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R Z2241 u99 99),Z5692,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3198 u46 46),(R (R Z6721 u68 68) u98 98),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4262 u91 91),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1259,(R Z5120 u91 91),Z1259,Z1259⟩,⟨(R u49 Z2546 49),(R (R Z5982 u28 28) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z6953 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z508 u76 76),Z4492,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1507,(R Z5265 u96 96),Z1507,Z1507⟩,⟨(R u63 Z2815 63),(R (R Z6187 u28 28) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3598,(R Z7139 u99 99),Z3598,Z3598⟩⟩,⟨⟨(R u15 Z732 15),(R Z4771 u91 91),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1943 38),Z5447,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z3003,(R Z6416 u99 99),Z3003,Z3003⟩,⟨Z3823,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z158,(R Z4098 u76 76),(R (R Z7733 u98 98) u99 99),Z158⟩,⟨Z1072,(R Z5000 u76 76),Z1072,Z1072⟩,⟨(R u110 Z2331 110),(R (R Z5739 u96 96) u112 112),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3237 63),(R (R (R Z6755 u68 68) u82 82) u99 99),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4314,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1298,(R Z5146 u96 96),Z1298,Z1298⟩,⟨(R u113 Z2635 113),(R Z6024 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3437,(R (R Z6989 u94 94) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z587 u44 44),(R Z4546 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1525,Z5326,Z1525,Z1525⟩,⟨(R Z2880 u40 40),(R Z6227 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3642,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z757 79),Z4797,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5505 u112 112),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3024 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3860,(R (R (R Z7504 u24 24) u28 28) u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1100 u24 24),(R (R Z5053 u76 76) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5835,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R (R Z6819 u28 28) u68 68) u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4355 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1362 u28 28),Z5196,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u113 Z2738 113),Z6079,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z7050 u82 82) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z647 79),(R Z4696 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5351 u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2930 49),Z6342,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3703,(R (R (R Z7229 u28 28) u82 82) u99 99),Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4838 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2110,(R Z5540 u96 96),Z2110,Z2110⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6562 u98 98),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,⟨Z3886,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4006 u96 96),(R Z7631 u116 116),(R u65 Z30 65)⟩,⟨Z966,(R Z4914 u76 76),Z966,Z966⟩,⟨(R u110 Z2169 110),(R (R Z5647 u91 91) u112 112),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3154 127),Z6666,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z281,Z4221,Z281,Z281⟩,⟨Z1174,(R Z5091 u96 96),Z1174,Z1174⟩,⟨(R u113 Z2533 113),Z5951,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3318,(R (R Z6905 u28 28) u82 82),Z3318,Z3318⟩⟩,⟨⟨Z475,(R (R Z4428 u91 91) u96 96),Z475,Z475⟩,⟨Z1491,Z5228,Z1491,Z1491⟩,⟨Z2794,Z6162,Z2794,Z2794⟩,⟨Z3553,(R (R Z7109 u28 28) u99 99),Z3553,Z3553⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4747 u76 76) u112 112),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1891,(R Z5408 u112 112),Z1891,Z1891⟩,⟨Z2984,(R (R (R Z6391 u24 24) u88 88) u116 116),Z2984,Z2984⟩,⟨Z3764,(R (R Z7293 u24 24) u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z88,(R Z4060 u76 76),(R (R Z7685 u28 28) u116 116),Z88⟩,⟨Z1045,(R Z4959 u76 76),Z1045,Z1045⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z5706,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R Z3203 u46 46),(R (R Z6731 u68 68) u82 82),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4272 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1271,(R Z5127 u96 96),Z1271,Z1271⟩,⟨(R u49 Z2550 49),(R (R Z5991 u68 68) u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3394,(R Z6959 u28 28),Z3394,Z3394⟩⟩,⟨⟨Z512,Z4506,Z512,Z512⟩,⟨Z1511,Z5291,Z1511,Z1511⟩,⟨(R u127 Z2834 127),(R (R Z6195 u82 82) u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3614,Z7151,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z741 15),Z4777,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5453,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z3008,Z6444,Z3008,Z3008⟩,⟨Z3829,(R Z7428 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4108 u76 76) u112 112),(R Z7747 u98 98),(R u1 Z195 1)⟩,⟨Z1081,(R (R Z5007 u76 76) u96 96),Z1081,Z1081⟩,⟨(R u110 Z2381 110),(R Z5746 u96 96),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3244 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4322,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1308,(R Z5174 u112 112),Z1308,Z1308⟩,⟨Z2665,(R Z6036 u82 82),Z2665,Z2665⟩,⟨Z3454,(R Z7000 u98 98),Z3454,Z3454⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4628,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5332,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6238 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3651,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z761 15),(R Z4802 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2083,(R (R Z5517 u91 91) u112 112),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3866,(R (R (R Z7511 u24 24) u28 28) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5061,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5850,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3264,(R (R Z6842 u68 68) u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z437 65),Z4364,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1435,Z5202,Z1435,Z1435⟩,⟨(R u113 Z2745 113),(R Z6102 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3500,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z658 79),(R Z4710 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5359 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2946 113),(R (R (R Z6354 u24 24) u28 28) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3718,(R (R Z7237 u28 28) u82 82),Z3718,Z3718⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4855 u96 96) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2128,Z5569,Z2128,Z2128⟩,⟨(R u108 Z3107 108),(R Z6570 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩,⟨Z3918,(R (R Z7540 u24 24) u88 88),Z3918,Z3918⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3980,(R (R Z7556 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z917,(R Z4885 u112 112),Z917,Z917⟩,⟨Z2135,(R Z5582 u112 112),Z2135,Z2135⟩,⟨(R Z3119 u116 116),(R (R Z6590 u99 99) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u38 Z260 38),Z4184,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨(R u49 Z2515 49),(R Z5870 u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R (R Z6860 u68 68) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4378 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1446 u76 76) u96 96),Z5207,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨(R u38 Z2767 38),(R (R Z6116 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3521,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z677,Z4722,Z677,Z677⟩,⟨(R Z1786 u36 36),(R Z5366 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2956 113),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3735,(R (R Z7249 u82 82) u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4032,(R (R Z7642 u28 28) u94 94),(R u1 Z37 1)⟩,⟨Z974,(R Z4930 u76 76),Z974,Z974⟩,⟨(R u110 Z2181 110),(R Z5660 u96 96),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u127 Z3166 127),(R Z6706 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z294,Z4236,Z294,Z294⟩,⟨Z1181,Z5103,Z1181,Z1181⟩,⟨(R u113 Z2539 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3325,(R Z6916 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z491,(R (R Z4456 u91 91) u112 112),Z491,Z491⟩,⟨Z1499,(R (R Z5243 u91 91) u112 112),Z1499,Z1499⟩,⟨(R Z2803 u102 102),(R Z6174 u82 82),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3572,(R Z7127 u94 94),Z3572,Z3572⟩⟩,⟨⟨(R u110 Z715 110),(R Z4755 u91 91),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1919 u102 102),Z5417,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2991,(R Z6402 u28 28),Z2991,Z2991⟩,⟨Z3773,(R (R (R Z7311 u24 24) u88 88) u99 99),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4074 u76 76),(R (R Z7696 u94 94) u98 98),(R u1 Z104 1)⟩,⟨Z1053,(R Z4972 u76 76),Z1053,Z1053⟩,⟨(R Z2318 u46 46),(R Z5730 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u110 Z3215 110),(R Z6742 u68 68),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4297 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u91 91),Z5136,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u49 Z2595 49),(R Z5999 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z6976 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z524 15),(R Z4532 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1516,(R Z5308 u112 112),Z1516,Z1516⟩,⟨(R u127 Z2847 127),(R Z6203 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z746 79),Z4782,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2001 u40 40),(R Z5463 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3014,(R (R Z6454 u28 28) u98 98),Z3014,Z3014⟩,⟨Z3843,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4124,(R Z7805 u116 116),(R u1 Z211 1)⟩,⟨Z1086,(R Z5034 u76 76),Z1086,Z1086⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R Z5751 u96 96),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u127 Z3251 127),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4328 u96 96),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1330,(R Z5187 u112 112),Z1330,Z1330⟩,⟨(R u49 Z2707 49),(R Z6054 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3463,Z7036,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z631 15),Z4648,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5339,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2912,(R Z6302 u28 28),Z2912,Z2912⟩,⟨Z3675,(R (R Z7216 u82 82) u94 94),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z766 15),Z4812,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2095,Z5531,Z2095,Z2095⟩,⟨(R Z3068 u91 91),(R (R Z6534 u98 98) u99 99),(R Z3068 u91 91),(R Z3068 u91 91)⟩,⟨Z3878,(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3990,(R (R Z7567 u28 28) u94 94),(R u65 Z22 65)⟩,⟨Z940,(R Z4899 u112 112),Z940,Z940⟩,⟨Z2146,(R Z5597 u91 91),Z2146,Z2146⟩,⟨(R u63 Z3136 63),(R Z6598 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z264,(R Z4204 u91 91),Z264,Z264⟩,⟨(R Z1151 u24 24),Z5080,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u113 Z2526 113),Z5879,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6884 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨Z1456,Z5215,Z1456,Z1456⟩,⟨(R u38 Z2773 38),(R Z6132 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3528,(R Z7097 u98 98),Z3528,Z3528⟩⟩,⟨⟨Z692,(R Z4733 u76 76),Z692,Z692⟩,⟨Z1871,(R Z5371 u96 96),Z1871,Z1871⟩,⟨Z2966,(R (R (R Z6368 u24 24) u88 88) u99 99),Z2966,Z2966⟩,⟨Z3756,(R (R Z7256 u82 82) u98 98),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4040,(R (R (R Z7649 u28 28) u98 98) u116 116),(R u1 Z41 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R Z4941 u76 76) u96 96),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2218 108),Z5686,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3190,(R (R Z6714 u68 68) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R Z298 u102 102),Z4244,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1248,Z5112,Z1248,Z1248⟩,⟨(R u49 Z2543 49),(R (R (R Z5975 u24 24) u68 68) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3351,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3351,Z3351⟩⟩,⟨⟨Z504,(R Z4468 u91 91),Z504,Z504⟩,⟨Z1504,Z5255,Z1504,Z1504⟩,⟨(R u63 Z2808 63),(R Z6182 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,(R (R Z7134 u98 98) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z728 15),Z4768,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1930 38),(R (R Z5432 u91 91) u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2998,(R Z6411 u98 98),Z2998,Z2998⟩,⟨Z3799,(R (R Z7350 u94 94) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4079 u76 76) u96 96),(R Z7711 u94 94),Z146⟩,⟨Z1064,(R (R Z4991 u76 76) u96 96),Z1064,Z1064⟩,⟨(R u110 Z2328 110),(R Z5735 u96 96),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3233 63),(R (R (R Z6752 u28 28) u68 68) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4306,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1295,(R Z5143 u96 96),Z1295,Z1295⟩,⟨(R u49 Z2606 49),(R (R Z6019 u68 68) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3432,(R (R Z6982 u94 94) u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z556 79),(R Z4542 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1520,Z5315,Z1520,Z1520⟩,⟨Z2855,(R Z6212 u82 82),Z2855,Z2855⟩,⟨Z3637,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z750 79),Z4787,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z2013 104),(R Z5495 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3018,(R Z6462 u28 28),Z3018,Z3018⟩,⟨Z3854,(R (R (R (R Z7501 u24 24) u28 28) u88 88) u94 94),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4136,(R Z7852 u116 116),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z5047 u76 76) u112 112),Z1096,Z1096⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5828 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5191,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2731 113),(R Z6066 u99 99),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3488,(R (R Z7043 u82 82) u98 98),Z3488,Z3488⟩⟩,⟨⟨Z643,(R Z4680 u112 112),Z643,Z643⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5346 u91 91),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2921 49),Z6318,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3686,(R Z7226 u82 82),Z3686,Z3686⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4827 u91 91) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2107,(R Z5537 u96 96),Z2107,Z2107⟩,⟨(R Z3093 u28 28),(R Z6548 u98 98),(R Z3093 u28 28),(R Z3093 u28 28)⟩,⟨Z3882,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4000 u91 91),(R Z7587 u94 94),(R u65 Z27 65)⟩,⟨Z953,(R Z4905 u76 76),Z953,Z953⟩,⟨(R u108 Z2165 108),(R (R Z5607 u91 91) u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3151 127),Z6626,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z268,(R Z4210 u96 96),Z268,Z268⟩,⟨Z1167,Z5086,Z1167,Z1167⟩,⟨(R u113 Z2530 113),(R Z5919 u99 99),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),Z6893,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z470,Z4420,Z470,Z470⟩,⟨Z1471,Z5223,Z1471,Z1471⟩,⟨Z2788,Z6139,Z2788,Z2788⟩,⟨Z3539,Z7106,Z3539,Z3539⟩⟩,⟨⟨(R Z696 u46 46),(R (R Z4738 u76 76) u91 91),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u38 Z1879 38),Z5400,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2977,(R (R Z6378 u24 24) u88 88),Z2977,Z2977⟩,⟨Z3761,(R Z7282 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4052 u76 76),(R (R Z7664 u28 28) u116 116),(R u1 Z45 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4950 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5702 u112 112),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3199,(R Z6723 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z305 15),(R Z4264 u91 91),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1260,(R (R Z5123 u91 91) u112 112),Z1260,Z1260⟩,⟨(R u49 Z2547 49),(R (R Z5983 u28 28) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3366,(R (R (R Z6956 u24 24) u88 88) u116 116),Z3366,Z3366⟩⟩,⟨⟨(R Z509 u76 76),(R Z4498 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1508,(R Z5266 u96 96),Z1508,Z1508⟩,⟨(R u63 Z2820 63),(R (R Z6190 u82 82) u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3602,(R Z7144 u99 99),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z735 15),Z4772,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5450 u112 112),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z3004,Z6419,Z3004,Z3004⟩,⟨Z3826,(R (R (R Z7408 u24 24) u88 88) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4100 u76 76),(R (R Z7739 u98 98) u99 99),(R Z164 u36 36)⟩,⟨Z1074,(R Z5001 u76 76),Z1074,Z1074⟩,⟨Z2338,(R (R Z5743 u96 96) u112 112),Z2338,Z2338⟩,⟨(R u63 Z3238 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z349,Z4316,Z349,Z349⟩,⟨Z1305,(R Z5147 u96 96),Z1305,Z1305⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6026 u68 68),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3446,(R Z6990 u94 94),Z3446,Z3446⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4548 u96 96),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1526,(R Z5327 u91 91),Z1526,Z1526⟩,⟨(R Z2881 u24 24),(R Z6228 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3644,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z3644,Z3644⟩⟩,⟨⟨Z758,Z4798,Z758,Z758⟩,⟨(R u104 Z2066 104),Z5506,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R (R Z6498 u94 94) u99 99),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3861,(R (R (R Z7506 u24 24) u28 28) u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4146 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1112,(R Z5055 u76 76),Z1112,Z1112⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5843 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6821 u28 28) u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4356 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1363 u28 28),(R Z5197 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2739 113),Z6094,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3495,(R Z7052 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z648 79),Z4700,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),Z6344,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3706,(R (R Z7230 u28 28) u82 82),Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4847,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,(R Z5541 u96 96),Z2121,Z2121⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6563 u98 98),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,⟨Z3894,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3894,Z3894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4007 u96 96),(R (R (R Z7633 u28 28) u94 94) u98 98),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R Z4917 u76 76) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2172,(R Z5651 u91 91),Z2172,Z2172⟩,⟨(R u127 Z3162 127),Z6667,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z284,Z4223,Z284,Z284⟩,⟨(R Z1176 u88 88),(R Z5098 u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u113 Z2534 113),(R Z5954 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3319,(R (R Z6906 u82 82) u94 94),Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z4440 u91 91),Z478,Z478⟩,⟨(R Z1494 u94 94),(R Z5231 u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2797,Z6163,Z2797,Z2797⟩,⟨Z3555,(R Z7110 u28 28),Z3555,Z3555⟩⟩,⟨⟨(R u110 Z706 110),(R Z4748 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1897,(R Z5412 u112 112),Z1897,Z1897⟩,⟨Z2986,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2986,Z2986⟩,⟨Z3765,(R (R Z7307 u24 24) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4062 u76 76),(R (R Z7689 u94 94) u98 98),(R u1 Z89 1)⟩,⟨Z1046,(R (R Z4962 u76 76) u112 112),Z1046,Z1046⟩,⟨Z2295,Z5707,Z2295,Z2295⟩,⟨Z3208,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z315 15),Z4282,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1282 u91 91),Z5130,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u49 Z2551 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z6960 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z513 15),Z4508,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1512,(R Z5294 u112 112),Z1512,Z1512⟩,⟨(R u127 Z2837 127),(R (R Z6196 u82 82) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3615,(R Z7160 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z742 79),Z4778,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R Z5457 u96 96),Z1977,Z1977⟩,⟨Z3009,Z6446,Z3009,Z3009⟩,⟨Z3830,(R Z7433 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4112 u76 76),(R (R Z7756 u98 98) u116 116),(R u1 Z199 1)⟩,⟨Z1082,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1082,Z1082⟩,⟨(R u110 Z2384 110),(R (R Z5747 u96 96) u112 112),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3247 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4323,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1314 u28 28),Z5175,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R Z2668 u36 36),Z6042,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3455,(R Z7001 u99 99),Z3455,Z3455⟩⟩,⟨⟨Z618,Z4632,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5333,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6294 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3661,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z762 15),Z4807,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2084,(R Z5521 u96 96),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6526 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3868,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5062 u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z5851,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3265 63),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u91 91) u96 96),Z5203,(R (R (R Z1441 u76 76) u91 91) u96 96),(R (R (R Z1441 u76 76) u91 91) u96 96)⟩,⟨Z2750,(R Z6104 u82 82),Z2750,Z2750⟩,⟨Z3501,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z659 79),(R Z4712 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1729 38),Z5360,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2947 113),(R (R (R Z6356 u24 24) u28 28) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3719,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3719,Z3719⟩⟩,⟨⟨Z886,(R Z4856 u96 96),Z886,Z886⟩,⟨Z2130,Z5571,Z2130,Z2130⟩,⟨(R u108 Z3109 108),(R Z6571 u99 99),(R u108 Z3109 108),(R u108 Z3109 108)⟩,⟨(R Z3922 u91 91),(R (R (R Z7543 u24 24) u88 88) u116 116),(R Z3922 u91 91),(R Z3922 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28562 ok28562)
