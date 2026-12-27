import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s30868 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 120960372670546) (lf 57349)) (node (lf 125356406513826) (lf 8855401004873196158992) (lf 125356406513826) (lf 125356406513826)) (node (lf 8634058124478159274122) (lf 1080966172667183162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 828752495148040204) (lf 16443662515) (lf 16443662515))) (node (node (lf 9740061023700435124228) (lf 13086556184) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 963883575726948376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 990866691188293640) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905708437720) (lf 91269397528596) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14161207443) (lf 981880387217866798) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 8855401011470265925660) (lf 101717107957927) (lf 101717107957927)) (node (lf 843877) (lf 909834883244310596) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 828752498369429540) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 138549404860500) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564859) (lf 1117012562409111592) (lf 1564859) (lf 1564859)) (node (lf 7449960491) (lf 91268592222216) (lf 7449960491) (lf 7449960491)) (node (lf 3178809) (lf 97867943788586) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1597575) (lf 3441009) (lf 7748542345840383574084) (lf 1597575)) (node (lf 1035927981531652258) (lf 102258474024984) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 113813011087502) (lf 9298122889031309770816) (lf 113813011087502) (lf 113813011087502)) (node (lf 112434676543674628493180980) (lf 1062940778772611084) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476787339) (lf 783715955829489692) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 1135043453861691416) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2040025) (lf 120952655151116) (lf 2040025) (lf 2040025)) (node (lf 16846315707) (lf 111060607123476) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626131) (lf 1135014320695902262) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772813353) (lf 963869282075574312) (lf 31339772813353) (lf 31339772813353)) (node (lf 1925283) (lf 990907373118521426) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 882795693897973796) (lf 3178773) (lf 3178773))) (node (node (lf 270351) (lf 79170474541072) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 1116988373153251374) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 8117369107938839773192) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522881) (lf 8707755008982864412714) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630683653) (lf 3539321) (lf 8117513259410799607882) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 927840484519739416) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1089990970954113218) (lf 1117010369023246422) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 13153894412) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239495) (lf 963877533110681628) (lf 3154239495) (lf 3154239495)) (node (lf 29140480991253) (lf 7084360458003596869660) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407790235) (lf 12819136548) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 9002920916466635718676) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 107215269298240) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023593) (lf 1080966172666970152) (lf 66524816023593) (lf 66524816023593)) (node (lf 15906676933) (lf 9126903816) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 9003074047650059616292) (lf 3359007) (lf 3359007))) (node (node (lf 1237135) (lf 837748699420753936) (lf 1237135) (lf 1237135)) (node (lf 14430101703) (lf 8043708256622689763380) (lf 14430101703) (lf 14430101703)) (node (lf 7584211047) (lf 129751499767816) (lf 7584211047) (lf 7584211047)) (node (lf 3244363) (lf 12348883000) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 95668450910254) (lf 9597689991) (lf 9597689991)) (node (lf 7315169293) (lf 1135009369000722456) (lf 7315169293) (lf 7315169293)) (node (lf 48933972254741) (lf 1135024762163740756) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528440295481) (lf 1098987168514752524) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 2214731789) (lf 10939433000) (lf 2214731789) (lf 2214731789)) (node (lf 101716973625493) (lf 9298023790048298139676) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053766861) (lf 860288695843356722) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056439) (lf 747687705076613156) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 131955086876784) (lf 6107144219) (lf 6107144219)) (node (lf 11585104751532957909018) (lf 138552156323880) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15503777959) (lf 8117233999950018412552) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 107763280150566) (lf 3391789) (lf 3391789))) (node (node (lf 1581217) (lf 9297969740255699828752) (lf 1581217) (lf 1581217)) (node (lf 1663051) (lf 918839889314185270) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 945830695518486536) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490135) (lf 9002983986652628320312) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 548869) (lf 3342691) (lf 14496366680) (lf 548869)) (node (lf 1368103) (lf 9298239956233342550032) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 981896881838440512) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315699) (lf 909817289648668684) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731907719) (lf 13691543576) (lf 9731907719) (lf 9731907719)) (node (lf 16174817425) (lf 119852807913496) (lf 16174817425) (lf 16174817425)) (node (lf 1108004270018969750) (lf 90166329114636) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905573990584) (lf 9002758786880050085908) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 810743593928343592) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 107759119622212) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 108862657576996) (lf 3318163) (lf 3318163))) (node (node (lf 10478164982626875817996) (lf 1135024764781297750) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441187619047669792) (lf 1135043453861691432) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16846266603) (lf 8707610875103090622472) (lf 16846266603) (lf 16846266603)) (node (lf 3326265) (lf 828755796904312874) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335443) (lf 3178869) (lf 7969939303522319876164) (lf 1335443)) (node (lf 31338833174565) (lf 5637472280) (lf 31338833174565) (lf 31338833174565)) (node (lf 7583948817) (lf 113263388557390) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028069) (lf 891806189405683724) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13624500363) (lf 837759151358033948) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 837755296490520604) (lf 133602945179827) (lf 133602945179827)) (node (lf 67626072694811) (lf 765693306889125908) (lf 67626072694811) (lf 67626072694811)) (node (lf 9298289549712696230074) (lf 9932963860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966516703378) (lf 112163273785402) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737953558553) (lf 864791188308672552) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876069) (lf 990910671653404760) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 8707755005684329529380) (lf 3375385) (lf 3375385))) (node (node (lf 516123) (lf 1116971880478343184) (lf 516123) (lf 516123)) (node (lf 1459212463387459588) (lf 7600923348458071916596) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104396091621) (lf 7305739390291907379208) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 107764085456946) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 3391869) (lf 1062960569982451786) (lf 13221568645)) (node (lf 7181131819) (lf 1080962874132037656) (lf 7181131819) (lf 7181131819)) (node (lf 8929206034056095482002) (lf 1117024662674407536) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 14496235532) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956871) (lf 1116982328255512604) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864357) (lf 7896017197248293535772) (lf 64325255864357) (lf 64325255864357)) (node (lf 1126020867820175514) (lf 945846088077295652) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105000128732) (lf 972858890352525332) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 31337759285257) (lf 981891934036115520) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641436780481642561560) (lf 105558753935400) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 15369543845) (lf 74773770108936) (lf 15369543845) (lf 15369543845)) (node (lf 3522847) (lf 8707628905994274553894) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 963849490866176016) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 981883680853753908) (lf 14430036103) (lf 14430036103)) (node (lf 110620845065368920025317422) (lf 9002893888271801679880) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3211601) (lf 7453367412465659838520) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 963875879145439256) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327672045589) (lf 9150566962934502342742) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 115455700910092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 87970662170760) (lf 136350381572136) (lf 87970662170760) (lf 87970662170760)) (node (lf 828761849185206420) (lf 981896879422521372) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16980353181) (lf 13154902084) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 7231889378995314442276) (lf 2023615) (lf 2023615))) (node (node (lf 10537361547) (lf 138552156905596) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 1080977167783411752) (lf 138001260109979) (lf 138001260109979)) (node (lf 66527500738601) (lf 6567779555349635563528) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408175) (lf 11140923430) (lf 3408175) (lf 3408175))) (node (node (lf 352291) (lf 864770298930003984) (lf 352291) (lf 352291)) (node (lf 12175328519691862294538) (lf 963882482657837110) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242088) (lf 9003001974662858768392) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227993) (lf 115461874925636) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1106053) (lf 3260777) (lf 134155183489116) (lf 1106053)) (node (lf 56628540137479) (lf 864776894657298456) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137707204) (lf 7896134310629814681664) (lf 129757137707204) (lf 129757137707204)) (node (lf 68727597867123) (lf 1098968476816801804) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1006739467) (lf 13086916632) (lf 1006739467) (lf 1006739467)) (node (lf 131954281660560) (lf 981902372551442456) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106603545) (lf 516108) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389615707) (lf 97866467393556) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 864791194952532022) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418967) (lf 1116988373152940072) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876163) (lf 990900776048754758) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 120957285662756) (lf 3211529) (lf 3211529))) (node (node (lf 121506840682645) (lf 1135026965952036954) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 864786791604420654) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 7453250292487068925960) (lf 16040943787) (lf 16040943787)) (node (lf 3473723) (lf 108863060230186) (lf 3473723) (lf 3473723)))) (node (node (node (lf 872488965) (lf 3342709) (lf 9002983993249698086980) (lf 872488965)) (node (lf 57728185999399) (lf 136347495235608) (lf 57728185999399) (lf 57728185999399)) (node (lf 184725470298128) (lf 1135020369486250062) (lf 184725470298128) (lf 184725470298128)) (node (lf 1135043461982863588) (lf 12348489740) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1946296333) (lf 112161126055964) (lf 1946296333) (lf 1946296333)) (node (lf 6863008549520194945170) (lf 85767544438812) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439179) (lf 945837291984273428) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 7453367392674450538516) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 981886984287633466) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 963870381587218472) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047258149) (lf 1062970465587028060) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 945846088681275428) (lf 3490073) (lf 3490073))) (node (node (lf 86441664369572614215221262) (lf 7084252365015470014480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369609413) (lf 112162266316852) (lf 15369609413) (lf 15369609413)) (node (lf 9298240007368016167116) (lf 828737105206640648) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3162439) (lf 134152364916786) (lf 3162439) (lf 3162439)))) (node (node (node (lf 882795696851320965) (lf 3506557) (lf 1062964968028962898) (lf 882795696851320965)) (node (lf 837765199679471754) (lf 112162400288792) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132995625029) (lf 1080977167783460942) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 16375513100) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706443) (lf 95668450738216) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 9297969746852769595420) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 51133398294557) (lf 90166933577764) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 1098959680724336660) (lf 1056887) (lf 1056887))) (node (node (lf 84626873552489231146975240) (lf 1135014321366990912) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184565) (lf 1116998268757737512) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986815079) (lf 6272559592575707807752) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 101166210285606) (lf 3309861) (lf 3309861))) (node (node (lf 2214797329) (lf 1134986279256391696) (lf 2214797329) (lf 2214797329)) (node (lf 13356277897) (lf 8043744285419708792884) (lf 13356277897) (lf 13356277897)) (node (lf 16175194287) (lf 8707754990291166740488) (lf 16175194287) (lf 16175194287)) (node (lf 3342673) (lf 8707746009480191049784) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13356032135) (lf 112161125957648) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 113263388508184) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106587207) (lf 738665112055087112) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 129749620686860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 1098977826827436180) (lf 927827290783072284) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778327) (lf 14093639762) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 6789203550022498926628) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698111123) (lf 1117005970372755534) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078618) (lf 119852807913512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13282196222757368004648) (lf 7453223270889304653832) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162419) (lf 882796793409601574) (lf 3162419) (lf 3162419))) (node (node (lf 1400995) (lf 1080976070419546128) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 1080963973643927606) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986913395) (lf 9932275724) (lf 7986913395) (lf 7986913395)) (node (lf 3391835) (lf 129755526299716) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 7748524331441874059332) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 1116978477548142616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302181903) (lf 1080969471202066496) (lf 5302181903) (lf 5302181903)) (node (lf 66528305913909) (lf 882796790993436684) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2885804043) (lf 136352529055768) (lf 2885804043) (lf 2885804043)) (node (lf 30240126951443) (lf 1117012562409111576) (lf 30240126951443) (lf 30240126951443)) (node (lf 12691900403601495457816) (lf 108858027065356) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16980599019) (lf 828743702276407316) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371656237074) (lf 107214598209590) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 9076653869361651925142) (lf 864790088797028392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 972888576562495562) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 7305793448880598712356) (lf 3375377) (lf 3375377))) (node (node (lf 120956816408724) (lf 79167521751056) (lf 120956816408724) (lf 120956816408724)) (node (lf 614467) (lf 927837186387722286) (lf 614467) (lf 614467)) (node (lf 1941613) (lf 9002776794681489833992) (lf 1941613) (lf 1941613)) (node (lf 3408193) (lf 129753781469226) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1098986069003403332) (lf 1409392645)) (node (lf 57727112224777) (lf 95663149137944) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 136353133035604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1135041812513980596) (lf 972878680487821324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1140973575) (lf 927848736091652124) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 1116978477548240924) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1062930883168428052) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227553884) (lf 9002893894868871446548) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 112163072270400) (lf 5838921751) (lf 5838921751)) (node (lf 31339638497305) (lf 864793387331960872) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564549) (lf 747672307484426248) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 990882084955062308) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 8855139796094808195088) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 1117004869854494772) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1135037413930598604) (lf 108860778528776) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293511) (lf 111063023042616) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 1099008059235991656) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 864793387331960856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 9150566958536455831630) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 1062957271447273484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7600842263877932630150) (lf 107215269134376) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702591025331) (lf 918836589034422300) (lf 134702591025331) (lf 134702591025331)) (node (lf 1567303803656110108) (lf 860288695306485802) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1007711) (lf 7231871364596804927524) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210760) (lf 13691805780) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 136352328261812) (lf 117661435084840) (lf 136352328261812) (lf 136352328261812)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 7969822193439333613606) (lf 3326247) (lf 3326247))) (node (node (lf 12953329821) (lf 810727103401459728) (lf 12953329821) (lf 12953329821)) (node (lf 118760544960648) (lf 9298140896832749518900) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040911023) (lf 909801898499457032) (lf 16040911023) (lf 16040911023)) (node (lf 3539285) (lf 9002902921859335503928) (lf 3539285) (lf 3539285)))) (node (node (node (lf 22541666164743) (lf 1134996725959720976) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745419407) (lf 131955086458904) (lf 11745419407) (lf 11745419407)) (node (lf 119311441748119) (lf 891787499385962504) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 7748371182666264117268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10403094675) (lf 112161864310830) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407855654) (lf 1080949679992766492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14765719712) (lf 15838576703) (lf 14765719712) (lf 14765719712)) (node (lf 8657969217) (lf 7231952429390097743908) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 119859854393428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 1080981565829988392) (lf 516155) (lf 516155)) (node (lf 7449976939) (lf 738665112659066888) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 9002956955159259398182) (lf 3359031) (lf 3359031))) (node (node (lf 2751766533) (lf 981863889644453904) (lf 2751766533) (lf 2751766533)) (node (lf 8634058124478226456770) (lf 918839889582620730) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7718199347) (lf 1098959680723648524) (lf 7718199347) (lf 7718199347)) (node (lf 3244381) (lf 129755660517446) (lf 3244381) (lf 3244381)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 14093713490) (lf 90117)) (node (lf 125355399856260) (lf 9298122862643030704144) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849541) (lf 927853686309896256) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880275) (lf 11006148620) (lf 16577880275) (lf 16577880275))) (node (node (lf 9740061028098481635332) (lf 95668450738200) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953444497) (lf 981897974504865816) (lf 12953444497) (lf 12953444497)) (node (lf 1108004270019068102) (lf 74773770788872) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136905708437688) (lf 7231871355800711905300) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013756563) (lf 1080959579020197934) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 9150666010240467468316) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 945863680263340100) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 8707691955289546227748) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 138551552344148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564855) (lf 1135026961187029032) (lf 1564855) (lf 1564855)) (node (lf 8255266891) (lf 7969741112153366380552) (lf 8255266891) (lf 8255266891)) (node (lf 3211577) (lf 101166478721066) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1204363) (lf 3457393) (lf 8117477227315245695044) (lf 1204363)) (node (lf 1035923583015338118) (lf 105557411561496) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130855776895118) (lf 9298140903429819285568) (lf 130855776895118) (lf 130855776895118)) (node (lf 139104933028083) (lf 828755793682972684) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13624270987) (lf 810737553593761820) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 783712100156768284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 6980100108) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 115458653700116) (lf 16846250203) (lf 16846250203))) (node (node (lf 99516339626117) (lf 864793393975787578) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772813337) (lf 981883680853491752) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990851) (lf 115455701016658) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 8707745998485074772004) (lf 3277077) (lf 3277077))) (node (node (lf 778273) (lf 963849490866044944) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 1135002771931168814) (lf 1728707) (lf 1728707)) (node (lf 139104396091627) (lf 9002812823478508863496) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 1062942977796407338) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 9002956974950468698186) (lf 4630814725)) (node (lf 1400875) (lf 98961684070424) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1135024767532761174) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798679) (lf 13288128524) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723143) (lf 981874339434151964) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412517) (lf 918833290499489820) (lf 64324987412517) (lf 64324987412517)) (node (lf 1126020867820241098) (lf 11006631972) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067180253) (lf 7969939277134040809492) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 963870385950048390) (lf 963875884313002048) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023577) (lf 1116994970222805032) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676901) (lf 882780298318807048) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 6789167522324991524902) (lf 3408159) (lf 3408159))) (node (node (lf 1564823) (lf 864770297587630096) (lf 1564823) (lf 1564823)) (node (lf 15503843527) (lf 9150512901047276126260) (lf 15503843527) (lf 15503843527)) (node (lf 7584211023) (lf 134149546344456) (lf 7584211023) (lf 7584211023)) (node (lf 3260747) (lf 129754720993336) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 734172510832263184) (lf 10134560903) (lf 10134560903)) (node (lf 164933992267812) (lf 112163071459352) (lf 164933992267812) (lf 164933992267812)) (node (lf 64327403610133) (lf 1080983764853276756) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926621122617) (lf 111057654333452) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10035172900632860393480) (lf 119857706909736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134702591025317) (lf 927853683893977116) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733389981) (lf 12819300408) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056431) (lf 8707610890496253411364) (lf 2056431) (lf 2056431))) (node (node (lf 6107389979) (lf 131955087138928) (lf 6107389979) (lf 6107389979)) (node (lf 11585104751532957843482) (lf 113255335444520) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1108016365720617126) (lf 9002677715489687502856) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457325) (lf 108862791794726) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 918834389205827600) (lf 1335331) (lf 1335331)) (node (lf 12175328519692063694914) (lf 9150449851752004452406) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211053) (lf 9002956938666584981512) (lf 7584211053) (lf 7584211053)) (node (lf 3539287) (lf 990893080071340088) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 90119) (lf 3178857) (lf 129756868477016) (lf 90119)) (node (lf 30239724216359) (lf 9298275985030361579536) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097464516) (lf 1080976073640771648) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16309182643) (lf 945846087204503564) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731907717) (lf 13691805720) (lf 9731907717) (lf 9731907717)) (node (lf 12886327440) (lf 131948912214040) (lf 12886327440) (lf 12886327440)) (node (lf 1108003719927611542) (lf 91265840758796) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056315) (lf 93468420816916) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 837768497676632116) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 112161863352360) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 111061680865316) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1135024766928781398) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1441222253865320504) (lf 918833291707449390) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 15906726091) (lf 9002758780282980319240) (lf 15906726091) (lf 15906726091)) (node (lf 3359035) (lf 8707691958588081111082) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597587) (lf 3195253) (lf 8117513256112264724548) (lf 1597587)) (node (lf 22542605918217) (lf 117653515862040) (lf 22542605918217) (lf 22542605918217)) (node (lf 22549495886) (lf 981897982155374670) (lf 22549495886) (lf 22549495886)) (node (lf 139104933028021) (lf 93465468026892) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 909820593553129611) (lf 864780749122306076) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 102816485367955) (lf 864776894657396764) (lf 102816485367955) (lf 102816485367955)) (node (lf 104575551798932480008470554) (lf 882786897200971796) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2072701) (lf 129752305074196) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 927843788759089210) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023607) (lf 112162400288808) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315726437) (lf 118754235899992) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 909817291662245924) (lf 3408153) (lf 3408153))) (node (node (lf 778267) (lf 1134986279256260624) (lf 778267) (lf 778267)) (node (lf 1459221259480481796) (lf 864790090139303988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132507057823949) (lf 7453313342881852227592) (lf 132507057823949) (lf 132507057823949)) (node (lf 3260741) (lf 120958225186866) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 3416479) (lf 9002984000946279481426) (lf 11074183301)) (node (lf 102816082649227) (lf 1116991671687872536) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369477) (lf 1135043459230433400) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 14764703756) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745239183) (lf 1116999920441557020) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864341) (lf 8043591149838238384156) (lf 64325255864341) (lf 64325255864341)) (node (lf 1126020317460381850) (lf 972867685841567780) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139105000063196) (lf 8707836061681529323540) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 48929945329673) (lf 1080969474624847936) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115288719541) (lf 963875879145439272) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099008066820014244) (lf 1062924286097981448) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178789) (lf 6789203551122010554406) (lf 3178789) (lf 3178789))) (node (node (lf 2214830105) (lf 981863889644093456) (lf 2214830105) (lf 2214830105)) (node (lf 127008023109831) (lf 1080962874132299828) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175194347) (lf 7453376393276635529224) (lf 16175194347) (lf 16175194347)) (node (lf 3244369) (lf 7748515317645549535288) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 837759150552727568) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 1080969471201902616) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135043605) (lf 9298140915524447191126) (lf 64327135043605) (lf 64327135043605)) (node (lf 66527500640313) (lf 1098993765584617484) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1204243) (lf 136352529055784) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 1080976071224852508) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053652125) (lf 13154115652) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 7305676355290286866468) (lf 1958079) (lf 1958079))) (node (node (lf 12550643867) (lf 113262784577614) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 1117005965339246632) (lf 138001260044443) (lf 138001260044443)) (node (lf 66528037642281) (lf 6789140484234552836104) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 129753513033766) (lf 3440943) (lf 3440943))) (node (node (lf 417827) (lf 112159850397712) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1080976072969682998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 1098953083654569992) (lf 16175194349) (lf 16175194349)) (node (lf 3277145) (lf 118760409858116) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 15838576744) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 112160655245336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 8043708263219759530048) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 765703198936973324) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1812045835) (lf 117658683621400) (lf 1812045835) (lf 1812045835)) (node (lf 16107700368) (lf 1117010363385823256) (lf 16107700368) (lf 16107700368)) (node (lf 66526426882073) (lf 1564684) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 101165002326036) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801155093) (lf 878307492667850806) (lf 46732801155093) (lf 46732801155093)) (node (lf 135801968320663) (lf 1135002771930857512) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 108858631249990) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 11006705700) (lf 3293449) (lf 3293449))) (node (node (lf 87971467575444) (lf 1135039060579942512) (lf 87971467575444) (lf 87971467575444)) (node (lf 106115624272032) (lf 112161863663662) (lf 106115624272032) (lf 106115624272032)) (node (lf 16846250187) (lf 7969759126551875895304) (lf 16846250187) (lf 16846250187)) (node (lf 3506491) (lf 118758665027626) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 990899677141106756) (lf 1409359877)) (node (lf 57727112241161) (lf 138546786926616) (lf 57727112241161) (lf 57727112241161)) (node (lf 22549495824) (lf 117661435084884) (lf 22549495824) (lf 22549495824)) (node (lf 9298276040563618513076) (lf 882806686598234124) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1946263557) (lf 112160655564828) (lf 1946263557) (lf 1946263557)) (node (lf 8929061901273753084066) (lf 963856087935942684) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139091) (lf 972858889748545556) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 7748515297854340235284) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677910023) (lf 981891933633462330) (lf 1677910023) (lf 1677910023)) (node (lf 35737953542185) (lf 1080963973643681832) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852630117) (lf 129749620686943) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 8707809048879858073636) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 918820095554453520) (lf 1319067) (lf 1319067)) (node (lf 13758931077) (lf 963882482523619380) (lf 13758931077) (lf 13758931077)) (node (lf 1135039063399416036) (lf 8707691939896383438856) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211591) (lf 7453376416366379712562) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006706695) (lf 3539325) (lf 1098993765584797778) (lf 1006706695)) (node (lf 1053944579064422562) (lf 100061195714584) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327672045651) (lf 8043744299713359953998) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 891820483057057804) (lf 16577781975) (lf 16577781975))) (node (node (lf 11745222791) (lf 98966985670696) (lf 11745222791) (lf 11745222791)) (node (lf 11363716797751741415444) (lf 918834390011133980) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 68725718605853) (lf 1062939679261450276) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 6272640672762163413028) (lf 1056863) (lf 1056863))) (node (node (lf 84628054144109948558278664) (lf 113263389204558) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565532897460) (lf 1135012667535654952) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047274567) (lf 6789068426640514777096) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 7231952430489609371686) (lf 3326245) (lf 3326245))) (node (node (lf 4362346521) (lf 783705505637187600) (lf 4362346521) (lf 4362346521)) (node (lf 14564253833) (lf 9150548929844295155764) (lf 14564253833) (lf 14564253833)) (node (lf 16040943823) (lf 9002902895471056437256) (lf 16040943823) (lf 16040943823)) (node (lf 3162451) (lf 9002893914660080746552) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7305658333200028598407) (lf 112163273441296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 13690896408) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 9127321608) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643491687329514818043960) (lf 6789140490831622602772) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 7896134290838605381660) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778319) (lf 14496292952) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 97867541135396) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627467) (lf 1135020368882270286) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998013082) (lf 131948912214056) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 13282196226605860044840) (lf 7748371176069194350600) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326259) (lf 8707745999584586399782) (lf 3326259) (lf 3326259))) (node (node (lf 1466531) (lf 1117004867438575632) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 8043744286519220420662) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679251) (lf 882786895388639244) (lf 7852679251) (lf 7852679251)) (node (lf 3440987) (lf 134153572876356) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138823) (lf 3211631) (lf 8117459212916736180292) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 1134992876326060056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 131405532717255) (lf 1116998268757901376) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727329169461) (lf 891803990382395404) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033287691) (lf 138549404860440) (lf 5033287691) (lf 5033287691)) (node (lf 32439284424723) (lf 1135026961187029016) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777879) (lf 111057050353676) (lf 1777879) (lf 1777879)) (node (lf 16980599003) (lf 9002839851673342902292) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840614172431630340) (lf 981884785264377910) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651826838) (lf 112162266054696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 990902975072010314) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 7453367401470543560740) (lf 3440913) (lf 3440913))) (node (node (lf 120957017759892) (lf 810727101253746704) (lf 120957017759892) (lf 120957017759892)) (node (lf 680003) (lf 963865983540953134) (lf 680003) (lf 680003)) (node (lf 7584194667) (lf 6789203534629336137736) (lf 7584194667) (lf 7584194667)) (node (lf 3440961) (lf 134151828045866) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 9003074065242245660740) (lf 2483134469)) (node (lf 57728185999369) (lf 1116988373152940056) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 138552156323924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748852) (lf 101162049536012) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 89620667334684) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 1134992876326158364) (lf 1482805) (lf 1482805)) (node (lf 138003542139035) (lf 765702102982148132) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020088513050675347548) (lf 7748524305053594992660) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159251) (lf 112163273834560) (lf 12282159251) (lf 12282159251)) (node (lf 66524279119913) (lf 112162668757032) (lf 66524279119913) (lf 66524279119913)) (node (lf 7852564517) (lf 765686706262343688) (lf 7852564517) (lf 7852564517)) (node (lf 3440925) (lf 9003001990056021557284) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 9297861653864642740240) (lf 1269911) (lf 1269911)) (node (lf 12027664488512300269574) (lf 1135019268364009524) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399366860) (lf 115457848393736) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3342663) (lf 115461069619256) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 2885984269) (lf 112162668757016) (lf 2885984269) (lf 2885984269)) (node (lf 64327135158293) (lf 9298140911126400680014) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1098986069003108364) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 13691543592) (lf 1187857) (lf 1187857)) (node (lf 99517816152213) (lf 918839887569354780) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853197) (lf 12819185706) (lf 14832853197) (lf 14832853197)) (node (lf 974959) (lf 7305658340891777351716) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107194376) (lf 117661435715670) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 119860458373160) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 7453151213295266594824) (lf 16040911015) (lf 16040911015)) (node (lf 3375401) (lf 828753597881057318) (lf 3375401) (lf 3375401))) (node (node (lf 1319069) (lf 7896017190651223769104) (lf 1319069) (lf 1319069)) (node (lf 13289160840) (lf 9150666023434607001652) (lf 13289160840) (lf 13289160840)) (node (lf 16040714415) (lf 8707773004689676255240) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 909828286778523704) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13745036271621) (lf 1135014318145765392) (lf 13745036271621) (lf 13745036271621)) (node (lf 16040452263) (lf 136353133035544) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 909801897895477256) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 8707601874500905631764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 112163273687086) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 1116978477548601372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14765719712) (lf 15838576735) (lf 14765719712) (lf 14765719712)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 131948912214051) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 1117010363385823272) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 8707601867903835865096) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 972868785957175334) (lf 3424567) (lf 3424567))) (node (node (lf 6778331173) (lf 1080943082922999824) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 9150449853951027707962) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577896691) (lf 747687700647411724) (lf 16577896691) (lf 16577896691)) (node (lf 3277149) (lf 118760812511306) (lf 3277149) (lf 3277149)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 129756465823826) (lf 155653)) (node (lf 1026919682161262724) (lf 9298140877041540218896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886871749) (lf 112163071623232) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 882795691481792524) (lf 16577880243) (lf 16577880243))) (node (node (lf 9740061028098951421958) (lf 107214866432024) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 16174817455) (lf 1117005965339246616) (lf 16174817455) (lf 16174817455)) (node (lf 972895731106496662) (lf 1062924286098661384) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1121531563521802424) (lf 7748380189865518874644) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 9298239962830412316700) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 972885278027612228) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 9002839860469435924516) (lf 3285391) (lf 3285391))) (node (node (lf 85837127537679366701088780) (lf 981902379597906006) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 1117024657037197352) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 8117315064743311228936) (lf 7181262891) (lf 7181262891)) (node (lf 3277113) (lf 7231952432688632627242) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8707773037675025088580) (lf 1335435)) (node (lf 1035927981061849222) (lf 13690535960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130855776862350) (lf 9150666030031676768320) (lf 130855776862350) (lf 130855776862350)) (node (lf 136905641320629) (lf 11408850956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11476885643) (lf 819744752848519196) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 810733698323644444) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398278219) (lf 129749620613132) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 118757188632596) (lf 16846250171) (lf 16846250171))) (node (node (lf 810733704834072708) (lf 878307492936286266) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279136309) (lf 1080962874132037672) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990819) (lf 1062964968028889170) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 9002893903664964468772) (lf 3293461) (lf 3293461))) (node (node (lf 221207) (lf 981863889643962384) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 918834391621746740) (lf 1613893) (lf 1613893)) (node (lf 132507057873101) (lf 101164197019656) (lf 132507057873101) (lf 132507057873101)) (node (lf 3178821) (lf 101167015591986) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9002983996548232970314) (lf 10000343173)) (node (lf 3959808043) (lf 963869282075574296) (lf 3959808043) (lf 3959808043)) (node (lf 1089988771729391762) (lf 1080983771027472474) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 13556596748) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301985295) (lf 981891931620196380) (lf 5301985295) (lf 5301985295)) (node (lf 64324987412501) (lf 7600869292068403839004) (lf 64324987412501) (lf 64324987412501)) (node (lf 990912328639266970) (lf 891802892548751396) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139104664527069) (lf 8117513229723985657876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13745439023113) (lf 963877535526600768) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524279021593) (lf 112163071459368) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547845) (lf 891787497707765768) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 93469628776486) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 112159850037264) (lf 1564815) (lf 1564815)) (node (lf 13893165191) (lf 9298086853637220974644) (lf 13893165191) (lf 13893165191)) (node (lf 7584210991) (lf 7748515291257270468616) (lf 7584210991) (lf 7584210991)) (node (lf 3342667) (lf 134152767569976) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11208302727) (lf 878287698908119056) (lf 11208302727) (lf 11208302727)) (node (lf 164933992267788) (lf 927847081589604376) (lf 164933992267788) (lf 164933992267788)) (node (lf 64327672045637) (lf 1117024657037197396) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 1098989367538040844) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9731956873) (lf 119859854393384) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025301) (lf 112160655704092) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353229) (lf 909832140437930040) (lf 16980353229) (lf 16980353229)) (node (lf 2056383) (lf 6789167521225479897124) (lf 2056383) (lf 2056383))) (node (node (lf 85232590957988797898440714) (lf 136353133387896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 102816351084699) (lf 963883575726948392) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642343) (lf 6125057697579801018376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522861) (lf 115459861659686) (lf 3522861) (lf 3522861))) (node (node (lf 303139) (lf 819734302656217104) (lf 303139) (lf 303139)) (node (lf 12175256455500754599946) (lf 927853685638807606) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 972852293282758664) (lf 7584194665) (lf 7584194665)) (node (lf 3178841) (lf 1062950674377801784) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 155655) (lf 3211625) (lf 134154915053656) (lf 155655)) (node (lf 30239321546759) (lf 85764591550488) (lf 30239321546759) (lf 30239321546759)) (node (lf 120960038027460) (lf 1117004870659801152) (lf 120960038027460) (lf 120960038027460)) (node (lf 9224480056519836713138) (lf 90166933094412) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79174032212100) (lf 113262784528408) (lf 79174032212100) (lf 79174032212100)) (node (lf 16107700398) (lf 136347495596056) (lf 16107700398) (lf 16107700398)) (node (lf 1777753) (lf 93464864047116) (lf 1777753) (lf 1777753)) (node (lf 8389615731) (lf 7231889370199221420052) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496403) (lf 98961684070435) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 927837185984806952) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 909835982755938374) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 115459727441956) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 1117012567442522202) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11806492703664705568800) (lf 810743596075876398) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 6567806576947399835656) (lf 15906726059) (lf 15906726059)) (node (lf 3391803) (lf 9002839863767970807850) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 945863680867319876) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 119852807553048) (lf 57727112241189) (lf 57727112241189)) (node (lf 22549217296) (lf 1080977173957705806) (lf 22549217296) (lf 22549217296)) (node (lf 136905641205941) (lf 828760191729549324) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 15944059559947) (lf 878307490923020316) (lf 15944059559947) (lf 15944059559947)) (node (lf 133603213615283) (lf 112160655343644) (lf 133603213615283) (lf 133603213615283)) (node (lf 104576584825608357357961242) (lf 891794096455729172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 134150351650836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 810733704834072708) (lf 927848738104918074) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 31339772715033) (lf 927841584031383592) (lf 31339772715033) (lf 31339772715033)) (node (lf 7852597349) (lf 1062968266563772504) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 8707773020082839044132) (lf 3424537) (lf 3424537))) (node (node (lf 188431) (lf 702640709391581200) (lf 188431) (lf 188431)) (node (lf 11953940565910645915652) (lf 9150449850652492824628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091597) (lf 7748461248061741924360) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293509) (lf 11946229810) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 990907373722501202) (lf 13221666949)) (node (lf 129205167055019) (lf 1135006070465789976) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327403610195) (lf 963883575726997582) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130743) (lf 851980) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892722831) (lf 1134996726765027356) (lf 13892722831) (lf 13892722831)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810525) (lf 990882084351082532) (lf 1810525) (lf 1810525)) (node (lf 139104597410012) (lf 9002983966861419020308) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 48932092846101) (lf 1080971125838446656) (lf 48932092846101) (lf 48932092846101)) (node (lf 136901614297269) (lf 981890277923356712) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892455) (lf 1098953083653816328) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 97867675353126) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 1080943082922639376) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1116991671688134708) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 8117459179931387346952) (lf 16175194343) (lf 16175194343)) (node (lf 3260753) (lf 7969876246530466807864) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 1116998268757737496) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974726248130400632852) (lf 74773166129160) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445950943320) (lf 118754235842572) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1812111379) (lf 138549404860456) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319124) (lf 1117004868243882012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135028616763637916) (lf 13288333382) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 137455464202430) (lf 765702103586127908) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 14698127515) (lf 963883583041880142) (lf 14698127515) (lf 14698127515)) (node (lf 855786745484361882) (lf 1135020364117164072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13282196226605860044900) (lf 90169080578056) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 134151559610406) (lf 3457327) (lf 3457327))) (node (node (lf 1351843) (lf 963882480107700240) (lf 1351843) (lf 1351843)) (node (lf 120410416455883) (lf 1117004869988712502) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175186156) (lf 738671705165299724) (lf 16175186156) (lf 16175186156)) (node (lf 3342681) (lf 120959433146436) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204357) (lf 3342697) (lf 16375513192) (lf 1204357)) (node (lf 88859811120685952419553314) (lf 85767544340504) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5302214727) (lf 9150512907644345892928) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 828753594659684364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 2885787659) (lf 117660831105048) (lf 2885787659) (lf 2885787659)) (node (lf 1466419) (lf 1135024762163740696) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 778252) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255135803) (lf 7231952420594004721684) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 112163273752630) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 819754091852234792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 1062958370959122502) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 1135043456478969976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 565315) (lf 1080976072432812078) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 8117333079141820743688) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 120957688315946) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3375481) (lf 9003002007648207601732) (lf 2483101701)) (node (lf 31338833158153) (lf 864786790262095896) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 119860458373204) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 891813885987192844) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9887580933094851559428) (lf 112163273539612) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 981870486713860124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733439131) (lf 990873288258060308) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227619436) (lf 7969876226739257507860) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3691192343) (lf 1135009371618508858) (lf 3691192343) (lf 3691192343)) (node (lf 35737953542169) (lf 1116992771199516712) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693637) (lf 666607512983797768) (lf 7315693637) (lf 7315693637)) (node (lf 3244315) (lf 9002956954059747770404) (lf 3244315) (lf 3244315))) (node (node (lf 1319063) (lf 702640712344371216) (lf 1319063) (lf 1319063)) (node (lf 1026932878448541828) (lf 981896881033134132) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994218402152652) (lf 9002839845076273135624) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3227975) (lf 107764488110136) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1062968266563846232) (lf 1543577607)) (node (lf 1053937981793255562) (lf 1116992771199516696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995624981) (lf 9150548944137946316878) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 945863679390810124) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892706439) (lf 102265520603176) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740197) (lf 819740899725983772) (lf 101716973740197) (lf 101716973740197)) (node (lf 68725718556701) (lf 12819152934) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 6789149506826970382372) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 113263389466702) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 136351858475188) (lf 113263388508200) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047274535) (lf 81372987424776) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7305739406784581795878) (lf 3162407) (lf 3162407))) (node (node (lf 4362346513) (lf 7084360451406527102992) (lf 4362346513) (lf 4362346513)) (node (lf 14564237449) (lf 9298122882434240004148) (lf 14564237449) (lf 14564237449)) (node (lf 16040943791) (lf 7748542312855034740744) (lf 16040943791) (lf 16040943791)) (node (lf 3227987) (lf 891813888269008952) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 79170474631184) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 117661435084824) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 9127583752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445145505848) (lf 90169885884436) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8043708243428550230044) (lf 1499191) (lf 1499191)) (node (lf 14832836769) (lf 852031) (lf 14832836769) (lf 14832836769)) (node (lf 8658034801) (lf 8707664933691781955620) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 117660831105108) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 136347495596072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860028456) (lf 7969732104954111623176) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375413) (lf 9002893904764476096550) (lf 3375413) (lf 3375413))) (node (node (lf 1351717) (lf 1135019265948090384) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 8855401025763917086774) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679219) (lf 945837291111350284) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 118760544075846) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 8707755023276515573828) (lf 1204359)) (node (lf 127005875364007) (lf 98959536488472) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 8043744292016778559552) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 909818389160312844) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 2885902347) (lf 138551552344088) (lf 2885902347) (lf 2885902347)) (node (lf 63225878470707) (lf 1117024657037197336) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711885015) (lf 115455096930316) (lf 16711885015) (lf 16711885015)) (node (lf 16980598971) (lf 107762072190996) (lf 16980598971) (lf 16980598971))) (node (node (lf 83418980840616371454885892) (lf 981891933365026870) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 927840484519739432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1062960569982378058) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 7748515306650433257508) (lf 3457297) (lf 3457297))) (node (node (lf 270363) (lf 864770297587499024) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 981880382318870574) (lf 1614019) (lf 1614019)) (node (lf 8389501035) (lf 97865662087176) (lf 8389501035) (lf 8389501035)) (node (lf 3473729) (lf 8707746001783609655338) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630618117) (lf 3473785) (lf 9002956972751445442630) (lf 4630618117)) (node (lf 10920724715757726105608) (lf 864790088797028376) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 102158438020455122562727954) (lf 981902380201885782) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 1062950674377408524) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 107212853379100) (lf 5301739535) (lf 5301739535)) (node (lf 31339638579237) (lf 918829991964557340) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410684874907) (lf 860288694903832612) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498824900700) (lf 9002902902068126203924) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 14429642899) (lf 927847087293972544) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 927843783054671912) (lf 66524279119897) (lf 66524279119897)) (node (lf 6778560549) (lf 801715503818178568) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 1062939679261524004) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 810727101253877776) (lf 1269903) (lf 1269903)) (node (lf 12027736546106338197510) (lf 927840484922605620) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 118759604551736) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 4764917767) (lf 4764917767)) (node (lf 7315218469) (lf 102260219002904) (lf 7315218469) (lf 7315218469)) (node (lf 64327672078421) (lf 981902372551442516) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393817) (lf 108858631045132) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1140973581) (lf 13691805736) (lf 1140973581) (lf 1140973581)) (node (lf 134702322573477) (lf 864776895999770652) (lf 134702322573477) (lf 134702322573477)) (node (lf 16980353243) (lf 882798991828877354) (lf 16980353243) (lf 16980353243)) (node (lf 974943) (lf 7453232293481722200100) (lf 974943) (lf 974943))) (node (node (lf 1269787) (lf 117661435977814) (lf 1269787) (lf 1269787)) (node (lf 67623924883483) (lf 131955086458920) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577781959) (lf 7748299118475156291592) (lf 16577781959) (lf 16577781959)) (node (lf 3424553) (lf 8707691956389057855526) (lf 3424553) (lf 3424553))) (node (node (lf 12953329809) (lf 8043591143241168617488) (lf 12953329809) (lf 12953329809)) (node (lf 14497136776) (lf 9298239976024551850036) (lf 14497136776) (lf 14497136776)) (node (lf 8855513644349823500462) (lf 9002920909869565952008) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 8707773031077955321912) (lf 3408215) (lf 3408215)))) (node (node (node (lf 22541666230281) (lf 89620666875928) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971431) (lf 138552156323864) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 972852292678778888) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 9002749779680795328532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 95668451049518) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 1134992876326518812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1802400) (lf 16375513183) (lf 1802400) (lf 1802400)) (node (lf 3187075) (lf 7453313358275015016484) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 131954482479188) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 1135024762163740712) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 9002749773083725561864) (lf 7315742763) (lf 7315742763)) (node (lf 3473719) (lf 1062940778773151782) (lf 3473719) (lf 3473719))) (node (node (lf 88255274414891845003001860) (lf 1116971880478834704) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634004080183119200394) (lf 9298023806540972556346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846332147) (lf 765702099425329164) (lf 16846332147) (lf 16846332147)) (node (lf 3293533) (lf 13556842570) (lf 3293533) (lf 3293533)))))) (node (node (node (node (node (lf 286725) (lf 3309923) (lf 134154512400466) (lf 286725)) (node (lf 1026919682161262724) (lf 9150666003643397701648) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629963) (lf 963882483328925760) (lf 130306960629963) (lf 130306960629963)) (node (lf 16846315731) (lf 891802890870751244) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740061028098951421956) (lf 107215269134360) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174669969) (lf 117653516222488) (lf 16174669969) (lf 16174669969)) (node (lf 1108004270019068054) (lf 81370235961356) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905708208312) (lf 8707610881700160389140) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 9298275991627431346204) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 990899676537126980) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 107763145932836) (lf 3293443) (lf 3293443))) (node (node (lf 10478164982626875818004) (lf 1117010368419266646) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1581121) (lf 1135039055815114792) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 747672311913824264) (lf 16040960235) (lf 16040960235)) (node (lf 3309881) (lf 7305739408983605051434) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1597579) (lf 3539313) (lf 9002920942854914785348) (lf 1597579)) (node (lf 8486322024707295297670) (lf 113254932480024) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071970524325265550) (lf 9298276011418640646208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664576181) (lf 882798990016725004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624369291) (lf 878301993364799516) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 819740897712603164) (lf 100617462112403) (lf 100617462112403)) (node (lf 67626072694859) (lf 738671709124853780) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 120956211920916) (lf 16846119099) (lf 16846119099))) (node (node (lf 85771907383428) (lf 112162669617210) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 1135006070465789992) (lf 35737953558569) (lf 35737953558569)) (node (lf 8929278100447367282850) (lf 1098993765584617535) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 891802893152731172) (lf 3326229) (lf 3326229))) (node (node (lf 221199) (lf 1080943082922508304) (lf 221199) (lf 221199)) (node (lf 1459221260487139394) (lf 918839889179967540) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104127639757) (lf 7231952413996934955016) (lf 139104127639757) (lf 139104127639757)) (node (lf 3195205) (lf 7453313365971596410930) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 3375485) (lf 9003002010946742485066) (lf 11074084997)) (node (lf 3959775243) (lf 981883680853491736) (lf 3959775243) (lf 3959775243)) (node (lf 1089990970752647314) (lf 1117012568046501978) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 14093533196) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956875) (lf 1080953531236483100) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 810733700471226396) (lf 31339638464533) (lf 31339638464533)) (node (lf 1126020867820241050) (lf 909817291058266148) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105000128748) (lf 9002956945263654748180) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 18143619751945) (lf 981890282822516800) (lf 18143619751945) (lf 18143619751945)) (node (lf 94300641405253634983526424) (lf 927847081589604392) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16443547813) (lf 909801896485683208) (lf 16443547813) (lf 16443547813)) (node (lf 3490079) (lf 765703203097755686) (lf 3490079) (lf 3490079))) (node (node (lf 855771900466610318) (lf 79170474672144) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15503909063) (lf 963869282075836468) (lf 15503909063) (lf 15503909063)) (node (lf 7449731119) (lf 8117450172732132589576) (lf 7449731119) (lf 7449731119)) (node (lf 3178833) (lf 7305793459875714990136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 89619861667856) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 105558753935384) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 1135039055815114836) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 990907372917112844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715081) (lf 131952334995496) (lf 10805715081) (lf 10805715081)) (node (lf 134702322458773) (lf 963882480913006620) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832738461) (lf 105015709335608) (lf 14832738461) (lf 14832738461)) (node (lf 2023663) (lf 93469494558756) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 136353133650040) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 981897974504865832) (lf 138001260109995) (lf 138001260109995)) (node (lf 66527500754985) (lf 6272631650169745866760) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359023) (lf 118758396592166) (lf 3359023) (lf 3359023))) (node (node (lf 319523) (lf 918839886764048400) (lf 319523) (lf 319523)) (node (lf 12175328513094792527882) (lf 112162400534582) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8657969261) (lf 990866691792273416) (lf 8657969261) (lf 8657969261)) (node (lf 3211609) (lf 1098979471933636664) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 14764802140) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 810733698323546136) (lf 56628540153895) (lf 56628540153895)) (node (lf 129756131049668) (lf 1135019269169315904) (lf 129756131049668) (lf 129756131049668)) (node (lf 2007157) (lf 1062939679260966924) (lf 2007157) (lf 2007157))) (node (node (lf 1138699) (lf 10939432984) (lf 1138699) (lf 1138699)) (node (lf 16107552912) (lf 138546787287064) (lf 16107552912) (lf 16107552912)) (node (lf 66526426882133) (lf 105015708942348) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389615723) (lf 6789203541226405904404) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004497941) (lf 98961684193332) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418983) (lf 95663149137960) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 972886377539240006) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 118758262374436) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 1135026963804553306) (lf 121506572230805) (lf 121506572230805)) (node (lf 1441222253865320480) (lf 819750795330633774) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943819) (lf 93467615510536) (lf 16040943819) (lf 16040943819)) (node (lf 3440955) (lf 107763548586026) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3309941) (lf 9002956971651933814852) (lf 1089541)) (node (lf 31338833174537) (lf 131948911853592) (lf 31338833174537) (lf 31338833174537)) (node (lf 184725470298128) (lf 1117005970976735310) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104664461493) (lf 11945787404) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1946263563) (lf 112160655302684) (lf 1946263563) (lf 1946263563)) (node (lf 133603213631667) (lf 927827290380107804) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 909808494965243924) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 7305793440084505690132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703364) (lf 107214866645050) (lf 98966516703364) (lf 98966516703364)) (node (lf 66524279136297) (lf 100061195714600) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258181) (lf 120953259155548) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 8117513238520078680100) (lf 3473689) (lf 3473689))) (node (node (lf 778263) (lf 6641530507245635469328) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 927853685504589876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104127590605) (lf 8117396129536604045320) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342661) (lf 129754318340146) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3473789) (lf 9003002015344788996178) (lf 13221798021)) (node (lf 129204361715851) (lf 864791188308672536) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972369429) (lf 981897974504915022) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 15838576652) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 11745222795) (lf 11745222795)) (node (lf 11363716797751741530148) (lf 9150395794262824747036) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605909) (lf 105014367158308) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 9003001981259928535060) (lf 1056891) (lf 1056891))) (node (node (lf 48932092846089) (lf 1116999922857476160) (lf 48932092846089) (lf 48932092846089)) (node (lf 136902151184567) (lf 1080969471201902632) (lf 136902151184567) (lf 136902151184567)) (node (lf 7449944167) (lf 6051198663690790535176) (lf 7449944167) (lf 7449944167)) (node (lf 3260709) (lf 8707664934791293583398) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 1116971880478474256) (lf 4362346525) (lf 4362346525)) (node (lf 14564253893) (lf 1135006070466052148) (lf 14564253893) (lf 14564253893)) (node (lf 16175194319) (lf 891787499989942280) (lf 16175194319) (lf 16175194319)) (node (lf 3293521) (lf 882806689014251576) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13355901063) (lf 878307490117713936) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 1135012667535654936) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 666607518017028104) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1098999263142838284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422724115) (lf 810743601377476654) (lf 3422724115) (lf 3422724115)) (node (lf 9002839869819446395028) (lf 1135019266753396764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778331) (lf 13556768842) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 8707628904894762926116) (lf 8658067577) (lf 8658067577))) (node (node (lf 12550627475) (lf 981897981551394894) (lf 12550627475) (lf 12550627475)) (node (lf 1126004372998078634) (lf 117653516222504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13282160193960349040680) (lf 7305649318299359805448) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522863) (lf 7748515307749944885286) (lf 3522863) (lf 3522863))) (node (node (lf 1368227) (lf 981896878617214992) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 8043708257722201391158) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 828743699054886924) (lf 1990771) (lf 1990771)) (node (lf 3359067) (lf 13154189380) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 134156257230956) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1080949679992307736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 963875879145603136) (lf 7449731147) (lf 7449731147)) (node (lf 68727597867061) (lf 11140382732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033271307) (lf 119859854393368) (lf 5033271307) (lf 5033271307)) (node (lf 32439284441139) (lf 1080983764853276696) (lf 32439284441139) (lf 32439284441139)) (node (lf 1549304248486510676) (lf 107758515421196) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980599027) (lf 7748461254658811691028) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980732527781374738436) (lf 927848737836482614) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651925158) (lf 837768490630152232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 945866978798223434) (lf 1990887) (lf 1990887)) (node (lf 3326221) (lf 134151425392676) (lf 3326221) (lf 3326221))) (node (node (lf 120957017759898) (lf 702640708586242064) (lf 120957017759898) (lf 120957017759898)) (node (lf 581699) (lf 1117004869451841582) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 8707628889501600137224) (lf 15772246187) (lf 15772246187)) (node (lf 3375425) (lf 11409358890) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 1062957271447568452) (lf 4630585349)) (node (lf 57728185999397) (lf 112161863352344) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618231379) (lf 131955086458964) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004498612) (lf 909828284765110284) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 927831143905607708) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1080949679992406044) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139083) (lf 81370840555540) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619420) (lf 8117450179329202356244) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838675991) (lf 1135014320964337722) (lf 5838675991) (lf 5838675991)) (node (lf 66524816023605) (lf 1135007169977434152) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315693605) (lf 738665108095467528) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 972867686445547556) (lf 3375389) (lf 3375389))) (node (node (lf 1319055) (lf 8043483056850111528976) (lf 1319055) (lf 1319055)) (node (lf 1630279) (lf 1080976072835465268) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416012) (lf 107761266884616) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3260743) (lf 108863999754296) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 1098999263142936668) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1135007169977434136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158341) (lf 9298122896727891165262) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 107759119400972) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892968591) (lf 105564055535656) (lf 13892968591) (lf 13892968591)) (node (lf 101716973740181) (lf 7896026204447548293148) (lf 101716973740181) (lf 101716973740181)) (node (lf 1567320846287716436) (lf 882796792805621798) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1007727) (lf 91270471270436) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252196339615170568) (lf 13691543636) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 136352328261814) (lf 13690896424) (lf 136352328261814) (lf 136352328261814)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 7453313359374526644262) (lf 3309863) (lf 3309863))) (node (node (lf 10805813393) (lf 918833289694183440) (lf 10805813393) (lf 10805813393)) (node (lf 14497136836) (lf 9150566944242804670516) (lf 14497136836) (lf 14497136836)) (node (lf 16040911055) (lf 8117477194329896861704) (lf 16040911055) (lf 16040911055)) (node (lf 3277139) (lf 8707755016679445807160) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13745036271623) (lf 107212048072720) (lf 13745036271623) (lf 13745036271623)) (node (lf 16040452267) (lf 119860458373144) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 882780300131205128) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 7231862348601457147924) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10134659219) (lf 878307492130979886) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 963856087936303132) (lf 31339772796967) (lf 31339772796967)) (node (lf 1802456) (lf 852063) (lf 1802456) (lf 1802456)) (node (lf 8658034753) (lf 101166076067876) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698373275) (lf 119857706909780) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 138546787287080) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 8707755006783841157158) (lf 3424565) (lf 3424565))) (node (node (lf 3557105701) (lf 963849490866536464) (lf 3557105701) (lf 3557105701)) (node (lf 120410416439435) (lf 9298276005921082507318) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255332435) (lf 990873288056143884) (lf 8255332435) (lf 8255332435)) (node (lf 3539291) (lf 13288407110) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 9002902928456405270596) (lf 1335431)) (node (lf 819750800901554310) (lf 100059182333976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 130855776895174) (lf 9150548936441364922432) (lf 130855776895174) (lf 130855776895174)) (node (lf 112434528969722038816768052) (lf 91266444738572) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5033517067) (lf 89620666974236) (lf 5033517067) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 1135039055815114776) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16711885015) (lf 118753631862796) (lf 16711885015) (lf 16711885015)) (node (lf 16846315739) (lf 108861583835156) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840616371656237060) (lf 1135007172595253302) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515577) (lf 98961684070440) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 972892974609006674) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 8117450188125295378468) (lf 3490065) (lf 3490065))) (node (node (lf 270359) (lf 112159849906192) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 1080959575597416494) (lf 1630403) (lf 1630403)) (node (lf 8389533805) (lf 7453286321284087955464) (lf 8389533805) (lf 8389533805)) (node (lf 3506497) (lf 9002893906963499352106) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 1062958370959196230) (lf 2483200005)) (node (lf 10920940896786378440740) (lf 112162266054680) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 133605361377491) (lf 1080981572004216918) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1098979471933243404) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301723147) (lf 963859940924637212) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864371) (lf 783712102706954268) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003407855771) (lf 11006369828) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 7748542319452104507412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 927848738507571264) (lf 12282159239) (lf 12282159239)) (node (lf 35737953443865) (lf 981886979388424232) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443613413) (lf 828737101985054728) (lf 16443613413) (lf 16443613413)) (node (lf 3522845) (lf 1098968476817358884) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 819734300642836496) (lf 1564827) (lf 1564827)) (node (lf 12027736550504384708614) (lf 7896134304032744914996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211051) (lf 9127657480) (lf 7584211051) (lf 7584211051)) (node (lf 3195211) (lf 120958627840056) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 7315218445) (lf 1116994970222805016) (lf 7315218445) (lf 7315218445)) (node (lf 64327403610181) (lf 1080981565829988436) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440393785) (lf 1062958370958917644) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1140957193) (lf 113260637044776) (lf 1140957193) (lf 1140957193)) (node (lf 134702322573461) (lf 9150449837458353291292) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832853149) (lf 990885382885965866) (lf 14832853149) (lf 14832853149)) (node (lf 115457138689183988937637950) (lf 7969741127546529169444) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3959660571) (lf 119860459233370) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909034) (lf 136353133035560) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577781927) (lf 7969660047360073564168) (lf 16577781927) (lf 16577781927)) (node (lf 3457321) (lf 9002839861568947552294) (lf 3457321) (lf 3457321))) (node (node (lf 1319057) (lf 9150395787665754980368) (lf 1319057) (lf 1319057)) (node (lf 14497120392) (lf 9298276004821570879540) (lf 14497120392) (lf 14497120392)) (node (lf 1974385) (lf 8117513223126915891208) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 9002956965054864048184) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9739988966106397196292) (lf 107212852920344) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 113255335444504) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415255) (lf 990866690986729480) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641107641) (lf 6789149498030877360148) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013723795) (lf 107214061338670) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 8043744272225569259548) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1769632) (lf 891820484734795844) (lf 1769632) (lf 1769632)) (node (lf 3219847) (lf 8117396144929766834212) (lf 3219847) (lf 3219847))) (node (node (lf 18143888187405) (lf 136352529055828) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 1080983764853276712) (lf 1581247) (lf 1581247)) (node (lf 7449960523) (lf 6789149491433807593480) (lf 7449960523) (lf 7449960523)) (node (lf 3506487) (lf 6789203553321033809962) (lf 3506487) (lf 3506487))) (node (node (lf 98967120789636) (lf 1134986279256752144) (lf 98967120789636) (lf 98967120789636)) (node (lf 8634058123378647646346) (lf 112162668970042) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443662547) (lf 801730896981164044) (lf 16443662547) (lf 16443662547)) (node (lf 3318163) (lf 129755928952906) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p30868 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10021fdc3a107f50fe61d083f8862f0e0c18b431b87060c6a18ec383063911061d1844086eb0e041ba436f87020dba1b6c38106d908960f78224844307bc110422783de089a12bc1f104ad0ac60f982b0856b07cc15a444987461122221c3a30885087e0f7821e862b0e0c18a431987060c6215cc1f305710ace0f982b2856f07cc15b425983e209621e6c39f07990ff61d083fc87ff0e841ff44478746111a1c9c37f072541a62e79068a0530e7c814510783e2441a869c54721a508160f68204a12f0e0c84b472d90761cb20c1c1cd016218ec0d381828447158411147438e8606c28adc0410759456608e9157a1ea0eb23aec83b0eb945563bf87e190021f823bdc83b0ef5454e8a6861ea2a305ac0c9514f8c3e0eb48a6c7ad105d3a260778b349d0b3a14744514b84ea028412a51498ece1d6a8a3c725105d01a603480d3217920362a0880ca28b168c2d48526a05301c42b083cc9edf07cc34e86970571034e06980cf00590eb61ca83ac9d8723642f64eb59d6a1134231845f1d653ad6761845b08ae3ad2761cec308d640a2222c3a308893a168a28e8508d63dba8a2c45b08ae3a0a8a1c1ed008e44642858202a283073c89fc15f030d44f622d902aa27711ac22d902ca27305d406381c69653057c2788a4f086e1fbc3f8885710961cdc3ee8187033e11ca39fc7a30e7d293e0b18695086e12b250fc69d06dd0936126836e91b317342e58526907320ec41c432b91b2293c511832b143d293e1a18331165123661a2832f0682293a440d13911020d0c46c5139868a0d0444351379aaa35040c08dbca26b0194899c045011944c61398252a1e71524879512f8ee21e92896ceb92062113c817512b9d9e40d422c904e966b0e54020811b21ea0eb2222c60b0889295659a8a549ef3194c1e384889d133a247bc84591ee9401e756900708b23fca222c107088923ae475894f067e2262894ce471be2116472044ab82c210dc25551278742165c293437187020dc25f1c04700ca02321dac40307692cd65f1833f06522cd25f1cb51065a2f8a892c04f0769295652a8a31064e29b2891c0fd088d448600c80210119447e88b9118a23b0114093911b803a023288cc0650449445e2af855b0dd90a860f582a0a22b0e8c07e8444a2271a741b8511187461112887c5430405399640987138ffe1c4a730ce61082a3992886d01f082a409a1b9c38106e5442e1c0869d06e544260b58196a20f165c0548256a20b1bbc30b86b6a20714bc2b851018bb2175429343a9872a0ea287fc6e10d0d43f601e83af8a6a0eba3d6c7ff0f5908162a4804f040943ee2a386328e4b1ffc39250f9868a187a87bc3950302425485a90f58f5e1c9e3ca8726a1e7013c10150f183b6139c27e4dc79bbe37a422b8dc6a1df43bc23484551bc543be6ef845b1bd143b628a85170d5143ae286850f0d5141ae2b0906aa1d304540c350e78dca1b8c370821d063a070414050e5819a108a871c37f03c20e4a870c5c506fa02ec13750df8de60e32869c1ed05ce434a86ec3950a6a0eaa86dc7710e41436686086eca1af052c231811a8ee3210c3b850d583da0b84869c04b040943460f084fea19f033407450cd820e112217dc37b05f5432e01b83ab00fe1c4638887a6a19300dc1d550c7873e01ac06b83cc844707bc038827b04454316180906a8ecf215c3b341c583720714074473990961ce2861c6412175430634c86970a4d42fe2c785dca17b07bc111506b83de41aa83bc0d720ed42ee1bd820b0b8a09c40d682fca1731a540b18360a16f0e0435285cb0dd9066e1c086a70dd906660cc81b3033542d6162846b01de0472859c33f065a2f82858c53103f942be2ab805f077d42b6052851b0a32145412c816f005942ae04090a98e9a1c464228710a14f1a7437650a58fb6215c39450a38dfa1e92850c6b108d2188240cc8331031427e13380db0bbe0a3a84ec5130a1a095284dc553213317942b747058e0a20b431050978cae050418c47bd8f7a210c3d250958a72010423583aea127116c078811ca123195c0a08486a11f04743a78723903a1c8a846c1370c7e056433a908b8e62200441f508986f604d432082fd0cea1de442b8834825f1a6c2634129825e0054094475987421d62843d07f02491d662cb80a907f9001e00380050eb141fe07c80f7038d1d5683f87548e13154c3849078a0ef176c211506583e60b7c83240098012000c83b47598bea0a82386c70d0eb142163ab87b98ffe1ee2841c273051d420642187bc8f630e741da46fd8dfa1ec283fc843101541ce1ce9072a0fb008c09647098f7215c43848812a0f71ecc3df47898e1a1e223ebc7050fad41e600480010aa60ef2406c40907691bfe37f880c8f671bfc3d950778af60f9a0ffc1ed05c207fa83ac7c110661f52839c545076941c60f681fea0df03ec096420383da080a38ec8430ea9081e0f682068b77209438e45b78b7614342db506d827e04ec016506b80e20892834c3ed0845419e3c58857108d0e3e1bb838e8c7702c407146358c76143c31a506581f6180415a5063836a06ec0cb5061831e06440e3505d836e06f40cb505ba0b6417478b82bd1f61417e21b895ca0bb0afc1648ef2a0b73bdc7d282c31f8901b6034806d038d34d682d8d35006200d46f64d35a0b6353c01d8d34a0b700cc01c803f1a6d) (ReplayFast.packedGroup 6 0x13128fcc64505f547de30d81151d9d47b60b881c6a3d3467c0c451d38e7a1e4a8d0c15f0d2646840c451a58e5a1cd28c9d19f0d6d461e0de84c8a2ff1bfc28451618e2e1eba87bc5711d4f1bfc3d34bb9833241740cb80e9008a02248ed47f39772457c3f94bb99772139c3f94bdfa0fe04aa5edc38123a52f5e6f58d7d046e36d25e6c3c1083d2eb68068ea508d63faa567c04513bf428404647f393be459c3f989df22c22b3a525c72d0f360e323f9cbb9159e1fcc5d681cf23da2f7a4efd0f722fe2ee44ef8a4b17b62f0e2d691e894972b3c2148bc309fa06cc5258bcd025204448c38bd709a23a9a8c3c69b230d45fe87b84e5177143de5ef917f159e43dc4ef80b11c9545fe56787f3175a073c8ca8799103a1e7c39e87950de6464c5dc4bd39b823dac1158f148fe71fcc5678bd323722ee28b2c1cb0222056c0c2d16503092f4e8bf8bb88fe72b3c4ef81cd1772078487190d109fa139426d831f091a126c2668bdf17ae2f345258bd3022244b409b91a50fe547d6022812aa3e7143428e8636a3e3151c10051efa0e20804009909ca3db4654379879f0f321e5439e881d232547ae1e28424a3d31b2c8f3c6e30bd9479627284fca3c70e3c0c491e18e7a1e7a8dbd1b70759477e03a83daa3bb181432c51db82ce05a401651d9826a05628ebc16d032d475632786eca3a71a841b891d18c0a1bb28e7c5c704dd47362b891cb8dfe1d328e4c69b09ba1b2a8e3c6e7050147160af869306c5470e2c68252a3831bcc8dfc38f237b1ae48ddc81d0f3146e62729166a36f1d4c3d751b5871a46ce8a78158a36341b418d51af8d4e132a8d6c11102a946ae32291a9827211d28d3c73b234b1cb40aa51a38e721d0a8d0c6b9233f1cfc429519d82c61a541b1519b82c612ba8ccc0652179465e09b8158a32b1bcc1c75193899a136c5eb8bcd02c21a44256818708b61ada8c8c5430401463e0de80e8a31b0584269918b8d2212ba8c4c79510a1461e1f684c8a30b0fc4055518387da41da898c81f0ece1e2c898826ea30305dc35384c8a2ff2f7c0f090d1149613f4846849b0396136c5e6917f17a62f5c39b87ef225945fe26d8bd7179a05848bec111030d45ee0a987330fed45e60e791778df20e3a8b0c1df211a458452551758ba217b28b9c71f0f3d45c6274915ea2df011c103516d819a41a28b5c7a1104d45a637d87a4a2cf077c27e51658e721caa8b1c33f071145860e581df09fe13f4246849b09ba2f345e98bd7022204dc0b08437030e1cec39b87df0fde11cc36a84aca2bf076c27e514f8e621e7a898c1a706c544b60b08691223f10dc25650f789aa2f3286fc5c704e1435e3eb87aa8e07206c38150cb8d2212b2864c81d1011430e0ed84fea16b1eb43a250b1814202a421150a180c2018c0e3508d899a13f2383c7070e8942260d888069653173c2124a558a72453a527c5cf0bd923ae1e084889103011c838485f820e182c15b485d89a22ca242dc1ef223d21661ca90ca90af0cbc861485589264232034c1ef00d1212e75a912c895713bc25548498066435a422c3312111210e29990a08c77073431d483b89de293a126c385049920ce44088ea905b07bc89843b587420ed2195c32b14a920961bb90de875f0e541d74801872a43223ffc04121ed1fd60f290b08f47010485a426f86fa09ba1f5c39907d50ee61cb83b8877f0e5c1df42fd86f60bf210cc1e7043108560f38214842f079c10b421383ce084a10dc1e7043509c61be827084d70df413543e787320f9a17fc37b05fd0be61bd82f886bf0de41af426d86fa09b20fec1e503f90a8e0f582a2853f07ac14f438d86ee0e321c5c37707150e261bb838887570e541d543a7872a0e9a21dc39b08750eee1cb83ba877b0e5c1de4439873610e2257c4ef095d1d063d187408f431e8c3d0476f8f461dba3b2c7a30ec91cce3d18732836320040d8473d90021cf23cac8010fe91c7e400871e8e632004398400f8f2a003a3a9c7950ea51c5e3ca87168e2b1e5438a47738f2a1dca383c7ff0e0d1ff63ff87fc8f9f1ffc3e74823904a208a3b6c8250ed91d8e41287628ebf20943af477790761dda3efc83b0fbd207642588488fe3212c3f8478d90961e323b0c84b0ec1200e42b88028e17215c38547ef90ae1fba3edc8570fb51e2e42b878a8ef3215c3bc481b903a20b23fdc81d0ff51fae40e87ea8f0b20743c24165906605923fcc8330ff11f2e41987ca8f8320cc3e045c9908a17223f3c8450fcd1f2642287c88f0721143c1474990861d2237dc8430df51f4e42187d28dbf217c36f480990b21b7a403c85d0dbd201642d86de9007215436f45c990361722284c8050a111d2640185088e8f20242844745900e14220d8c74703611d063a481b08e6b1d140d8470b8e8206c20b2c73502c9003e385800e8e0f1c1c00747038e06003a380c701001d1bee37d800ea2bb01343d8436186f20d821b1c37906c512b627784ac88e713c4239447589e211d21f2c39907c90fa61cc83e887c70e641f1443d873610f28a5c1f1229520361ce880c943f0e0450f511983de4462892c39d2249449e0f89126a2270e0488951238746448a862c5612189433630590cca12b0e5484a50b986f242e2857c397215d07fe02581fe85030e14140420183da0802128c1f104a109560f8825484a707c412944018742)) (q (ReplayFast.packedGroup 6 0x4e4e02183aaa723005c00c88d8a71f14bc400538d8a720eb29c5c4b107fd2ee60eb8bb8a7130fc40688420a3fb195c8fe42fb8c820bea9c3c4df22bd4e1616382cb1af94e0e37386e30c1a23629c0c58f08014dfe03581c6a11f03bc847537d99aa08b41148ce6a6f7474415b5379819a071a9bbc1d302a922560f7839f0ac24302449c893112a149a9bac1cf03aa074c4cb47d58ff21f52560cac126ea2eac0878a66a6eb04540888a3c95832844560811315b9174e2e98526a6e7136c1f684fd036606dc26486e3084513ee0f084faa6e31804318536f83b20e4a9b6c415185944962a49124a6d717d4150536985b20ad2847c03f211e07f29b3c16725f71f6c41a527d894a4bec93e53258a8e4c9231bc54705c618da9b2c54726bd4d8e3dc8750a6c310242f6535f808e080a83cc0f1089e41e29aec45b0c3d4bfe3b881eb0e920a8c2bb92fe840f0b8c103535b847207f29acc041075a1e943b880ef054248c459a5263a4c607f29abc37104ad4d5616b9312a36f010c8db53538e2a1eea854c05721514d46405856ca69f1bf4857528b83d214ac945534d866a4d2e52581548e8f03d42fc8746a693012c10153478046004c09353458e7e1b7a9a1cea707554d060259070a67f1054991532ba6561e9a99ec55500ae08cc10b533b85921fca99cc58d04ad4cde025910ea593180416f92c8a66b10541f253338e520562998c0fb056d4cbe2c685b2a65b1c5c05a532b8dfe15b2994c66d264f20e4402532585c60802991c05f0aae0ef2990c7010f824b6a98fc05b0df54c761a28854a6371c143d552a38a164a8a98cc409262f15048ae52d3a5a61eba98ac0a90b2e1002061c601056d02fe05f80c30df54c4e07d812aa39f03148e747e78fce1e9a988d1bb0d6d204640d8810a61f03f422150cd87464332986c047221d4c2e16681fca613162c1fc53078d4e05dc1b951bf8de61a448df50db81de17d4162811b21b60a8a982cea70add4c0e297866b046215c2980c1012221463e0d9918ea5ff0d6c12b52fd80be085a93ec09724f9365e12d8d96a5f7141c21e52f98a3a095a97bd24d08014bd634092f38dce17b2978c4a109fd4bbe3328496a5db1a6c26152eb8b1a16e2974c58d0b694b9e139921287fb162c1fe52e58b2e0ffa971c261202d4b860098254a5bf37c475582611ce94b761398254a5b7025c2bd83e6a5b3154c02c83bca5af1a7436352d58aaa481a969c72702354b4631786c6a59f029c0548372a45b195c9165211879a019c1ef470785be4842107c1e7041a083c38352cda32a1c2c3cb51e3839e478a10ac29d04294b2e9418806a5931b14963c53f0c714b162c585b88c6f19fc31b52c38cfe18d2960c7a110811d1e15187730e8d4afe37b867110821e841c652bd8dee0e3295dc0fd024d4ae628692b78a3a18c295ac70d0f5d4ace287851d0b714ac622b861ea55f199c30f527d894a0fa283dc0811cca15ba3f1c7410fc648da83cc14d0235002620a800920f641e2407c7c1101d335666a925d038a49f2956c5530add4aae83d83e6a55317fc888527ba4f607f2953c5ff0a4d4a9623791108e8b1ee43a24083847600dc3d787a70e2a1bfc041833122054a8e28a85b8a5431dec39a529b85e64a6c175529f8a7e18c428e85b0a53b142c28a85b4a5370e041c180fb05714a6609b8167252f422c0aa52958a7e1b1431852939036187a744c46b1d1118ce28e8632a523004400e812aa36f46dc0fe528f87020e142cb80a904b14a363f08806a2ff45fc2b851cba39615ba945c57d0e914a261c1837f06554a1e2c283e6a50b00443d852738a5a0b1493947d78fae1eda8e6c531239a1fd2941c4f3018a06c2939c5f524e54a063d88011043d49fe2a087b0a4fb0e141bf828aa4f71d443d683aaa4f347840c35277829e020a93ac553077149ce33284630c3d49c62ff8630a4df0e041c1926d820e182c15c476f8b8a09b43b786dea4d7094c128850d0026080a934c381070a470a87cd0f90235451e08d91470c3d0efe2a98059077d499e23b9114a4cb03f4095526390361d3a930c5f50c3d45568aa8474a4bf17fc8914207808e151c103525d87060e1492dc065043d48de2499236a4b30de43498802a4af1de43cb51d18c12474292ac6930d71494e0eb8196a4a300d411a853b059242a604190a903f9493e38883a8a49b05dc35384c6a497031c064802ca49318ec923d173071949160af869306c1490e0f084fca483195418e523f83b613ea91ec1df09fd48ee322813905f948e612291c4a46f04dc31f8472a46b183c1785233a0da00b41538318a4630cc409a864105f948be2cf86bca45b050424541678c7e19c2082c167032504060828101038d48ae83f9229808a049a913c135026e2fa2912c1d30de60cd41c65223870205ac0e351eb81aa173c8f5522182d60dca90fc5db01ae10928c2c16901a246128fcc13923f14876122919ca3ff0aec8ff905aa4370134095521986c648541c7521786c648563c68798a1ef43dc1d552138b1a09528cdc695233548463008636a41f13a40ed9108a1c3075487086f90ece1e5c1c6520d82c21344874514b837a452c1b9520b827219140d8877f05f5482629f8632a40f015c10c5205821e072c0c352038d221ae28d3d1a7031948068e98186a3ff03ec15851fd828212228fdc3a30742) (ReplayFast.packedGroup 6 0x53e60af91e2a9ef402c72482611e1d53d61308f00a9e70cc4a3c54f18f221db48e754ef83a60d0ca5954ed9c9a098478954eb9c9e3e6412d8f148ce71bdc339838c90bb044442e54e98dd6539e0808442a9031b8ca404eb79d8a115c75b54878dc61b9ca4354e586864f2aa71c1d302a5538607d8126a9bf0bf4a61826ca7574eac2f44823904617a2a6ec6e70c561a0aa6dc62b0d0945ae37c85e922d645daa6cc2451f0552f600b802903e652f2a6bc179038d51c650f947122254e660da81c101d1455622f939885f719048aa82faa9ab514417943d9873e0e741ec542b8d26057ca1554d38d22058426984aca85750ac35c54d1a96a0ae2a67c1d3039e2862a66c2b905e1474e85c91d3241952c6375859104b252c405081c6a997185c3399224a99313942084673a58219caa63c05f04314f7609b93dd02cd45f626a917ca92f525c8e254c581f2049aa61c76d0ef953069608166a20b44149db49b183a6072c4d854bf9d263e941608ef6a97b049c17454bba96a00b2a5cc107088d52de0d984fca96b1bac9f0c0ff27c152ce37c838ca9630294a53546b873e51aaa57c54107b552b62ac83cc8c6f1b8c31b86c6a957180415a546b874251aca54c0cd08414db67dc936d1f6d4eee37b93ba97eb18fc3208bf4a94f164412c54a58a16529230cc619285e2a3aa52c50d0bb9528e29a8710a8d71464a3550fb8c0243eaa50c01100260362a4fc59104a9527605281c690bb18fc42e54998dde5262a36c5cb04a60954052946ca937185c30a8ac6a9130cc4a4453cd86864f32a4ac3432929520ea418728a93348e4a4bd06724a9525624a947aa9270e8c9268990a9231644129548f8fc21e7a9e6c11109a24f3299ec70d2679512e09b863f092a0cf4a25548d8c7e04dc94bd2970ce952263779488a9171254a25548983961254088861528f14eb60888b1ea35b072c8d642ad855a4eb2a43c6270c19484690883d6a90b10fc306548382c21c2aa40c4e90d9551fe28b851d0bb94f360e593cd071951f60da84fca8f704440e984d5104a4f363cd879f0e5a1cf49e65479826a1904a0c5477866a1fcaa3ac1b5090d04fe18c8317027e42f2a39c36f27374e6c1b8547182e60952a33d467063951be09a8641259551b62e586e306e20dcc0f982ad04aa009c46c546b8a3e17723a3c1eb0e8d51a6250923ca8cf06ec1ba546582225062a31c5870b6551860b582a506e1517e0f781f3062d4f369e68154a8bb1b8c363545b908e1adaa2cc4f1225a1a44a2bc7f11011480626a924502be48022ebc5870b69174e2eb85d2a8ab1bbc30a8670a8a7139c8b354518dd6513e83f8126a6970cd49a5544da1164dda9a5c1d32695512e08986192831512617186c6a697043c9a5544787460e7c241544583e60e8c3058526a8870aa418c415b8226056a33bc1130ad61bd424a815b8c32056a339c6770da219caa20c693287f185435b543d81b2071aa1dc6190c2e2ddaa1cc20b1d09441636a9104827b122409e8482a86f028412a5435a222132aa19cc4b0c322eeaa18c113156150be30a8617148550b634881610d6e50ae8cf8186a85304dc9e35423a8462e84a13c61b0fe5509630b8615163d508e30b8615171943268649202a8430d0c58c541f8c2a4f6aa0ec81d2405506e088818aa8334a5c338541783c2505624d84fea8270a9484b541182820c72a07c1e123c9502e09c8472959b503ca058acca81f043c0888bcaa81b044430a9298a817044c57c540982222172598c135026e2cc2a03c34f0d054d4e02c83bf26a60202a02c10f02a9500e21b8472a80342940ac53ff826a0cc49ee93aea7fb126c8fe413d827a111a9fdc2a522254fe60dd831ca7ef04d417d53f58c7e11d29f9c81d106d4fc609a8154a7df137426453ed8aa647329f5c0430759399602c8e6525594fa683f8142a7cf1bac373831d27cb0d940e353e38c820cc433a51a5a34a05529f0c103038d4f7e8a78150a7bb422c0ac53db82b2422c33853d982820c6a9ebc49d0d0d4f5601a803b1a9540969c99024a5fb155c97e53d3836a13fa9e8c1cf10494f3e3f88798a3d305848f49202a5a3043c0a8418d87aa152a0c5c18b033a06320cfc6e325a1056e33b883f0e62055e0ad819f02ad4f360d28186a7971bdc9e353c9868a29aa9e3c1d32369217e42f831ca78b28bc5c2849316f1209e61b859f18751d963b28826a78705dc1ba53c180e242f29dfc59f16c14ef602b87108eab155499e87550add4eee0e9838d258219d20b2c1650e014ee63878080a76f1bbc30b8670a76b190409a90888f730194031831c8eaf1d5c3dc90aea767124c8cb4e659cca02029d8c10f234f072c8d353af8c8219d2388c03701021c4440053ad82d60dc2993d3270ce94eae41c8820a753075c0c953a7808211ac2fa8a54a74b17d407782a2a7474c141d553a181de4daa9cfc803106a19c29cec01b04a94e6e05282548e8f0e6c3a350f78a5e43da924c1d524914a662499298a41713c490552af8a5a4aba9ccc52f236d42662959098a45f1bc491751f789aa47da42dd25d10b54d6e298935aa2b714bc8ad50a78702429a981c5552605426e295909aa5070df4941512d89a244b28b1c1d122c512ae26884aaa72714f49c952d584664b52352c1cf23290936352824ca1fb0e5487e539783ba13f29cac0cd1651))) (q (q (ReplayFast.packedGroup 6 0x2dd430d8b88a7ef07bc14051c7a38e0c729f7c4e7247d4f660ea838e8ce7075433952b78a7e4adc2d953c187420e7428f85110b66102a9adc5ff08813b467689038a433142c28a85b290bf490c149426f839a02c48f441a18b1216ca08fc14123fa4244713885e8233091437c85c5023209bc0d081a7243104663b487670f1a1e5c1b1819d22ed001608f800502311b2e1cf86ca84fb09f493d534f8a7a54824d8c1d1136143ee16e90faa17f1a6c9f74fa38ca2510a7c5c33127ed3cf601a935a855b1a841564edd8cae4f62713c56127811dbe1be876e9a77176c2e7828c96831b141794833867e0d04546419f833e48f2365c5590a4d067e7d18b410d965374044952f0dce0f54a8c819f065620cca2f831705525124a7f8e2711b20a32313cedd0c4e34ec606462786820d14531419f9f462d040458627033e080a40cc7a51f0e4d3c7a14627a37253543138fa316820f54a7f86cb2a5e206479e4de5aa8e379240cc5d128da177c3558de52a0214d47c587a9103216842be8e2304c23b927c5c3ab272600f47004f3d851a3e2c85f8f3ca9ab3e8ca2e50bfa17e37927d1c5eb0b0e54dc5a0930d01161b2ca9781df22e20a3406594d49c4f1b9c195883328be0c5c15491009a770cfc53d46cb9c4e1b2c2e88d3b1f4653a6aa394ea9c4f17ac365c6cb24793816702826104be3ba2702ce2704ba3812381c22d1ec91b2e5a083d501121c0c7d182bb2a321b2c69d95472a89521e2c783f88d972d0404481df23721c0ca8c86cb09ba126c2508fa307aa53fc15d80cb050653a41ab94871f16551479e90bf8bca42fc12f82611dd942fe85f825d1c553cf64b189612201365e79e8d971ce1551e7a38e0304ba38927a3c2611e8d551678a8ff11fd63d92a8ac5e529d93fae7b58f15045a404a7b3cfeb1ece3d9478747038e0648f2a43c2a9290d54464258eb508c2112c76354d19e2652d6726825b1f2d3d9e8048f67045a3c3aa35c6c522cd5146024880ca6f30564967d14f071149ee032951c8e071c0c0ee927b0d8a13f256acad504162afa93dcb410e060394141834b03ba1b8c36484e90dc61b245a0808b221e51ac1e980890b0e49ec21084070b6a143c967945105e14b3e37194bb259e534293dd4a52a293d9629e804324f5395622d8e548e072d049868b4107aa022c1e981df2372128424d917109fa137436280892a320d5c38186eb2a6a03342109451296a029c178830326f11c0e2c38b410d560aec06594e928a24c3413b94b50b6a023c29495112a7e550caa083951eca3c347738e751dae3c24a8780f103d2010402f87029ecb010c1d687ab1036543c801822d1ec93b4682984591da154465ab90072252551473b8e7d84b63e3a73cce792a2239f273cc45708d639e2a9fd5431d0a54fcaa2c45708d63a8aa9fd53f1ced550e80a8f6d045a3c5aaa0cf611e0e54fe1168feeaa173864702822d1cad2d065a085eb0b9e077c8dc941501d20324a5683db073a067ca8580170f6154c616a831caa5b077c8674ed382c2057c59f4e13854a287a6b3cbf51ace384c76950ab8a62016485554fb9a9208c469c54b9944a2d141948b2aa90308ec1178f7ca8931b8c16e86c69f1709dc1464b41968254c26f2cf031c7a096c7c54d6784c2359a6c1cde51b0608b46ba4fa38dc6512269dc6e31a753d1e12f8ee69c27097ca934d3b8b225244a5c947097eb2fd469d4d678456384a5fac25f04c2359a5a0d23d1e8e54b436582bb01b612340ef84a12902126c26e80e9219e031c065947f293e0a34a7d863706965434a758fa3170a2adc5a08b7316f22fd4517940916fd54f66d28f5104663f02a9dcb85169e0d0c5175535a94a175aa96d52d03ba0a0c2c390cf294a54d2943c09f250d54e623284511bc554de3179535a37216d2a99ce0d0456387aa98d52d2a5f07741c9552daa4a0a32a95c5410bad54a669c822d1a91549e70682331bf55496065952383be03a27a3c55b1e8e09ec0ee828c9b0f361c1ab4f3f8a723cfa76eca2516be0d0c5a24e979e5608cc76e4e959d2a3a6c22b8e96aa270bcca70d4e105d53b861798d8786020bc26b2cee11b0e35e46b282311ad5361ea8982370452361aa89d5131b613b86a91823b045e08d47705523aa463b541198f00aa4708e41158f5aaa4314d42978f3caa3f14c429b853d206d54762ad90bcaa37176c14655198ab609ec85e55178dfa4cfaa8ad1b90bad544e1168d7e9fbf15547e5c22d2399358e6b1846b08b23f7a6b1cfd308b63f2a6abd5131aae357422b8d62aa27544c23584591bc5544e6e4845b1b89544622c8f34aa0f08aca83550f8be61882a86d50d1b7e35b41168d80aa1b543478982331dad543611582391ed139de78e8e7708b63c92a6bc12705e152d6375945105e20bcca5a8357054a0c0ca6b550b8dc61b1c0cf862711b1542631586809e8f09ec146822106960e4a769cf47046608e47694f479dda08ac7a34d3b9a76097469b4fa39f46098412f85e51dd93e8e85f825d1f4634ea85fc5e51c193e8e85f8e1384ba384a6cbc25b1f4535ee6a58d971af5541e02b90aaa17f015c29b90ab806a42ac0fe441b883642faa5dc1f3297554162f99503808211ac52a54b985b21b1a305c60b297154067c2825d1df153fe317854a8d971b8c36554fd8ece473aa7dc6e301d2463c063949f06e5) (ReplayFast.packedGroup 6 0x30f48688cad180e13748e08c42996b13cc27783c1185230ac65684dd196730c430a92ef185d32b665a84631a5132a667e84f309e232a46199501185132a622e8469196532262c5852698e30f74637ccfd224a4c5c1ea83cf18de321c6368c99191232a4ace4c6f879e0f5489284f318de31c466280df24ea329e2168c758f961ed2637d125262e0eb41ea87b1005e0f3c6378cfd09e60b3463a927519a6567406f87510f9e10b263ac7bb0ea63cf463a4c6f89e231bc6538cad0472037c9a94cd3879e31e2664c0df08591fb65e683ad19fa13c48ae8cb9199234b43328463092e1f943f686fd0ea649d468a87b1224a0f440178cd3190a08e416687f4999344941ea8cd319ee329406f8c84979b33f429684ef09e233ac5e69595007a5664ac0958d075634b468e8d250f4a332437e8d3124ea12c468a8477187956566758bcd19493326296959909de133423283a72b36332421f8c34ab0300f4ac187bd0755559e3d483aa9947117c2358457194532562f586ec979b0eb467e84f309e23254ab3842d0856177c2da85d70aee14742c591712b0202c45718bcd15cd5606296959909e613bc64d83e30f7e42043d987a524ea4254aca83a6aacf14b4acc87c70f921bf43d3927526270eac933c801007a326463683d3193d328e28e858b1a2e343468c9267195d325667e852d2b320eb427984ef0b7216dc2bb851d0b16177c21587c70f921bf484087a724ea0f8c84a83a71a1a3464657845724ce345a40bc2db26251f4627984ef013e16141f546178b9e43921d6c3ad19fa325465145a184721794279842b0fa21f243e78753102e204c79e85750ade185c28185a0a6c713ccac2842b26a31f243df52ef8c961a0286bd2751a1d34ce00e812699ef13c41ea83cf190a345401a823926a5330e27892ee992b32542f2854119f532562a085490a5213cc21587c70f9e1bf44099275192a334c68a83d1079e321469682390cca15d264acc9504c2330a678c55324ea199437e935099a3036c2ef829299470eb42a48cd1194615041308d3299df037c1e98c76875b0eb46754cdf80260232654d36324e9152e93a8cfe875b33f4287852919ee152c65483ad0082337c2329599074e1e9466487d30871337e28785291a6232d43f395990f8e1f2469486fd0f4e49d41d38d1108ae499c69043ad9952143c294958d075a0eac664c7a50f4e1bf43e492750fce34c46928d1508ca34b423b8441081713cc278959b081632ee1f68c4c8fcf13ccac043ad89e2117c33287e7075932a62a1852909e613bc67887a50f4e1bf484087c924ea10ac67783e12b060f941f18003011e027c2838cbb193214a4ac69599193e3274287850d24ce11dc220918104ae337c6548465059a3d942b58a54997713cc294854319e21e9437e92752b32143427784f1199633146648cbb08ee095c12a918120ee314a678d393074e11946664cef99da14a4acc854319e233bc64f95971992010cac68c9c9993559c664843921ae0e9aacbc4350a5256642a1850f2b2e20043d787531912564cacec2cd1e79566e2788c3299e314a4acc84f309e200f4ac683ab0f4e1f2421680df19e633c4acb84771a3610342328c32ab2f11dc287850b09e21104888801d079a0fb41e98c3308ca32022a5ccf719fa143c29484f30a96565c01e95992b1a0eac3d287a70dfa42043e492752b0610ac2f2959d0a8633246628cc72b36332aacecd251a2a3474696959b896211dc22055978a9633dcacb8cfcab3313c422f8665074e1f9e3f38496ab2f143c29484f31912150c65285e508561f1c3e486fd0f4e49d484a83a708be565622b95928a9733dc67e81f50a96325429480432b1a0eac3d286fd210249d4ac18cef080e13cc27784f119e233b42588c2b078230f2ac1c4f309de560aac9cc9d190e32649338c9eab23019c1eb558f89e613bc2788c4f18ba0f0424d83d6ab1713bcac5558d88ae0eb486b843989de13c42f984388fab13bc27885f308a656343ea8438ab1b13bc358845309ad562e35884d6ab131f4c3f2558789e613c45aa83c116b1561627984ef0af60f8a93ac4f309e249d2ac1c09707c956062f2842aaaff4e4c3d4842caafb17e4150557b8cd615d2abcc57b07d1481e01880808107155402b87a501061c7490350b18b9e42c49095577a2de142c8cc557589ba490aab9c6230c52174aab8c3830c9a1bb298ec1d100fa4c72972c0a925c955be3258682aadb173c27e81b7084955ae3298488a84f1854a1355698c0e180c3764f1d88a63c72ab3c4651e5f115c797556598762ec430b8c38aac70a5c8e95561839607344cf5067a0ce0d8aaafc4330f531f2c3d4555d8bfa17ec37654c183aa1bdca60838caab70734aacc0b10311555e34884cf0d655556090812301a5554e1b881090d4e1a8422050df818a437a852c111092205548528472aaa3061caa7c7390f320e22aa6c6490c8e149aaa5c3b7243d55261a8936eaa8b451432386230d0554de31f84930ce9548609b863f0dee0e343cd872d0fbe20e49bb923708b619c29fac13709264fd2a80c49b07820f728a7d14f296504f634d86970dc2127c3408629027a0f1c86054eb863e438aa6ec6230d0153560149110810f192c2444085810e0004042546d894213daa24c58b0801510e2ae86eca87750eca21505388a2119482954438fe6)) (q (ReplayFast.packedGroup 6 0x126c24680fd19fa13bc278800118d2135c548861518d645c457f81110f6a0c7c1a190e31839000624d800119fa13c435183bb26e61f021ddc4f309e20eea3e0cc4118861854619440b89e613bc20546a389ba52dc85f469f8d3e1a8c29344318b9e108a000c49b0002490c218848d01fa33f427884a1180e566c6208a7506861ed42348d2e8f7f1a6c364443189e613c421883ed09361efc2508c548f7f000407e8d2f08620fb4278849b09e6490c608848d19fa313427884f308d22a043dbc3430f6b1b740d181af0da64a5a218c001093610c221cd569088110c627884ef2486307424680fd19fa12846348c5d09de13c436e81af0da61854635917115222bfc0888343289a19d2000ccfd09de13c424d800109b6139462e8c6b0c2a1284634400181fa0eb467e87b5096200021ddcc4d18aa185462b40018f6e13cc2788d131a4610c41ea8d090a72115cac6843900020eea218cd230f6e344c27984f107b6320c218805908720eee3eb83ba8f6f0f3c1e98c831a12348c01b85392b191ed624d854b89de13c461e4497802e00a40934431a2ba348c22d8cb68817316430a8c5a87c7164c2c786ec81fb152c67e80fd07c6325c2a58497081633f407e83e30bca13cc3da8d012b0a1efc3e48cef08611ed62a58497081633f407e83e30bca13cc21587cf10260f4c63b825f19ba165c05487b50aaa4b7466b47b5a13208cc66b85a184e6389a2a5c497079e102a24bc0fd0bca13cc21587c70dfa49d4676440b99fa03f41f185e5075a13cc20593630a96125c3db92750b421ed23dbccff1a1a0ed43d9c04907b9152e2f284f308561f1c3e686fd0ff649d4ac5845d1a1d125e2968d2919e23442205ccfd01fa0f8c2f284f309e2102c3db87b30a961f5468f866508ba10ac65684968f6f13c46828d030cca113463884968f67102c67980fd0bca4d8c1d68cfd0f66118c2268cb11a2e100c8ae47b399fa03f42f284f319861fa42d0c7cb0855152e6948d21089a32a2205ccfd01fa0f8c2f2852d09e6102c21587cd0fd6330c22e8ceb07a243cc2a58c810b4233322a5ccfd01fa179420584f308560f8c9b187cd0fd633ac8798cc308ba0eb42a58cc704c2326a2a5c4ef09e2100c2588c3d22ba32d2216c7c90855102e67e80fd07c6341429683d118fa16848798cca87c714b43f395990f8e1f2437e87a724ea499c86e40fd99fa14b43f6842d07c6342cacc8d2d0816119423584571a6232e469280fd08ee345493a86fd0f4a0eac01e8ca481fb03f422184b1081d102e2968d0b2b3234b41d387a50dfa1f4c93a84391a2a349423b84d709b6102a26bc4ef09e231721f1c7c3085a1fb467e852d09e613bc26b840d07c6152c3d987b724ea1ed437e87c10f4a0eac001803d07ca326a3d9ccfd0a5a115c3d9848d09e60edc23b87d10bbe10ac3e487a726251f4667e852d08ae1ecc23583ad0fa25604643959301fa147422184e10b651f4667e846b075a328c65785b301fa138422147b3993a560468b43e3885a135c3e183e30a97325c68095830f7e1ecc3e48c5318ee0f4c2a543e38fda10b426b840d0f8633f429683ad09e613bc1d387a50f4e1bf484087c924ea10ac2ef87b70fa2326c1f185772b1e13742d947d1874e1e9c3e487a521020f4c66247b79932560468644d78f8610b43f68cfd0a5a0eb427984ef0b16101c3e887b7074e1e943d587a70dfa1fec3e492750856177c3f284d71a211f9667e852d074e1e9c3e484070fca0f4c66447e589e633f429683a70f4e1f2421585df0f561fec2c583ad09de135e3f284d68f6f33f43f6842d0f861f44203858b075a13cc2788c971a0e1edc67f83d318ee314c3e387d30872340c23b8cbb2b1d1ede27984ef24ea1edc3da87fb0f9631b23e8c40719d614b42328ca1007a0eac3d287a70dfa1f2493a8cc907a634423e1c42d0fda33f43e184070ff21f4468284651a511f46296959908ba341a3e1c52d081a1f44acc8c971a02560c3e187bf0fd61f246618c5308c6113463b8cab1a06011427392ba8ff333cc3f684070b1610b467e852d075a13cc27795991986341c3f487cb0ff231b621584d70bbe1f9635585b28fa3341464f95811a3110b63f687e5085a10143e88c9f1a32560c3df87b30f92314c63e83d121ad1f463e887c70dfa420463c958318d931e61ea84f1190a31ea3e8c3d50fa21efc3d98c6d18a60f3c93a8c7898db0f542788c6d077e0f3c64c47d187aa13cc2778cc5193631b41f287d1011e32341e78c9924ea484c97387bb04ce4cf46454cc99942314c6404cc598a6560c63d4c85877e0f3c6864c5389e633225e6c49b18a510b665287e51a5a0f5464284f301be10b43e386fd24ea0f3c68a47e58fda33f42798bcd0fca11746988403194a3474ac187bf0f661f2493a842d198a34523f2c7ed179a33f42798cc30fca1fa437e87cb24ea10b468a8ca5198b037c1e88c84979b10242028cfd09e62f3422e8ca11a36560c3df87b30f9249d42168d1101be0f446404bcd875a33f42798cc30fca1fa437e90810f961fe493a842d0856177c5e6958301be34341e88c7a979b13cc2778ca11936135c1f186ab0aee16ca3f6cbcd0fda0eb4637c0490f611fb65e687ed262e31ba656c7cb0fd132a66948d21198631c6ac4843898df2f343f68c6f18e232a467e86d909de068c2788cb51866) (ReplayFast.packedGroup 6 0x307629a852f0a724162609c52f1e7d304601e956708652fce1a093c897df2a7419f8c24979b0cfc5504aff95fe2f34620849114f52f36247849514e92bfe5398c33092630e257ac1f127ed2bce848906a950747f47138edc95030e142e886ec92ef193418c4943854e0c52475d1db03251fe67028f9d1e46096c72c47eda0fe47d23f4c55505ee08c42b8880b0e3a1dc410c800d05411f360f480950df51ede00d8cde8dbb14ec931950e8db31b1472546d781e2116c2f9843c8da31ad436b85e8832b05b40ed84df03291226267883a890712245ac81b50da22d149788b5f24862d5c377848316c213a455646d18dee4bc45af4489836a5052241c1b509062d6c9788b5f2aea1bbc5b04483836a04c426881610372123427f43cb8c96120a0dcc6d10d9e10dc23984ad03571fc43ee4155a9060552000c4f3000206e427783cb09e22f32000c3cb091a06e4000860f0dba13cc0d181af0da613c40d584db2486126c2508c4d1822315454083430f6e5064579810b03b605b40ca41aba70e06ac24492430372000430786dd09e6068c0d786d315c629c46148c030f9a30ba244c4a1079506ae00084f10da6068c0d584f30db2183c0dc83cb09be137424447cd86861eda244c49b18ae2bcc3f48c4c879706e4000860f0db213cc27781ab03461b4c3e684f70912316c62787ed09ce2bd41e58a828fdb06e427984ef185512260dc84f309de12223f2c4df247d1f363e684dd09ed1f3636981a3035613cc36c8001037213fc30784f709b61f943e647e987962a023f2cc3114e20f2c61447cd83b606e42798ae2825f1374097417182ea05c23dbc111092a50623d9c1df09f10fbe20f83ef084516c629f85b08d470d3c9b741b9810e06e427784f118ba1ecc0dcc0870fda45c43f480870f6e1fb43fc80010c1e06e437186a309fa490c0d987e523f6131c2ff91110052174c2a287cc8fcb1b7427781a3035e1b4c278894328ca2a42351c7ed010e13bc27884dd0fc906e63f687b7010e13bc27886a3063e06e426e90e311d506e635180870f6e1fb43fc800109ee13f492181b3036e06e421184252aba0e841e183cf0f9a250c34d83f5098e5354293494389de13c4475cc1d06862a423e6d243000213bc0d786d309e2151c29f94ff0f9a4dcc5e88c1d26962a423e6c1af0da613c45d98c07269629d2351c7ed00021a8c29f91c90fda00042a385450a7e53fc3db80870dba13bc0d181af0da613c45e8948b15211a8e3f6808709de13c435192432aea1f92351c7ed010e000427784f111d630744a2894309ba1a8c3e683f509fa17ec29381b70aba1092475c6dd0f6e1b4c000860f010e1fb43fc867110821e840d1838c8ff313bc278848d092a13dc26e8a908fdb021c27784f10fda43c49c38c3c8fdb021c3f487f926e61edc04384f10fda000430786dd034606bc36984f121a2123453a811129d650623fcc0010f6e196c31a808709de13c463587f9183a2a44a448bf30ff70d2c87147f9a92a2a423f6cc071886525453a47e989de13c457f937315cd1f5e0bb87c1088a1f5a3f3c1770faf1a9c1b847d590a61e841c747b7810e13bc27887d709ee430c3db87d50fca31aa3dbc08709e24dcc26e87b714ea021c00086d90356068c36984f115ce183c1e547d789de13c425087d718d11f3634d84dd0dda06e427e464fa52a17b2265c4cb07ad152e29f85ec810f021c0db9414887f06d40c9441d8a261494318440ba7e619b21e5c4d5232645f2043c49b010d0eb60c7812681fb0e8429f8c88810f021c1e08424810f4f4c37388ea800333f41d680fd0002021c27b84db0796152c20e43cb8816000427f81b9036e06d404384f709b61f341d6895912ae0f2c32786e70ba610fc243464f8d3e1bb4211864f07ea149a205c087000213dc26d84f31852000404384f709ba136c3e68cfd09e632ca1e5c5170a360f2c20547d7a6e631023e6c087000213dc26d84f11866000404384f709b6430c86887cd0356068c2788c0715ce29d435291e122f9152e8ae854a8f9b000404384f709ba136c3dbc4f118851ece9b9959a8a9734ac2318cb689971ecc3d8417182e200b220ec7cd1a55102e2e9841f084a0fd40e0956b0a4d0fbe0de841d0995021e00084ef09e2152c04387d518d5021e2a587b7000203f467e83ef010e1f441e0840a8fa313fc325947487df00043db83ef27a6121a3dad1bd07190fbe00084f309de1b9c27f81b707de108c62743ef80021edc27f81b5090a0e7c27b90c30ca6192c327854b075a33f427787d109da25dc1f7454b800243443db80fd22e213dc27f84e5036a152c8488087090e192c1e084f309de304c6278af515062fbc62c8111065212543da47b7800213bc27887b70fae31ac27b87e589ca30f23ebc0010f6e1f5686884f109de30748618aff0faa1ce43cc86a48fab13bc2788a910356068c8be8c5c8f6f000486880fd19fa13cc27781ab0346021c1e084811826313c3db87d109fe1a140ed84f715060c7c57a84cd022255423dbc4ef09e603f40008087078213dc244c4e51855021e86884f309de13fc0da81b703b6122404386e7084a313c6098c5915062bd408884950f6d1f4627984ef0816313a3e6c45f1a110fbe1f785268917107c21086e70382122a3e1c41f08421b8c8c347c182ee46ba000c4a100010eee1a883928003)))) (q (q (q (ReplayFast.packedGroup 6 0x343e2508ca49a1b192c24e94469a170e741cf912107b5109e2ed84269a13249434887c11291109e1cf83a101ae109a683c1b705013416a5b91fa9a0705b48fd4d01873e0e842de85c3084e25aa67fc5cf083d33f61cf83a3026a04dc48c4cf7854a25da48cc919245a25d2679c691225a1bbc30a87ef28b533c630a849528f133be24f92ee99db0d141a08a6e99d70d34a094ce78d861bb23d4c7a9085d3396316868899bf0a941ac4cdd814e1002658c39f078e4a9c6584cd78b0e16243764cd3867a2c622ffc5ff0c7129265668a17022a2922666c2e506b12bce83b8af28c6714343194ccb8c8a04dca0091a8820f326c083909099931b9c3434cc7aa3e4d3c791852b1e412eb65d68cc71d3a117c7564cc788c2118c7f94cc5870a033c661c0a7038d32ee3d48cb2997309541288cb78b2a0dc265ac55d0c960f32659c03d075532c63258486995f4dc41744cad80820eaa655c03d195314bc2aa93a2994b139427b4a67835e299a651c53d236d3286249813728024fd264fd469011932762e794ac8fd317d415f87e8800b455c0024c9b8cae504264cc4b10c15325e02b8c9695e72bcc8144c97845e49da646c593096e0ffa2cbc0a90b2e0952645d569088d32262a28638990f12c42234c8585860b347484c7b9d5a0b047d84c79857650ea636c0bd09e61e6c3cf872d0e3e06c40a8817d01c52a3e2478674950f04d49508f8a94a7134c8f4488f8a1a147431c432986524762108c77103ce17d407787490df608449b54775a3a20ae21afc24306bd1dae2f980f1228d1d961bd81350e811d760dd83708c331bcc0b084d323c50fd6328831b063a0aa41ac4321a2f2057c90b41af835e2a34136c4a121a106be0d781e123ca29ca0d7c001035e268463d8a150162073454786ef04da2a2c1428a3906fa078492184cd282a0c845438a7f0c7e171c53984db15120584348934503110c8654786ef04da2a2c2e79243099a078414281af134231ec50a80b1039a50541908423037a17b42cc90b1234209bc52e8a890f821a9c222837486432a3c377826d15160a1463d8a150642057c0b08a5d15120fdc1fa8255260d0c861f09243099a06bc4d08c7b142a02c40e681890e6e1fbc8c58a8909b629ca17cc2392a6509b60d789a118f628542cf842914e629fc9b9826d04de2a22167c48d21a109b62669242835f0a0c1368a8d035e090c51c824514ba0a249838a8b15121bd42e282cf05f22a3c641859f240628a4427856b10450be61448a8b0b8a09b454686f5035e090c0ee8e130d3a287c1c98a53052a0b6418f8a2904161904363856b05f21664411877c859f0a2454581af1472091452e826d151a290c1678a2903ee15ac34e876523223c4a167ca4305122a2c1368a8d0c6a186463c8a2884db07741dd82831452290c1368a8f03ee06bc12181dd1472091452e910b143e0e4c0b7834f056a294c28b850f041608841008ed684db09b45148a4303ee0774a97831f069e294c190876b04160b3a190c59f0de2320c0d7824324aa480c52e930715110b3e42688470eba1d9c11e90df00ea433c53f41af850628e41448a8b0b8a0c8454786f1035e167c871834b069e290c5468a2903ee15ac16747658d8e47c47894321a37229ca167c2630eca17a20d7c1af04db0a2454541af990a2a3c52981dd06fe06bc1dd8a4314520c840fb8c6d04da18f43228a87111e224424f813d0dda1a04a6e95730c1e18a453f82cf22021dd4a7e8a3898db07741dd8a4306fe0a5414b8a5d0d3a444c50f8393014a0a0ca4f92130dda19ec363426d835e28a452981dd0776290c190826d0ed70a0c51c426d8b8a082c636826c835f2a346428a8f0dea294c3208283147228a42e2820b0ad60cbca6f826d035e1dac3b3876f1072207c345866f0bd2183c2cc86c6990b0a24545859f0de2294c0ee8a29050628e410585c504da1da43b38761103e098c2f481f70ad6290c1dd8a8c990713348b34c818442087c28a939c98fb405c12f8f9a98f743c45394c798ad6405263bc25118e30284a4e4c6da9860be2625c34f0c9a1a1a46ecd631d2905a69b7946902d2430ca2983d505060dfc625917103b603941aa849b01160224a738c6d11d614442918631043e237447d895928722452636c1ed03e6107417848dd91b62374475416982d24dba635d425164d3136ab29427286505a68b8834b28a60a0c625828911024ea40b4816b04a216dca744c4b83b631341c18c4b21c603941a587ec98d30b5c1ac488b911622240164c4b9896459a62ecc5d28ee29ea62ec337068628fa625cc4d0706042c861848d22e2076c273818f09361284313807501ca071c0988c5d02ae1ca43ed8c4b180e30246068c05086e48da625cc4b149531765398a7514f629f453b863f086e515497d84729497055c0e98a4a98971bcc37b8c4a98b703d4abe4c4f8dce49ec18d4c4da186076c27e818f093602246278c4c98b3162c1ff4c4f86fe039462a4c4da1860f4c04484a10936313c0ed84fd031e514c0bd83570656039462a86eb189a323c212809707f6339262bc1d32a4131569f481c698a7148428985b8989f430c24d81db09fa430c01180c70036023c0c7817b0286071c626c37f01b612841ea83570656339c6748c8f0a5e00f41d591610169310e2069449082130f6305925f05d530c629e85311f9d) (ReplayFast.packedGroup 6 0x257431f84890fde1e544238987100e1acc4b185bd0b3217b20dcc86f12b21adc39f8523128a06e4288863111322454490887322ce0f64688895f122a190426786ef1e7a0cc4a2a8837103a5102490cd1112be058c26784ef0c2a1bbc1ec839d07462504490912b1e7a19040e883310eca2104a2a492187b200ac01080270032042c44581d129e521be878873f928a0e7435b8899037222f430a85230a2218c41d18d15200d1b4e0ce90668d6f06e44a288cf0b8f43c44b444f392e634bc4c941b991320de44a286b710de260c680815f02f60d6c1ec802b004e0e7c1d185c709e61b4c37a86f71326253439f8d2f1a2624240f0897309b603140bc89910372262c9168921113a0cc444381cb022246920dcc37f07b2008401381b9026234c22e3c3a107461a2c34a899109b6130a279c89906f2251435b886f13063404791839f07420e8c2798973084e34bc9b989091326122c4c289910b8a25fc4c544f39132251435b886f13063404791815f1a0a264c68984db132213cc484894d050e34ac43d44f389e6057c1bc839f0746171c06286df100e1e5441d898b245a248444e81cb0ec93416279889906f2251435b886f1306340479183d9073e0e8c2e186df100e1ccc3ca8d0510f6459c26d89911076262c9168921113a0cc444391ac9a0b13cc44c894510de3c8c1bc85c302be073405e9089110e2272680c4cd09a234144c8486f90de133426984d51a0a25e2437cd2310de22424bec39f07420e8c9b9848b083e26142de908890ef13cc4ba486f9a46244c44c86ef0d26057c1bc886f11fe109c4a6896b1f1a34ac279879710ee200c0658d01050e25f2437ccfd0396057c91c87930e7a4a0caad896b10de21da691c89902f6148c28889450c6200ac1ce8019074618540939006931b122c4b946b7928a1adc34989688d6f251435b896909aa256235bc945113225a44ac86ef0c2a1adc42388530f161e84352894d247223ea4a2cd17128925fea2b883a92e3074ca59494592e245c44b3894524861cfc44c86f707b200ac01080270032256445a93cd111525164b3897102c61a5444c84cd128a258c697895512fe23ec12294f106c525fe8b88967116a253414386f71a5621ca4a2c967128a2562489c899073e0e8c489494592ce45c445a8971113225fc4a686f5099a259c0b1869509de0de40158021004e00641cf83a10746251447d89870f2a20ec4ae922d0916222c48a8955039651ba4c3c6f5073e0e8c4a288070c7e1904691895c92ff13344b3802b0042009c00c91790f3e1cf48a08111111525c64af8967873a0e84272840c923310dca0549138c7e190448c48cb882a232a44cc5230a22259c68984e509b618c44c689131132261a489c96721e225fc1ec802b0032049c24d891291970e741cf8ebd08ae3aba44ccd2912ce43c4465897f1a5e25c421b904b1d76044444c4ebb873e0e841d18ebf082a3aea825c96721e23452694c9672096139469450598b324702825c39d074210344b350318a5e456c2a990b490cb072c0e888649e470e7c1d1863f1e453e7619c83450fe5261627884ef13093e361a193d0910b0e841d1888491cb0d144724917873e0e8c48b922d12d9221e1cf83a3026e04d44434f238c82221a453c39f074618fc32088a692eb171c965491d87b20e7c1d1929928f22614916891c87b30f644ba4941817a02ec4a043d99f3a3e3424683d892eb3c8c4ba848d0a46144428f8519112612544c383d9a8d20f627d8d20523c248927cec493091e22427c6c97f0922226279fd27927b13cf60158021004e006443f84e711153c8e246839f074612169e984848d0b19343424ecd9e0a3e3412d8e3e9d2b1bcc1c54e138d221bcc35b4d31851250f2696d215248934ae05891e29a2b00ac00c81269a1b0b940954d0b873a0e7c1eb47738a7217d462d877310624ac2684c71d12751ef620a8cb30f7a4b6a4a8c16b06d9253e04d931e92931f04276475d854a0c5c18a86e10eb925162e285c3128323ec2138954927f074c19f94b29277155ca634925870e0a4a489c39d07463ad481888f79d9a116482548ad8dc21b1a443c921245a262a437c39f074252a239fcd0b0e7e34ac4a84741891a544239fc73f115a43c449d473f9a12253447b837d12761cfc4a78d150dde34343a0886f10121e3491c486f89de13cc4a49373127d1d066988d0907460e8449287c11292058439f894f0dde34544a688f706fa343427786df10de1d04443894528b22502443c39f074648b44898135110d34261d083a30d263422686c94d11ee0e7c1d085bd0b8e107c49f486f929a23dc1cf83a101760314696886e8e7f24ec68689451282384c4a4873f28d221ba709c4db1a091cfe0b081cd0e7e44b2702c4ed22cd34be1cf83a119fd34b6a54893e929b34b4685828312a234bc4a68427127e144428f839f074216cc2cf8ff9082a3ffa698c1cb110d34be1438d0a9a5b342c1418d0b1a5746e449d4d1789ba345a694c51f0a2216cc1ce83a1081d34966428c7a912f0c241124885912e1f0444242f985f2549a691d22d122934862cf92549a3f06cc1c943d9a2420f62453c8a7245a230268ec35121c5346e37a8d198ad64c7268bc3a107464bb23fbc07d226d1cfe3fb873f22fa221a68ac39f0746190431f8913245a2512689c39d07421032688c4df1a05)) (q (ReplayFast.packedGroup 6 0xa6c10748b583e63eb244ec883003e07bc00b888d10d2023403e8d80912707cc0f681ef03e23bdc7d28f83113a3d4218ac315069623bc46881f7062a0d3c4468892862b07cc0f7839d0629229e378859f0d6922761248247053a0a6c0fd81f9041d22660e8807d02a10a5e46881f7024a23cc0f981ed069e23c414b8ef291272344434801f03da005c4418891811a01f46b6488d91a224140f882891206221c2b594b483071cac39787390b76060a443c8d1120a07b4481856b1e2522160f6886910ff02c470146398de23482092c1f303e22544450812506da06cc1b78393110607bc0dd86e1063a23c443f890706a22414a4488fc824b07cc0f889510a4a144c4778a1f06da06cc0de8125110a18e40f981ed18f63c5a442c37f002e421a092c8a111de07cc01481ed002e220c092810f190a39d21bac17706e921fe0f981f1143d21ee8dc890709aa23f22eac5d505011af634086890c9a0d4a35dc6bd0d9e1aea439c2450b8a44c42f4486f8dc2347c1b84865846608e476f484b80323b0a3f1d53725f64fd23e1c27305191e0e33c86ec8e83428c1d546b78ba2313a322c5550a6208b42b845c78dce1a02291c6490ac5147e75a884b0e8223da28cc6f326220e2a288c2331d090dd60f981f10d4e0dd2279c28906ad122e9ba8388890b463c0c940199a16128400c442783a6453c9bb4417819603a21d1d1b905250e863228918873f1b142dc439d836a0e4a0dccbf51af505563c1874c80570ddc0b092cc804f02ec8d1955a804313bc0104019873e0e8c00c849b09090086088815480330e744b39171082e06e44aa88b512b200ac01080270032222c09381111d7506e61ce8967037245c445a8161082e257468b8985113200ac010802700320e7c1d084272952108447d8873016e0df40e6888b026e1f8a20bc95920be06e60dc83a1074624a43e0895e87b310dc23981a521950e7620b898312b2000487888bd07460e840dc892f0f8225e40b0869111321bbc489895907b20e741cf889119fa072c245896b09e623fc4a6834323be4f2a279c37d12e9122e0e58cfd073e0e84213842111fe02dc1be897c882f148c2888631113221bc2e38417091613343e1887f0d6e116426d887b082a223428c86f50dde13ca28cc1b911320e7c1d0851912de2214a54886511ca247228cc5230a22147c28c839f074210dc4c5896d1182224ca548865285921ee22c802b00320e7c0938ebc8d6f226435b839f0f86148c2888631074640f44378415082e122c43f888d10f521fe0dc83a10746245a43dc3a3005600640938ec711321bbc1cf903d082a349c26681b9073a0e8426d887f0d2221ec25687ef108e555c2cc840e90ff2314088888490f71bbc000839f0742058434888b910fe229c460841f246e16f494646b7873e1f0c29185110c620e8c81e886f082a105c0dc8899074224dc46787c11322058435b47c3882e226430a88cf07460e840dc89370f8226440b085c708d6115c01580190d6e049c75d46b7919e00041cf83a1111a25cc4c5842729521084484887b016e0df40e6889d110e1f8a245c4170b8e148c288863100560e7400c83a309161f0c22886b68f8700ac00c83a3209e119c0938ec6891700ac00c83a308ca115c23581271d89105e8af817b0f86139c43780010a461444318889907b20e7c1d083a312d2257c37786150d22232c21b895d245a122c48a89551e7a0dec3208331082e4e7a465c00111320e7c1d083a3207a349c20a89551a5e122c4b1895d1e7a261c3f092368f8706e41d083a312fd171e0dc83a107461f0c2e3897f0b8e1f0c44c88cb0c2a139c4b448cb8b8e1f0c29185110c620e741cf83a10746443481788cb086e24844aa848b12b924863e184e70b8d232e273895e8b8f1f0c43785230a2218c41ce839f07420e8c68185c7206a443481784a512be25bc69793c08b8f226430a85c68f8721bc29185110c6222641ce839f07420e8c46587c3124224b430a88cf29261344815901b086e10544c6898a925b0e741d19035205e129446284d52925248629185110c6206e444c839d126e24cc30a84cf20691f0e29185110c6206e444c839d073e0e841d187c10f8624dc49686152219232e0dc83a10746232c48bc9491251232e29185110c622264015839d00320e8c465902f0c2a233c093889d02223aca465c39d0a46144431888cb07420e7c88681b9113200ac00c84db111a248421b88c5024e245c4424921873a148c01585110a3e146400c88c1024e224c48bc1111d7122361cf83a1074611bc245891712e622e4a44888c919721bc29185110c6206e444c802b00320e7c1d083a30c2a116c49b87c1132210dc4c5848b12e6049c465486f8a461444318889900560e7400c83a10746248481090270c2a114c22d896910de3ac427381269243148c288863103720e841d189211282410c228886f128a25fe27187c11251251629185110c620e8c1d089412086114443783d9208a2484273895f086e126c4ae49419242148c288863111321854232896909ce21ba490c02b00320e841d1892108ae11ac0938ebe9243148c2888631005600641d083a3208611640938ec090df0e741d083a32046410422b90468e7f3fb422b90008d6f049c89541b991321adc377869306f20e7c1d1873f1a2221bc4ac895f0c2a13bc26781b9245a) (ReplayFast.packedGroup 6 0x645dc488d8032492a445c0192465221e00c910080d30064034488580324512441c01911b121f600c90d890f300648604871803241b2016c0190059149e00c852690db4f448dd86ba8c0f181c25984488e470b2c40d872321f121ae26d939690d333242f648678ad6091a431c395196600f48b448539d3208b473947d18a6a21623decf4904b638823c8c1d326f11d863e4842e8da7326c1ab467799aa333c1188cbc8a43096c7a1822d1f11146e70a822d1c75144e0df86ec82b712540ad44e38a6a1ef2257c0451a19020e1178082893b0d3467b43758a7a304a18ac13b12850be624e87d08537191ca6e40d38032099c01280d2852f0dec9da415b867a056a124c1cb22f9091e1a193ba842f0d1433b420f86f6482a096c239215504662d694c88053073c90640178536085c096820f115600a410b81f3114607c408c8a1f1152005c12382450049091e0f981ed03e23e041238ee6841f04648dc85130a420a242da820e825b085c0f681ef113e0be4a86402990f2085c18f887d03a651a491e849b117623242469521117d005e01480170259085e08c8217237209240f981f1143e249c01282450a350926124811910ce46e446d4217849207cc0f88119143e009410b886a8493036c1248217004909260f680b11c0607cc0f88119143e092210bc245042d099627e81b50639092614b88d4848f0b0474542178232009413381ed03e253a471280b110e216b41474119804a099c10b828b190607b40f8824921e20dd41238217004a07b40f88119115622a4122954703f31a4c37992550da6470208cc11906ea091c10b802503f2248c122815f24721e4c3c8878b0e7a1db4423955b0c7221b44a5831510a507e60f681f12a8e009412386a50f2e1d9c3cc87610f1648e4132881d0f3e1cf425782470d76183c1ba81ed1e2207e412d8869121512be08c820f09b6314a18ac1ed03e20334834824884cb04641ba80250a2614840f891cf125612bc7cc82650b66314c8b68314895f07b40f895468233085c123837509c6009445588c311521a44122921d02c604643c987910f16231c3ca876d0f2e12bc8e7886307c2185c45b44e386ea091c10b802503da07c4271894712621bcc122949729f2098477344e386ea091c10b80250d2205842718923048a48e43c987910f161cf43ca876d108e556c257863910da0f844a5861710a7473c49e44e382c2091c0f681f10de6073c44291e286eb091c0f981ed03e20dd41b684e302d6220c429891b114a073c2698619110b3d1c8df48539106091c37981f303e20db40d9836f0d1605ac0f69547211a470435c81cf10a6227c3d083271d29220e10b84e31222085c01281ed03de235c10582971dad091e01281ed03e223b4441820b123e138c49a8245048d220e0f681ef03e221ee76b8f4504b6385a431c6f327b21a94431487983da52f2434c1f303da062c35d810b246914960e791c08a3707b40f781f11e8a091e1238ee6842f144c2908217051216cc10744e383e607bc0f8836f06da1b849fc4497848a3e6218ac8a9016221aa10bd0e303c20c7c10b88ed10f2009405d941525e213fc4c4889b13022654246813700fa07440ac87290e5e1f6c2dd92370c7610dc4669387131d085e0f681f1042e43c4124cc5329d1085e0f681f12a8e53a4629924321a20be426d84cd042e238c433889f04de1bbc25088e8842f07b40f7950c842b45cc071412589c6475a012c125042a144c0128521042e0c5412491b903be032c2d9916709fe136c20080e907aa103a20ec1d52965092610b8125062a0924272885e8493049410b82f90a4a1284878849703e607b40f781f1083a092492184fd036a06dc8e383571aca0bbc44f88e111da47dc4694249842e049417c8525003e085428d849b079a0f6c18a8409042a09244348866849307b40f781f11ace0922434c8e70852237a292c2150a4a00a400f851b09ee13fc1ee84db036a06dc1e6844715ea1b9c2434861a1a20a4a2b7c4db08010c5610a81ef03e20a1c2e88281036e0be427e801f0a3650541e6936107b50be600f801701190a7617c95291a6d09260f681ef17a5085e0928217050624e4014801f004a005c91e848d28d2126c4b286271116255c62b895a842f21c409281ef03e209244b085d1050206dc10b4249824a08542148952842f255c014801f004a005c14292f1282a24e4313888b12ca2bfc4ad81d52a41085606b85db15e9078e0d5883a824b049447a829b1142073c107829d052221a444285df01620a5c0f185ad120e1a943cf871f042d078e14d88a1053a221443480b1041e04941488e4d0a6207bc70b855503e638bc0f88e25052e177c430852103c6314ca38856f11e6202c124871d042a1d2214ec8f9024a23d414d88a1039e083c2cc887b2372241c8df916709b6240214dc20f22e243c4629429783de0a5c70b822d1c990a5e0f781f104b63d14123c22d1f2d085e0f681ef1c06385c72685550a6215bc3aa880b01c61c7405c8216841f07c40f694e883f7043c0abc07d02ad07e60f981ed20223c441618faa824b2344441831511e204944798861065a224c0fc8351052e23ba0fcc883003e07b400b81f9110e0a24448886883f3007c0f781f1002e07e47a2822b1b1e223404641f983f207ec430812511e60c544788249048e227411688b5053a))) (q (q (ReplayFast.packedGroup 6 0x3be42718f029d670e041b28eb29e4702940164f0584a2313c63b4eeb8cae050418d82d519353b7e80b8ff11d5623dc7d74ecf9ed6370411990129d8f3f0c12f8f829d8b28745118337146119de6b28677222e0882039c07311493b0eaae91d105e13b062d185a910f235ea75fc41109b64c52475c46b11d53af624086ec9d77029412b4eb98dea19d2495c59f12551a861c086ed216e1a8275bc8a10d013ad666b85b29d67071c74cc0ff12893a3e35393c29d13335c35446338a7e18cc2d94e738b5e169c6484c4f8036313a714c8c3079937e6ab4911088470fc42114a49959a29245454d8780da087a6bdcc910dd934c61a6862d0d0534be5128aad021e2c6a694cf051de20b147394d279a4e0f6a2e3c5c7199218b41a94d2787be127ca564983a0e2080400889829a4b17441338025070a22843764225a22e0892691c6ed222e32441124d2188ce246a68fc91b08d644aa68bc5890d431a842934d15a3aa194c2934d138dde09ba688c3c70ac534362e88267004a0e142d4887c9a171aa43764d05870a22ac863401980325212681c4b12629116622c846b1cd53406ab4930099fb37cc6fc84571be933de71c86651c75333e90f9314992319543288526990b11ec8144c758cf61bb262ec6590dd9314e2c68526989f008c0a14c1382c2083a5fac67d0dd92ee623d8658966b067ca31499393262cd480a866920112cd6333866b201925ce7268df112e6390257ac0370a5e3992529c5b90d2e149a4cac8a10d05264e7e28fc10cca3ef23f4c6670a5a1fa24c5c98b1e89264666b8ce70b71263e1ed847d07bd263632c8ce693173a2c7cb8f8f0aaa25ca4c4c46b0bea40c24c3cdf11c82394471793a108d644bc9c64985800232446f88e411ca23914717895d2252026a4c1c50b0449225e2af889692b32564726498190fa16ca4bfc20919aa4744187897d99ae149a4bcc225114a21c40e349758dc21a0a4b9c04112c525be6c3835892db105496c896b98ea10ba3e5c9f313d618544fa47018f961c024b4c143038d0e7e29f839e92cf3f141668e928ec31e9c20a876090fb228443e49659e16105478449638a5e4e8a4b0c52f260a32ca4afc0570aaa41ea4aece45082a390a4adc2cb1e2d25663338e508e831d0499f4227a22e089a4aac6870d1214fc4504953914a071a2ffc5450bfd25364a68953133604544cb49538222044c4d7494d9342276408789b49297252c707852b1c19252e29885371ce1130e00c84c28dcb03fc0a144c98dca13224a4c53b007e4c2a4a3c2cd201925168e882b4898313042c9493d927a251472f825b1f41251612e82611c51164e2c98400897f12fc289494386d6095a47ac4c1080109661b58258823b03c40c0803911ea1c8408e494182e20fcc055493d9c0e3ca412f8eea927305cc0b7802c926f029c1ff41098276042249ac88d01d124ce983860a9263037c6e148b99a4a22e473a441d80fa074419f91b308390e76152839c925f449c2c6840e925b0f1c1eb492b82c21bc42698911a4064624865474389aa244235dc61509aa1aea151c0d30501026e07785f5058a14e484a88eb0f4a1ebc3d5877121021c9c40d93a105464a1c3d192610c4204d40af91c503961bbc3c98a530362026c1f2405b8a7200f42fa839701de11ac84a88f7058a24743d287ab039629540be877110364e841518621026a1a4c37786b9292e20743e6805b0e8510ee2f9843a9253490409d8448924f08b47b549239dba1112490d46906ad247e16293a0923b11ac3d190f52719246e48d891d1d8e1194759491d88a2114c75c491b9d6e3b3a48cc0d71651245e3269406922b073c19a92d0922707648a8488f8a7e4b1c44785fb0bfa32542d9411f82ee0dcc1b88759288a1f02083c6570282047c083802d111a05cc0e349118dde50fa485c111092a53ca484c1cf2a9e00a2483c1ef0d7e169c88b8526902314b430f88110ae103b6076817d0239241628183e69207141c28283e700160ef2480c50707cd216606f885891ff00d48e648fd806a08ac85448f78a7223da47dc02304ad23e600890bc91ef0b1474448f5a1021f4c93e48f3a12a1e943b880ef0bea4e8429c909511d61eac198929291e3053459a48ef8a7a0b1c8db48ed85ea0ad2002c04100090ebe2fa83ae91d7425402092d291d3020c9c748e7807e3f2a472c53922a64faa471c2810515238600980230255237e62e8c0d14c60cf45d348db8a3a143c2da48d9a0b217b246bc3810d3a22aa46ac33d299521be26e91668cef4df433b43d990a21e5442687df07b10e761a5886f073a0c62469c5a511a316ac293462d8c5a189429348cf85120caa16fc0fb05be04aa358c2cb02921daa21dc0f108b210ea1d7c53908ca1ac498d83ae919b4c1c15c48cb859a3a3a464c69109a61462463c4932851231612294f12471230e037937e84df134c13748c1aa5a52a445fc3d3247922f60bb86a7249a11141b848bb856e416a45ccf17058a3bca45bc0d500591d163a283bc887b03c421e48b58d361b1a3abc6e70d0515d602692648ae71d5c49d45018aea14042b948ab8ab2510a34fd08525f9078e0f183a08033006434f4171803205c2454c01911d5229600c91da827b006409e48a380325512450c0192a99227e00c9554913b00648d8489b803252ea2e9c0190ba5224e00c93829123) (ReplayFast.packedGroup 6 0x151c316820090c714dc9cc876125e60a1c0048e270512218c57ac31b063a0b541ac486392960a24431494b8ec2002414385970c2e25b44c4894b07992626008801b213a080a4b6c50b0a2a4b84101494b8ec243cc29b893d89360f7a431c357119e1fe67638e308f9f4d7c285800900ce039c14385970c2e50541e647618ec2551a3d6c54519611d8629b82870bda172c3b04537917e0022217cc77077f0c6c66f831c83d30a2446783571b6503d61198f44812b010c83d40098bda172c14385df00120efc07a8ff90ec2463c37580db0f9e43cc80980951c42396457a8d4a812b43cc6e080950a5e3fc204ac03100b243cc732895f29023dcc7a48f5d10b20eac0f4809503fe1ebc43190351d0d03d600483bf0bda0a1c2ef80db01ea40fc72f8dd11e5224f40188531293e257c00d951d1eed03d600483bf0bda0a1c2ef80db01ea547400d949f0372410c6cb40f5872e2f4c29b842f037201648278e0f1dc63bbc018920712be4d4c387852d08de1c743e68f4125aa03ac95482f51e6603d40788ef520ca39ea217c5370b2e3624827842e8a6f365c2cb8f7c877f00242f682870bbe036c1ed90f3077e24f4a4f801b2a3a14dc29587ad1c0e386c8248d448f5b14ac1308d6f0f5a3b6a29bce5d04c23c9a1dfc2870bda00241ed90f3077e547400d949f2a8d0efe1cb85df050e00241ed90f301b61fe42cb81b91c56359c29b85532096426c7768dfb1a6a202c6fe86fd0e3a4a2c1df92d50bde11bc17a91151c1617cc2fc8e1120ca37fa3fcc7f9129638744b685851c1238646a3496d9bf6386469c47f984c2417c795905912da3a5a3e7d51d03be01b2057c2e305aa1ffc01880ae8f5b00c44af4761a86e548a217cee30b0a3cb2004c00905330f5491e413f92760a643fa40098012177c06d813f207e397c80e852f182104fe00482870bda17342ef813f085e4084815442fa4f6165c80d413f8012177c663813f1b2e1fe42a9842f0cb615b440987ad19664e4c707442f827e00246cb87f9198e0a1c2f6927b0bbe036c6088e0f1c4208b4956880b0e3a24ec17a8de4853f46e4313413f998e002414385df01b6165c3b08553027e196c2b688130f5a1f3c2178415204a3cb209fc0db0bbe0a1c2f686eb01ca002466380e70ec2527c05281c729220d6c2cb840f24f60a24313900106ae0d6417a83030576067c75385ef08661f1c3e7877110260a7c9568ef5045a3d3a004c009208a002414385ed0b961b8c144813f26ca22047e5875705aa39c47f6413f80120a1c2f6927b0bbe331c09f865b1312381c7938edb1e32155472b498984c2394c72e8e1b0e03010c2aa907a827f0a1c2f68009127a527c0118597081e524414485df01b6189c21987c70ee2420409f870106b2410471a470181ca17b437580e7050e527c05281c7282a313c17a916729220d6c0478597081e002437182bb1d4e0a94a3085ef09da0a7c25195791f6504fe207819f241e47d46974009a8d248f41ea8f3d050e17b493d85cd0dce0a242ef80db001207b49b2888126be011c294850f1d4e04fc0ff82d506ae0c74438808f211a26241cb825f1f1e3d147458f81086600f40f3805f01de1c0209fc13f1c9a154c7318e30827f036c09f843319763e32753d16701ca039c2f686eb0dc60a1c2cb949f2922103c01180a5282a071c8888c4f0f8251842764009aa8e0a1c2f6927b0bbe036c2cb80089caf15b47538cb2801340f472b80091c89395e72b8e0c9c573c4c12e82611c5526264c48e40a11b3934842c25f1f2d04fe440832b027e0b6c842825f1c9a154c731508593163e5c1188f449e7b0a1c2f680e501ce1bac9ca8289033e459c91e91b909d221bc3f683d5290e51a4697c88124f60d643138f3d04c237bc28d8d2ea0f708b44b14f3d881e189c79e506d8a623862834c03712bd2bd61198af4a0cf43cc6b64e19806a3862824c03512bd410e8278f149efb41242c28f7c8a6f097429b82611c5608e4821495f8466257a82fd0591e5600c48254f2b9e8e3caa82ccf471ae13a5e74b8d70a09f14c49ea8e189ddb098412f80311dda412e2958e64a087097401a8e651c5540f681e9042a08309848208efaa08f08b470150459c8643cc821c2611e1141061308f471df940f61308f471e1540d6086932ca05722049b28001204607fc16a8e4f1fe233e4755901700b63eba811cec71c7940868cc90131c9e3fe47f88f6b0aa608c44b0501b81b63fe47ff85851ed540067ee85851eb923e610090710a1623e27e5cfcb0b2e3fb6721825f1f213f2e20786271c864d7c286888104be3edc7c882d51ce34e6c9354989872e38940f4857d1ca237c44c48e2e9cc74664440831f065604fc16d8e17046225ca3d4c50b0a2e18c2004c0090b0a1ea270ece1f0b0a398a3b0cd971ce240dc2cb8cb30ec2412270cc2391cc9100620084b908211ea670c87a91c39395e72b8e6300861ea620a87a88d6300cc35847a98f5243727d5c2bb1ec9376e29e822b277936266c48dd10b0a376a7d0c345067e2b7a4b5c87106ad161699f841512d5027e2c2809f082a4aac99f40af8ffe097c7458f451f1e3e047cd81e700ae14d4077891d015e218a3ffcd8f04be350202dc7ff00b53e367e88e3304be3e126f2c289119e0d5c6f24f47882a4b6c9a8842e9b6734fc6b582611b653cf67008efb1dfa)) (q (ReplayFast.packedGroup 6 0x195c3ae918f0b1217acab892a31a5e0f748b3848d001215042dc858b0b1a16241b992b30bd60a242cc84cd0f622cfc00a9434854f041c1c180090bd6005c15385a30b5218166488dfc854f0024083875d054e0f6c1438e271dba4a8c1c18d2e854f0a2400480170eba041c14383db1c4e51a41ac93992546181418e82a705ae014444695228c0b0e0c32b8d2e8a3f0bc4222851e844319ec6c44107820e1d740e241078eba00244908dd11146041c1ee946b00120a24143875d002e37ec46782210b5217ac2ef86050dc24a042b1412d9f6e369477b812d1f8119de7188ef704b63e0a302c48d01b6445c33b86c926322d043d88d3500260054909894510f632ec766905b0a5a28743f98b151632257c09a94e48443005c6fd848d0b5217ac110887d10f222146b286ed0c0a55748ea905b143a1fcc58c8b2103a6548458f4dfb8b52168c45089950d7e3252451cdd112421d7400485eb050e0a2400b83db1c4e359445188cf1bf615746fe4dfb8b52168c2f5801710fa21e444286ed0c0a55748ea947120b6352c58b94d91611228e2d485a31146265435f88aa9ba31d7400492a3256637442a085b919ae37ec1ee9469093619626fdc1071ba31d741ed83df093600243ae92a31a5d34c67ca8e4b04b63c42490c2891241336e19580948f5b14fc318475d8f5a0e0c00485eb002e1d742d185a91922204e4c891668ebb0a643d68cdb051251a41ac828700124a8c8cc8edd10264acc3ae85df1a62484c8e180a5004638146b3c6a7286934c61ac86270129204e143800925464664a3492b319b648241448359011602243d6838301ca039c00b85df0b16165c6e885b9038e150409d923d07a64e5469882b720b61fcc409809482eb05d40b986a899c70e0c438802d038e040c18e47ad850e496c1448cdb06a603940738075001217ac2ef923d091a0f54a3488cf19c6359c04a9213238602947599112812b21ec65d87ad0aaa025477b4d67a56648246fd92132386029475981c720b604c46b34dfba56648246268ecc99b7336c6fd83830012168c2d48017192217ac6fecce722cd37ee6fd946919c70a24467835719c537ee004828919b621f42d485a30eba17ac14380170112022c10f8dfb06ae459c36294e1168137ee3158eb707a6148a43ec5a90b4617ac00b887d10f222141ab86ed0c0a17ec1754cdb8eba03940738009192648ac66d4ded845a52d2698c597260e4c2266dc00919264a8c07280e70bd6005c044808b1bda34c466d92a32566324c00b8d310bd637ec66082f09bf70c0c18282a5038e335c64a81710d5137b60048289192617aca34835719b70bcc660c53f1a71324e9348cc11926096c66d4dd182e224da3aed1710eba039407380170112022c4548dd10012005c0738089011622a4085875d28d20a241ac92b32412039403a85eb119e37b45d38ba5147e2eec74a813503a64f7a6f6d1ff20b60e0474c92228ebb005c143800925464664959946901ca039c044808b112222a44528121252a00b46f68383038e37ec3ae82eb23860c440558cd7192a12dc3544dfb81ce022400b808b1152002495985eb01ca51a444888a526324a546f68383038e0a1c951919900ea0a242ef80db063e0c2c4c88529247a12341e99387272a4c246fd8e1718223d826fdc7bd2a8210cc60887c71c86545c7224ded85120d5c94d941518a937961789151057137461c187ec9a63193466b8d309b6736bc7f182391dfd365e1e193948adb14bc9a1856c9b13335c3164d27a31e07146934d67947e1e445d34969a14225a259fcc57168a28940e988d9237e1a4c59f4c57971228cc5a98b7716fa0d0c62b4d4ba162484c00d83cc9a7355743184d2f83be463c693d52d1c51337e4b189610086380265dcf891c76096c7804cb18a5e4cac1d34a3d808237b24b6cf9d0f9e0ccc19d8a6c8f9f1f3c3f946538ca6158a4a5c6531a2124f67a98ef9045a3f3a431c231046e3b62409c7cf28423b123e7c345068228f228dc51b1c011ef60988483168a4f1c51247ad9f0a38cc12d8ef88ec304dc3c846eb96c22d145af8a2516b21bbc46345378702071a217cfef202a3eb49d38ea883d3185c1e641b98a62257a083c3cf247902bea9884f281033d448348fb4801300240f48a4f0bda041c0f485ed149e196c05782870012389c2ef80db273210bc04090f31c9e404c7678f6b19563fc2040cbd31b2e06e428088130e26020402b87bd1dc502069038081006a383a217c5cb03e2527c00d94ad093e349c3d68cee820f17342e582871c4e0a240738067295a022c1e98cef002e1bac31681070b8d07a697982870012389c14481e9085e13cc1ac82d50a6e0c72217c42f015e4bcc14380091c4e0a24811832b063614de45f9398885f07a487982870012165c3e7896d1312185c49e83cc83d353a414481e906b20aec1ab80af0a6e4e6414482870012389c979838301b610bc0738f1520263dac6e085312a0d07a697982870012389c0f48edd063601bc2a3cc9d0bd907a605782870012389c2ef80db119e3c0c7ae8e3d1fca14c401d854712be07a22a3cfe5050e00247138f5d0aaa177c1e880951fa102be97982870012389c3b08537129643cc431865b149e17b42e585cd0a8e1a0c34081ff093e0f34008801d040641c428782bb015e44447208e471ca254146f8454783da) (ReplayFast.packedGroup 6 0xc9e19394b8837f005c04681bf0a4d39766c4802c9cb3143c2d94e5781fa1032729c5d3084938a60e5811109aa50aa710caeb0ad62bb270ec0a90059386e29f8cd70b69386661c8b570ad630da463c6f7118d2276648889c9c23005488d4e0f8ad627ca634cfad05823aa2625d13518d118b61c18c4b0c9a55c41a6862d0d79382e0e083f511a531a63db8045011a227463487b89217072c48549078b5e241a47fc23911fd23ce16288f28d63116c35848c78686231a1ecc4cf07b1253e1cb894e8057073c0154cf18dde33c2454c0171151365e0e98d969b07072c6c14d0d8b46343259ac00916692476020891c81db00e40764e098c024da2469c01711a5381e25884030a1a0ffc011850f088d0a1e2d485a3002e149a104c209050d009e0e6802698db07446364e0580120a2a6ffc1cd1e7d00860e5802090ef0df443b402b89de00aa678c33119e11dae22d876a950f0dec5434dd183a64d326cbc48f2a4136260b795529b0704dc8524cf389a233ca697c23b2af51d5611987549123005c448488ba8be222a690d0771c4d239e2aa88e69a3f220c2b14af5981a303c30a8c0492d70d5c3db8017008e2f8c4b58af49a2b010496983a89a233c6c76c8f19013e3ba2200c401081d0c9e859832699bf1ee46714cdb88aa34848174cbb8a2a006c85e4b4996ea2d241a18a2899270d0419f8a84913b517c44e4c31867a306a608c337066a2a32193ca63064e29425dcc60106e12d0630a9006967f073c3dac6f30f692c561b382f0898755a42614a8f8c7e2a3a4c5d12b1a3e44f448d49858202322a442c5a9110a21e48ea49739a2a1bb240bc04b102d254e0f786e11922216a490c8a11d6e1afc37643fb814e0fea47ac06d217905ae0b6816a919f1a6c376486583ae0394044808b12a508ae6c188651ef608ac79b48a3826e46d20dfc0650a4505ae0df851302d63a221c5c63f0dee0e2c9608a8e9097212c4518f13046a36fa451c237047635b2425cfc11dee08e46d24813902636fc1178f68902708ec1188d808f9f1f3c77b8ed704623c4a3e7c7cf046e08a47b4470f8dee0e2a2b7c40f0ade1042318cc950c5b335c29f86bf0b71171e2e585cd0b8d185e0dd86e518aa0bc2279cc910ac50a262e585cd0c5a1d5a143ccd5222d07a697a862910950716a84829b0bda192444240af8bda293c9c04095880a4b12040c52d12bd002604a90f300124c341ed81c50bd6150c04085ad015e157440940afa8d2020404a8009261a07142a18201221e012c2f581ed110a3b04aae91d109e60bb2040c0950012443c025930d050e43cc1ed8e270026484c2a1802f0bbe036c0f485170a9a51a4040898b12e602bc7f78dbf1d523da41ca8057240e1c4438785390f9a405407790fb1f5902be4b18db71ec2257c29686311fe5020604a8009261a150c10090f3050e0f6c71381e928d215749cc80811b7e3da411780af1f8102062ef809500124c3414490f3050e0f6c71381e928d215749cc80db0c2e14bc451831b065602046d248a380120254879930d050e0f6c7138543040207a4a34855d273202ba30bcdb704663d820f4c00903d21694143809521e64c341ed8e2707be07142a18201221e012c00885eb03da149caae91d105da185c1e68eeb093e13ca30bc09500124c34a9641e9850e02548798009261a0f6c71385430402443c00892a30b72185c2c58eeb03d1185e04a90f300124c341ed83df038a443c008854325464acc2dc858b19ae185c65a8bb88f9f3d441168fc08993005c0cb8199008a2292083c1bf099102560048107012a1a86204916687e73c446de8239201d0a9e6a0813b84b6363a08ec4550239025600481070b5616942f58287002e177c09d81c527320f6c713809519220c7464a91d111a615341f9950d054d0fce1b391c2854f05d4a68896312c200dc6a041759c8239f4783409582760f6c04a82871c4e153414485df2a1a51a446783571f82337c7da4095850e002409d83db1c4e463c08385ab0b4a17ac00b852717b6470ca3482890bbe233c1ab80948277002408385a50b5a0a1c07380e50112022c153925d2332087c88b8d9702ea04ec20641758a2e005c2cb86a102ea0fcc0e390ed061a0db2350c87111ea071a09dc009050e0a9c71383d7091a466428b925d222e022410f808b01ca039c03a81070b5616942d68289002e1a840e38131060e0c3409d94690c62416c1758a1d0fe6539458c413b80120a9c1439199002e03940458089043e041c203925d01ce16b42d291170d42071c43881410276181c18683071c4e145c2d582890b32177c06d946921e218c49a3905b05d626143e78fb51dee30c460846a18a2e05d425d802d02de43b2302c1bb015621c2153c009020e16ac2d285eb050e0a2400b85df054e18148e186a1117e158a302c0091926181407280e7020e16b42d285df051216ac1538c95002e02240458ce3114602ac2039166914706ec0ba860906391d7605389688c0b002400b82870bd6041c2d580e701ca177c14485a5054e1814a34875c90fb229462a475d86ae336a302d2132386008c0b986a11a2225a2153c0171142324419583571ea23bdc7e08fb50aaa08b466f410780120a9c2a08107070617ac00b875d0b4618123aec009054e1504951875d050e21f4a869285217921f6083838300120a9c2a085b919ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc90f8293002e183407280e7011212bc666808b063e0f542b986310d1a459c36086ed061604640e3468d80ea3c8a318c017049600b44388d888ae73afc20744719ff23dac7f5900508e215ca312cf3720aa098473646179922337a306c53f0b1a4cbc59a8efe8a7b53a405581bf199a0d641ab82930112039429f828d166a0a045f991b9256d06fea34829281a719fc33d83d70092151404680d30c4a18043dc40d3811a019470880d3002e221c63a82810b2a06fa055c0ab06b2128435e40ab815e02ac30693fd06ad12c652e919b151102ae055828b096245d4055828b015614f488e83f922bd14f605784b10156183430b87b7002e14f2316ce791ced14f690f83fd0bd60d5c18f80751dc20bc418282a50ac64ce4760887b0dd637b429e46178bd60d5c3db80170b5616947028c911af6312c58a8ee10502158c705460d815602bc1a684a109fe06dc14980170d024bd42e38e6307ae191c324854110b6149c2c688e28bab3e7c8138f75013e407a291c9e70852300a28fc5ad052512c6055829287f301140c8818f13bd0e2e6198a730ec230120c6c18d180d046603a88c7091a04640b8863d0716301456d8c0714c63024a048bf8871701d41fc8a7b14e629d4512856b07150fe63b08c4110ce2d621e5c3cb07f2123c2498a6687f329b42488c1a8797307c5348495182d088624a8a2a831b298c2498c0c823306ec18e8273215a4662055c6310156005c291808b0112039c0728009063e01d4110802d014a071c08c88a911220b5ca34835705ea050418393872186139c8b8930f091a0f543de88c70ee65454493411981ce0394055808b011202bc0048119002e088401680a5038e0d3430b849f07960a34125926d29ad02ae045808901ce039431688a920fe04ac29180e5002e0224045862d114a039c454907f005a02ac432889100120a3416b83f906ae0c2c0a0830708860a04371860d110e063486143f9802e0224045862d114a039c45480e520fe00b40558891015e0024146921f069a147c34685d5079612c41fc840307ad18c6a3483588bab145488c85d48a4718c4045808901ce039400480af002e22a44488865114a1c0c3e1858d051a09dc291835706b20c2c2738cda8a4741fc00b8523093e47d41a68c548e07022c044801701ce039431888a920fe00b44489319114a219405780ab080e0f5c8fa868d06ae0c2c66d468d893e147a318c08b0112039c072862d28d2046600b835706b2046411094d68a470f5c2918541130118b60458089002e0394073946906b208840168357024e0bc418181c7014e3b8415d80af0bf20f540ba887b29a21c0c29e45f981ce13fa29ecf091dce3b5c04f8f0a8a3f005c1a682210eba00b20e2c1150226284a057c0af038a131e1459175052512be04588a920fe12ba225c009051902bea3480ae844341fc9f082f0838b02bca348067011a00bc8998e110f6e005c057865b07a60f4418f82930bd618b4835835305763b0c0e2892d2222131c33d8631044238242a6851f1ece3c9c473846108963a8a28fc65b0a3d05ae0b581928a3f177c27b84ff09b606cc776836d1e520e541d48cb10f4a3c4c7548fad200614f407785f925fd131e708806707a20f4c3db828b052617ac7619111002e071415d906b011a00bc2cc868105e2398c28f86490572341446982811dc60d942638969099a072432d90c30d193ca678388e79fde3a744738f60925b24b411092ee8c5b19341a6862d2ae21a042d685fd258d31a66348f128d1b27ac5ab8c0515ca30ec058886d11b2542c3468a549e4f39d42308f0698b73ea462d8fe88ee70aec46386eb1de63c347898f071e2e15ac3b940af815e0f4c91e82929e47231c3758f1baa2a3faa493c92720253bfe35f8d7a9ddf176ca564d3ba5ca41da579cd3b2959046618193e11e46071a057c067001244cc70887b7002e0d641ab83d307a213dc27f81b71dfe046426d80af0bd616ac2d284071dde38146458d7b15e62c5414040af815e103a77fc0091dfe3c6697991e715020a2a77fc3d309fe06dc0d98067001244cc3db835906ae17ac004828b1dfe1b84184830506e24ce41404eff8bd62a043188b151dc20a0277ac1d119413bbe2d58d389ddb16943548c94887f06ec21f4eeb8a7e3b0c3188d390caa0a1a774d07720513b8e62c92a320ee484276dc5e50b093b6637a931c95e72bcc7134ecd856e51fc9bd4ec789da490a762c04122b1386e9f0802c987f42441e9922c918f31246058a79118e30fa66dc0091c3616da5fbc32d17ed262e4a588789237262c48d846919b5321e29f8cd70d7e16ca4c2c21d0a4514de2a985f5251512fe9c5851d190d0ace25f8984820752ac30080ff820603fc29b82b29d670f8c1ff4ea7a8fe5572221c4b108853a660e5944a9d2f1bd40e8944a99a72d545ae8429138925b64b68ec519a63a561a1947699a7334c5a84e89aae20892743c421083e487c0db81c129611ee63dc835286670ccc19c8a669cfb1b143194e7b9cf6165a6f9c0431be535ee1c18d7a9c37067c6734c8d991a1bb25f9c383112e386c77048f388d623ca497c5150a1a14744974befaa762fcc5f74bcd979a309a73dd21f0eb139c6023959101192c562ca8b1504ad28f601e8a3c9be700ec01f8df29cc71b843404e5fa0163fd47248f471ff5340e2078d030821) (ReplayFast.packedGroup 6 0x114668384511a31292e11c8a4a9553371c6838239155135fe4f5807d14e5354e06f8e029a6755a488a4d21a91e4fd268ad0531a29346678e8f249a2b40b422990389a0f3cec7978f1e9553415c819845720991cfe39f9010949754e46e284531b9124ce03e8a4a88cb0b5c499891a88a311942288f3483c72ac45538ab3156a078c5544afd95fa06ba42aca3f13ae2ecc58d8bb703a215ac37a88549a0b30e470c8c3713d62d5c76c8c3295fb2bec57b8af9136a2bf43778d1899fb3fdc1168f6299ef3a0c7468eb1013e3aba374c6e10dce1ba44b949378b1624da07fc0ff0569337e1a580aa926724cc9364cdb9e2239d40c08e02999b07446784caba0d60f5a649cd3704763832159c1410cae0acc9164ba98fe629041a18ba894bb324c60a834514b9320611a823b1e7110be2178ed0928702944a148fb8b2a0d9c47d877498d731e463587f288b333f422c8e551cb530961ec9556984706f41b64c1f939e27444d689c9138e33cc4e54bfd808200dc6aa47c1870237e43e04b418c964f5a070c0e1151b12841ef485b951a299c19b8a42863700546fc40e181c2438c18d86268f9711ec3d946bd96be216c512431b9956038400b85ab21c60cac4b68c2316820c6a070cc1f184a32ac2f58cab1aca150c1018015266e0d2435e844b183e0024250849b07b637e41db80e122e2305c640892681c334e45fe8c810f9629cc61c8c3301c2037c6504c1f995600242ef90f10b5a54f460f8349135a26644e881cb0942126c4e789c713921bbca064cc5936a27e426989fe99772d145af8a2509362d646cb8b56995745d4871828a978713945e1431b86560e0c4b680170b5a16946118d7b1922474415286a90636136ca3e4c8191ba355c1178e8498b7112c6fd4c4b8b2e1032448c3671121310655680b113890a2600b82890bd91a7e34f9322984b00242ef8c1f1389308e00b8627065616943b046058382181260fcc23183e037c6d38cab1afd307e69f8e33006e307c70a4c239b62037c71d40a38146071a60fc555183d30868e8955d05d9307e71d89631c65305eaae86bf11560a1a5fecfe71ebe08cc6da4bf39c822d267c7825f1fe12d0615488828dcb1b949f24021826a008258ac8350cd92b8677d8ee51daa027c77e4a899b6a0b346a94a2996de28a42498b7494df1ec400a8c8a90672d244198a67068a306a52ecc9314c925ae4b582c9057e35a24b5cda3057a35f24b3c0bb041d105e06c907e878f002427f81e1098d0d261a483df0a82105c3439469002e22842c690d105160f1c1494349869224b691e8860869321a420b4155869205540fe492b94f2267c2148a70924f2b9405889ea878f112c2f584ff078e341a491c32f14a122462ca86a8882f22440ef90e3082e0a2a473d3e10569238e66b86570799224687184c721c60a4c14585d11122112c00b85a30b5213dc3618d7b12e613fc0db81b309ee438c14585d107be0f1c1ee880d05021ecc0098bdb2671224644890e3052617ac27b88c711c64c641ef48e3a1c6238c4b688e705e5238e47188e7a1e60f7a471c3df0a8210242dc858d0ced231e2258cc09123438c26348679d1637c412f8eaa90cb219469f424f849e0a02432ce3b04723802159c2b3038d2176648831a8baf4ba42eb82808f7b176c3de485b86622caa3e3ce492016097c7c943c7802e0f7c1ee85410ac241ac71383c71d8240a404a90768f7b035c14046bd8d7a53ec11d822f1c3d094e1968bec84a309cc3dc828b073a094c65d8250878f0f741e3906b12fe425a3dcc27319011ece37688ab0cb11dce0088d328ec3324418b475d801a3452387c28b0526032c1404703806e01fa375c92324d91af671d8d3f0466385215cd3e105711a3669090288c63167c378826e8c4b0a14713461799ee38fa306d33120b5174e4c987f28b2709dca4f453d8ba64392225c37f089512de4b38ef689634f8415b43859c623bdc1308fc2840f4efc5ae40ab840e48f4055428d8f8e1f243b887a7074e316a055c207015643cc73842078156220416a81ff040e0c7c1e984a1096e0a3407380e500120a2c246838526be143c879930d00ea126c9808001118e0e2c80384b50bca10be89d8ea8851b12dc07380e5001212841ab80ab07a60a2c90f848d070a220416a82bb26be143c28690f303fe081c986831f00ea103c20883e1099a15cc8dc84db28a615bc66e8023198a0db4146844302620004217853d183212c4612453d896a179484644bd84be393225acfaf1d56405c7f88cf9096a393a25bc4a101564c3414992f312d512c6803861517fa29bc5708c2110ba308a217c7911dbe10bc387879f0f2a12dc5a084b0896f29848cd8a9a885f10bc2f28a9c896b016c7fc40ab8156112e1c2828b88960a2a257c437125511c6a769012851b050491681c7088e12d425e840c8233104420784b70b25034e13b94e8815f147472c40ab823202ac0048f18815702ac057811900120a2c0698ccd06b20d5c2e8853f2aba3bac126c5d1002e16944698c91043a158a08cc0ab015e0a4c06d80e501ce022c0df835706b20bd416c80170a7a183414687c3193604641eb8545049a441c3d9907309b64d6c257847129da54549e2903d208e385a126c017049a092c30b44af81b6441c312900b0bca397a08cc1bf06ae02ac1ac82d90a7a1f0c64d828d04ee)) (q (ReplayFast.packedGroup 6 0x37e426d889313f225445588abb15662ae455a86150c7e1bbc61249518a2206bc57b895115f527e64d685111369224e59789f9112602c422c8b3196ea2ddc6898b709127144444949f993f214444e449f9835e27fc4fe89f713f21bbc9fa9203103a1f72597c14306fe0d6c0bc81c701b2104c59780010136307a597c51109ae026c4ff89fd2932274a288cd570a2210ba449c0b11125026e1bc80b11be2121c7208e2f013639124a8c07d1de9224e6f884871a8238bc03e90da88ef224c23b8c9c85570f6c1ef837f06964acc2f587cb0b72150c14283912546399c24d93870f66352c354895105560b5c6f242fb835e2dd45978b6f16620bea733c3db07be0dfc1a592b30bd61f2c2dc8543050a4a8c83585df0936352c7338c4110f6393472087011c05399e1ed906b2a191f2e2c487cb19ad238e1c192a3221e150c00888e30b7137267478305033528469ba8a109453489c8d249c3844228a24ccc48d1332270c4e34b3f95662d2c59f8b7c938726b44e8947b138526de26789b69b47075492380e284cb09941ab4caf995e0bca6cbc6f50de22c1a66dc23719b5359e2508686990332046f382371aed314e73a8a7f9d16096c6f849858fea14c48e5467994fe2a2c21489a0882f4d1c20b81268b634a7c2d8867919ad183630684b6875b0e0c76040f981f20eb24bfc0090b6917662ec8984919f0d0c6cb424f86fe233a067c0cf049d09fe2c8827e8983029c260497983e2314a04dc46b013523c60f7897884230b141084745872e1d12013c37d004d1a9e0f9897e823f1a9c08f446188c223c267bc49327b9251e1cb903082ef05dc6b345d58baa3942137c26f10c1176e2ed8423878a108a2eacf9b04b63c5a220c4b720de416a137c0d704de1394921851e84df126c06b8947057616641499219015e112c14787fb21c6490c32c826721e2101c26d84091d6a41dc22085290a863b646d183d3223a0bc46e4826f2a7e18b47428df303fa3d943a585d519ee1c7422d92fd203109be1379541074e1e9437e8e6719f9368e24d828f05261fec8718ed908820c7c1ed83cd0ee6368ca9f8ee39d4a27226d1d50d04df368c5bb8b7115622dcc4e386f504dd3b6688c8e52878b0f140684e6f881a0f3c20f4e6790f637b499f8f0a82af0d140ab4e5b9c823d947014dfb9d06114c2434df79bee39bc22d8e6695fb42bc8518cb2928f035c8c8829306fe3b5c1aa849b24860784878840709b610242728129051e02bc83b844715fa1fcc4a3842f200e509c6fd8b2695fb22e41808e5b2a7e06bc57e810f1d0239d41168ea89cb731e472d8ead200e043c0d74e5b9cb626b276bd0e305253b464ac8e309d4b116406f8d569a2b004c83e49cb9d263efc0c08e3081af272c75289cb01ae236c2db931705260dfc8b8849b24861fec3b9911d0d860a3c1ed8eef0f652aa61fc898f20c1292e302831888a311445548a4b1a293afe2c694712385272e06b929d11b616dc3df917105260dfc3fd90d12486126c14784410cb2335c67385b504f615042a18eaf13953726147839104ee09d47588dc90cb211fc9f24ebd820a3792758c8fb0dd934ee69d87bc90ab1b0c3e58ce6832f028c6278c5881af035c0cb812881af035c3f9829321c60c7c868849b10aa275a223c60b0882111c64d827902013abea9f8e09988211624a3c9d9179610a45de40d78b6e1efc8c888b9096e182c1aa80d7128e424457f40d7a32212dc45c85b706aa24c42da854111b60d64182830301ae1efc180860b0936334ca9f89ca81af0dfc14783910bb6035c70447bf89ba1efa13fc27f286d028e49b80a318b1065e8b885b680e741748318073032d12de25b895b9546256c73a4ea5a62e34161eb83df00ce44ca551c2c705923ab24e5cd05035d215651f8b1b00fa2152158d3e10561259e5068aa315662a9c0e88966939326b44e589bf139e26644e484370c82360a110c22116f612445184221891e088274bc56b18693a3625090c29d0736ec06f8e4699fb33f47844dbd9c96037c6de4c49a18e40a414045238a46302a261c015009a5332083c517020e130a498c383060a335a243c9311ca1070e72a81c324de121a4a3cea5128e3c3a617cc2f13e610a462440d5a0ee389c06a4d07892618fc09b936708e90dd668383751e4a14b47904e7989262b221c0c3811a2e2fd2068c0d1084939b673689fe9cef0e041584423805a03442114e718aba4772736c7b513d1397e31f8c349cb72adc55c8ab1141a3a5c5594e59933227444a689cf135a39644e04b17964e2a9458f84d5143a4eb458b4e5983961bbca154b178fe626f45528b27162e1bbc0e6942a90fb048c43e4e55931625ca259d5690965394e77483da9253145c86689289a67111469982f09c9341843b940d58842107c06a951c9c3f01b4183943c9c1b06f40db81929c170c0c1828e0986d2144c0e34c23802e0fb47298c2321d922de302831c81a3034445b4dfb8ad62f726e4d3e10ee9371e2e285c31619121e37484869b8b0e0c13c830720c112ce89184b31d7a34ca6d3c16110ed368e4e78b6b08522e1261ac6f527563ae2609cae5172627ac61a8be71866558405d8c129b1312ec0e34d198cca3f7a369c2d70da5088e83582231af50da60e38369096110e623b84389a0f0dd429d8531207130ae6158c45085227ba4c5c6e31315) (ReplayFast.packedGroup 6 0x112c2f58051261a337c1ab8e11050a496c72a87bf22e2322c88e82f1052a3abc609405187b617ac22580190b5a16a42d1801700a20d5c6488d7b075a339c34d8895131624a404d82d704c9026e48d819915ca29cc4f587f716ad014600b80190bd6112c2d185a907b60a147138e5506960e4424685ad063e014408581ff05ae51c43df91712486065c3b984cd0d8622ac1e68431016e54344e481e31da60734ac38b0b144a0df45144051802e0f6c7138e5506960edc246831f01363b0c02882f110aa157414a8eb108ca543417d409b87b6389c1a583b7091a0c7c2cc910f05aa0044009801528e2050c3df91712486028c21c8179099a071ca50841302d6041404d85111c11026e26b809b17fd05ae4fc895103c504164e4851113ca274c10589271c2d03466a082331c2d016e0ea82148033006402d83588033006466f835700b7434400c8e11020a47d400c810506aa0bd405582850f6e484c2f58391089638441e9848d261a166400b82090936490c6fc816b1172016c0b68cff1652034462c8e0d005e4c1c58b953f06e62b1a02dc8b92486166426d82ab0002016a0b6c019261a041410485eb0896384424d8df90156005c1e987b707220d54921816b11720a14909848d0b324acc1fe8177032605b4155953f176105de00088b909da05dc02d8b1682d717ac182893126f6066c0b591d10ac623420b5c5eb256605ac276405b90f6550467e95431bda3bcc7018e75197e016a104c019020a0d5417a80ab050a1edc90985eb0722112c70883d3091a4c342cc919906120c040328517254608240b588b9011a1fcc01783691c3e036426082b3081a12ec303826306e60dd45268a4719e62912131c7f315a22b245658263158d0dd645c83730c5a1164088825b1d150dce4ec80b1130d0da628b850b184633fa082c01901560e442258105008a2b3c146c0f92485041600c80ab050a337c3db92130bd60e442258e11261a0c7c76182f1119a04144698ebd1d8d04162f58e1108964c341788775052a3b0c142925b05761edc909837507a6177c2cc85150ca6158c22486e122960dcc9108b2902ba3374082953f13922ad44b34105820a0fbc4e3410590f62b54146822d10fe0412146c87b1bda3c4a082c87b045a3444aaf83a680a33b0c32c897c803300641ac805103b20dfc1aa83db0bd60a147138105051a195c1e0898f0792326c47086ed01b247441b4428da1e20a148c883df091a0f6c2cc92a31a964e1ca86828d0555041602890f107b600641ac8051050a389c08242ab8fe62c9c5908b23163e098e3779427039318fc61241058bd607641bf9191122604149bd80699172543458d4051803204a400c8359248600641ac835507be0f6c00b80690b4a16ac2038c9109361a3426d8285232201441bf80170bd6325421c81c905560d9c45c950d04c50aaea868263051b31e42ea4263963e3a944de41c98d52470c30488b680d300641ef83db09360d641428e2709da4a8c2668355232216642f58d4b1b92543472c8b1718f2121a00cc06922be01a4155835707060bd415d83df07b6177c18f8017003207fc16b877306ea126c64e8d33039216942d58c9104ca40a4209826308a226646fd873e84c70a3421541c9891a32ec2288d7f0715006603482ab06ae0e0c1ef83db002e098c2d285ab1922006424d84fd04ca06cc0db82a9054a111446986cb115638143548281220e131200cc01705560d5c13185ab0b4a3244034838305ea0aec1ed83b7063e16648628e270ac23b842e888d3221e004c017840d003240a427e8a8107da55a40e4868b1236261c23b8cc50162285457b8afb194201f41f744779b7a39b200cc3c10032310a131c06905560d5c1ef83db04c6126c27e81b708ee0bc4222891b2a1a2d5a23bc54311c616e42c5843084c70e0c1848ee10a8616e42c48c9480d301a4878801705560d5c03485ab0b4a32441c183db04c60aa415286cb09b6342a131c2ab06ae01a413180170b5616946488407099a0e0c1ef848d07b60c7c2cc82f10ee6126c26d847709661bb4346868b2a1a315c60f8b3f090e3a0c1f78615086e2e021f7cb311561098e00b82ab06ae01a42d585a51922101c1c182f505760f7c1ed85df063e16640fa910f05aa43540088015005e11dc24d8e050dda37e4346826720ee0f34873824304c6355c2178e850eaa14b48034263930e098c3b1879d09162b7405889e880d30aac1ab838307b64a8c1f787bd00d20bc418282a5270e17ac64a90eb132101a61ab83830242048c44986d300d22aa2449c357070606440c788c3079a4e1c1458dc51a751ef62a190d50b7238342c5843111c50fbe95182ab06ae0e0c1ef83db07de1ef4182830309da126c27a828b192a431c6c447bda5460e0c178849b09da4d1c3b98c9d079a1f9c99c828b20ee1ef41848c8c87df4acc1c183df07b6443c2a18015272216e42c5858909da126c4718df907dd0aae92182ab21e20aac4498b2f05ae0f6c1a5906b076e0f7c18f849b2a1a0a54246844505f6136c7714b2f8556224c1a582bb063e0bc487883db021641ac1ef849b09b654344e48ab515622aec5068aa7199a2ae255ac0b11cb527264e489c691270aac2d5834b063e443c16a90d50722490c878801707b60f7c2d5801108ee0a140178015002641ac1db8599080e126c266837f091a))) (q (q (ReplayFast.packedGroup 6 0x29a4349863f062e20cc1e5861526510c5e1a083450b7a170c2e28a5d146a41dc21183f71a750a8e0ce80cf0eaa2f343aa8627033a0c5c19f8755051600245f786f101160c7c195896d062a022400b802d01ca176c52e85c310660a8c8ca8321299d0c5e18b875514da00245f7859f0de2005c044808b106638a456f8321914a139c92943178eaa189a151cedd152613c4349879f0f2e1e543c59259091218f454c831712820a541af419d8eaa0cac4b6808b063e0c540448017005a092c067819d17120a8c5a1424b84960a2a151ca3116a2074c18f832b1dba2dec278813700122fbc378896d057601d4349838f0f361e5c3cc872d0fbe20742cf88a70c72088415184b322d616f42e1870f06422daa259c6f1102217042a8925885472dec51881370be617d42f88473096612348618ab88443088423494e2833b022c18f8755065625b418a8089002e00b4067819d16a60c7c1958edd169618fc278896d00122fbc145859f0c5e092c0fc8b3884970a8c12582a50dce1b8ca33462f801216f42e1870f168e0c8605490e483f31a4c37a9259103e211c2f486670d690676004875517de1bd4045831f065625b418a8089002e00b40678edd068628cc515863f0516167c0ce870f0546090c0548a2103f21a4c26683210ec628341ea923e833b3b7451584f106ee1b9c2de8317052a0a94510869324b220243cb878d232a06741b040cf8eaa25b4004819f019e07c438740cf8eaa25b40cf80090e1e0a2c3aa896d033e022c18f832b062a022401680a9019e1d7439f87610c5e0baa3b1c40d0c4d1cfe073808b063e1d54195896d062a0224016928918e20c44054923d0eaa25b40cf928907aa37f439f475da61a43cc39f47558116022464f473f881e189a381cc4f18e10d960e3801718ee0d946388e5c8d0b0d3c34246d58be64d72369c08715fd1b2e09b81cb09a2093c088917a8d7343fc6648e888d531b141cf92b32546161c94a868d8a7e194c3c1431b86361ec2329c58914a50a8e011801304960a8a327c2d50602260a324c80d09f1191e16588ea8c6714ec01a82c9046a07f20d0c53f0342518c63a86328c13150420285b48c07037c6ed45d580b2481a2c8c34f051515961a6897685f71d7417d4563843e337cabb455987aa014228ec2bb0fda22e210cc5550f761bf43868753101608640fe83250c89145e42d8517182230c228bc7f306862eaa289c1d70116022445444e99c3e361a0d3cc37185210a44f54073802e01ca0c4c1a701ba0622254c4491d7d03fe70580fe86bb1b1466042d78942359c67288a0849f058488f41a98ba2518a0b4d3650691059633f90e282570dfcaae864f248504860e984930c7e0d0c95f40f989421a22079c6830bda191c32488d2813b0d0c37a863f0926171405d81d106fa04dc27894ef21c21e6c3cf87970e5a1f7c0d8880302b248dc04e84a901e60d7403b807b02c903de31f8691086e48dc3ee87df0fe220140d490ca8097490c02580f7002e03e4090888d03ba137c0b480e881f3012ca6280f705060b5c9a38cb901ee07741bf804b024e41fc07280cd0ee64d1c17094e921a2126c07b82e10506002498c83db049e0f3207bc04b03ba0dfc00480f902524d54095907f01ee0a0ca2984e90b6e07fc1f194e889e7012c0ee837f17bd135e63b836b04b21644a39404b89ae0114141804b009a004c00881dd001213cc867824f08a1144623b86ec849f0dfc28a855d0ab20954a74929d2432339c12744f3809a01141ef44d7808a01341ed44c5869e02aa260cdf3147912ee1c3828a89732a9458f8a1d16422c8c08884371d4512ce69686a4894f323c65e825b19b110f637986b88383159430e40a3883e10940e080a287d7160c253843d20ea0faa245c2c5274911f6139825123dd01be23e806e890b005c6bd83568277350409d8d6c8457094411540f5a10a404a068cecf01a2097c07a8f96890300248dc952d2432114223cc50b08a111de2ca8254844f1bb4184822688cb418c8848c7688b3075c242445189360f3220dc559083501be0378142887f10fc63b843f244511261818365038d111623c93008873474444886ec8857155410c43fb89021574301865887df236c94e898c87db1b5433743e3a86e32dc63b4259814a144c2ca825887833cc4734826120a10e9e6c08dc31b4a1fa46ce438b9fde3d847f98fa90fd23ed21c1cc811b650dd622c8867200e11ac5a4424f849e310a1b2c0a506ca4be425842b3a7c20aca1b9c2c520290da660e8369207214cc81b43698a5614b481d42fb806e493c38142b391ce51fc0b642ab8a2a147432c83e2845308a47b8426596362e2c5d2820b10f5085625c83fa81eb03d46c742098a724c6a0f1c6e1190d070ea7487b92a1903460688e4c833717344a541978b52168c27983ac82ef074c0ea89a082db39dc4a24019803205b413680aa82db2a3400c416b81562a3204dc6c52485006604d816b0d8a006442f416b80324adc04dc26f003317ac225801901361b1460b83db020b490c055409b918e0062028d0d1015500662f580170032014422585a90b460d641aa83911922339c27e405180a20f7c66f8cab261a341400c85a90b46005c178809b0bd6070a04dc0511a0a0f7c98682f119be0f5c0338019193a39c4853844b1c221dd2028c0190b5a16a42d1831f002e) (ReplayFast.packedGroup 6 0x161471b816f1bde41fc70e87f882df14bc656846b128e1eac2ce8704811f033c3fc81f1019e112c04f819d01ce0394044808b070a22049b282ed20fe00b4047838b019e0e14440809f26ca0bb404582030a52112c07380e501b600f41d587af0e2e02d40bd944e814f38ec70a8e391c66185c71f855508be32c204fc8bf013e067406780e701ca022404580db014e07e40b78fe502e653d20b7c0e501ce07cc06d816f1fae3d747ee821da67e1054653416f81ca039c0f980db02e605ba0f9c1f3251e02a470d416f84c205ba0fcc1f31c7638d46478e3d1c2a17949f08585005a02a471b417383e6039c07280db089643cc9f0802d015252a420781731c7638d471e8e151db638da0b9c0091f8605cc7ea8fcf09c63f6a0b9c5e526d9029e0ce930d0f9e029a098cf011df63b5477e852f0e81029e05383d501ce027c067844b011607cc04480e527c200b4638800902e64ba446d853f144a00245ae848d0262039c0728b57088a358c213952f168905ce053809f011607cc04480e501ce112c9f0802d015252a404581f30112039407393e1005a02a41ea840d18e2163400491b909b6126c2d98703062210e413b94a4814f0a641eb409f81160224067819d02e6027c1ea80e7014e102427c40a782e6022c04480cf033a49fc04fc0e501ce4c3425393e103e600b404f80a70a423bda053c1f327c200b410e81f905ea088423789691272029c1588fab15c1088610e82211e023bec76a852f15f908869c9825b1031087677c825b1f0907e60fc8f011df63b54297893b256a32ca0fcd39304b61e947a18d091f0d027e28d8e011c6a388c70a8e33013e4e4c71b87a5014e1bf438e90af127611bc17a8968834712dc3f9419d81ce00240ce83930f8506760b9930d019e19da0b9c0cf0ff105c649c910a82df3c0c7008efb1dfa17947a3416382c650c45524163821e4eb2084c0010b3e1bd42e2869303f2198443940cfa9d61d54045808901ca039c067810902de05c41a281731f42058c0048bef0c4e46e461388330de2167c71441738eaa022431380e709ce13220b8c08901ca033ca8c8171117e10920b8c0cf0eaa05bc0b180010116022407280e70212189c0b8941514d105c60048bef14ba170c536863f237233b42cf81f882c705bc045808901ca039c3aa80cf002e25b4195928906820cfc0b98a19114a071c438825102c6067454c41638eaa0cac00b808b01ce0394944808902de0d0419f817314320c7c0048bef12da033c08481711526058c37c9171154220cc2cf8437099e24420b9c16f06821d5419f808b01120394073831f25120cac0048bef12da005c067810902e22a4c27886f906f245e43cb8173005a21c444591ed0c7a195454c91990d2a200c2e18a85243e0f4c27f417380121d545f7808b0112039407380cf021245e43cf87950f2e073c0af816f06820cfc18f9289065625b400b8171152613c437c835b06f205cc54c9139026206c40ce82730b4202a47438a3b018a29720cec9410c4d05ce3c584f106f20cac34a90b9233a0a5412181730c0a0f84255883282e70cac944831f038e0c64053863d01aa200c2e18a5c82e3195c84b814111160a540e3913902ba229454c8173143105be045808901ca039c3aa80cf0212005c4b6800917de0cac944831f02e2288c0b78a2b0cae425c0a0888b052a071c89c815d114a28b450681738d2a45e490a836082df00243aa8bef02e228c4045808901ca039c0678109002e0cac94484f10c7e0a2c139821d02e600b443888f123da28b434a829f02dd05ce5188173141a45c4519859f03f2170c51391850c4d05ce0118a2322f21e5c0b98a270bb6189a0b9ca310dea0de42e188030c4e1a544a08a2c82e30a2c3aa817316a2022c04480e501ce033c084800917de05c40d181cb155645c48618b5307a6126c2cf921f16962d1c31f85c303f105c606780090f861d545f7817316a21bd4045808901ca039c0848379002e0cac0b8813110e205043028b4b09e218fc313894107e22d345a381630d2a170c84488070fc210649fa41718eaa005c044808b01ce039494481c702e225b4195831f1f460a2c0ce8447187d0676045808901ca039c3aa80cf021205cc00b9289038e05c45a68695114a2aac03a8b4b13861b2c41941738116022407280e70eaa033c0848379002e00245f7832b063e0d0c37c817302ba06ec0b888a517022ae4277869522f21e6c3cb87df0f160d8414a909706322dec31e8655026e200c8cc85c316d6487c1db89c308e905ce1a1875500122fbc0b9859f171246e45af41738eaa022c04480cf0656039c0729289038e0c34189801703a600245f786f90686042418f87c3071e292c3cf83e10f2a05cc5c48c830686466c4378b8082e700245f786f903a60e3c3cc881d0f361cb419580e701ca4a240e38141026201d434991c1114e08844194109821205cc5a18b39068628820b9c01712da002419582a5127206720b7ca23146628b4506859f09a61492084c01712da0cac94482a3054a05cc016907f020205bc084417392da0cac152800902e606763e1836c819f1d5400b896d06560c7c044808b062a00b4125819d019e0a8e151833f068a2fea151ca5f06822962067c19d01160c7c3aa832b12da0c540448017005a033c76e800917de0de415186f50ad60d141a08ced0002)) (q (ReplayFast.packedGroup 6 0xdfc152929d0b6e54d447a81a106224344921849b1bfa1aa41f783050ff601a2188c37f11b643cc8c8854307b60f7c1a587cb0b69068600780e9019200240d083110cfa127c66b8d27295e2602188c08907ba260465a8cd6854b459c20481dd001e0a941ed80e901921202160c7670ef2215a138c135041602ec03e863b0e361c643bd876705fa1b6c13842b18d9e0fb20c9c05903250a7e70387b10026005425f424f89a2093a00fc01f053d0a9600783de82d34c940b442a3809e130a111c1ef044509362d5824c853f00441e241fb867207ea14cc6e311f5098e29f8efe835712b40d59236849731c412a4241839607340e7899c84531394921821d0a3d089e6fb82271d5a1154735422788a611a46fa422188a6357210ec00f2a4a1634a1b8219801e548a0fcd2692aba180413b8ebe83e7126c62e41f18a8205cc29e41a18b0e17720cfc1d3259e245204ac541012906761148f208327025c01880df02624ee202fc22d0a62017c10c933e82e3037c9de416f8aaa26120adc0df010104fe172812922e24b0a098d0810dfa016420a8905077904162d58d1f11a504060808a33166e0cc45c4410182022fdc5504101868a0cbc52b40ff85260a2c2e8828081cf112c1fc40e59d76064a067c4cd1c262dfa053c41f04fe108204dc8631279022e6da82c31b3502262a083de805b14e4310400f805a003c0558009014e16dc0ad80e7001e02ac1bf802d0012029c05780e501360a0c90c919919be022c044801705322f7c28985b7019e023c64d9301069e4c3409f851d0fe6166420690e52422123426d8263097254fc5e38bcf035e2f2c5c68bc9177a04dc31f86f103961a446d340cf8dce161c2ee8ce327120f4c86840a7827e003c055809b19be00b414c801705060dfc07380e50112022c00484a902e2029c07f86e72a32338c01180cf1d9a040446040cf8136039400780170116022414c802d027e029c07f86e701ce546467180230b7a02ac66f828306fe12a45ef8513069e4c342cc80cf0012147418e8c9b0fe618142038443083654d41eb83f7091a04145e38b1f179618fc74b4105aa7e12e207fc6c3261a039c05580e519be0a0c1bf8bdf002e023c67382270a3a195c739865126022ec4a9f8b1a814f0414007409b805a4c34007801701560dfc07380e50112022c004813102de0d4407f80a705e2026c95b40a780124f840538969033e24e405782b882df003c3aa835482b7101c921413f801e02ac016837f0a7e04fc1a88b35198200b4007809b015504fe004800f01560dfc016809b034104c60079417015500b600780ab0262220415d808b040614a416a81ff01120a0c2b193250bf20f4c14c802d0b2e03d60008bf310ce12d409f83950f4a056c07a825f1f223d147cd8f8103ce17d40b7415b9c8639447268e2f0a6e389209fcbf3195a219a016c00f01560a0c2fc813103fe220466f8299081e022c101850f264a0dfc07380e5011204fc24d8b57005a4c041ba413f853217e41e994a9081e003c055813111020d4466f808b0406143c0ff80890506158c99281f506fe033c07380e500ea00240ad813f172e2fb424d820b18724c04742413f8dea15ac09f415b972a30b45f5820b047a452486f413f891a09043af883d275e19d431f849b17d104c62fc8299001e02ac141837f01ce0394044808b00ea0024a748597081e51a424d802d19be2f7c2898365060e04c45098aeb155a2bb47108ac315ca1bd40ad413181b604c45128b5f16b22c6c5ab84831d3104c6663954109820eac3d387c91e3610ca080c08f0606330c44d40ff90fa513a053d3e10eea24e44b4409f83960a5a047d1d101fd00b600b8f050e0624e43728cb8801f039c045808f001e0f54324400f819e3f04047930d013e067406780e701ca022c0078e2d0a36380471980a71ec9003e047930d019e3bdc04f80cf0076096c7d28131045a003c047930d013e033c07380e50112022c016810127263d943d382c30dfe112c322865b027e3f641e98fe082033f341e98fc6805b04c4116808f013e033c004848d005a33a47c281f10b1a07cc7e9853f265e3afc08086bf138609dc4b941f385863462016c131045a1554047930d013e033c07380e50112022c0168f6521ee0aec160865b089604fc5ef8e9a827f0aec0048e7d0992421ca5f4131801e023c986809f033a033c0048e151eb63b547a58f5507a60f447ac8f53027e00b47af853f25d246e4997402d8bea0b0c332845f11c9003e0ce80cf011e4c340078ed519aa0edc07380e50112022c06d8131005a3d5c20a82992afe3d4a098ced50262385209fced50263096c7a1400f819e003c71840a7991e0aec1608bdf1bdd003e1db808f261a027c06780e701ca0224045800f1de2029c670802d04b63dfa053c0db043a3e9a007c3b7011e4c340ce80cf01ce0394044808b014e112c0168299001d04066648920801f0edc080803b00be079c1cb813127263f3c49e8fc9012e4cfc3dd870d0ea604fc00741318f4a1bf499f8fb882033be401e8130805b16340f880a90b2e441c73d802d243e101c08092f682e7162c30440a7819e3e0c047930d019e096c77b408f819e023c8798384811f036c045808901ca039c067819d011e027c7168e331c7638f42f28e150e0238040f681eb191e22049b282bb014e38fc1e985f51c6a) (ReplayFast.packedGroup 6 0xc406a8d5480b300c46aa80591d26035618a854118dd01660188d5500b2514474e40599d5200c46aa930d1cea08dc6f88f6504b6256c745858d073d00c66f880751d52005c0188e750a86016474e852f01be32cc3d287af0ee21c548878243232200447498349057608ec47487110baa3a040068e9f20d6158417a80d50b16149c2f782a905423a4206ac56101aa114202cc03121e639d2018c1f518a607e475680df1d5201642a0823906323a840c98e9f00624ba4114932e806300c42ef85a102b50c6610e8405138907e606f8ea900b2150411c853103ea00c462981f91d3e39940c985df02e63a820fcc44b1d520c64740895f0bbe078c99781f9115625e218cc58d002e4b9c2b0882d014a149c68b8bb880b33aa411c853103ea3a7406f86030e223a0462980590b423a7a18ac315048639d218ac019043a29fa188cdf11c060b1c71842e39ca24b8c78b424b8896092a170c4d30d221e6440e859f08790ac615886b485ab112c13f8510855706bc506811514390a7e204844b0d8a16c214bc74f10361b52134c399012e4c82120c2411362284210fc403053d08464298e7e83e70afc930417d80ca003c89941598b22087a07ac02d040903a6055839113bd02fe0168880813300245174053800214cc2fa803303e64254a8186af0d5a1e943d787a70e4e014a01ec46b00820e542fa80ef01d243f44758ec50d5e1ab43d287ab039605f43b8881b123e122c9308135238a19043c787930f1a1dec0d8880905fa02442bc8210807351742f6402d85aa0c7c15d803d01ea0c8401c824305c63074170802d1b3a3eb402085e506323d3423e8f8104be38ba016ccad0f56206c3d787270f4a1e9c000846b0bea00b435692610dde1dc448f864111ee04d448e81cb0916057c1ca80531b7e49cc05f815906c61ca418a928a80a7247447b81cb0ee2122c0af891f0bea03bc0f5846b00820e5442480bf06c615f43a480530556153c14b405380a6026437d40bf8c820dec09a80ef03d601041ca878f0f261e343bd8839036220249ac93e3017e153c2f0857904d21722170c24305c600e460e803d195a1eac40d87a50ee20c842358041074a0e5407a82d505c20aec67d8faf19f2370476f80ef123a17d424592610396051401686ef0622057c92a91a1292e21443e680530361020617a906a807343cc01e8e411fde090c7f880f51b6e00e419085e501be02047b0825f08fa3e3a190c2e321e63fcc171803d04860ce480a803306410ce617180f51b850c8680b85e506323db423e8f9b04be394218cc23319510c562a792588623060401c8e411ca2393c1d78e2e8567403c0c08e4c807300e401980411a850aae3b2884127c50a964f88e0f1389091602380670407003c04640f5801e011c101850f0a1a142c66f844b01560d441c887b713be03d42c9825706d61bb4a0b865881eb003c023808d00ce090c17190f306d2337c8a182d505c20aec07a4243a1e64c3402780188413112c66b41f384124e32027c243038100f6170804f007a3aaa027c1a1221e013c00c81f304870e44867806883e7443c027801903420706a92828a82b737c4754815b1d010686170803d008e443c75540e98a6618848a690fc818f441c2cb87e7199d03168798e9c816f33144dd84d1140900f61708ea905c20b8c75690f31d3a14cc6f8803d07560b8415d82e31d5a02dc16a8e9103d617d40628d5508fa3a042aa90f31d3a0e5429985990f4a1eac3a4881b0af616740168ea1175a115c2cb83d31d46487c6818e7a818b11f4740855521e63a7401b8233018a167c65440c5806e03144b140b785c202da062c3950a66166c9c787a50f561d2440d81c0816f1664433409f802615ba010c1dd0042003c87980e90192027c10083db08f20f7a04fc1dd001e03a406380b7231e012c22c828300420314879806906a20d2c16a836d048a027c152840f06fe43442b7849b0555027e1418069004243cc992800100121b1c188868b02322cec5ae8a2516be2ab4595815f1b8e179c04f40c5a3de03a48c782d5018e32e2010c1a100d2005c14181dd0042003c13680c50ff60c5412a847723e61b1a062c26d21a2126c14181dd00120dfc782870325ae1a7412a85150b263a9c0f940218342012c14181dd06fe0c5c0048021040e06841bf81dd0506012c86882b30b2e01a419040218342090c1bf81dd0506012c868924305660c641a58351091a165c034831f10d6139c01080c5001228bc5b98ab7170a522459940c58b3e0c82010ca3316da2aec5bb8b13166e2e0c1be80c500410c867558fff1e2a0c845138aaf02222d8a190c4151eca3fe41e78ff08633490c266828300122c9418c8b27163a2c2458d86f1239e21ac3b4941d16450ace15d82b3258622e2159c0090566031c13f847717ea1bb418283548567112415943198b3e2c9a18bce0d087d0c46007801703ba0c4418ac013004624d2188d0f300d24b5c363828302322c2c24b8b3a848b0c44122917116d909160048b690b3e0c441418b0d009601a47cc824512262cf2188c283161a0df40048b691b8e289c0258069155e0c445b680010b3e1bc47cc8eab048a043c59e8b1d260e0d441a58b6716d62cb426986910c824322188c1dd23ca2d52152c2831d8e4c1c5568b0b16c2231459d41a1a9d201a602581dd001e463c00b82830012)))) (q (q (q (ReplayFast.packedGroup 6 0x28e0c48a3901462e4419f8b0e831306245c880a384da028a0c4c0cd13a628e40e883890f3e1e5405184a107462afc0c484f705f22e4c26d84351a1e2e74a698ba2831303344e98a3903a20e243cf873d0f2e0ddc0c443a3a1e22e4a0c4ca39173604dc27880a3094203344e981d1218613dc55f84cd03121c2c0b08b9d09b62e4a0f4c5a90b460ca206ac29b03d1028e06689d30146074451c40a394722c3c06a8ba107460f8c5cd80cd13a601f465083b727661ca43f783f1173233fc2e784bb1722490c0f083ef07b6293c20180952aea028a1f8c4bb1722490c20a8b93281e43c426d8ba3157e46345ce43ef89762e4486880c321c50f8e25d941717210e8e51c8ba1068a2c3a06ac28f019b0354066432186320f7206ac00f070e0702066c00f019a042c22c83ee819b0e8c1f783e3161e0c84a9780cd26821162066c3a306420f8c5c681f700122e7c0669171174503362cf80d51e2a13cc066806887df0c841f18b8d14ce2afc087812901a90f8e14183a286430f8ca34832087c7299c1d1828307c6124c17a8b9a87c70a0c0048b9f07c6167c5d1940f17250f8ea978283161e0d140048b9f0ad60d2c0078b8f0c8230d42e1952d17310e8e5c8821981960862190cc1b05062e8217ac49b2479031e06394e884432f0c11042c39a5231ec16188ca8443503c1d1419da1de3ab41108d6082334c34074c0c30f9d026e49e809b0339030e00783d500320f4c3db8e110156030c1a5802d072253a42c980a70bda0a3c13a80e9023224bc0698401018a11fc19040e9801e0f5400c80c3005a53a405587b70b2617b41e980a704a238441a880e90722126c0d383632a7e24ac1f183ed22a245c417a43ed93662b8c2148aea87c7044404140c3801e0f4c1ea80190186487c527828e8573112c15c43e188961c0a18dc44b06350f2e22584d6878b112c638435d88960d721e0c44b0d510ef6225868c875f112c35c43ab8896119218bc44b062d0e562258a6e8147112c051438f88961122047c44b011d0e2e22583e286ff112c20b437588963ac21b7c44b1c910dae22590608533112c14c4369889630821b2c44b0f650d8e2258df886c3112c258435f88963aca0f1c44b03c50d062258e888673112c442432988962482192c44b1a710c862258968863b112c76142258896089218cc44b17e901b6225806c85db112c4c842b78896223a157c44b120d0a9622588c284fb112c455425988963252119c44b0f0508b62258ce6842b112c62a41c7889655a20dec44b2ab906ee22591d081b3112c83f40d388961bb2062c44b038d030e22583d5003202ac1c880c313be011c06280d30896031437180ab0722030c4ef804721421edc1ea801901b2071c0dd830306e2529ca7441bb889638440558391037a0d52062c44b01560e4406187b71c2203142748279038e0c1c24d8968818b112c1ea80ab0722030c4ef8047018a0064a7440c5889602ac1c880c313be011c07487b707aa490c70881bb038e023c06284c5037b127c4b440c5889600642f683550616031408c86ec837709d4a5040c58896326c0d38df92a7e03148f99356818b069ca9f86c10c69030e12c828d01560e440dd81bd01d209b41aa82330dce0f5400c87b7248638441908215063a09f406182b728ba143c062822d2a8509f64899307055e13b431b94e8846709f413b823284b3112c1ea801901d202ac1c887b724863844190826d06aa126c0de815d099a0c7c2468075011e17b418c81a7064a02fc12c953f0c6a45c426e8c2b06520a9471080b105da459451f432998d20f0421b8bb284b30c241398258864b0f5400c888129d10c8622581bd09b643c42008119081e15cc0bc858f011e0dba146c27b24f503a622580ab008a003c14680e88633112c680405b867e096c02d41ad8896348a02dc79122c606b402d431598c6319c60c861915f10bd695c825685e34d040168392844f02c411342ed822a020a154c1d306510a86531807d1689090e320824321163ae2121c1cb27e108ce9f394b0845b103c626422988961a1c346868283f3073c53141b982f604a40d08c4d0c6a3ab20d0c17b034229cc0e28a3e8343043c0888bb082b70bc401682ec818b00b48b740a7a43e165c053408382b60314018c0311d56020c6f8825f1d1611f40adc03125bd020e7548df100623aac2f28e810aaa056c0418d5512c208c474981a11101056e74080311d5639d40c98ea88107056c73a80311d5637c412f8e8b08fa3a0475480311d5614d440087a70dfe1e9438e815b1cea08cc2aa808325aa440c74982f50cb600b41aa41938bca1c020adc0311d5609846f840d581aa003c6aa8e75006a036c0188eab1d5217940dc906d1d023a7c12e815a81ab003c6aa80db00623aac8798e9d1be2097c745847d1d02015ca5182331d5101662a4935e8063112c75480311aaa4c3473a85311be200ec02c81f904523a7418a819307563d9474987a504b612dc15e871d1d1614fc0f18e91265e18044bc890701a908a60188d5500b20f5420484f683f300c46aa800f261a39d47548237045a3a4c740831500ca012404641939d3a00c46aa930d1cea37c401d8ea90bbe2584654855304b63a0474f815b8b423a2a06ac54d1d0222ac87b8e9f064a24ea02ccea9006235549868e7501aa3a4c11b8059033237c40078c4081ab) (ReplayFast.packedGroup 6 0x71c364427d837a0aba034c0692a5d08b62ad855f045a490a0bcc4e109d605e2126c67f0f5908a635f80d280c709340278229055243c4031812884df0f5403340638032013404a8cff04de02dc128806284df1dcc142839106fd0936027801904730f3c0334229809e4c5c00c404f801e013a0e3d0e30b5a0a4c06bc00f05ea077c06b850b0a82349c1ed40d785ea51a4272800f01ae54bc362897f0a2a04b41ed9319224a0bcc46f412d83be349a06bc4e50d8a04b434481c70452035a096c49b0942071c36280d7038e4a7436280db001e13d469383db2632449425b812c838f45c471885a30b52005c36182590dd232443628c5b0b5a071c11c824d05e60bac98c8e7101f648a41ed424d802e168c2d486c304b232442f58c5b261a0d2499b90f306d20d941ed4239801204a47498fc51f76116c49341c79c62168c2d480170d8609643748c910bd6316c2d68009038e0fec18d828707b60f5c2af8119188106ce31a94271d59022e0458d6a8353298c53e88c914ed066e56681778252020a09dc8cf1765041615d83e3096d03fe6ee84151ba5022615d88ba80cf48f400b8089261a24b427f85eb03c202ac08283d701fe019c89a8cab0ac20ebc1d688c7027503fe27f81e101fe0a2a082c08928a213da07fc4f70112514449684ff036617ac91e80890f6e06dc140933917b6078405580170b1a255470881b509ee4c341eb8d0501fe0414469839f02770bcc25b85d2820b1634266850b033609f442e868b0c0e0a6419587a9195e05da07fc8d7050d022691e808907ba0f7c868810509ee13fc2f58409036e0bb4145855d0bd6022400b834902764bac07f8071112d04ee1d68d0d06ad0416868923d052204140d482212a55041691e90d1052204ec91e817321a20a4483b82390b6e4cbc90c80af256e04145a08c4884731b1427b413ba47a05cc83b801704de3adc6778e6304fa163462441078746035a05bc01905161024a3684f709fa0d5c1e781b507ea0932031c2a921e200642049243002e150408285eb080a041c27b849b1cde0f3ca3680f50156018c1f980b70276534411c8d5280c7018c4ae8d310276037c05b41058032102415485eb09ee0f3c2d2924328da150400b852705b21b8408283571c0a0c0487342d9a8da490c24240b7998a02dc26a89b68553006414fc40910bd09ae2978460808f011c4c4808c848b09140f180d2848b16b415b423d843a1edc973422b857618d463c81291d59089620b9332842312441d0420d841a2a8c544420d9ad64e146a741bf867a3052097ca77074229d2077c137280502ee0e5833d2809026e0f4822480b706fc04d80ef001226cc50981d100b62b9c2498aad00fa465c396879b257a2b6c39487db246e10d4398883f026e18fc1428abd06fa02ec572841928aa10dc0ae8aef025e2ba2071c0bb041648ec3bf877d0e3e1d7c3b680e3047a096c13540ef80b62b9c0df80ef037e2ab4575805b15ce08344d98d1b14250836575809b037e016c573863f0cb62ab47108eb910821e841068adb107e1f845099237037e2ab404d805b15ce18fc5728283086e2af457485c510de3a5c2cf8aee841b026c4b88a1281df123c572409b853e06fa02dd41705ea06fc56d93750dee284c1a1838d0f361cb41b7805b27fa2b4c154849515c9016e02d83d1010e0f2417a89b315c602f456d81bf14260d0c37b836f1b46126c16c9415036a3de427b84cd26ea0e343cd877b0e5a1e5c1bb88af11662ab4055808d048a3414017822b15a641ac09a92311f160aa4106809b0422105c07784950752024c8b4422b9162195c54186b722ea2a0419c868b11b22bba02dc2f513660dbc24d83df155a284c56d81bf0cb643cc1a4835915ca12546ba822b00b6364a1b7c2f5142626cc03e8aac85b30bd404383ec8453003c1a442258b9e293c8f5828b123241dc1e1858b045234344aa86e10c9a02541e9822483d3002452780190516246483b83c31a1a02520dfcaed03d206fa129c2090b7107a655692f103c20a2c25088b10ba245d40f491750b32174445882d914264bc40f08adb067e128427b84cd001226cc0e88aef25461ed412992110d2613b4406809515b200543e042d9a5e207840db84a10012293c59484310786162c14589551a1a0fe20dfcaed04da06fa158c6f105b220e4158866f109e1b6c41142d98de2208442686d0853f284c1a28aac83db07b42ef80db10c107b62ef865b01b60a4c0f084fd21c6006414f826e80c72d8c5a38b6b144e233c5b2406180c2018c1b7416983da0f040b4403f807e25243a887250e961f4c16686dd0dae134c849410385b20e3c081436588f60d92222d3170331110e00b8882887f099c0128886887b09dca48400180024c9a01ec001007903de00080f68873000484440278002009a219c001150d108e00093288843000492c441b80021dba20cc0010e6906c600081b0882f0004385440780021b7a200c001100d0b0e000880282ef002416188dd17562f3c0bb88d8868325d41a043f9812a00621fbc5fd04b10fc633d82090cfe14fc00b862311060ca21f7c28b0bb20d4a112c22501c10f8e04788b884671b1411987ac87471b142db4389810e30ca189c54109950c2e189830b01c1094e2e88267004a192c67780d322ea152c329418983120d14491418984a629ea098c0970261)) (q (ReplayFast.packedGroup 6 0x35b48c891ef1a82370412f8d8e825f04f402c8285146e2894136941714f629d4539863f21c61fec18f8a510272082c17e877f0ef21f8441a812f28aa55d453e413d859e016208fc64b19de04f414d86291106034a02cc00900b20044263405994c6047c53d805900b600244cf80b10c4e1bdc0a18a71017a492403a83df07b6126c81480e10032131a0a1c009149e006471840598012267c0ea938722e2457c5398a7714fa133430a8058823f050c531888900da3a34250946d149e035497a92f30bda016c2668a7d0c1e1a1c2e685cb03521464055869307be296c2a2811e82870c7c19380f98c9a359a036c4a100cd01a60d08e928093066402d401180da004407c806d00d2150400b801118b64a8c2f583bd0321004603680690a82004433d83f104a50046034801700da050c2a087b1009200540098011262e33bc07a85eb02ba0a1448b8159242605b445c826482bb17ac2a0809b02ba16e49518589079a0c820aec28b0bd615042d18d0d06520f3c1f741438a821ec400a931719de03d42f5835102b60c741a681e905160a8c0a1851525463dbc69241438a821ec40088381079a132a095c16f1c2d01b62a0812b0286132c1ea806d025643cc0d1406d80d20024095814321e617ac2a0815d07aa4c5c0368095195e0c9467f8c4d096e2ebc4eb80ff0113037c730406d8a821ec400a90f300d2002400b85eb00da1b0c34e869b0d2e1afc2228089072a0bcc02d89d7044e2ec20aec12b0626050e1e783d1069104ae11c8541099643cc03485eb0a824c5c3d880110256225c10482ed0b7208a4921896e82574c5c1ea90f300d200242a0849b025616e495992a3049a082432c893102b622e4626848713ad04ae03480090a821ec400981cf19fe00542f5849b00224c5c1ea90f3002e065c8b8835706aa050c02d8285072204acab094a102b6031414a815d2a1a27145aa8b5f144a2cac05e8432839f162c04a83fd07fe1374ab641a39aca2d7c5ab849b144a2d6446790e316890646637834882e7126c033406d8bd615042d19285035901a600b88db00da07c4034815584320a2a036c173051e41dc669828f052616dc0b9907700da43cca8685410b6e0a4c147817320ee01b42eb81b70726030c1e884ca829f35046b682611b8100c61638030829b073c0ea89ae81d3068404140c7801e433a040c1d500b1014e162805280b31bcc3ea8e1280ab1ee4139828b02fa212c183830906020e441e283cb1971014698687cf01d20142001c26f07aa156400185450d12264c1d885490a1a01541e8800f29d2029c61792f323ce13dc54084ff04aa06449a3400380b201542ac83d100924d7c040814d029e380c71881e5046e000c335815505be031a0aace432136202c84086fd0aa60e5c2958e4512ba15ec481917e829f393c0a6c08126be016402a855907a201240a68f151f863fe411b803b0cd6154c8e6822d057a405c16f8fae829b02049af805900aa15641e883d5001e0124a74838504c2029c335886125e61a1c0a68b6b12ca0ed427b414d82fa1f3a075d0830f9d02069af847080b30f5402c935f29ed01661ea854929ed015602c855907aa012402a80850a8a41cc1108080810b0bcc0424081995e18d202ac3d509ee1564041808105d20f441ea8559199201243448545076a107c839880d0bda003c1c294f7029a03ac02a844f0cf103ae26d860a81030f542ac8cc900921a240409072810b264c34481a280ab01547234081994a06f46444055a00a09847864043852e2522003c3d51c8239347188e03046e001c02a865b1c06010c7268e31046e3d9487b83110aaa05f470b40079c82380c0218e4f0bca258c00394e880ab0f547268e311c0608dc02a853f1c82380c04183111946119c89486d924e1015629f83d51c821c1c71782bd1ec900d60308202800f15342aa8e1704e64662001ce4d1c6219ac2468e510d124cec726852d1c62183c4ac82bb000e380c1758237052a000c6a0814f0c6600d447f925111fa1d443a7874d02aa154402a87130f0a1bfc04283471a5e075417f925722ed000e15d8e4d000e380c718823722aa390430782f30a5a2564040845d089a392c7239451043e30f47278e45094615ec2f2850110162054840875307d2000c0fe40819c9a001c7018e31046e183c246868912b22dd2003ce4d0a5a38c430789590576001c041814d08c60204720804114aa4e343b5826b0bde1eac72380eb0fd64a9424c4081800e020402c8d408103020c718814d0c1e12343448e4d12b208ec5184007857638c416d81eb1c5e35042fa80071c2e020422f90f31c810206726823b029e183c4ac92af102220c42a987891c8602041a341eb85ce394416d8e2f0bea07ac71881f31c821524726852d045e11748ae83d11c96390ca288403072e154c7278e4512ba17942bd842d0a1108be72682e71ca20b6c71785f505764abc414822f02f2385a117c7710e3a0bdc118936b001a10aa0f9ce3105ce394433482db1c5e14e422f81f310561bfc0bc8e1726063932003c22f029e19a417b83470f021e1c3b88713000e325a116c2c90cce4fb20bcc00f17c501b6034822d00da14342d3820921c6225c942801880db01b42da85410032438a036c28f04f609cc0f785af04fa149c43c81bb035a006c00e828107221b2450f817900d90a06147827b04fa) (ReplayFast.packedGroup 6 0x506a067ca2f0322050c592812f169e48943cc881d16e6186c91f87e5019d04be0978ab70d4602640a18a2f16e62c940c8861b0d5618d44e681d1004e1bbca258b79092a126c8064143828602640b141438286009c04c8d1d0525050e59981910d5628bc5b986ef0c2a1254a44864106622adc3388143106e2dfc40e84cf0d2243c410386b2832f06445178b73013227340e888250f3220743cd87df1f7e137c5bf8e130c1e55bc1088b788287064404c89cd145e07445b9814319e1065626a80b1283506460c88099052506460c88b86825f2dcc0c88a2f170e09b4013812f29121fec5994191a81e2d72097cb25021e05ec115409983222adc0978b4f0132438c025808302222dca097cb73025e0646a298b5c825f51a40138387025e46e45ae418382c200a20bec1d31a424af20bac32d04e105be03e81fb021e060a00cc04f003104b62ca894281af136c27b404f801e035c1ed8009009e486400781730259035e35080090b6e013e02780d722cd05b66498237046a352207dc0fb2435059e29f82630b65058e3fd829282bb0f5c00283da82b3058c15541438216065209ec6a5279e4632010c1dd018e0082084c34506622d845ae8b0b165604241ce8b3a825f002404c8b4f156e52545c34119858a020a07ec3731f5900fe229803e81df124407740a181420b5200fc1cb03f1007600e801e81ef133c07b408d87160312032c335033d01862fb83ea800b00140078045011a01848af911c800b03f40078005261a04f403a80ab07a60a2c48c806509420bcc013896d096e2c744de8b19017a1bdc9248aa521e232ea032c119001e384409e80fd000a4c342f583d50156019411e8341025e20cc33b412f8bd604bc0b98362827b003c14980fda1c60f5407e412f91ba10bc11b862c81e71d5c079400587aa03f4002800f094202bc871851f027902be95b80af0f5903f60078018815f17ec1fb402f815e16dc90c8e56800b001414681ef07aa1b141e082b7000e00242d2801905ae0d72003c6c5015e078c1194005801e1edc973817d26ca0f5400c8199000a016c4e5800719b65342003c19926ca04ba002c28d07aa14fc20680050b16254c122400582fa0f54007801926ca0ba43008065040600bc3db92e703de14fc157840d0b1603f42d9854d0bbe00141ea94d112c605d2002c2bb26ca0f5404180071a62534433b8181046e3c1c297856d08ce0d14002413da2e20f54007801926ca0464097cc41000d03a615c815a80b306f407e402780b2009c5888285170a0a0c4e7812f17122d7c8788ab9248618c4074412f825e0162013c059004e2e24097d40f16bd009e02c8027139e0bd45bd8b7500122e145af90f110d62ae42578b80804f427c0138b8481d3136c5c04059804e016455c80e916be28c45ba811116a2009c5c286f92372273c2148b6b26e62e040b084d11bfd01668788b5e804f2d7c8788ab916ea009c26a84d1171201645c0402796ea2ae45188111004e057c0b08b431702136c27b9243091a2d4402c8b89045651ec3f9831f0656504c45e402796ea2ae451880271702136c9218b5100522e2402cc5ad2391009e01382211711009e55c8a310012273c02c8b5103c20a145888027026e50545bd40e997122ae40aa8a31170a2d444e78b5f01d201645c040e9a6e610a45b5405982c22dd4014c6a523c20922000c001063e438c02c8293000251a431394eb000300a4000946901d100a6136800194e600a402d8001037204bc53d941714ea18fc53e861500b229e43788aff02ce20d441f8795225a29dc09e87790ece1f843fd8a2514a242ec8d5954b146d04f602c8a79000229f43788a710b86108452d93070eb21f5a097c02900b600045398a7d14f6185426a805914f2298c2cf886c805329cc746813d025e289402c8a7914f615ac014413d800229f430a8e8d14f504be0008a7d00b229e42cf8a730de23a348689417270e29ec2468a7514ee18540e4402994f6000453e805914f2167c31382b08003016453c800114c645c402d91790f361e7c3ef873d0f2a04bc0ef923d001e0bd443784fd091a29d453b8a73099a00a41d0883b147e294452d918f27f504be00080e980b229e4668899e80d3016c09480688003289402c8a79000215ac0748a7a8003438c1c8800114f60eec073400181ce016453c86f521c60c7c1a58a510c8200041418a370b8a0b04105875b103e20d411f85e90cde09742cc860f08361a2c3634001a2e2016453c899f03da438c1a58a5100b6472453b8a7302c21344000805b2ac2016453c899f0c821bd4871831f0c1e19bc41f873d2ab1000618f805914f203a453d899f03da1b3426686c70d1622d453b92d714b615ac539812f00021b4c495412f80b218fc53a8087125500061bc805914f21bd40008eb90b8620fc5388795010e20ec53a40e9a2e204bc52d80e900da4b5a097c06d01d222d453b805b28d255844cf84a102be016453c8a7309a204bc51f8d1d14c61be4695412f94e6016c15d81c523a6558c0948ead14a20afc342890914c503a602d862b025203a2073d17101a304a4074805a80b304bc51f80590012267c0738a2503ee0a146a98075232223e48f780d081cf04bc51f80590012267c512813d050a22040fb80031c0602c402d81d926de0064a74831701ce0eaa09eca25025e28fc02c828503ee))) (q (q (ReplayFast.packedGroup 6 0x1dc404b804308d2373402f8415250e0f9c1f28d950aee128c416860b06b6122c6d04043812e067400c820d0a7607f43a590811ab2105494383e51aa2128c053860b05de2c7201fc011004634d400c820d007614ec0fe874b2102041c2048405009a00fc04b80431ac235746ac84a52669010e04b83990a7607f43a887250e9642040f2801901da018c6d78c7f1b9a377c20a80f12126010c03083e70df6253c0bf865f0cc615fc02e843880c704746dd403f9bae356c01f8dd4809b00440118019041a00ec29d8107081210140268dd71ab606048478d9f04b6182c6c891810b1a20b4375405fa1021c746d78d85082a24ec1f282f70946182c6d0404d803236e404b84351a6a083429d81fd0e9e206c3a887250e9642040268daf18fe3584076841507ce0f94283857f0b0612b430f87950cbe198c200404d810634d4106853b03fa1d443fe8181211e013430584a309b1013610682ef00c610540538bbc807700440118019041a041c2028d711afa025c6bc84091aee353c23484051ae200642968d6b0cce0f3c6b785530076203c2b8403b8aa6105448088108047041c0088409080a00641e780231ad635e46b78d711afa35dc333852d0aa6025c20a857110161bf484083b907ca11bc25184a5261e35ca011c3cf020e00442048405003200ec0118da91b6236bc6d58553012e105402687f50e961bf484083b907ca11bc25184a5261e36b2026c2bb01f6022a011c10700760f3c0088409080a04246f58dd31bba017c04b8d8b00461f143a987f5057603ec4b54023802210146ee83cf01fe10246f4804d250e0f9c1f28d990aee128c25292e7105a378c011857522460ab40934109807614ec16481fd0e961d3c840881b0212373c6e68dcb0cce025c8e685030a0a0fa495784cf0c39042601d82c90a7607f43a590810dfa08b46ec8de7012e10541f383e50a06128c25283b91bc211bc98741078022101400c8d4d1a6e34fc6a3853b1a920f3c3338d45082a1c2411640e982da219200dc01b0026080a06ac1890d79033602d81111d25031e1a580e881734dcc5de40b3818e02cc0cd8a8a816703540848c5f027203346328099065e19041bd810718ce1bbc15d80b313f6031c57c81cd12f62a2c03e849319964c7405c93b30aa615a460087290ef21f6c3f791f908e60a543a387e70d1e318c161857f231904260598925282e306206ac0b317e2249406a40b982be0de41a2807d0dde073431f813709264ecc98e8ca119ee089439485670ad2184405c80bd0f1610843a285812389041e05989251832503c03240cd8166249468e8c18818f43c403240c1805a438a059c065237202cc0ee8a8b019a319c878886b21a22be463181cb0d22058424d84a118be319409b863f0dde21dc0638c50816703040eb8125016503060598a8b1832074c066826715f246e463391950f2e1e2c91c8c010182165c26d9180818302cc0668af92372319c60c8a8b03a646543cb878b24724c1c60040b3a8a646e46318af902c230640668a8b03a60df44bd8c67062a465409e84d301661e7c3cb91bf0e7a1d9c12f8187239e04341348133018206c206ac7fb183102de701812b1c99018e69e8d8d04b635a200cc04f0032019c25080f501aa041c110840900c6490c05b80af12dd041e008801881ab013c03380190942217c204810681774c1c49b836c81471aac0d940698c86155c23a406596ae028c19982bb000202ec60281d3021227ac03e8065186e035461c8359257a01a43cd879922e2457c8618839103a30ec266848d220903561bb8957094201b45278e8d28da0354614805b099a30ec9e88c6d034a3ec2032c07d085230a40438c331a3604dc61c80651d1a016a084c0bb180a2d5c0518333057600040049469019a30dc61c8e1906b2099c37c893f00d21e6c3cb917110720b0461d953717ce2354619848d150502ee5ab80a30666000408489eb001251a406682f5186e30e470c85c518662bfc37a95371cbe04dc41f88270e6245c405d805a82132d5c0518333000201f40e8826d21a2505c61c848d186605bc31f919700b61cc48b8883f276e30ea071c4a1051217b41a685c6814700045ab80a3180a0a2c19f8267019a27ac149807d0ba2038c61c806d0bd9038e0e992bd0f361e7c396871f276630cca0a808703b630a402d80bd0c75028e5d8800116ae038c0848009050a27ac05191710ff6016c0ba8be6821300045ab8c371a3a1fec61c8e1902ee2f9c37a89eb019a0bd41058aff1089038e5d880e3186e209c000819113d651a414180cd05ea30e470c81090b8a30cc57f8e5e832309b40bbc0db186e00045ab8c39034e346c1c440e3976200045ab8009050a27ac051807d03a2438ca0b831f069630cc0718be682c7178c356840682b341dc145414398fa3942097c5930bd9044e62682e2819f05640bb4099832228bc5b980cf1666050c5928099139a07440898cf1004e04bc1368b4e825f06445178b73019e2ccc09a8143164a0c8c04c89cd03a2044c6788027070e1bcc0b18dd106a62adc246923f099a065a067c19116e6050c592861b145e044c04c89cd03a204bc5a786f3244a0cd43cd877705a20a54067802706b2512c84b8b78819f2dcc517819102862c940978b4f02c62adc25080ce82c70cd430d8113244a1e6c3bb82d30f3e1cf426a886d04c2) (ReplayFast.packedGroup 6 0x172c21e827f020651c2023c0110bd9011626a941a804300dc00c800f008a070c0108154808b003c1a581c080830c7c01bd0e302a900be8718626801b1794654400b84e653a2003c14f00064e3c12f87a50dfa098477385a11e124b64209875912c900160a7825f04c23b9c2d083a500064e3c1308f090f4a1bf496c841304be15cc7734003800e000c7f780051e26002c00680191f8200c47b294d1047a0142006c00508e1002e0028471000a0112003c037000e002c809806b1fde001400c884b1f823c4c726825b1f2e3d94017803080170014a764007800a00442384005a1e60034809930d1b7e150c0088fef00163f0499b91910692020c72682bb0292037c00282fb202a119c8078169038e518c003400d806e16640068e4d0082097c7cb9175008d010601b82930016438a006cfef00163f0425e8f9708fa36fc29a8f69102605c4726400b83fe002c99290148017001407a8fee800b020c00280410016400c1d2846b0c1e003416580fd1f820064024400d9b7e14e40268fc1009e052400688591c9901360208dbf08d600dc726802d01be2762020d0950f5e1d4c29c80411e260b3403781fc800b00147e08019017e11c2002c04d063e020c0018fef08d6183c01b8f13010a001480980671c5501360018fef0106002c801930d11e63eb423583a500930134085841105660122026c0651932103a005c04d001636fc02980bf1f81014e026800b1b7e000c7f790950f56206c3d787270f4a1c74020845b01e217cc16586470e4641e436a9009066205e47b4893b07a63fda026c0370a7214cc7f7901300670044035400b809a3fbc019845b01e20e6c84a87a50e3a013c7e08019005a404c02a814b028e0514726800b00fa01dc02987cd1f5a3e5c32791ef04023da483882670a1e0054476821280173f0400c9013005a42543d287d308761ebc38b87270e3a00dc67a80570f46097c05a8fad1f2e002c04980970122193c1078ffd08323da42cb87df04ce01a410d405782f6253202ac0f11fde013c7e090950f4a1ebc38a87270066116c1cd860f11d6045c07e864f1ed2079c02b86fb00fe02b4726404f8292191a026c04d00aa404a026d1250c1e013c026803308b603c42f982cb0292046c3908725105e210c80784031ffa0f3c72681311fed013e07a8fc113261ac2026c0f51f8100de01b804f009a11c2027d0f3006f00dc0078dbe806f013c80994ed006e3fbc0008e4d0a6a01d406d8cf504be3e5c23e8f69277a204c7e0802d264a07fc838820123de405404180130a1a0a0c13b803d0296095c0458358806f3fbc06d80711ed202240078dbf006e015c6ed8f13009e404c86e94a30fa21e9440987711f8200b4726825f1f2e02a488385970b264c940ff835b0506405404183590916052c045cfad20120d9c18c4089809e103a038c00f009e0f6c8098e4d04be16847cb4055a1e60136008806b043a5342022c01929a201140178f12808b01543e7402f802208740358fef1c9a013411e8f65008a004410e806b0b1a3f0400b82bb057a0b247d690152592419429f802f113a45c468a404d802208740358fef1b7e180c7b28f6905760132037c84b003211c2033c1f51f82016407588ee80c700444344059a1c6002201cc011149d00260048011098d00d600880388047011401a401180c6008c02c801107b5018600c90e280b3016401180612546019c00c83d3079e0384038845080b3019c002801900ce0f3c070806100464acc1e185cf002e189404d815920d616842c580590b72150c03782bb096e183482d8025260e0c3c68a835e80df008c030858b0b72150c0338019079e038442580610b1616e42a1906b00ce0024013806f1dc22c6a037c019004a3104768406180ce005c00c85a90b460f3c03085cf00c6038403888950359018e002806680c3019c1e7801900c20014070406180ce16a4642889504b1008e01185a50b56005c00c815d00c60184100806f0b4218944b6867680df008c0ae801901c20f4c0334063804605742f585ab0012006403180e107a64d7c03781bb037a3414177406f801216ac2d2802300c60064070801702ba0f4c4aa935f0b5a1eb468282f280c7008c0ae85eb0b4a16ac00b80190ac2088c83585270d4e17f4175934902b5008e033840922be013c0358063009e01b4035801907aa43cc00883b3015e544c220802280d701ac110801080d70a7c2db4023801202541e78cff00220064079840900460e0c074806b01be2f5c058806f21e22b42037c7f321e2526a035c9e113b2135487889ae804726f40118c6b01122c72031c5ad0021018600c8c5b056e265202fc0650002044402d405d8cce009a025c11100c900968b881db004a0bc402580d921c6490c8788019027e0dac037834b069e044a025c02521c6012c01290e30032076c178805d051e09d4a74405da1c60064035849b0a8d00961e9828b04ce00941e78e8d00ba032c44f827905260d64070405d83b6017406282a5093608541e78af3051645c41e984fd02aa139c26f8293098e0c2c00c82ed01a6038487585a11ca60c3405d405d83b6063c27e404d91c24b9a021c39106ea09d41a5838e807b0b1401e403f866e2a1201dc1bf1751008e1ea83cf1b8600ec00880231a6a041c2048405007e010c6eb84691ab5010e0ce8019041a14ec0fe874b2102)) (q (ReplayFast.packedGroup 6 0x1d60048a9c80e30024038404d80120132036c009142d01060048040807b002401e403b801200ea034c00917b9018e0048a9680b30024535404b80122c02024c0091609011e0048b02807300245db403580122a7a00dd0d10019004600480c4801b0324004c00d00b2011c2e580390022002400d80f5005a027c8384009801201641c880470b960a140248011025e524412580a506e20c0ca0b8c4e80370044a74401581be1862006c00d091a00441e3400d8036016c006801500120a1402c804b0186000a00ac01b00b6076c978801b00b60004013917116c2076c9c3941500ca011c5ad8b590b7a03ca006d17103b600049789387282a019402385bd001a01f40138b6116b603cc5ac400d802a01ac00680f300d1006e004801b02f601641a880d080370164004803500c606e40168011029e53a400d812e80c700d400081b900ea01640bd80110bbe0aec016834b29d2070c3dc809701d201ec05b404b802253dc3e3802d23dd00fe18e80c6800b00145d4803f14c900c632e8162802f125437a807d085203dc10b80170062505c3fd8bb2803f00d408680d521c6040c8b88065003e2fac5f68d1b085200c65f4808717c9007e02d811103a201f409a8031003e31140b084d1016202aa018c05b0222311c0b084d101e202aa00fc1110ad6125407f40178096005c085806d0191005e025917100b6018c018801f180602f45a2807d03a2005c6038c0d27661cbc2dd863a8097018c00b8c07026e00c45a2807d03a2303c0258e8d181a063431f86ef15ea4f6a025c04b00c70c7c19380f90c4d012e02d8031003e300c05e8b4500fa18ec0188017180e04dc5a2871b0e5a012c44c401f8072546c0188017180e2d1401c8c0b1a36303425084ff036e10941db80650062005c6038b450072302c68d8c0d094213fc0da8e8d00b651b4266813700fa074403184910222054c394872b0fb61ce48d5801f093a2f8206dc6ef0c7e03bc07983d92aae1f6c2f08b14802f000403280eb181a036c02d80310222125400b873b0e5a03ea00bc113020e036c02d8065022203ac0438c03002e4ff40a086570062007c1df869d1c4e10a45408c0a8227041c032817301b6016c26891c91811007e02d801f227e2fe2083c0eb181a019424a80db00b6044400b849b212210d40188c0f15ea135423687d90e6603ee0ab8b4481d7019400b80010936036c02d801f0282195c088806319d615941a68bf9052a536c9008c0e81b7076ca0a40ab830a054200bc0ab00ca000424a8c0d168202ac0328001010e05cc24a8c0d06a6005c06d40ab81f60c9c07580ab000503ae24d8fbc80db1284083406380da016c0898083022a00c42508129000203ac6038491026e3b2c0318c0b0bca3b22031c4a10002016c031831f0156357c06f93b081d7128408b806301d633bc17c85ff02d5045e04380da8227134426a8c09181e042c45a4083974e43c40948ac101050436085806d115a1284340410b8216043427d81650217042c064410d8c5645c427280d08217188c3148443008d04261a1817c820f004497a41038032472207fc331048503f6249948c81f70a8401840f7867e24ca079c6ef01ed029e3f980a90142029c056809b284e0482078c05b016201aa003c0110032001a071c3d3243d034e09480d3014502160428d1b18c1005e00b80e2800f001c76b40ed800e0532075c017023d03a60038c4081c3001c12040db800e148a06cc00719a5034e003894c8197001cab040c9800e0a4a062c007051d02ee00389a0816b001c4d340af800e21d2056c00713b102a600389e0814f001c4ea40a1800e276a04dc0071335025e00389c4812b001c4df4093800e26b2048c0071381023600389aa8117001c4da4089800e271a042c00713fd01fe00389fc80ef001c4fb4071800e2802037c00713c501ae00389f280d3001c4f64067800e275a02bc007135d015600389a280a7001c4d44051800e2742027c0071415013600389b88087001c4cb4041800e281a01ec007141100ee00389f0806f001c4ce4033800e26ea018c00713cd00860038a02802b001c4fa4013800e2772007c007134900364f78007806e003c0aa946921a20a0c0ef952d2a460324003802d01ea080423c83da800f003c8c79399006e0064010835529d2023418280a0800b2ea419a803a800700146b690f3006237046db80030a56001c6ce80051ada31cc006831f264a07fc6e18d410106097c01e400d9b6e001c6ce80051ada3694006934123e2020c4798dc2801b36940188dc10006001c0028d6d001a434c1d3847d0ffd00360188dc11b6e000c5fe8d4104be363c1288d8110260032003c0051ada205c0028d6d000600c46e085e5000e00cc6db8bfd1a82097c6c7847d1b02080483891ef0aaa0034286850f0026005413b856d0462095c15a865b1b4a0c0c1828043077d00ce0038005040a35b2003c0051ada00c46e082bb05ba370c0168da50006199c00380030bca020c6db8bfd2a0614142b6403180323694020801900223b5a003d067000b0a9c002800703ea053a003c21d0065001615381f5002e36dc0028dc1003200442c6884b1b4a3d9416482bd0062370c6ce90650a7e4b24300816725d210fc62540059b6e000c0c98d810b3207d46a08005000d012600891e6806b438c01a8011050a4c941c894e90bda) (q (ReplayFast.packedGroup 6 0x5c24d800b004612340078015035e000405881cd0dea490c26684db00322a545198a9b0ad6058400d90e9000a438c016829c80371cec39b87df10721fbc1d08a8f1076295c19d801b14c1006600a800f0c6228b4548856b0c7e0062003c26d002e0044003800f002a2a84000863108522a648c18a84800f09b40138017003a001c0058023004a01fc020804f01a6167c871802d17a500961368027004612340b7807d000a438c003802d029d007e24d801d0046123400b826d29d6007c0138047160e167c018401f84da009400b801104ce00a404c8a0d01262acc0678abb1b2e007c3fd8615106a2a9c6838779247610a434f4029802e00ac01480b3006100ae01980308053005c03e81d10052012c024863f026e1bbca0f402983a201f413680171b2e15ac68d821727fe00143fd8ad6804b2ac457d8a150116002468d8af6803b00bc060800729d200ac00394e9005e55240ec8017003a4ae4012891301c90096017801d05ca438a00ec00729d2004413b8029000e53a40178035002209dc1a5802303b2002c091802500e6063c24d821521e200740e18096806b00bc011800705c6552400383850016359402e84708053244c014402f800e00bca74801104ee09d400281d9002e438c04792c311724a4401a86a3093e0c640968214806b001c01790e3002e4b0c17190f1189900be00281d9000e47c410093410a1a143c4898e0d01ca0d8401781428063001c0058ece80331bd430a840b245d002e00690e300620064005801080630034030800d03c20bc423e90e3264a193c0168143000a00be08c802f1f5e097c7c0402f823238ba014c0290722041401f8004805709d40084029896e0bcc002401b873a001200ac00f0012005c01a801b002a01b4058802900c61a4430c816100b2556c136873d00ea21443a140298002136c026401b899a0132007c029005601ec01b80150036003c02182e10d4900ae00b808c80530054021801b001e058403d8017011a02ac37884d3122202ec21b941700a9006e00084db2486000400a8043002e0234055803701c246543cc803b103a014c35d80ba802b43c400040058036020c921826d002e0014004803909ce005200fc63f091e515200dc38700190056094802e8027006c0014005802600143f9826d0052020a009c0ad000a1fcc009810d0151004e00287f3002a004c25080d700cd005600287f304da3a34041809b0306015a002c02b000a007c05080170152196c00a848d015a026ca1380db0026136c92180a6802b0054015c00500cd007e0028067093600560028017015202b49f790d100ae020ca4a809a800b017c00b865b000a2eec0158bb301064344921848d0002019462681b901b6016c26f8bb4800b007c022800526e6017c00b80150062291c5078a4519e62932018c8cf15922f540c18bd0802b01140ea8387000a4dcc02f80170dea196c5e780310a2e290c5e38ac717920054451401f800a4dcc02f808321a243c42468129003e299c5e38d1b163d007e00b865b003e01a45ec8acb0222028a034c01700d22f5468d8b2680d3196c05194270222036c564401f802e291c50786311499001602f801708522f145d78bbf000a133427384db158a2f045de869102c210dc0d58a40800b017c2148bbf0cb6490c0418a41000a011424988cf026e007c213405f802e10a40438bc5175e505c24d808327de2b145de9495148100c6214848d27de03b405c805f00622b1450780871cf1017e5e08a47010e124c5e840318d4a1e8437c837709a646fc0188080805700a43f980450df210a400b8bbb175e016c04386a517661e6c3cc8839103a019431f86bb284e123c2f2866c80530114214801728da1334014800117762ebc02d80870d4a2ecc3cd879f026e1cb439e805f00ca062c24880688053011400b803b0052290c5638bcf1792186406e802a805300ec02281d50852005c0148a4d141e29045239177010e1a443cf8a450f2a093a014c03b28da133402286f9002e00a45688bd9022205846ff4029807600a4022ce8d0df20ddc21480170fe601ac9f78045091a126c2f285e300de18fc1238017149a2904a17937308461a44523406f8fe62f545228bc71d2a509c339406b80022ebc0328087027501163f9817b0df2005c9f7848d093601145268a41285e290c52293730c7e309452340458fe61be400b8e9529de1e6440e80452982233c0848bcf121e24345de83b7013a487ca114045802e2f545df8bc726e6509caab8bd0805710a40148ac717922ef40158087026e2f1a014c4290052060c5628087159204dc248841d154900a65658bc10d4a044401480870f361e7c0d28bd10e5a1cf4248804500d3037ca71403b89b651b2017c09f014601a200fcbbd021e2bc200bc22101ce001c110801f0216003400b8064803f1b1c34c869d001a1fec87181e1282e00b4a7483e104ad005e8b8805b0002183c3fd80d5005e005c01d801f0131005e000811101961bd4485929900de005c595402f80d6007c013401b8036008e05280bf0032008c1e983d50022487c2b994e8804702d4250802f00ca0004006924326de008c06640b58186025c0718010809b490c0064033809a167c01940b39436167c03640ab811a167c03d40a5a1c60032004c009016502660048098813f002452440978012036203dc0090169) (ReplayFast.packedGroup 3 0xd21a2003400f801109360074011848d000e000400280090b3e000c067800b0c6210a40078b6316e2460c032400f8d76467c0ca400b8dde0224a448e29012a0e7404840038b3e1bbc2b583450562000c30986150c2201f403c8077015e1f8c72f85c30b7e17043a240098dde072c0048099022218541a28003253201f403840058002005c0058099000a00f2005c0010396001c13680170936007424686f5001601440678b7716fa02c4088863f026e1fec0808d832532114c8d3400b8dea072c2b58345010a044407e8021000b01f40094001800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30868 : (runProg 6 (evenMask 217) (s30868,get4 s30868 0) p30868).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 29] [30] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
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
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h36 h38 h40 h70 h76 h84 h86 h88 h94 h100 h104 h106 h112 h116 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30868 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R (R Z7719 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u86 86),Z4891,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1923,(R Z5690 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2947 113),(R Z6905 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4056 u76 76) u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1181,(R Z5030 u76 76),Z1181,Z1181⟩,⟨Z2229,Z6015,Z2229,Z2229⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7057 u30 30) u94 94),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z5180,Z1369,Z1369⟩,⟨(R u49 Z2509 49),Z6539,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3321,(R Z7235 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4670 u106 106),Z689,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5305 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2713 49),(R (R Z6768 u30 30) u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3581,(R (R Z7412 u30 30) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7742,(R u65 Z27 65)⟩,⟨(R Z965 u84 84),(R (R Z4925 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5742,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2990,(R Z6930 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R Z5056 u76 76),Z1259,Z1259⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z6087 u70 70),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,⟨(R u127 Z3163 127),(R (R Z7120 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z491,Z4468,Z491,Z491⟩,⟨Z1396,(R Z5229 u84 84),Z1396,Z1396⟩,⟨(R u113 Z2536 113),Z6659,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7254 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4744 u76 76) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5492 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2774 u38 38),Z6814,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,Z7804,(R u1 Z44 1)⟩,⟨(R Z996 u24 24),(R Z4971 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5805 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),(R (R (R Z6982 u30 30) u70 70) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4168,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1296,Z5104,Z1296,Z1296⟩,⟨Z2341,(R (R Z6190 u30 30) u94 94),Z2341,Z2341⟩,⟨Z3209,Z7151,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),(R Z4528 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1412,(R Z5255 u84 84),Z1412,Z1412⟩,⟨(R u113 Z2573 113),(R (R (R Z6720 u30 30) u70 70) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7292,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1796 100),Z5561,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2811 63),(R (R Z6837 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3665,(R (R (R Z7640 u30 30) u94 94) u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3915,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1095 22),(R Z5001 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2151,(R Z5842 u106 106),Z2151,Z2151⟩,⟨Z3080,(R Z7008 u70 70),Z3080,Z3080⟩⟩,⟨⟨(R u40 Z368 40),(R (R Z4226 u84 84) u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1328,Z5147,Z1328,Z1328⟩,⟨Z2382,Z6402,Z2382,Z2382⟩,⟨(R u127 Z3253 127),(R Z7185 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4610 u38 38),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1470 u30 30),(R (R Z5284 u38 38) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2636 113),Z6744,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R (R Z7343 u30 30) u94 94),Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4825,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1871,(R Z5599 u38 38),Z1871,Z1871⟩,⟨Z2860,(R Z6871 u116 116),Z2860,Z2860⟩,⟨Z3722,Z7681,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3774,(R (R (R Z7724 u30 30) u94 94) u116 116),(R u1 Z7 1)⟩,⟨Z917,Z4902,Z917,Z917⟩,⟨Z1967,(R Z5720 u38 38),Z1967,Z1967⟩,⟨(R u113 Z2956 113),(R Z6909 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4086 u38 38) u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 Z1228 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2240 u111 111),(R Z6035 u70 70),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7067,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1376,(R Z5208 u84 84),Z1376,Z1376⟩,⟨(R u49 Z2524 49),(R Z6559 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R (R Z7239 u30 30) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R Z695 u30 30),Z4690,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5312 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2731 113),Z6777,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3587,(R Z7431 u116 116),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3842,Z7754,(R u65 Z31 65)⟩,⟨Z972,(R (R (R Z4930 u76 76) u84 84) u106 106),Z972,Z972⟩,⟨(R u40 Z2040 40),(R (R Z5789 u38 38) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3002,(R Z6937 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z239 65),Z4142,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R Z5061 u84 84),Z1265,Z1265⟩,⟨Z2314,Z6111,Z2314,Z2314⟩,⟨Z3175,(R (R (R Z7125 u30 30) u94 94) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4480 u38 38),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1400,(R Z5236 u84 84),Z1400,Z1400⟩,⟨Z2541,Z6675,Z2541,Z2541⟩,⟨Z3432,Z7263,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z733 15),(R Z4749 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5534,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2790,Z6820,Z2790,Z2790⟩,⟨Z3635,(R (R Z7578 u30 30) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R Z7815 u116 116),(R u65 Z65 65)⟩,⟨(R u22 Z1032 22),(R Z4976 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2135,(R Z5814 u38 38),Z2135,Z2135⟩,⟨(R u127 Z3049 127),(R (R (R Z6987 u30 30) u70 70) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4182,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1303,Z5109,Z1303,Z1303⟩,⟨(R Z2345 u111 111),Z6211,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R (R Z3226 u94 94) u128 128),(R Z7164 u116 116),(R (R Z3226 u94 94) u128 128),(R (R Z3226 u94 94) u128 128)⟩⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨Z1420,(R (R Z5261 u84 84) u106 106),Z1420,Z1420⟩,⟨(R u113 Z2577 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3467,Z7305,Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4778 u84 84),Z758,Z758⟩,⟨(R u100 Z1800 100),(R Z5567 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2829,Z6847,Z2829,Z2829⟩,⟨Z3690,Z7644,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3990,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1148,(R Z5006 u76 76),Z1148,Z1148⟩,⟨Z2155,Z5855,Z2155,Z2155⟩,⟨Z3087,(R (R Z7024 u70 70) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4246 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1335 u94 94),(R Z5160 u38 38),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u112 Z2390 112),(R (R Z6494 u30 30) u94 94),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3259 127),Z7192,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4620 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R Z5289 u84 84),Z1492,Z1492⟩,⟨Z2662,Z6751,Z2662,Z2662⟩,⟨Z3538,(R (R (R Z7350 u30 30) u94 94) u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4852 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5619 u38 38),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2881 u24 24),Z6880,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3727,(R (R Z7691 u30 30) u94 94),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3797,(R (R Z7729 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z937,(R Z4910 u76 76),Z937,Z937⟩,⟨(R (R Z1976 u70 70) u104 104),Z5726,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2966,(R Z6916 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4096 u76 76) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5042 u76 76),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2246,(R (R (R Z6057 u30 30) u70 70) u94 94),Z2246,Z2246⟩,⟨(R u63 Z3127 63),(R (R Z7096 u30 30) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,Z4426,Z472,Z472⟩,⟨Z1383,(R Z5220 u84 84),Z1383,Z1383⟩,⟨(R u113 Z2528 113),Z6587,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z7244 u30 30) u94 94),Z3352,Z3352⟩⟩,⟨⟨Z710,Z4708,Z710,Z710⟩,⟨(R u88 Z1649 88),(R Z5457 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2739 113),Z6785,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3594,(R (R Z7435 u30 30) u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3849,Z7762,(R u1 Z36 1)⟩,⟨Z979,(R (R Z4935 u76 76) u84 84),Z979,Z979⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5795 u38 38),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R Z3012 u106 106),(R (R (R Z6971 u30 30) u70 70) u94 94),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4154 u38 38),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1282,(R (R Z5066 u84 84) u106 106),Z1282,Z1282⟩,⟨Z2326,Z6147,Z2326,Z2326⟩,⟨Z3194,Z7129,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨Z1404,(R Z5241 u84 84),Z1404,Z1404⟩,⟨(R u49 Z2545 49),Z6695,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7280 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z741 15),Z4757,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1750 100),(R (R Z5552 u38 38) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2800,(R Z6826 u116 116),Z2800,Z2800⟩,⟨Z3642,(R (R Z7587 u30 30) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3878,(R Z7840 u116 116),(R Z87 u70 70)⟩,⟨(R Z1070 u86 86),(R (R Z4982 u38 38) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2141,(R Z5820 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R (R (R Z6991 u30 30) u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4194 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1311 u30 30),Z5114,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2355,(R Z6223 u116 116),Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z7171 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z586,Z4552,Z586,Z586⟩,⟨Z1433,(R Z5266 u84 84),Z1433,Z1433⟩,⟨(R u49 Z2596 49),Z6733,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3495,(R (R Z7332 u30 30) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z763 15),(R Z4783 u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1848 100),Z5572,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2841 127),Z6854,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3696,Z7650,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4014 u38 38),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z5021 u38 38) u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2191,Z5963,Z2191,Z2191⟩,⟨Z3094,(R (R Z7034 u70 70) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1339 u94 94),(R Z5165 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6511 u30 30) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),Z7215,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4644,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1496 u94 94),(R (R Z5293 u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2671 u36 36),Z6756,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3553,(R Z7359 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4873 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,(R Z5635 u106 106),Z1901,Z1901⟩,⟨(R u49 Z2914 49),(R (R (R Z6890 u30 30) u70 70) u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3735,(R (R Z7695 u30 30) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7735,(R u65 Z23 65)⟩,⟨Z941,(R Z4919 u76 76),Z941,Z941⟩,⟨(R u40 Z1984 40),(R Z5735 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2981,(R Z6922 u70 70),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z206 1),(R Z4116 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,(R Z5049 u76 76),Z1238,Z1238⟩,⟨(R Z2266 u36 36),(R Z6067 u70 70),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3152 127),(R Z7115 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z482,(R Z4444 u106 106),Z482,Z482⟩,⟨Z1390,(R Z5224 u84 84),Z1390,Z1390⟩,⟨(R u113 Z2532 113),Z6611,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,Z7248,Z3392,Z3392⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4734 u76 76) u84 84),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5481 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2753,Z6792,Z2753,Z2753⟩,⟨Z3615,(R (R Z7442 u30 30) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R Z7767 u116 116),(R u1 Z40 1)⟩,⟨Z986,(R (R Z4959 u76 76) u106 106),Z986,Z986⟩,⟨Z2104,(R (R Z5800 u38 38) u106 106),Z2104,Z2104⟩,⟨(R Z3016 u106 106),(R Z6977 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4160,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1287,(R Z5071 u84 84),Z1287,Z1287⟩,⟨Z2330,Z6163,Z2330,Z2330⟩,⟨(R Z3201 u30 30),Z7136,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4518 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1408,(R Z5247 u84 84),Z1408,Z1408⟩,⟨(R u49 Z2549 49),(R Z6715 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z7287 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),Z4765,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z5557 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2804 u86 86),(R (R Z6830 u30 30) u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3649,(R (R Z7635 u30 30) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R Z7852 u116 116),(R u1 Z92 1)⟩,⟨Z1075,(R Z4991 u76 76),Z1075,Z1075⟩,⟨Z2145,Z5830,Z2145,Z2145⟩,⟨Z3068,(R Z6999 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z349,(R Z4212 u84 84),Z349,Z349⟩,⟨Z1318,(R Z5129 u38 38),Z1318,Z1318⟩,⟨(R (R Z2370 u38 38) u48 48),Z6302,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u63 Z3239 63),Z7178,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z590,(R (R Z4596 u38 38) u106 106),Z590,Z590⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5279 u38 38) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7338,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z787 79),(R Z4819 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5580,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u127 Z2850 127),(R Z6860 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3715,Z7659,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z149,Z4046,Z149,Z149⟩,⟨(R u88 Z1161 88),(R (R Z5026 u38 38) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2219,Z5995,Z2219,Z2219⟩,⟨Z3100,Z7047,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z437 65),(R Z4334 u38 38),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1363,(R Z5175 u106 106),Z1363,Z1363⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z6525 u30 30) u94 94),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z7228,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,(R Z4656 u106 106),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5300 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2701 49),(R Z6761 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z7387,Z3572,Z3572⟩⟩,⟨⟨(R u22 Z876 22),(R Z4884 u106 106),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1918,(R Z5654 u38 38),Z1918,Z1918⟩,⟨(R u49 Z2932 49),(R Z6900 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3745,(R (R Z7703 u30 30) u94 94),Z3745,Z3745⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R (R (R Z7720 u30 30) u94 94) u116 116),(R u1 Z4 1)⟩,⟨(R (R Z913 u84 84) u86 86),Z4893,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1955,(R Z5717 u38 38),Z1955,Z1955⟩,⟨(R u113 Z2952 113),(R (R (R Z6906 u30 30) u70 70) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4062 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1216 88),(R Z5031 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2236 u111 111),(R Z6019 u116 116),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7058,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4358,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,Z5190,Z1370,Z1370⟩,⟨(R u49 Z2514 49),Z6547,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z7236,Z3323,Z3323⟩⟩,⟨⟨(R Z692 u30 30),(R Z4672 u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5306 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2717 49),Z6774,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3582,(R (R Z7423 u30 30) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7744,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),(R (R Z4926 u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5746,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2992,(R Z6934 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z233 65),Z4134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R Z5058 u84 84),Z1260,Z1260⟩,⟨Z2295,(R (R Z6091 u70 70) u116 116),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z7122 u30 30) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z502,Z4470,Z502,Z502⟩,⟨Z1397,(R Z5230 u84 84),Z1397,Z1397⟩,⟨(R u113 Z2537 113),(R Z6663 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z7255,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z730 15),(R Z4745 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2781,Z6817,Z2781,Z2781⟩,⟨Z3620,(R Z7486 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,Z7807,(R u1 Z45 1)⟩,⟨Z1023,(R (R Z4972 u76 76) u106 106),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5806 u38 38),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3035 63),(R (R (R Z6983 u30 30) u70 70) u94 94),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4170,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1297,(R Z5106 u38 38),Z1297,Z1297⟩,⟨(R Z2342 u111 111),(R (R Z6191 u30 30) u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩,⟨⟨(R Z562 u76 76),Z4530,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1413,(R Z5256 u84 84),Z1413,Z1413⟩,⟨(R u113 Z2574 113),(R Z6721 u70 70),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,Z7295,Z3462,Z3462⟩⟩,⟨⟨(R u79 Z752 79),(R Z4773 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1797 100),Z5564,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2814 63),(R (R Z6838 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3666,(R (R Z7641 u30 30) u94 94),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3978,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R Z5003 u38 38) u76 76),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2152,(R Z5844 u106 106),Z2152,Z2152⟩,⟨Z3084,(R (R Z7013 u70 70) u116 116),Z3084,Z3084⟩⟩,⟨⟨(R Z374 u24 24),(R Z4234 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1329,(R Z5157 u38 38),Z1329,Z1329⟩,⟨Z2383,(R (R Z6450 u30 30) u94 94),Z2383,Z2383⟩,⟨(R u127 Z3254 127),Z7186,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4612 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1471 u30 30),(R (R Z5285 u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2645 u116 116),Z6747,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3531,(R (R Z7344 u30 30) u94 94),Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z4829 u38 38),Z811,Z811⟩,⟨(R Z1892 u38 38),Z5606,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2862 40),Z6873,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3724,(R Z7682 u116 116),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3793,(R (R Z7725 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z922,Z4903,Z922,Z922⟩,⟨(R Z1971 u104 104),(R Z5722 u38 38),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6911 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4088 u38 38) u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5039 u76 76) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2241 u111 111),(R Z6039 u70 70),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3124,(R (R Z7071 u30 30) u94 94),Z3124,Z3124⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨Z1377,(R (R Z5213 u38 38) u84 84),Z1377,Z1377⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7240 u30 30) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z696 u30 30),Z4692,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5422 u38 38),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2732 113),Z6778,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3589,Z7432,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3843,Z7755,(R u65 Z32 65)⟩,⟨Z973,(R (R Z4931 u76 76) u84 84),Z973,Z973⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R Z5791 u38 38),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3004,(R (R Z6943 u70 70) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R Z244 u70 70),Z4146,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1267,(R Z5062 u84 84),Z1267,Z1267⟩,⟨Z2317,Z6131,Z2317,Z2317⟩,⟨Z3177,(R (R Z7126 u30 30) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4482,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1401,(R (R Z5238 u38 38) u84 84),Z1401,Z1401⟩,⟨(R u49 Z2542 49),(R Z6679 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z7269 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z734 15),(R Z4750 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5535 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2791,Z6821,Z2791,Z2791⟩,⟨Z3637,(R (R Z7584 u30 30) u94 94),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,Z7836,(R u65 Z69 65)⟩,⟨Z1063,(R Z4977 u76 76),Z1063,Z1063⟩,⟨Z2138,(R Z5816 u38 38),Z2138,Z2138⟩,⟨(R u127 Z3050 127),(R (R (R Z6988 u30 30) u70 70) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4184,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1304,Z5110,Z1304,Z1304⟩,⟨(R Z2347 u111 111),Z6215,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R (R Z3227 u94 94) u128 128),Z7165,(R (R Z3227 u94 94) u128 128),(R (R Z3227 u94 94) u128 128)⟩⟩,⟨⟨Z580,Z4542,Z580,Z580⟩,⟨Z1421,(R Z5262 u84 84),Z1421,Z1421⟩,⟨(R Z2593 u116 116),(R Z6729 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3488,Z7320,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z759 15),(R Z4779 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1808,(R Z5569 u106 106),Z1808,Z1808⟩,⟨(R u127 Z2834 127),Z6848,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3691,Z7646,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4002,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),(R Z5009 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2156,Z5856,Z2156,Z2156⟩,⟨Z3091,(R Z7026 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z406,(R Z4248 u84 84),Z406,Z406⟩,⟨(R Z1336 u94 94),(R Z5162 u38 38),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2394,(R (R Z6495 u30 30) u94 94),Z2394,Z2394⟩,⟨(R u127 Z3261 127),Z7193,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4624 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,(R Z5290 u84 84),Z1493,Z1493⟩,⟨Z2665,Z6752,Z2665,Z2665⟩,⟨Z3539,(R (R Z7351 u30 30) u94 94),Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4869 u38 38) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5622 u38 38),Z1897,Z1897⟩,⟨(R u88 Z2889 88),(R Z6882 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3729,(R (R Z7692 u30 30) u94 94),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R (R (R Z7730 u30 30) u94 94) u116 116),(R u65 Z20 65)⟩,⟨Z938,(R (R Z4912 u38 38) u76 76),Z938,Z938⟩,⟨Z1977,Z5727,Z1977,Z1977⟩,⟨Z2976,(R Z6917 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z199 1),(R Z4098 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5045 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2252,(R (R (R Z6058 u30 30) u70 70) u94 94),Z2252,Z2252⟩,⟨(R u63 Z3128 63),(R (R Z7107 u30 30) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z475,Z4428,Z475,Z475⟩,⟨Z1387,(R Z5221 u84 84),Z1387,Z1387⟩,⟨(R u113 Z2529 113),(R Z6591 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,(R (R (R Z7245 u30 30) u94 94) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4728,(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5474 u38 38) u106 106),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u113 Z2743 113),Z6788,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3595,(R (R Z7439 u30 30) u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R Z7763 u116 116),(R u1 Z37 1)⟩,⟨Z980,(R (R Z4936 u76 76) u84 84),Z980,Z980⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z5796 u38 38) u106 106),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3013,(R Z6972 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u22 Z264 22),(R Z4155 u38 38),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1283,(R Z5067 u84 84),Z1283,Z1283⟩,⟨Z2327,Z6151,Z2327,Z2327⟩,⟨Z3198,Z7131,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z517 15),Z4496,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1405,(R Z5244 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2546 49),(R Z6703 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,Z7281,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z742 79),(R Z4759 u38 38),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1751 100),(R Z5553 u38 38),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2801 u86 86),Z6827,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3644,Z7597,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3879,(R Z7841 u116 116),(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),(R (R Z4984 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2142,Z5823,Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6992 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4198 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1314 u30 30),(R Z5118 u38 38),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2358,Z6227,Z2358,Z2358⟩,⟨(R u63 Z3235 63),Z7173,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z587,(R Z4590 u38 38),Z587,Z587⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5267 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2597 49),Z6736,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,Z7333,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z764 15),(R Z4806 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1853 100),Z5575,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z2846 127),Z6855,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3697,Z7651,Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z139,(R Z4016 u38 38),Z139,Z139⟩,⟨(R u88 Z1156 88),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,(R (R Z5985 u30 30) u94 94),Z2212,Z2212⟩,⟨Z3095,Z7041,Z3095,Z3095⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1340 u94 94),Z5166,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6515 u30 30) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R Z7216 u30 30) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4648,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1497 u94 94),(R (R Z5295 u84 84) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2672 u36 36),Z6758,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3561,Z7360,Z3561,Z3561⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4874 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,Z5638,Z1906,Z1906⟩,⟨(R u49 Z2920 49),(R Z6891 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3737,(R (R Z7696 u30 30) u94 94),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3820,Z7737,(R u65 Z24 65)⟩,⟨Z943,(R Z4920 u76 76),Z943,Z943⟩,⟨Z2015,(R Z5736 u106 106),Z2015,Z2015⟩,⟨Z2984,(R Z6923 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z207 1),(R Z4118 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1247,(R Z5050 u76 76),Z1247,Z1247⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z6071 u70 70),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,⟨(R u127 Z3153 127),Z7117,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨Z1392,(R (R Z5226 u38 38) u84 84),Z1392,Z1392⟩,⟨(R u113 Z2533 113),Z6615,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,Z7249,Z3394,Z3394⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4737 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u22 Z2757 22),Z6806,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3616,(R (R Z7443 u30 30) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,Z7768,(R u1 Z41 1)⟩,⟨Z990,(R Z4964 u76 76),Z990,Z990⟩,⟨Z2107,(R (R Z5801 u38 38) u106 106),Z2107,Z2107⟩,⟨(R Z3017 u106 106),(R (R Z6979 u70 70) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4162 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1288,(R Z5072 u84 84),Z1288,Z1288⟩,⟨Z2331,Z6175,Z2331,Z2331⟩,⟨(R Z3202 u30 30),Z7139,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4520 u38 38),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1409,(R (R Z5249 u38 38) u84 84),Z1409,Z1409⟩,⟨(R u49 Z2550 49),(R Z6716 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3454,Z7289,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),Z4767,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1787 u36 36),(R Z5558 u38 38),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2805 u86 86),(R (R Z6833 u30 30) u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3651,(R (R Z7637 u30 30) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1082 22),(R (R Z4993 u38 38) u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2146,Z5831,Z2146,Z2146⟩,⟨Z3071,(R Z7000 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z353,(R (R Z4218 u38 38) u84 84),Z353,Z353⟩,⟨Z1322,(R Z5139 u38 38),Z1322,Z1322⟩,⟨(R u112 Z2376 112),(R (R Z6306 u30 30) u94 94),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u63 Z3241 63),Z7179,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z591,(R Z4598 u38 38),Z591,Z591⟩,⟨Z1447,(R (R Z5280 u38 38) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2633 113),Z6740,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3508,(R Z7340 u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4820,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5584,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6861,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,(R Z7664 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z152,Z4048,Z152,Z152⟩,⟨(R u88 Z1162 88),(R (R Z5027 u38 38) u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2223,Z5999,Z2223,Z2223⟩,⟨Z3101,Z7051,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,(R Z5176 u106 106),Z1364,Z1364⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R Z6527 u30 30) u94 94),(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩,⟨⟨Z671,(R Z4661 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5301 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6762,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7389 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u22 Z877 22),(R Z4886 u106 106),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1919,Z5661,Z1919,Z1919⟩,⟨(R u113 Z2940 113),(R Z6901 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3746,(R (R Z7707 u30 30) u94 94),Z3746,Z3746⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7721 u30 30) u94 94),(R u1 Z5 1)⟩,⟨(R Z914 u84 84),Z4897,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1956,(R (R Z5718 u38 38) u106 106),Z1956,Z1956⟩,⟨(R u113 Z2953 113),(R Z6907 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z166 u36 36),(R Z4076 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u88 Z1217 88),(R Z5034 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2237 u111 111),Z6023,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3120 u128 128),Z7062,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,Z5191,Z1371,Z1371⟩,⟨(R u49 Z2515 49),Z6551,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7237,Z3324,Z3324⟩⟩,⟨⟨Z693,Z4676,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5310 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),Z6775,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3585,Z7424,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7746,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),(R (R (R Z4928 u38 38) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5750,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2995,(R (R (R Z6935 u30 30) u70 70) u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z237 65),Z4138,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R Z5059 u84 84),Z1262,Z1262⟩,⟨Z2300,(R Z6095 u70 70),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z7123 u30 30) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4472,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1398,(R Z5232 u84 84),Z1398,Z1398⟩,⟨(R u113 Z2538 113),Z6667,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z7256,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,(R Z5512 u38 38),Z1712,Z1712⟩,⟨Z2782,(R (R Z6818 u30 30) u94 94),Z2782,Z2782⟩,⟨Z3632,(R (R Z7567 u30 30) u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7811,(R u65 Z63 65)⟩,⟨(R u22 Z1025 22),(R Z4973 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2133 u106 106),(R Z5808 u38 38),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R (R (R Z6984 u30 30) u70 70) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4172,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1298,Z5107,Z1298,Z1298⟩,⟨(R Z2343 u111 111),Z6199,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3220,Z7159,Z3220,Z3220⟩⟩,⟨⟨Z567,Z4532,Z567,Z567⟩,⟨Z1414,(R (R Z5259 u38 38) u84 84),Z1414,Z1414⟩,⟨(R u113 Z2575 113),(R Z6722 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R (R Z7296 u30 30) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4775 u38 38) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1798 100),Z5565,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2815 63),Z6842,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3670,(R (R Z7642 u30 30) u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3980,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5004 u76 76),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2153,(R Z5850 u106 106),Z2153,Z2153⟩,⟨Z3085,(R Z7015 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u88 Z385 88),(R Z4236 u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1330,(R (R Z5158 u38 38) u106 106),Z1330,Z1330⟩,⟨(R u112 Z2388 112),Z6462,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u127 Z3256 127),Z7190,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z643,(R Z4614 u38 38),Z643,Z643⟩,⟨Z1490,(R Z5286 u84 84),Z1490,Z1490⟩,⟨Z2652,Z6748,Z2652,Z2652⟩,⟨Z3534,(R (R Z7347 u30 30) u94 94),Z3534,Z3534⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4831 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1893 u38 38),(R Z5617 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u40 Z2871 40),(R Z6875 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3725,(R Z7685 u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3794,(R (R Z7726 u30 30) u94 94),(R u1 Z9 1)⟩,⟨Z925,(R (R Z4904 u76 76) u84 84),Z925,Z925⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5723 u38 38),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2961,(R (R Z6914 u70 70) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4092 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5040 u76 76) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2242,(R Z6043 u70 70),Z2242,Z2242⟩,⟨(R u63 Z3125 63),Z7072,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z460,(R Z4393 u106 106),Z460,Z460⟩,⟨Z1381,(R Z5214 u84 84),Z1381,Z1381⟩,⟨(R u113 Z2526 113),Z6571,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R (R Z7242 u30 30) u94 94),Z3328,Z3328⟩⟩,⟨⟨(R Z697 u30 30),Z4704,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1629 u30 30),(R Z5424 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2733 113),Z6780,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3591,Z7433,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7756 u116 116),(R u65 Z34 65)⟩,⟨Z974,(R (R Z4932 u76 76) u84 84),Z974,Z974⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R Z5793 u38 38),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3006,(R Z6959 u70 70),Z3006,Z3006⟩⟩,⟨⟨Z249,Z4148,Z249,Z249⟩,⟨Z1268,(R (R Z5064 u38 38) u84 84),Z1268,Z1268⟩,⟨Z2318,Z6135,Z2318,Z2318⟩,⟨Z3182,(R (R Z7127 u30 30) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z510 u106 106),Z4484,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1402,(R Z5239 u84 84),Z1402,Z1402⟩,⟨(R u49 Z2543 49),Z6683,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,Z7270,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z735 15),(R Z4751 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1736 u36 36),Z5540,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2793,Z6823,Z2793,Z2793⟩,⟨Z3639,(R (R (R Z7585 u30 30) u94 94) u116 116),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7837 u116 116),(R u65 Z70 65)⟩,⟨Z1064,(R Z4978 u76 76),Z1064,Z1064⟩,⟨Z2139,(R Z5817 u106 106),Z2139,Z2139⟩,⟨(R u127 Z3051 127),(R (R (R (R Z6989 u30 30) u70 70) u94 94) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4186,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1308,Z5112,Z1308,Z1308⟩,⟨Z2348,Z6219,Z2348,Z2348⟩,⟨(R (R Z3229 u94 94) u128 128),Z7166,(R (R Z3229 u94 94) u128 128),(R (R Z3229 u94 94) u128 128)⟩⟩,⟨⟨Z581,Z4544,Z581,Z581⟩,⟨Z1424,(R Z5263 u84 84),Z1424,Z1424⟩,⟨Z2594,(R Z6730 u70 70),Z2594,Z2594⟩,⟨Z3489,(R (R Z7321 u30 30) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z760 15),(R Z4781 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5570 u106 106),Z1817,Z1817⟩,⟨(R u127 Z2837 127),Z6852,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3692,Z7647,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4006,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z5010 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2159,(R Z5955 u70 70),Z2159,Z2159⟩,⟨Z3092,(R (R Z7028 u70 70) u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z411 1),(R Z4250 u84 84),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1337 u94 94),(R Z5163 u38 38),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2399 u106 106),(R (R Z6499 u30 30) u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7199 u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z648 79),Z4628,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1494 u94 94),(R Z5291 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2668 u36 36),(R (R Z6753 u30 30) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,(R (R Z7352 u30 30) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4870 u38 38),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1899,(R Z5623 u38 38),Z1899,Z1899⟩,⟨(R (R (R Z2906 u104 104) u116 116) u128 128),(R Z6884 u70 70),(R (R (R Z2906 u104 104) u116 116) u128 128),(R (R (R Z2906 u104 104) u116 116) u128 128)⟩,⟨Z3732,(R (R Z7693 u30 30) u94 94),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3800,(R (R (R Z7731 u30 30) u94 94) u116 116),(R u65 Z21 65)⟩,⟨Z939,(R (R Z4914 u76 76) u106 106),Z939,Z939⟩,⟨(R u40 Z1978 40),Z5730,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,(R Z6920 u70 70),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z200 1),(R Z4100 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1235,(R Z5046 u76 76),Z1235,Z1235⟩,⟨Z2258,(R (R (R Z6059 u30 30) u70 70) u94 94),Z2258,Z2258⟩,⟨(R u63 Z3140 63),Z7108,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,(R Z4436 u38 38),Z478,Z478⟩,⟨Z1388,(R Z5222 u84 84),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6595,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R Z7246 u30 30) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z720 u94 94),Z4730,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5478 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),Z6789,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,(R (R Z7440 u30 30) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,Z7765,(R u1 Z38 1)⟩,⟨Z984,(R Z4955 u76 76),Z984,Z984⟩,⟨Z2083,(R (R Z5797 u38 38) u106 106),Z2083,Z2083⟩,⟨(R Z3014 u106 106),(R Z6973 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4156 u38 38),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1285,(R Z5068 u84 84),Z1285,Z1285⟩,⟨Z2328,Z6155,Z2328,Z2328⟩,⟨(R Z3199 u30 30),Z7132,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4510,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1406,(R Z5245 u84 84),Z1406,Z1406⟩,⟨(R u49 Z2547 49),(R Z6713 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3445,Z7282,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z743 79),(R Z4761 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1763 u106 106),(R Z5554 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2802 u86 86),Z6828,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3645,(R (R Z7633 u30 30) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7846 u116 116),(R u1 Z90 1)⟩,⟨(R Z1072 u86 86),(R Z4989 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2143,Z5826,Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R Z6995 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4206 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1316,(R Z5120 u106 106),Z1316,Z1316⟩,⟨Z2367,(R (R Z6250 u30 30) u94 94),Z2367,Z2367⟩,⟨(R u63 Z3237 63),Z7176,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R Z4592 u38 38),Z588,Z588⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5277 u38 38) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2598 49),(R (R Z6737 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,Z7334,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z766 15),Z4815,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1859 100),Z5576,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u127 Z2847 127),Z6857,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3701,(R Z7657 u116 116),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R Z4021 u106 106),Z141,Z141⟩,⟨(R u88 Z1158 88),(R (R Z5023 u38 38) u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,(R (R Z5987 u30 30) u94 94),Z2214,Z2214⟩,⟨Z3096,(R (R Z7042 u30 30) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5167,Z1341,Z1341⟩,⟨(R u112 Z2493 112),(R (R (R Z6521 u30 30) u94 94) u116 116),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u63 Z3269 63),Z7225,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4652 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R (R Z5296 u84 84) u106 106),Z1499,Z1499⟩,⟨(R Z2673 u36 36),Z6759,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3563,Z7361,Z3563,Z3563⟩⟩,⟨⟨Z864,(R Z4875 u38 38),Z864,Z864⟩,⟨Z1911,Z5640,Z1911,Z1911⟩,⟨(R u49 Z2921 49),(R Z6895 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R (R Z7700 u30 30) u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,Z7739,(R u65 Z25 65)⟩,⟨Z961,(R (R Z4923 u76 76) u84 84),Z961,Z961⟩,⟨Z2016,Z5738,Z2016,Z2016⟩,⟨Z2987,(R Z6924 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z211 1),(R Z4120 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1248,(R Z5054 u76 76),Z1248,Z1248⟩,⟨(R u112 Z2274 112),(R Z6079 u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3154 127),(R (R Z7118 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z484,Z4452,Z484,Z484⟩,⟨Z1393,(R Z5227 u84 84),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6623,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,Z7251,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z726 15),(R Z4740 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u22 Z2762 22),(R (R Z6807 u30 30) u94 94),(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3617,Z7451,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3862,Z7786,(R u1 Z42 1)⟩,⟨(R Z991 u24 24),(R Z4968 u76 76),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2108,(R Z5802 u38 38),Z2108,Z2108⟩,⟨Z3018,(R Z6980 u70 70),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4164 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1290,(R Z5093 u38 38),Z1290,Z1290⟩,⟨Z2339,Z6186,Z2339,Z2339⟩,⟨(R Z3203 u30 30),Z7144,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),Z4522,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,(R Z5250 u84 84),Z1410,Z1410⟩,⟨(R u49 Z2551 49),(R Z6718 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z7290 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),(R Z4770 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1788 u36 36),(R Z5559 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,(R (R Z6835 u30 30) u94 94),Z2806,Z2806⟩,⟨Z3661,(R (R Z7638 u30 30) u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u22 Z1083 22),(R (R Z4995 u76 76) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2148,(R Z5838 u106 106),Z2148,Z2148⟩,⟨Z3074,(R (R Z7006 u70 70) u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4220 u38 38) u84 84),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1323,(R Z5141 u106 106),Z1323,Z1323⟩,⟨(R u112 Z2377 112),Z6311,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3242 63),Z7180,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z618,(R Z4600 u38 38),Z618,Z618⟩,⟨Z1467,(R (R Z5282 u38 38) u84 84),Z1467,Z1467⟩,⟨(R u113 Z2634 113),Z6742,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3510,Z7341,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z792 79),Z4821,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5585,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2855,Z6862,Z2855,Z2855⟩,⟨Z3718,Z7665,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z158,(R Z4050 u76 76),Z158,Z158⟩,⟨Z1168,(R (R Z5028 u38 38) u76 76),Z1168,Z1168⟩,⟨Z2224,Z6011,Z2224,Z2224⟩,⟨Z3107,Z7052,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,(R Z5177 u106 106),Z1366,Z1366⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R Z6531 u30 30) u94 94),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩,⟨Z3318,Z7230,Z3318,Z3318⟩⟩,⟨⟨Z676,(R Z4664 u106 106),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5302 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),Z6763,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3577,(R Z7395 u116 116),Z3577,Z3577⟩⟩,⟨⟨Z888,(R Z4887 u106 106),Z888,Z888⟩,⟨Z1920,Z5662,Z1920,Z1920⟩,⟨(R u113 Z2943 113),(R Z6902 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3747,(R (R (R Z7709 u30 30) u94 94) u116 116),Z3747,Z3747⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R (R Z7722 u30 30) u94 94),(R u1 Z6 1)⟩,⟨(R Z915 u86 86),Z4901,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1958,(R Z5719 u38 38),Z1958,Z1958⟩,⟨(R u113 Z2955 113),(R Z6908 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4080 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2238 u111 111),(R Z6031 u70 70),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R Z3122 u116 116) u128 128),Z7066,(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z5192,Z1375,Z1375⟩,⟨(R u49 Z2518 49),Z6555,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R (R Z7238 u30 30) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z694 u30 30),Z4688,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1606,(R Z5311 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R Z6776 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3586,Z7425,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,Z7747,(R u65 Z30 65)⟩,⟨Z969,(R (R Z4929 u76 76) u84 84),Z969,Z969⟩,⟨(R Z2029 u111 111),Z5752,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2998,(R Z6936 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R Z5060 u84 84),Z1264,Z1264⟩,⟨Z2312,Z6103,Z2312,Z2312⟩,⟨(R u127 Z3166 127),(R (R Z7124 u30 30) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4478 u38 38),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1399,(R Z5234 u84 84),Z1399,Z1399⟩,⟨(R u113 Z2540 113),Z6669,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7262 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z732 15),(R Z4748 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5533 u38 38),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2787,Z6819,Z2787,Z2787⟩,⟨Z3633,Z7570,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,Z7814,(R u65 Z64 65)⟩,⟨(R u22 Z1031 22),(R Z4974 u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2134 u106 106),(R Z5809 u38 38),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R (R (R Z6986 u30 30) u70 70) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4178,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1302,(R Z5108 u106 106),Z1302,Z1302⟩,⟨(R Z2344 u111 111),Z6203,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R (R Z3225 u94 94) u128 128),Z7162,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨Z576,Z4534,Z576,Z576⟩,⟨Z1418,(R Z5260 u84 84),Z1418,Z1418⟩,⟨(R u113 Z2576 113),(R Z6723 u70 70),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3465,(R Z7304 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4777 u84 84) u106 106),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R u100 Z1799 100),(R Z5566 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2826 63),Z6844,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3689,Z7643,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R Z5005 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2154,(R Z5851 u106 106),Z2154,Z2154⟩,⟨Z3086,(R Z7023 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z396 88),(R Z4242 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1334,(R Z5159 u38 38),Z1334,Z1334⟩,⟨(R u112 Z2389 112),(R Z6482 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u127 Z3257 127),(R (R Z7191 u30 30) u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4616 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z5287 u84 84),Z1491,Z1491⟩,⟨Z2656,Z6749,Z2656,Z2656⟩,⟨Z3536,(R (R Z7348 u30 30) u94 94),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4850 u38 38),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5618 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u40 Z2873 40),(R Z6878 u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3726,(R Z7686 u116 116),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R (R (R Z7727 u30 30) u94 94) u116 116),(R u1 Z18 1)⟩,⟨Z926,(R Z4907 u76 76),Z926,Z926⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5724 u38 38),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2965,(R Z6915 u70 70),Z2965,Z2965⟩⟩,⟨⟨Z194,(R (R Z4094 u76 76) u106 106),Z194,Z194⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5041 u76 76) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2245,(R Z6054 u70 70),Z2245,Z2245⟩,⟨(R u63 Z3126 63),Z7095,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z471,(R Z4395 u106 106),Z471,Z471⟩,⟨Z1382,(R (R Z5215 u84 84) u106 106),Z1382,Z1382⟩,⟨(R u113 Z2527 113),Z6583,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R (R Z7243 u30 30) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z704,Z4706,Z704,Z704⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5436 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),(R (R Z6782 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3593,(R (R Z7434 u30 30) u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3848,Z7758,Z35⟩,⟨Z978,(R (R Z4934 u76 76) u84 84),Z978,Z978⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5794 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3009,(R (R (R Z6960 u30 30) u70 70) u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u22 Z255 22),(R Z4153 u38 38),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨Z1274,(R Z5065 u84 84),Z1274,Z1274⟩,⟨Z2319,Z6139,Z2319,Z2319⟩,⟨Z3188,Z7128,Z3188,Z3188⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4488 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1403,(R (R Z5240 u84 84) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2544 49),(R Z6691 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3436,Z7279,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z737 15),Z4754,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1737 u38 38),(R Z5551 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2796,Z6825,Z2796,Z2796⟩,⟨Z3641,(R (R Z7586 u30 30) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3877,Z7839,(R u65 Z71 65)⟩,⟨Z1065,(R Z4980 u76 76),Z1065,Z1065⟩,⟨Z2140,(R Z5818 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3056 127),(R (R (R Z6990 u30 30) u70 70) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4188,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1310 u30 30),Z5113,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2354,(R Z6222 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z7169,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z585,Z4548,Z585,Z585⟩,⟨Z1427,(R Z5265 u84 84),Z1427,Z1427⟩,⟨(R u49 Z2595 49),Z6731,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3493,Z7330,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R Z4782 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1846 100),(R Z5571 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2840 127),(R Z6853 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3694,(R Z7649 u116 116),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5011 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,Z5959,Z2189,Z2189⟩,⟨Z3093,(R Z7033 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z414 1),Z4314,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1338,(R Z5164 u38 38),Z1338,Z1338⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6503 u30 30) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),Z7200,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4632,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1495 u94 94),(R (R Z5292 u84 84) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2670 u36 36),Z6755,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3543,Z7356,Z3543,Z3543⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4871 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,Z5627,Z1900,Z1900⟩,⟨Z2912,(R Z6889 u70 70),Z2912,Z2912⟩,⟨Z3733,(R (R (R Z7694 u30 30) u94 94) u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R (R Z7732 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z940,(R Z4918 u76 76),Z940,Z940⟩,⟨(R u40 Z1980 40),(R Z5732 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2978,(R (R (R Z6921 u30 30) u70 70) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z201 1),(R Z4104 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1236,(R Z5048 u76 76),Z1236,Z1236⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6063 u70 70),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3151 127),Z7112,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z481,Z4440,Z481,Z481⟩,⟨Z1389,(R Z5223 u84 84),Z1389,Z1389⟩,⟨(R u113 Z2531 113),Z6607,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3380,(R (R Z7247 u30 30) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4733 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5479 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),Z6791,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3614,(R (R (R Z7441 u30 30) u94 94) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R Z7766 u116 116),(R u1 Z39 1)⟩,⟨Z985,(R (R Z4957 u38 38) u76 76),Z985,Z985⟩,⟨Z2084,(R (R Z5799 u38 38) u106 106),Z2084,Z2084⟩,⟨(R Z3015 u106 106),(R Z6974 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z300,Z4158,Z300,Z300⟩,⟨Z1286,(R Z5070 u84 84),Z1286,Z1286⟩,⟨Z2329,(R Z6159 u116 116),Z2329,Z2329⟩,⟨(R Z3200 u30 30),Z7133,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z519 15),Z4512,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1407,(R Z5246 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2548 49),(R Z6714 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R Z7284 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z744 79),Z4763,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1765,(R Z5556 u38 38),Z1765,Z1765⟩,⟨(R Z2803 u86 86),(R (R Z6829 u30 30) u94 94),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3647,(R (R Z7634 u30 30) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R Z7850 u116 116),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R Z4990 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2144,Z5827,Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4210 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1317,Z5121,Z1317,Z1317⟩,⟨(R (R Z2369 u38 38) u48 48),Z6255,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u63 Z3238 63),(R (R Z7177 u30 30) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z589,(R (R Z4594 u38 38) u106 106),Z589,Z589⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R (R Z5278 u38 38) u84 84) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2610 49),Z6738,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z7335,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z786 79),(R Z4817 u38 38),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5579,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),Z6859,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3703,Z7658,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z146,(R Z4024 u106 106),Z146,Z146⟩,⟨(R u88 Z1159 88),(R (R Z5024 u38 38) u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,Z5991,Z2217,Z2217⟩,⟨Z3097,Z7043,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z434 65),Z4328,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5172 u106 106),Z1343,Z1343⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R (R Z6523 u30 30) u94 94) u116 116),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩,⟨(R u63 Z3271 63),(R (R Z7227 u30 30) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4654 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5297 u84 84) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6760,Z2700,Z2700⟩,⟨Z3566,Z7368,Z3566,Z3566⟩⟩,⟨⟨(R u22 Z875 22),(R Z4883 u106 106),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨Z1912,Z5652,Z1912,Z1912⟩,⟨(R u49 Z2929 49),(R Z6897 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3741,(R (R (R Z7702 u30 30) u94 94) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,Z7740,(R u65 Z26 65)⟩,⟨(R Z964 u84 84),(R (R Z4924 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5741,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2989,(R (R Z6929 u70 70) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z213 1),(R Z4122 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1257,(R Z5055 u76 76),Z1257,Z1257⟩,⟨(R u100 Z2276 100),(R Z6083 u70 70),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3162 127),(R (R Z7119 u30 30) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z485,Z4466,Z485,Z485⟩,⟨Z1394,(R (R Z5228 u84 84) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2535 113),Z6655,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7253,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4742 u38 38) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u22 Z2768 22),Z6810,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3618,Z7452,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R Z7794 u116 116),(R u1 Z43 1)⟩,⟨(R Z992 u24 24),(R (R Z4970 u38 38) u76 76),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2121,(R Z5804 u38 38),Z2121,Z2121⟩,⟨(R u63 Z3024 63),(R Z6981 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4166,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1292,(R Z5095 u106 106),Z1292,Z1292⟩,⟨Z2340,(R (R Z6189 u30 30) u94 94),Z2340,Z2340⟩,⟨Z3208,Z7146,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),Z4524,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1411,(R Z5253 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2572 113),(R Z6719 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3458,(R Z7291 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),(R Z4771 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1789 u36 36),Z5560,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2808 63),(R (R (R Z6836 u30 30) u94 94) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3663,(R (R Z7639 u30 30) u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1086 22),(R Z5000 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2150,(R Z5840 u106 106),Z2150,Z2150⟩,⟨Z3075,(R Z7007 u70 70),Z3075,Z3075⟩⟩,⟨⟨(R u40 Z366 40),(R Z4222 u84 84),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1324,Z5146,Z1324,Z1324⟩,⟨(R u112 Z2378 112),Z6335,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3247 63),Z7183,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4604 u38 38),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1469 u30 30),(R (R Z5283 u38 38) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2635 113),Z6743,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3512,Z7342,Z3512,Z3512⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4824,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5586,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2859,Z6870,Z2859,Z2859⟩,⟨Z3719,Z7677,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4052 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1171,(R (R Z5029 u76 76) u106 106),Z1171,Z1171⟩,⟨Z2225,Z6013,Z2225,Z2225⟩,⟨Z3113,Z7056,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z446 65),(R Z4344 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,Z5178,Z1367,Z1367⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6535,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩,⟨Z3320,Z7234,Z3320,Z3320⟩⟩,⟨⟨Z682,(R Z4668 u106 106),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5304 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2712 49),Z6767,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3578,Z7411,Z3578,Z3578⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4888 u106 106),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1922,(R (R Z5673 u38 38) u106 106),Z1922,Z1922⟩,⟨(R u113 Z2946 113),(R Z6904 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3756,(R (R Z7710 u30 30) u94 94),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30868 ok30868)
