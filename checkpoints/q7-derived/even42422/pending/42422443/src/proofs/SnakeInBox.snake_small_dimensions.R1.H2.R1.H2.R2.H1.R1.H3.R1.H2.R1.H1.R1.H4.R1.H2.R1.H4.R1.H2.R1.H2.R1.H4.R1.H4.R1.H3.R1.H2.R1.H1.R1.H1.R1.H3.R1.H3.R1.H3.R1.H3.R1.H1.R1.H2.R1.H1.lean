import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s19707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080966172666970128) (lf 57349) (lf 57349)) (node (lf 7583686697) (lf 116560715481146) (lf 7583686697) (lf 7583686697)) (node (lf 123709890978005) (lf 134155384815724) (lf 123709890978005) (lf 123709890978005)) (lf 8658067521)) (node (node (lf 10537246853) (lf 10469408796) (lf 10537246853) (lf 10537246853)) (node (lf 12416639145) (lf 15034073166) (lf 12416639145) (lf 12416639145)) (node (lf 16040911047) (lf 9002776801278559600660) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 6107127827) (lf 6863008546213539004462) (lf 6107127827) (lf 6107127827)) (node (lf 1646665) (lf 1044940126306500620) (lf 1646665) (lf 1646665)) (node (lf 7584194665) (lf 909830484728037436) (lf 7584194665) (lf 7584194665)) (lf 3391869)) (node (node (lf 1384581) (lf 9298276001523035996206) (lf 1384581) (lf 1384581)) (node (lf 133605361344659) (lf 846774592856358962) (lf 133605361344659) (lf 133605361344659)) (lf 113643749955258445950812216) (lf 131956429316208))) (node (node (node (lf 1597579) (lf 981894675969933328) (lf 1597579) (lf 1597579)) (node (lf 92487031319405306755432466) (lf 123158724673600) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1826911) (lf 909828284765110280) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 1204243) (lf 123155771818012) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 138554572243056) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803301) (lf 6936804525309719674918) (lf 136905372803301) (lf 136905372803301)) (lf 3162443)) (node (node (lf 85837127663781805736280076) (lf 8855274920576303972398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15570903238) (lf 105013293285396) (lf 15570903238) (lf 15570903238)) (node (lf 16577880275) (lf 1044943972181147718) (lf 16577880275) (lf 16577880275)) (lf 1597456)) (node (node (lf 127005875364007) (lf 113254932676660) (lf 127005875364007) (lf 127005875364007)) (node (lf 7852499029) (lf 1004413780195098684) (lf 7852499029) (lf 7852499029)) (lf 8389615675) (lf 783718697226534928))) (node (node (node (lf 11208351879) (lf 1117005965339246608) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 1117005965339246656) (lf 64325255864341) (lf 64325255864341)) (node (lf 13060808272824844976162) (lf 108858899480584) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3490079)) (node (node (lf 83418980840616371454885892) (lf 11274715176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138551150198940) (lf 105014500835336) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742795) (lf 9002857882564526833714) (lf 7315742795) (lf 7315742795)) (lf 3359067)) (node (node (lf 270359) (lf 8855337970971087274030) (lf 270359) (lf 270359)) (node (lf 43435743043599) (lf 909832139229970470) (lf 43435743043599) (lf 43435743043599)) (lf 136905641320661) (lf 13087653934)) (node (node (lf 15637749927) (lf 138553498501172) (lf 15637749927) (lf 15637749927)) (node (lf 47834326425623) (lf 1004418179181199434) (lf 47834326425623) (lf 47834326425623)) (lf 70926889492573) (lf 981880382318559248))) (node (node (node (lf 9597722763) (lf 138553498501136) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 136354475212864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 893029) (lf 7674674273965792755724) (lf 893029) (lf 893029)) (lf 3375413)) (node (node (lf 1761431) (lf 131952670539816) (lf 1761431) (lf 1761431)) (node (lf 6778593285) (lf 1004384090159480844) (lf 6778593285) (lf 6778593285)) (node (lf 7584211023) (lf 9002902921859335503928) (lf 7584211023) (lf 7584211023)) (lf 3309933)) (node (node (lf 1237135) (lf 1008922876441165870) (lf 1237135) (lf 1237135)) (node (lf 132506252353743) (lf 860290894329774122) (lf 132506252353743) (lf 132506252353743)) (lf 16712130775) (lf 13826023502)) (node (node (lf 1548459) (lf 117659958689846) (lf 1548459) (lf 1548459)) (node (lf 1794139) (lf 120959097602136) (lf 1794139) (lf 1794139)) (lf 1056879) (lf 100059853537296)))) (node (node (node (node (lf 90119) (lf 524304) (lf 90119) (lf 90119)) (node (lf 4362412049) (lf 138550948364346) (lf 4362412049) (lf 4362412049)) (node (lf 121510733455517) (lf 936825693675814920) (lf 121510733455517) (lf 121510733455517)) (lf 3162371)) (node (node (lf 5301739535) (lf 819740898383806492) (lf 5301739535) (lf 5301739535)) (node (lf 136351858475176) (lf 15034122324) (lf 136351858475176) (lf 136351858475176)) (node (lf 1908841) (lf 9002857866071852417044) (lf 1908841) (lf 1908841)) (lf 3440961)) (node (node (lf 14698127515) (lf 7822239238048180518958) (lf 14698127515) (lf 14698127515)) (node (lf 4899528713) (lf 1098983321835044876) (lf 4899528713) (lf 4899528713)) (node (lf 16175186152) (lf 9002956967253887303740) (lf 16175186152) (lf 16175186152)) (lf 3539325)) (node (node (lf 30239724199943) (lf 954863182198259764) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206032956583854226) (lf 1004423675128807474) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 136905775554793) (lf 85765396856848))) (node (node (node (lf 1409359877) (lf 13825064976) (lf 1409359877) (lf 1409359877)) (node (lf 102266796662930) (lf 13825065024) (lf 102266796662930) (lf 102266796662930)) (node (lf 1843423) (lf 101162317971464) (lf 1843423) (lf 1843423)) (lf 3260685)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 9150548947436481200212) (lf 35738222026781) (lf 35738222026781)) (node (lf 136904835899561) (lf 1098969576328855590) (lf 136904835899561) (lf 136904835899561)) (lf 3457359)) (node (node (lf 88521223348365) (lf 927837185984954414) (lf 88521223348365) (lf 88521223348365)) (node (lf 1486246156383641610) (lf 1044957719029415956) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16309182643) (lf 1044949469739286608) (lf 16309182643) (lf 16309182643)) (lf 13087506460)) (node (node (lf 1035927981128999046) (lf 138546787123252) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 121510330785941) (lf 1044940129527726140) (lf 121510330785941) (lf 121510330785941)) (lf 16980599019) (lf 1080956277062172688))) (node (node (node (lf 13356032135) (lf 1080980466318344208) (lf 13356032135) (lf 13356032135)) (node (lf 11363716797751741530132) (lf 1080980466318344256) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1876163) (lf 114356457701384) (lf 1876163) (lf 1876163)) (lf 3227943)) (node (node (lf 10537312389) (lf 900812289283194920) (lf 10537312389) (lf 10537312389)) (node (lf 516151) (lf 105015977410568) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 1098976173398622258) (lf 16040943787) (lf 16040943787)) (lf 3318163)) (node (node (lf 188431) (lf 116559910174766) (lf 188431) (lf 188431)) (node (lf 131405666967755) (lf 122606687289382) (lf 131405666967755) (lf 131405666967755)) (lf 1135043461982863588) (lf 107214597963828)) (node (node (lf 1400875) (lf 900819985864589366) (lf 1400875) (lf 1400875)) (node (lf 103367511432038389123694614) (lf 1044946177043005514) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 68726792364093) (lf 1135002771930857488))) (node (node (node (lf 11476787339) (lf 756690503600504860) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 1135043453861691456) (lf 1515577) (lf 1515577)) (node (lf 2007269) (lf 7305757406889440149516) (lf 2007269) (lf 2007269)) (lf 3522869)) (node (node (lf 14429905047) (lf 1117015864165466152) (lf 14429905047) (lf 14429905047)) (node (lf 178127595274244) (lf 1004396184787566604) (lf 178127595274244) (lf 178127595274244)) (node (lf 16175194347) (lf 936849884811231288) (lf 16175194347) (lf 16175194347)) (lf 3277173)) (node (node (lf 1826959) (lf 1008923975952810030) (lf 1826959) (lf 1826959)) (node (lf 131956429430990) (lf 945860936517435434) (lf 131956429430990) (lf 131956429430990)) (lf 16577781975) (lf 14631329882)) (node (node (lf 12617859212) (lf 1117015865104990262) (lf 12617859212) (lf 12617859212)) (node (lf 104576584825608357357961242) (lf 12818677848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056439) (lf 954863182198259728)))) (node (node (node (node (lf 1106053) (lf 119852807749648) (lf 1106053) (lf 1106053)) (node (lf 1369155863667130408) (lf 1135030263882940474) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 139103322218653) (lf 1098959680723648520) (lf 139103322218653) (lf 139103322218653)) (lf 3252619)) (node (node (lf 11745222791) (lf 102265050841116) (lf 11745222791) (lf 11745222791)) (node (lf 94902964506261946789871642) (lf 15034138710) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 108807751456828358694338600) (lf 9002947938064399990804) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 14698373275) (lf 9150404811357684154414) (lf 14698373275) (lf 14698373275)) (node (lf 7047094345) (lf 860280997248581652) (lf 7047094345) (lf 7047094345)) (node (lf 1990771) (lf 8560280145480326545468) (lf 1990771) (lf 1990771)) (lf 3441023)) (node (node (lf 88859811120685952419553314) (lf 1135007169977434164) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327403610195) (lf 122607492759602) (lf 64327403610195) (lf 64327403610195)) (lf 1121531563521933496) (lf 900805692213133328))) (node (node (node (lf 172037) (lf 1835024) (lf 172037) (lf 172037)) (node (lf 1089973376620322962) (lf 1835072) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709890896033) (lf 103359999082504) (lf 123709890896033) (lf 123709890896033)) (lf 3326229)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 9298239993616737894484) (lf 68723570860061) (lf 68723570860061)) (node (lf 136904835670185) (lf 891806190613872682) (lf 136904835670185) (lf 136904835670185)) (lf 3227987)) (node (node (lf 121508719730837) (lf 123156979777582) (lf 121508719730837) (lf 121508719730837)) (node (lf 1053962173398212802) (lf 1099000914557960212) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727597867061) (lf 1098993765584666706) (lf 68727597867061) (lf 68727597867061)) (lf 878297596123529256)) (node (node (lf 2751782921) (lf 1135017065582231604) (lf 2751782921) (lf 2751782921)) (node (lf 120960574963860) (lf 1098983325056270396) (lf 120960574963860) (lf 120960574963860)) (lf 16846315707) (lf 819750793317302288))) (node (node (node (lf 79791760605864921497911300) (lf 1117010363385823248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339772796967) (lf 123159664312384) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 7248478216) (lf 1990891) (lf 1990891)) (lf 3195179)) (node (node (lf 1237015) (lf 1134999473396121640) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 122610311200776) (lf 1564847) (lf 1564847)) (node (lf 1126030764498567338) (lf 7453331383668640809016) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3228003)) (node (node (lf 1319063) (lf 131953073193006) (lf 1319063) (lf 1319063)) (node (lf 8781650092566125297806) (lf 1044957720237375526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135043461982748884) (lf 13087719478)) (node (node (lf 12550791339) (lf 963870381587300406) (lf 12550791339) (lf 12550791339)) (node (lf 1108007568553951382) (lf 122609505861712) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 139105067245789) (lf 109955995041808))) (node (node (node (lf 7453250302387237781643) (lf 783712101364776988) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 136352864600136) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 7453376395475658784780) (lf 7047274535) (lf 7047274535)) (lf 3506487)) (node (node (lf 10738647188) (lf 95661807009838) (lf 10738647188) (lf 10738647188)) (node (lf 12027736546106405347334) (lf 1004403881369075724) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943791) (lf 990893079266000952) (lf 16040943791) (lf 16040943791)) (lf 3408249)) (node (node (lf 4362346525) (lf 1008926174976098350) (lf 4362346525) (lf 4362346525)) (node (lf 63228026216531) (lf 1004423674591936554) (lf 63228026216531) (lf 63228026216531)) (lf 2039929) (lf 16913031292)) (node (node (lf 131403384971431) (lf 963872580610555962) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675162) (lf 1044957723861254236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663) (lf 1116992771199516688)))) (node (node (node (node (lf 1138823) (lf 138546787123216) (lf 1138823) (lf 1138823)) (node (lf 32439284441139) (lf 927851479636181056) (lf 32439284441139) (lf 32439284441139)) (node (lf 9298167940976811344028) (lf 97862440861704) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3326211)) (node (node (lf 1140957193) (lf 900805692213428252) (lf 1140957193) (lf 1140957193)) (node (lf 102816351084699) (lf 136354072559706) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789404841) (lf 9003001981259928535060) (lf 132506789404841) (lf 132506789404841)) (lf 3293509)) (node (node (lf 51131384569877) (lf 102266258800686) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047028745) (lf 860290892853379092) (lf 7047028745) (lf 7047028745)) (node (lf 16577896691) (lf 909835982286176326) (lf 16577896691) (lf 16577896691)) (lf 107212852920336)) (node (node (lf 96218610196615) (lf 1080966172666970164) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327135158293) (lf 122607895248952) (lf 64327135158293) (lf 64327135158293)) (lf 2056315) (lf 123155771523088))) (node (node (node (lf 1105927) (lf 954876376337989648) (lf 1105927) (lf 1105927)) (node (lf 64325524299827) (lf 954876376337989696) (lf 64325524299827) (lf 64325524299827)) (node (lf 876645) (lf 1098981670956531720) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 29139004465157) (lf 783718698434543656) (lf 29139004465157) (lf 29139004465157)) (node (lf 68723570810909) (lf 12818571352) (lf 68723570810909) (lf 68723570810909)) (node (lf 9150634525732254580904) (lf 9002839868166017318962) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424599)) (node (node (lf 8117414157133615939732) (lf 109962840309806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 860288695038050342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 112434676557187077582389332) (lf 123158389915688)) (node (node (lf 57727112241161) (lf 16107044916) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106587207) (lf 1004423676470984774) (lf 48934106587207) (lf 48934106587207)) (lf 9298289549712696230074) (lf 11677319184))) (node (node (node (lf 1138699) (lf 1117012562409111568) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 123159932780608) (lf 101717107957927) (lf 101717107957927)) (node (lf 7315726437) (lf 6789167508031340363788) (lf 7315726437) (lf 7315726437)) (lf 3211569)) (node (node (lf 5838921751) (lf 116559507521576) (lf 5838921751) (lf 5838921751)) (node (lf 96718788228421268288241696) (lf 14966161416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1639378441600868458) (lf 8560136028093227171896) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211625)) (node (node (lf 1269911) (lf 1008919577906233390) (lf 1269911) (lf 1269911)) (node (lf 62127843434513) (lf 1099000915765919782) (lf 62127843434513) (lf 62127843434513)) (lf 8121147447) (lf 1597504)) (node (node (lf 15772115115) (lf 1116992771199598646) (lf 15772115115) (lf 15772115115)) (node (lf 66526426882133) (lf 1044957723190165586) (lf 66526426882133) (lf 66526426882133)) (lf 139104999932092) (lf 15032811536))) (node (node (node (lf 1206980094371930122) (lf 9297942725255005323292) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 66524279119913) (lf 1008923977697640520) (lf 66524279119913) (lf 66524279119913)) (node (lf 16040927463) (lf 9003056020057410568204) (lf 16040927463) (lf 16040927463)) (lf 3359035)) (node (node (lf 12349341844) (lf 963865983540690990) (lf 12349341844) (lf 12349341844)) (node (lf 7896134315035445444742) (lf 1004418175020449804) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1974385) (lf 7453376421863937851452) (lf 1974385) (lf 1974385)) (lf 3539321)) (node (node (lf 1843361) (lf 1117015864568119342) (lf 1843361) (lf 1843361)) (node (lf 120410953392339) (lf 122606955888682) (lf 120410953392339) (lf 120410953392339)) (lf 66528305946681) (lf 1080980466318344227)) (node (node (lf 1071961176664260750) (lf 1135009369000771642) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718605909) (lf 127558314983528) (lf 68725718605909) (lf 68725718605909)) (lf 1958079) (lf 12482723856))))) (node (node (node (node (node (lf 90117) (lf 1116994970222805008) (lf 90117) (lf 90117)) (node (lf 4362461201) (lf 15033909306) (lf 4362461201) (lf 4362461201)) (node (lf 139103322218715) (lf 666609712007053320) (lf 139103322218715) (lf 139103322218715)) (lf 8658034801)) (node (node (lf 85771370446980) (lf 123155771719708) (lf 85771370446980) (lf 85771370446980)) (node (lf 136901614297257) (lf 131955220676686) (lf 136901614297257) (lf 136901614297257)) (node (lf 16040911015) (lf 9002812830075578630164) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 6107389979) (lf 819750793988456494) (lf 6107389979) (lf 6107389979)) (node (lf 5436416071) (lf 1044957718492545036) (lf 5436416071) (lf 5436416071)) (node (lf 7584194641) (lf 8560226102284798001212) (lf 7584194641) (lf 7584194641)) (lf 3416479)) (node (node (lf 1876137) (lf 837769590141796404) (lf 1876137) (lf 1876137)) (node (lf 8929206034056162730178) (lf 1004413779524010034) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 113643491687329514818043960) (lf 136354475827320))) (node (node (node (lf 1597587) (lf 123158724673552) (lf 1597587) (lf 1597587)) (node (lf 133603213631667) (lf 1080973869248479296) (lf 133603213631667) (lf 133603213631667)) (node (lf 778331) (lf 936849882931986440) (lf 778331) (lf 778331)) (lf 3178765)) (node (node (lf 3422724115) (lf 1080949679992602652) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 138555109113976) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 132506789388489) (lf 828753596807315494) (lf 132506789388489) (lf 132506789388489)) (lf 3244363)) (node (node (lf 86322065875085) (lf 9150422825756193669166) (lf 86322065875085) (lf 86322065875085)) (node (lf 15570960585) (lf 122605479329812) (lf 15570960585) (lf 15570960585)) (node (lf 16577880243) (lf 108858899628102) (lf 16577880243) (lf 16577880243)) (lf 15033982992)) (node (node (lf 819750800968704134) (lf 117653516058676) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 6241820693) (lf 945860937725395004) (lf 6241820693) (lf 6241820693)) (lf 8255266875) (lf 92363272028176))) (node (node (node (lf 13355835527) (lf 1135020364117164048) (lf 13355835527) (lf 13355835527)) (node (lf 64325524299797) (lf 1135020364117164096) (lf 64325524299797) (lf 64325524299797)) (node (lf 1892581) (lf 111056580591624) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 10537312403) (lf 100066832859176) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 122606955347976) (lf 1564735) (lf 1564735)) (node (lf 7315742763) (lf 891810588660383794) (lf 7315742763) (lf 7315742763)) (lf 3391835)) (node (node (lf 270351) (lf 9150485876150976970798) (lf 270351) (lf 270351)) (node (lf 100949364644900102929465358) (lf 1004413778718703654) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104664576213) (lf 123156979630115)) (node (node (lf 128105521160359) (lf 1135039055815114804) (lf 128105521160359) (lf 128105521160359)) (node (lf 103367511432038939215151174) (lf 111063492919370) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 68727329366109) (lf 123156979630096))) (node (node (node (lf 10403029131) (lf 1117024657037197328) (lf 10403029131) (lf 10403029131)) (node (lf 9076653869361651925142) (lf 138553498501184) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 958565) (lf 828739303156154380) (lf 958565) (lf 958565)) (lf 3391797)) (node (node (lf 12282159251) (lf 136350717116456) (lf 12282159251) (lf 12282159251)) (node (lf 178127595274312) (lf 860278797688422412) (lf 178127595274312) (lf 178127595274312)) (node (lf 7584210991) (lf 7674755362948341383224) (lf 7584210991) (lf 7584210991)) (lf 3342701)) (node (node (lf 1564823) (lf 8855392014166615818286) (lf 1564823) (lf 1564823)) (node (lf 132506252353737) (lf 1004406082405629994) (lf 132506252353737) (lf 132506252353737)) (lf 16712130743) (lf 14227767331)) (node (node (lf 1400973) (lf 131953610063926) (lf 1400973) (lf 1400973)) (node (lf 51133398278219) (lf 122610311200856) (lf 51133398278219) (lf 51133398278219)) (lf 1007735) (lf 900819985864507408)))) (node (node (node (node (lf 155655) (lf 113254932676624) (lf 155655) (lf 155655)) (node (lf 7583834153) (lf 8043744288718243676218) (lf 7583834153) (lf 7583834153)) (node (lf 139103053766813) (lf 76971719622664) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 5301985295) (lf 100066027552796) (lf 5301985295) (lf 5301985295)) (node (lf 1531963) (lf 136353669906516) (lf 1531963) (lf 1531963)) (node (lf 66528037642343) (lf 891794095985967124) (lf 66528037642343) (lf 66528037642343)) (lf 3506497)) (node (node (lf 12550627475) (lf 7896026214343152943150) (lf 12550627475) (lf 12550627475)) (node (lf 57730333745223) (lf 1099000914021089292) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175186128) (lf 1044938474623008828) (lf 16175186128) (lf 16175186128)) (lf 3359103)) (node (node (lf 56628540203047) (lf 963870381587218484) (lf 56628540203047) (lf 56628540203047)) (node (lf 8929206034056095482002) (lf 1044940128856637490) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775456441) (lf 819740897712504848))) (node (node (node (lf 73733) (lf 14227767312) (lf 73733) (lf 73733)) (node (lf 133053390700723) (lf 14227767360) (lf 133053390700723) (lf 133053390700723)) (node (lf 1827035) (lf 1098979471933243400) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 1008926177526235220) (lf 68723839311931) (lf 68723839311931)) (node (lf 136905372803273) (lf 9002812842170206535722) (lf 136905372803273) (lf 136905372803273)) (lf 3490127)) (node (node (lf 121506840682637) (lf 954858784151830574) (lf 121506840682637) (lf 121506840682637)) (node (lf 1486246157188947978) (lf 105013293449236) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 9224480056519836713138) (lf 9003002014245277368400) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 954870333855924252)) (node (node (lf 1035927981531652230) (lf 13422362676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 134704470319253) (lf 1044957721713770556) (lf 134704470319253) (lf 134704470319253)) (lf 16980599003) (lf 1116985074618007568))) (node (node (node (lf 891803995751956615) (lf 1135023662652096528) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11363716799950764785684) (lf 1117009263874179136) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1925351) (lf 115454627168264) (lf 1925351) (lf 1925351)) (lf 3260711)) (node (node (lf 14295474325) (lf 11274813480) (lf 14295474325) (lf 14295474325)) (node (lf 516143) (lf 122609103093768) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 9003056040948131495986) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 778263) (lf 117659421818926) (lf 778263) (lf 778263)) (node (lf 131405666967751) (lf 990896932522786854) (lf 131405666967751) (lf 131405666967751)) (lf 1135043461982863572) (lf 1597492)) (node (node (lf 10994736881380318601250) (lf 12214337590) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 135804116164807) (lf 1044957722653294666) (lf 135804116164807) (lf 135804116164807)) (lf 114852675792889672658288700) (lf 100059182432272))) (node (node (node (lf 11476885643) (lf 92369446043676) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558581) (lf 116561655005256) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892455) (lf 7748479264659274694668) (lf 1892455) (lf 1892455)) (lf 3359031)) (node (node (lf 12416376981) (lf 9150666016837537234984) (lf 12416376981) (lf 12416376981)) (node (lf 1630279) (lf 860285394758287372) (lf 1630279) (lf 1630279)) (node (lf 16175194343) (lf 9002947957855609290808) (lf 16175194343) (lf 16175194343)) (lf 3309941)) (node (node (lf 8191210140627507527822) (lf 8855401021365870575662) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131956429430984) (lf 1004418177033715754) (lf 131956429430984) (lf 131956429430984)) (lf 16577781943) (lf 1835203)) (node (node (lf 1433647) (lf 900822184887844922) (lf 1433647) (lf 1433647)) (node (lf 121510733439179) (lf 14966161496) (lf 121510733439179) (lf 121510733439179)) (lf 2056431) (lf 963870381587218448)))) (node (node (node (node (lf 1138821) (lf 15032909840) (lf 1138821) (lf 1138821)) (node (lf 1369155862459121680) (lf 9298239979323086733370) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 139103053717661) (lf 91265370996744) (lf 139103053717661) (lf 139103053717661)) (lf 3285391)) (node (node (lf 13892706439) (lf 8855274910680699322396) (lf 13892706439) (lf 13892706439)) (node (lf 94905178124558541550665754) (lf 136353804124246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 108807751488355205353373736) (lf 945837291514511380) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3195205)) (node (node (lf 1286173) (lf 9297978763947629002798) (lf 1286173) (lf 1286173)) (node (lf 5436416009) (lf 1004396185324437524) (lf 5436416009) (lf 5436416009)) (node (lf 7852679251) (lf 990895279363031100) (lf 7852679251) (lf 7852679251)) (lf 3473791)) (node (node (lf 88859811084653856798556166) (lf 102258876825652) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6241820755) (lf 1099000916571226162) (lf 6241820755) (lf 6241820755)) (lf 136905708437688) (lf 10469212176))) (node (node (node (lf 10000375941) (lf 16107044880) (lf 10000375941) (lf 10000375941)) (node (lf 33538930286643) (lf 16107044928) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709958095008) (lf 990895278289027080) (lf 123709958095008) (lf 123709958095008)) (lf 3375389)) (node (node (lf 12013756563) (lf 1135030261869674524) (lf 12013756563) (lf 12013756563)) (node (lf 35738221977629) (lf 9298239996915272777818) (lf 35738221977629) (lf 35738221977629)) (node (lf 9150666052579048063176) (lf 9002947950159027896362) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3277139)) (node (node (lf 121508719730829) (lf 1080959575597252654) (lf 121508719730829) (lf 121508719730829)) (node (lf 981897982089117834) (lf 860280998456541222) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528305913909) (lf 9003002015344788996178) (lf 66528305913909) (lf 66528305913909)) (lf 107213658423336)) (node (node (lf 7046766631) (lf 14227767348) (lf 7046766631) (lf 7046766631)) (node (lf 134154714497172) (lf 1099000917242314812) (lf 134154714497172) (lf 134154714497172)) (lf 16846250203) (lf 837765192095219728))) (node (node (node (lf 9740205152082650513412) (lf 1135024762163740688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93696104730989123407855654) (lf 1080981565829988416) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 134148203937800) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 5838659603) (lf 109962437656616) (lf 5838659603) (lf 5838659603)) (node (lf 4362575929) (lf 127556167467016) (lf 4362575929) (lf 4362575929)) (node (lf 13429788193594314408036) (lf 7674692312553558081592) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309923)) (node (node (lf 1319055) (lf 136351119769646) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 105014501408806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 123158390030390)) (node (node (lf 11745452171) (lf 981884780365217846) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553853078) (lf 115461539430482) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139104664395965) (lf 426000))) (node (node (node (lf 1155085) (lf 95667980976156) (lf 1155085) (lf 1155085)) (node (lf 66524279136297) (lf 138551887888456) (lf 66524279136297) (lf 66524279136297)) (node (lf 7449927719) (lf 891789697939456012) (lf 7449927719) (lf 7449927719)) (lf 3522871)) (node (node (lf 101165808402580) (lf 900815587817979950) (lf 101165808402580) (lf 101165808402580)) (node (lf 12027736550504451858438) (lf 1004406080392364044) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040911023) (lf 1044936275599753272) (lf 16040911023) (lf 16040911023)) (lf 3424633)) (node (node (lf 4362346513) (lf 8855419035764380090414) (lf 4362346513) (lf 4362346513)) (node (lf 50033618214931) (lf 1044940128319766570) (lf 50033618214931) (lf 50033618214931)) (lf 66528440295481) (lf 1080977173353726030)) (node (node (lf 131403384938639) (lf 123157785083962) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 122610311331932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647) (lf 1135007169977434128)))) (node (node (node (node (lf 1204359) (lf 13422362640) (lf 1204359) (lf 1204359)) (node (lf 30240126951443) (lf 954873077803057216) (lf 30240126951443) (lf 30240126951443)) (node (lf 1135030266232520860) (lf 1098976173398310920) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 44531361882121) (lf 10469507100) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010609527555859234970) (lf 16107962480) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136904835915977) (lf 9003056024455457079316) (lf 136904835915977) (lf 136904835915977)) (lf 3342661)) (node (node (lf 51131384569869) (lf 7600896323561772761134) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745161) (lf 1004411578487455764) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846332147) (lf 936857580050448454) (lf 16846332147) (lf 16846332147)) (lf 107213658325008)) (node (node (lf 127005338443943) (lf 1135009369000722484) (lf 127005338443943) (lf 127005338443943)) (node (lf 6241853525) (lf 105015709368376) (lf 6241853525) (lf 6241853525)) (lf 8389615731) (lf 1080949679992307728))) (node (node (node (lf 2617319431) (lf 963883575726948368) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 963883575726948416) (lf 64324987412501) (lf 64324987412501)) (node (lf 876647) (lf 936857579513495560) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 46732801187861) (lf 7379481348182792060968) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107357) (lf 105012755791880) (lf 12685107357) (lf 12685107357)) (node (lf 9150666052579047833768) (lf 7305757427780161077298) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490135)) (node (node (lf 8117414157133615939724) (lf 7600959373956556062766) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1695823) (lf 860290894061338662) (lf 1695823) (lf 1695823)) (lf 112434528969722038816768052) (lf 1080971124227833896)) (node (node (lf 3825541129) (lf 16643981364) (lf 3825541129) (lf 3825541129)) (node (lf 65426915254355) (lf 1044957722384859206) (lf 65426915254355) (lf 65426915254355)) (lf 2072701) (lf 927837185984806928))) (node (node (node (lf 2885787659) (lf 1135026961187029008) (lf 2885787659) (lf 2885787659)) (node (lf 101717107859607) (lf 1080983764853276736) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852597349) (lf 9002812825677532119052) (lf 7852597349) (lf 7852597349)) (lf 3244337)) (node (node (lf 1237139) (lf 117659019165736) (lf 1237139) (lf 1237139)) (node (lf 1630403) (lf 134153237331976) (lf 1630403) (lf 1630403)) (node (lf 1639378441399517284) (lf 846777892263657528) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178861)) (node (node (lf 1269903) (lf 8855364992568851546158) (lf 1269903) (lf 1269903)) (node (lf 62127843385361) (lf 860285396771553322) (lf 62127843385361) (lf 62127843385361)) (lf 7986667575) (lf 15033983040)) (node (node (lf 15771984011) (lf 1135007169977516086) (lf 15771984011) (lf 15771984011)) (node (lf 66526426882121) (lf 122609640243282) (lf 66526426882121) (lf 66526426882121)) (lf 139104597278908) (lf 131948911951888))) (node (node (node (lf 1206980094170578948) (lf 819740897712701468) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 66524816023593) (lf 1008926176720928840) (lf 66524816023593) (lf 66524816023593)) (node (lf 16577798375) (lf 747678907909849108) (lf 16577798375) (lf 16577798375)) (lf 3391803)) (node (node (lf 1269787) (lf 123156979679278) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 105012756414476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856946281) (lf 891816086218522684) (lf 62129856946281) (lf 62129856946281)) (lf 3187075)) (node (node (lf 319523) (lf 1135030263077634094) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 1098983323848310826) (lf 133605092925651) (lf 133605092925651)) (lf 66527500640313) (lf 123159665205334)) (node (node (lf 1071961176664227982) (lf 109963645616186) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398294557) (lf 1099005865245966440) (lf 51133398294557) (lf 51133398294557)) (lf 1126035162746568894) (lf 927843783054671888))))) (node (node (node (node (node (lf 155653) (lf 1135009369000722448) (lf 155653) (lf 155653)) (node (lf 7583834159) (lf 131953878499386) (lf 7583834159) (lf 7583834159)) (node (lf 123709890977949) (lf 828739301008310280) (lf 123709890977949) (lf 123709890977949)) (lf 8658034753)) (node (node (lf 1171471) (lf 1080949679992504348) (lf 1171471) (lf 1171471)) (node (lf 16711622839) (lf 117661971955796) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 828743701202665492) (lf 16577781927) (lf 16577781927)) (lf 3375425)) (node (node (lf 10537361555) (lf 100067235512366) (lf 10537361555) (lf 10537361555)) (node (lf 5973286983) (lf 105012756578316) (lf 5973286983) (lf 5973286983)) (node (lf 7584161873) (lf 936852083834486844) (lf 7584161873) (lf 7584161873)) (lf 3441021)) (node (node (lf 15302197380) (lf 100059853537332) (lf 15302197380) (lf 15302197380)) (node (lf 8043744303020015894674) (lf 105015306551346) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 113643749955258445145505848) (lf 138553499082876))) (node (node (node (lf 873778601320824964) (lf 1080973869248479248) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 133602945163411) (lf 1117002666804314176) (lf 133602945163411) (lf 133602945163411)) (node (lf 778327) (lf 101160975794184) (lf 778327) (lf 778327)) (lf 3195149)) (node (node (lf 5570207763) (lf 1116978477548437532) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 1008926177123582030) (lf 1548349) (lf 1548349)) (node (lf 132506789388457) (lf 7674692302657953431590) (lf 132506789388457) (lf 132506789388457)) (lf 3293515)) (node (node (lf 121506572230805) (lf 900815587818078254) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 1004423673115541524) (lf 1663051) (lf 1663051)) (node (lf 16846315731) (lf 1098987168514900038) (lf 16846315731) (lf 16846315731)) (lf 131954482479120)) (node (node (lf 1035927981531660455) (lf 15032909876) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7852433429) (lf 105015977639996) (lf 7852433429) (lf 7852433429)) (lf 8255135803) (lf 900812289282998288))) (node (node (node (lf 11208417415) (lf 981901273039798288) (lf 11208417415) (lf 11208417415)) (node (lf 11363716799950966136882) (lf 963886874261880896) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1925349) (lf 114355115524104) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 14295408787) (lf 837761893963087912) (lf 14295408787) (lf 14295408787)) (node (lf 532543) (lf 105015306240008) (lf 532543) (lf 532543)) (node (lf 7181262891) (lf 9002902918560800620594) (lf 7181262891) (lf 7181262891)) (lf 3490139)) (node (node (lf 778273) (lf 9298059828740921819182) (lf 778273) (lf 778273)) (node (lf 100949364644900102929432590) (lf 936853736994242598) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028053) (lf 123158389964846)) (node (node (lf 15637881001) (lf 837769590544482358) (lf 15637881001) (lf 15637881001)) (node (lf 103367511432038939215151126) (lf 122609103208522) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 68727329366077) (lf 1080959575597105168))) (node (node (node (lf 11476770955) (lf 1135039055815114768) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651826838) (lf 1117024657037197376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443580645) (lf 828739304498331660) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 12282159239) (lf 138549740404776) (lf 12282159239) (lf 12282159239)) (node (lf 178127595175940) (lf 1004393985764278284) (lf 178127595175940) (lf 178127595175940)) (node (lf 7449927759) (lf 909828285704781880) (lf 7449927759) (lf 7449927759)) (lf 3285391)) (node (node (lf 1826967) (lf 9150539919346505515054) (lf 1826967) (lf 1826967)) (node (lf 123159329751240) (lf 1004411579963850794) (lf 123159329751240) (lf 123159329751240)) (lf 16577880279) (lf 14228676692)) (node (node (lf 12684976269) (lf 136351656640566) (lf 12684976269) (lf 12684976269)) (node (lf 67626072694859) (lf 127556167467096) (lf 67626072694859) (lf 67626072694859)) (lf 1007727) (lf 12214255632)))) (node (node (node (node (lf 155659) (lf 116553870213136) (lf 155659) (lf 155659)) (node (lf 7583637521) (lf 8855419042361449857082) (lf 7583637521) (lf 7583637521)) (node (lf 139103322218709) (lf 76973061799944) (lf 139103322218709) (lf 139103322218709)) (lf 3219847)) (node (node (lf 11745222795) (lf 9297978754052024352796) (lf 11745222795) (lf 11745222795)) (node (lf 33539064487979) (lf 138552693194836) (lf 33539064487979) (lf 33539064487979)) (node (lf 108807751488355205487820872) (lf 9002902902068126203924) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522881)) (node (node (lf 14698111123) (lf 1008906383766503470) (lf 14698111123) (lf 14698111123)) (node (lf 57729259986953) (lf 860278798225293332) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124957392) (lf 103361341489212) (lf 132507124957392) (lf 132507124957392)) (lf 3383707)) (node (node (lf 56628003266567) (lf 981884780365135924) (lf 56628003266567) (lf 56628003266567)) (node (lf 1744981) (lf 1044957721042681906) (lf 1744981) (lf 1744981)) (lf 136905641238713) (lf 837755296490422288))) (node (node (node (lf 1409392645) (lf 14362001424) (lf 1409392645) (lf 1409392645)) (node (lf 133053122240658) (lf 14362001472) (lf 133053122240658) (lf 133053122240658)) (node (lf 1827031) (lf 891816085010481160) (lf 1827031) (lf 1827031)) (lf 3326221)) (node (node (lf 12013707411) (lf 15033663516) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 9150566961834990714964) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803241) (lf 6936804527508742930474) (lf 136905372803241) (lf 136905372803241)) (lf 3539279)) (node (node (lf 103914386137229) (lf 963865983540789294) (lf 103914386137229) (lf 103914386137229)) (node (lf 129206509461643) (lf 122605479493652) (lf 129206509461643) (lf 129206509461643)) (node (lf 2007157) (lf 1098992666073202768) (lf 2007157) (lf 2007157)) (lf 963877533110681628)) (node (node (lf 1384489) (lf 954873077803057204) (lf 1384489) (lf 1384489)) (node (lf 134705007206549) (lf 105015977803836) (lf 134705007206549) (lf 134705007206549)) (lf 16980598971) (lf 1134999473395925008))) (node (node (node (lf 40133315338245) (lf 123159664312336) (lf 40133315338245) (lf 40133315338245)) (node (lf 11363716799950966136852) (lf 1135023662652096576) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1990887) (lf 1098993765584617480) (lf 1990887) (lf 1990887)) (lf 3309863)) (node (node (lf 14295408773) (lf 1080956277062369320) (lf 14295408773) (lf 14295408773)) (node (lf 1564859) (lf 12818513928) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 1098976173398786098) (lf 16846250155) (lf 16846250155)) (lf 3162467)) (node (node (lf 86441664369572614215221262) (lf 119858445107246) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967695) (lf 1004423674323501094) (lf 131405666967695) (lf 131405666967695)) (lf 1117027414004498644) (lf 15033983028)) (node (node (lf 10994736874783047434250) (lf 927841584031465526) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1108007568553951430) (lf 122609103372362) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 114852675792889672121417788) (lf 102258474123280))) (node (node (node (lf 13624369291) (lf 6715398554930970476572) (lf 13624369291) (lf 13624369291)) (node (lf 66524279136309) (lf 15034024008) (lf 66524279136309) (lf 66524279136309)) (node (lf 7986815079) (lf 8117414146134136815628) (lf 7986815079) (lf 7986815079)) (lf 3408183)) (node (node (lf 12416458901) (lf 819750793317351470) (lf 12416458901) (lf 12416458901)) (node (lf 47834058006599) (lf 1004400582834143244) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194319) (lf 945857082723811384) (lf 16175194319) (lf 16175194319)) (lf 3252619)) (node (node (lf 1318945) (lf 9150548926545760272430) (lf 1318945) (lf 1318945)) (node (lf 1728595) (lf 105014769680426) (lf 1728595) (lf 1728595)) (lf 16577650871) (lf 16107724912)) (node (node (lf 3154468903) (lf 12482773050) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029675210) (lf 134153237332056) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415) (lf 123157516566544)))) (node (node (node (node (lf 1204357) (lf 131948912050192) (lf 1204357) (lf 1204357)) (node (lf 1369155863667130384) (lf 9298276008120105762874) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 1135030266232520916) (lf 93464394285064) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293443)) (node (node (lf 13892968591) (lf 9150422815860589019164) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550600218) (lf 15034171482) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136905372803303) (lf 9002956945263654748180) (lf 136905372803303) (lf 136905372803303)) (lf 3227973)) (node (node (lf 33537050976269) (lf 837765192497971246) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047159881) (lf 1004400583371014164) (lf 7047159881) (lf 7047159881)) (node (lf 7852679219) (lf 1044938474891575356) (lf 7852679219) (lf 7852679219)) (lf 3506559)) (node (node (lf 88859811120682653817520134) (lf 900822184887795764) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7852433491) (lf 860290895269298232) (lf 7852433491) (lf 7852433491)) (lf 136905708339384) (lf 927827290380009488))) (node (node (node (lf 1155205) (lf 16643981328) (lf 1155205) (lf 1155205)) (node (lf 64325255864371) (lf 16643981376) (lf 64325255864371) (lf 64325255864371)) (node (lf 1013431976714698912) (lf 1044938474622779400) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3440925)) (node (node (lf 14161436819) (lf 9298239962830412316700) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311925) (lf 1135039062526099568) (lf 68723839311925) (lf 68723839311925)) (node (lf 9150666052579048063144) (lf 6936804531906789441586) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359063)) (node (node (lf 6936696433977169445004) (lf 1116988373153087534) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053955576127045770) (lf 1004396186532397094) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727329300533) (lf 1098999263142838360) (lf 68727329300533) (lf 68727329300533)) (lf 927848736896958504)) (node (node (lf 31338833174537) (lf 14362001460) (lf 31338833174537) (lf 31338833174537)) (node (lf 134155184283796) (lf 1004413780866187334) (lf 134155184283796) (lf 134155184283796)) (lf 16846250171) (lf 95661806960656))) (node (node (node (lf 9740205152083120300038) (lf 123159932780560) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93696104730989123407855638) (lf 1117010363385823296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1089999768121016514) (lf 1099005860212703240) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3309867)) (node (node (lf 3691175943) (lf 1008916278968647720) (lf 3691175943) (lf 3691175943)) (node (lf 4362575905) (lf 127558314950664) (lf 4362575905) (lf 4362575905)) (node (lf 13429788193594314408036) (lf 7748479288848530505784) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342691)) (node (node (lf 1564833) (lf 138550143057966) (lf 1564833) (lf 1564833)) (node (lf 1712209) (lf 122606687453222) (lf 1712209) (lf 1712209)) (lf 8121147507) (lf 1080971125167358006)) (node (node (lf 15772016811) (lf 123157516648502) (lf 15772016811) (lf 15772016811)) (node (lf 9076798001593970114710) (lf 122609640079442) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105000128732) (lf 113254932578320))) (node (node (node (lf 15944059559941) (lf 7895990175650529263644) (lf 15944059559941) (lf 15944059559941)) (node (lf 35737953542185) (lf 1008922878185996360) (lf 35737953542185) (lf 35737953542185)) (node (lf 7986798631) (lf 891789699281633292) (lf 7986798631) (lf 7986798631)) (lf 3277113)) (node (node (lf 12349259924) (lf 11677368366) (lf 12349259924) (lf 12349259924)) (node (lf 113812943986823) (lf 1004411577950584844) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 101162318233656) (lf 16040714415) (lf 16040714415)) (lf 3449251)) (node (node (lf 1319069) (lf 9298140893534214635566) (lf 1319069) (lf 1319069)) (node (lf 12470512451469814947858) (lf 1044957720505810986) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 66528306077785) (lf 963886881576763476)) (node (node (lf 855780147877691534) (lf 1080966172667019322) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 1099000919389798492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615) (lf 102258876825616)))) (node (node (node (node (lf 1597575) (lf 927851479636181008) (lf 1597575) (lf 1597575)) (node (lf 63225610018867) (lf 963880277192015936) (lf 63225610018867) (lf 63225610018867)) (node (lf 1135028616763703452) (lf 846777889042399240) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3211529)) (node (node (lf 5435957261) (lf 927827290380304412) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 16644833400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904835915945) (lf 1098959680724369428) (lf 136904835915945) (lf 136904835915945)) (lf 3162439)) (node (node (lf 85835946946058649289785356) (lf 7896044228741662457902) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107132035271) (lf 1004413777510744084) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443662547) (lf 8560226107782356140102) (lf 16443662547) (lf 16443662547)) (lf 107214061027344)) (node (node (lf 100616656707719) (lf 109955995140148) (lf 100616656707719) (lf 100616656707719)) (node (lf 7852466261) (lf 1098983324787834936) (lf 7852466261) (lf 7852466261)) (lf 8389615723) (lf 1116978477548142608))) (node (node (node (lf 4764803079) (lf 981897974504865808) (lf 4764803079) (lf 4764803079)) (node (lf 33538930286613) (lf 981897974504865856) (lf 33538930286613) (lf 33538930286613)) (node (lf 942183) (lf 108857557303304) (lf 942183) (lf 942183)) (lf 3408159)) (node (node (lf 10182981046450943836164) (lf 95668786282536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16980091067) (lf 122604941836296) (lf 16980091067) (lf 16980091067)) (node (lf 9150666052578913616040) (lf 7674692309255023198258) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539287)) (node (node (lf 8117414155484147122316) (lf 7822320302841473335342) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535523139655) (lf 1004406082137194534) (lf 44535523139655) (lf 44535523139655)) (lf 112434676543674628493180980) (lf 107214061076526)) (node (node (lf 7046766601) (lf 16912449588) (lf 7046766601) (lf 7046766601)) (node (lf 48934106587159) (lf 122608834936902) (lf 48934106587159) (lf 48934106587159)) (lf 68727732084845) (lf 954858784151683088))) (node (node (node (lf 5033271307) (lf 131956428636176) (lf 5033271307) (lf 5033271307)) (node (lf 135801968418983) (lf 1135026961187029056) (lf 135801968418983) (lf 135801968418983)) (node (lf 860261) (lf 6936804511016068513804) (lf 860261) (lf 860261)) (lf 3326257)) (node (node (lf 1237127) (lf 119858042454056) (lf 1237127) (lf 1237127)) (node (lf 1663171) (lf 134155384815624) (lf 1663171) (lf 1663171)) (node (lf 1639378441600868452) (lf 9002857885863061717048) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3195245)) (node (node (lf 1564827) (lf 9150512897748741242926) (lf 1564827) (lf 1564827)) (node (lf 123709085573321) (lf 860288695306485802) (lf 123709085573321) (lf 123709085573321)) (lf 16712130803) (lf 13423370312)) (node (node (lf 102816082649227) (lf 109963377180726) (lf 102816082649227) (lf 102816082649227)) (node (lf 66526426865737) (lf 1098993770618060882) (lf 66526426865737) (lf 66526426865737)) (lf 1056891) (lf 138546787024912))) (node (node (node (lf 1206980094371930116) (lf 837755296490618908) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 94300641436780481776877608) (lf 1117015866312949832) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 15638257863) (lf 9002758786880050085908) (lf 15638257863) (lf 15638257863)) (lf 3440955)) (node (node (lf 3959660571) (lf 1080959575597154350) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 122604942458892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 70926084186217) (lf 7674755365147364638780) (lf 70926084186217) (lf 70926084186217)) (lf 3219847)) (node (node (lf 352291) (lf 9150666020136072118318) (lf 352291) (lf 352291)) (node (lf 120410819158163) (lf 1099000916034355242) (lf 120410819158163) (lf 120410819158163)) (lf 113643749955258445950943320) (lf 1080981571400237142)) (node (node (lf 4362461225) (lf 7822320309438543102010) (lf 4362461225) (lf 4362461225)) (node (lf 68725718605853) (lf 1099005867393450088) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577) (lf 963872580610506768))))) (node (node (node (node (node (lf 286725) (lf 109955995140112) (lf 286725) (lf 286725)) (node (lf 7583686673) (lf 136351925076026) (lf 7583686673) (lf 7583686673)) (node (lf 139103053766869) (lf 846753699786227720) (lf 139103053766869) (lf 139103053766869)) (lf 8657969217)) (node (node (lf 3154255887) (lf 1134992876326256668) (lf 3154255887) (lf 3154255887)) (node (lf 16711622825) (lf 119860995244116) (lf 16711622825) (lf 16711622825)) (node (lf 15503777959) (lf 9002839851673342902292) (lf 15503777959) (lf 15503777959)) (lf 3408193)) (node (node (lf 12550643867) (lf 7600878309163263246382) (lf 12550643867) (lf 12550643867)) (node (lf 7047028807) (lf 122604942622732) (lf 7047028807) (lf 7047028807)) (node (lf 132507192074449) (lf 9002947960054632546364) (lf 132507192074449) (lf 132507192074449)) (lf 3506557)) (node (node (lf 1368103) (lf 900819985864507444) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 122607492595762) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 113643749955257345633878072) (lf 1117024662070427760))) (node (node (node (lf 872488965) (lf 1135017065582231568) (lf 872488965) (lf 872488965)) (node (lf 133603213598867) (lf 1135017065582231616) (lf 133603213598867) (lf 133603213598867)) (node (lf 778319) (lf 1044936275599491080) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 5570453523) (lf 1134992876326354972) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 1117015866715603022) (lf 35738222026805) (lf 35738222026805)) (node (lf 136904835899593) (lf 891803991590617126) (lf 136904835899593) (lf 136904835899593)) (lf 3440975)) (node (node (lf 121506572230797) (lf 11677466670) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979639883) (lf 1044940126843371540) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315699) (lf 9002947967751213940810) (lf 16846315699) (lf 16846315699)) (lf 900827138327379996)) (node (node (lf 1035923583082487942) (lf 131948912050228) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 134705007206611) (lf 1004423675799896124) (lf 134705007206611) (lf 134705007206611)) (lf 16980599027) (lf 11274616848))) (node (node (node (lf 13355901063) (lf 123159530078224) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 123159530078272) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1990885) (lf 1044949469739221000) (lf 1990885) (lf 1990885)) (lf 3211559)) (node (node (lf 117108525670547) (lf 102265856147496) (lf 117108525670547) (lf 117108525670547)) (node (lf 516155) (lf 105015708942344) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 9002947954557074407474) (lf 16040943819) (lf 16040943819)) (lf 3539291)) (node (node (lf 221207) (lf 113261375242286) (lf 221207) (lf 221207)) (node (lf 114912858300615) (lf 105014501244966) (lf 114912858300615) (lf 114912858300615)) (lf 136905641205973) (lf 1080971124630487086)) (node (node (lf 127555698237606) (lf 9150422830154240180278) (lf 127555698237606) (lf 127555698237606)) (node (lf 103367511432038939215052822) (lf 1004423676739420234) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329235005) (lf 1116988373152940048))) (node (node (node (lf 13624254603) (lf 1135043453861691408) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 1135039055815114816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908965) (lf 9002839847275296391180) (lf 1908965) (lf 1908965)) (lf 3506485)) (node (node (lf 14429642887) (lf 1008923975550156840) (lf 14429642887) (lf 14429642887)) (node (lf 1459221260487163908) (lf 860280996711710732) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7449731119) (lf 936849883469054008) (lf 7449731119) (lf 7449731119)) (lf 3482023)) (node (node (lf 1564815) (lf 9298113871936450363438) (lf 1564815) (lf 1564815)) (node (lf 131955422773448) (lf 1004413778987139114) (lf 131955422773448) (lf 131955422773448)) (lf 16577880247) (lf 14362894422)) (node (node (lf 1548429) (lf 138550679928886) (lf 1548429) (lf 1548429)) (node (lf 50033349713947) (lf 127558314950744) (lf 50033349713947) (lf 50033349713947)) (lf 115457138689183988937637950) (lf 927841584031383568)))) (node (node (node (node (lf 9518673074317735018500) (lf 117653516058640) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 7583834129) (lf 9150566947541339553850) (lf 7583834129) (lf 7583834129)) (node (lf 123709890928797) (lf 81369766199304) (lf 123709890928797) (lf 123709890928797)) (lf 3227907)) (node (node (lf 13892706443) (lf 837755296893321244) (lf 13892706443) (lf 13892706443)) (node (lf 33539064487963) (lf 119861129461846) (lf 33539064487963) (lf 33539064487963)) (node (lf 108807456308923179341512744) (lf 9002920916466635718676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3547567)) (node (node (lf 12550627467) (lf 8855256906177794457646) (lf 12550627467) (lf 12550627467)) (node (lf 5973352521) (lf 1004393986301149204) (lf 5973352521) (lf 5973352521)) (node (lf 16175136976) (lf 1098981670956761148) (lf 16175136976) (lf 16175136976)) (lf 3408255)) (node (node (lf 56628540137479) (lf 123157516566580) (lf 56628540137479) (lf 56628540137479)) (node (lf 5973385299) (lf 105015306715186) (lf 5973385299) (lf 5973385299)) (lf 136905708437736) (lf 85766202163216))) (node (node (node (lf 106501) (lf 14630469648) (lf 106501) (lf 106501)) (node (lf 133053390676114) (lf 14630469696) (lf 133053390676114) (lf 133053390676114)) (node (lf 1827023) (lf 936852081955274760) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 14161191059) (lf 131951865233436) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 1117015867118256212) (lf 68723570860085) (lf 68723570860085)) (node (lf 132506789159081) (lf 828755795830571050) (lf 132506789159081) (lf 132506789159081)) (lf 3162451)) (node (node (lf 121506572181645) (lf 981880382318706734) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768011) (lf 1098983322371915796) (lf 129207314768011) (lf 129207314768011)) (node (lf 68727597867093) (lf 990907372917162066) (lf 68727597867093) (lf 68727597867093)) (lf 1080971123422527516)) (node (node (lf 3825541159) (lf 123158724673588) (lf 3825541159) (lf 3825541159)) (node (lf 134155184283858) (lf 122608163848252) (lf 134155184283858) (lf 134155184283858)) (lf 16846315739) (lf 95661001654288))) (node (node (node (lf 9740061023700435124228) (lf 1080981565829988368) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1499191) (lf 981902372551442496) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 127550328864776) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 954848892909928580) (lf 1116985074618204200) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564855) (lf 14965997576) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 7305757431078695960632) (lf 15772246187) (lf 15772246187)) (lf 3195235)) (node (node (lf 1319067) (lf 15033810990) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297862) (lf 1044940128051331110) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1135041812513980628) (lf 131954482479156)) (node (node (lf 10994736881380117200906) (lf 954863182198341686) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999917328870719638) (lf 1099000918181838922) (lf 999917328870719638) (lf 999917328870719638)) (lf 114852675792886373586534460) (lf 4295393296))) (node (node (node (lf 13624500363) (lf 6862972507520915324956) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558569) (lf 131954818023496) (lf 35737953558569) (lf 35737953558569)) (node (lf 7047274567) (lf 9002857861673805905932) (lf 7047274567) (lf 7047274567)) (lf 3424567)) (node (node (lf 101165808402580) (lf 837765192095268910) (lf 101165808402580) (lf 101165808402580)) (node (lf 47834057990151) (lf 860288693293219852) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 9002956965054864048184) (lf 16175194287) (lf 16175194287)) (lf 3375481)) (node (node (lf 2214830097) (lf 9298122879135705120814) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 122606955724842) (lf 50033618231379) (lf 50033618231379)) (lf 9150697582724241866934) (lf 16644595832)) (node (node (lf 96218744414351) (lf 927843783054721082) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191345281055680184474) (lf 134155384815704) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383) (lf 1080963973643681808)))) (node (node (node (node (lf 1597573) (lf 136347495432208) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 13422362688) (lf 1466419) (lf 1466419)) (node (lf 1008927827197329564) (lf 891810587452260360) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3318163)) (node (node (lf 927837190347636870) (lf 9297996768450533867548) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399648923) (lf 131956025983066) (lf 103916399648923) (lf 103916399648923)) (node (lf 132506789404873) (lf 1098959680724205588) (lf 132506789404873) (lf 132506789404873)) (lf 3260741)) (node (node (lf 51129237020685) (lf 7379535394676855488558) (lf 51129237020685) (lf 51129237020685)) (node (lf 5973286921) (lf 860288693830090772) (lf 5973286921) (lf 5973286921)) (node (lf 7718199347) (lf 9003056046445689634876) (lf 7718199347) (lf 7718199347)) (lf 3539327)) (node (node (lf 100617059377319) (lf 12482723892) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704933397) (lf 105015709204536) (lf 5704933397) (lf 5704933397)) (lf 136905574121656) (lf 963856087935844368))) (node (node (node (lf 1220741) (lf 16912449552) (lf 1220741) (lf 1220741)) (node (lf 33538661834773) (lf 16912449600) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709957996704) (lf 103361341259784) (lf 123709957996704) (lf 123709957996704)) (lf 3490077)) (node (node (lf 1220629) (lf 9298275991627431346204) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 122604942254092) (lf 68723839311901) (lf 68723839311901)) (node (lf 8855486620552901755048) (lf 7674674294856513683506) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215)) (node (node (lf 8117288054694580748428) (lf 1135002771931004974) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1053962173196812426) (lf 860285396503117862) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727329169461) (lf 1099005860212703320) (lf 68727329169461) (lf 68727329169461)) (lf 963877533915988008)) (node (node (lf 57728185999399) (lf 1835060) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 122608834773062) (lf 1761367) (lf 1761367)) (lf 16846119099) (lf 900815587817930768))) (node (node (node (lf 9740205152083120300036) (lf 1080983764853276688) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93696104730989123407757334) (lf 1135024762163740736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 5838659591) (lf 113260972589096) (lf 5838659591) (lf 5838659591)) (node (lf 8657575997) (lf 12818677768) (lf 8657575997) (lf 8657575997)) (node (lf 1639371844329750628) (lf 846777890921480248) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3178857)) (node (node (lf 1826977) (lf 7896134300734210031662) (lf 1826977) (lf 1826977)) (node (lf 44535523123217) (lf 1098983323579875366) (lf 44535523123217) (lf 44535523123217)) (lf 8121147479) (lf 1080971125435793466)) (node (node (lf 12550758539) (lf 1080963973643763766) (lf 12550758539) (lf 12550758539)) (node (lf 48934106603593) (lf 1004423677276291154) (lf 48934106603593) (lf 48934106603593)) (lf 139105000128700) (lf 117653515960336))) (node (node (node (lf 1206973497100812292) (lf 1008901984511967260) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 66524816023605) (lf 9298113886230101524552) (lf 66524816023605) (lf 66524816023605)) (node (lf 6912794663) (lf 936825695555420172) (lf 6912794663) (lf 6912794663)) (lf 3326265)) (node (node (lf 12349341846) (lf 927837185984856110) (lf 12349341846) (lf 12349341846)) (node (lf 8486466157489772093634) (lf 1004413776973873164) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8855513644349823500462) (lf 1098979471933505592) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506553)) (node (node (lf 15100813469) (lf 1080987067549089838) (lf 15100813469) (lf 15100813469)) (node (lf 12470512453668838203410) (lf 105014769844266) (lf 12470512453668838203410) (lf 12470512453668838203410)) (lf 66528306077753) (lf 123159530987604)) (node (node (lf 1071961176664260774) (lf 1116994970222854202) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 127556167499880) (lf 1810525) (lf 1810525)) (lf 1958111) (lf 900822184887795728)))) (node (node (node (node (lf 1204363) (lf 954873077803057168) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 981894675969933376) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1135030266232471708) (lf 891813885987192840) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3227913)) (node (node (lf 5435957257) (lf 963856087936139292) (lf 5435957257) (lf 5435957257)) (node (lf 9224227824150620029082) (lf 136355548954736) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608430249) (lf 9002812839971183280166) (lf 128108608430249) (lf 128108608430249)) (lf 3293511)) (node (node (lf 85837127663781805736280084) (lf 1008908582789791790) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13960290502) (lf 1004418175557320724) (lf 13960290502) (lf 13960290502)) (node (lf 16443662515) (lf 945864779305205830) (lf 16443662515) (lf 16443662515)) (lf 13086654480)) (node (node (lf 100617059360903) (lf 524340) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973385237) (lf 1099000916973879352) (lf 5973385237) (lf 5973385237)) (lf 8389615707) (lf 1134992876326060048))) (node (node (node (lf 4765048839) (lf 123159127375888) (lf 4765048839) (lf 4765048839)) (node (lf 64325524332597) (lf 123159127375936) (lf 64325524332597) (lf 64325524332597)) (node (lf 942187) (lf 1044943972181000200) (lf 942187) (lf 942187)) (lf 3440927)) (node (node (lf 10182981059645083369476) (lf 8855220874082240544808) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16980091037) (lf 122605478772744) (lf 16980091037) (lf 16980091037)) (node (lf 1925227) (lf 846774592386596914) (lf 1925227) (lf 1925227)) (lf 3178841)) (node (node (lf 8117414157133615890572) (lf 1008916279371300910) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 61028197556295) (lf 891817740720455718) (lf 61028197556295) (lf 61028197556295)) (lf 139104933028083) (lf 900815587817930787)) (node (node (lf 12416524455) (lf 123159664312372) (lf 12416524455) (lf 12416524455)) (node (lf 65426781003847) (lf 1099000917913403462) (lf 65426781003847) (lf 65426781003847)) (lf 68727732019293) (lf 963865983540641808))) (node (node (node (lf 5033517067) (lf 136354475212816) (lf 5033517067) (lf 5033517067)) (node (lf 7010591510958326464662) (lf 131956428636224) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852630117) (lf 7453313345080875483148) (lf 7852630117) (lf 7852630117)) (lf 3162419)) (node (node (lf 1499287) (lf 15033761832) (lf 1499287) (lf 1499287)) (node (lf 1728707) (lf 860268902083624972) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 891813887195267128) (lf 1957999) (lf 1957999)) (lf 3244397)) (node (node (lf 1826971) (lf 9298086850338686091310) (lf 1826971) (lf 1826971)) (node (lf 132505178595529) (lf 1004403883382341674) (lf 132505178595529) (lf 132505178595529)) (lf 16712130791) (lf 123158725681224)) (node (node (lf 1053944579064422538) (lf 9150485880549023481910) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12691900403601495457864) (lf 1099000918718709842) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1056887) (lf 837769590141796368))) (node (node (node (lf 10537246859) (lf 85766202359836) (lf 10537246859) (lf 10537246859)) (node (lf 11511308769138242388008) (lf 116562057658446) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15638257831) (lf 765693306419363860) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 6107144219) (lf 1135002771930906670) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 1004423672578670604) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722695761) (lf 7748542341442337062972) (lf 62129722695761) (lf 62129722695761)) (lf 3375485)) (node (node (lf 417827) (lf 9298239972726016966702) (lf 417827) (lf 417827)) (node (lf 133605361377491) (lf 860288695843356722) (lf 133605361377491) (lf 133605361377491)) (lf 113643749955258445950943288) (lf 1117010363385823267)) (node (node (lf 3154452497) (lf 9298059835337991585850) (lf 3154452497) (lf 3154452497)) (node (lf 68725718556701) (lf 134153237332076) (lf 68725718556701) (lf 68725718556701)) (lf 8658067569) (lf 123157785034768))))))
set_option maxRecDepth 524288 in
private def p19707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x982132c2cf04c9099e167826687070b7c1c142a3859a0a8a14ec2cd05390a6e166829a87170b7c1c5438585be0e1217ec2db05f90f5621683d487a710b41e943d1885a0f42131c2cf04c50bfe16d82fe85f70b6c17d42f785b60bda17cc2db05f10cd616e8334866f0b7419b438985be0e221e6c42d07990f3e21683ce886710a421943f588560fd21f8c42b07e10fbe21583ee87e710ac1f94435885210d26fdc2db1bf537d61428df49bab0b7c6ea4e1188d208026b3c42d1acd35d61678d749c1f01040d3463d8c7a0532706c0e101e1382e33886bb8d961aea337c6f50cdd3826020816a9c0f13bc2844e0583a20a6a701c17501e1068e0d181a50022110c0c24e018c5e1baa6ffc0411bf2069a6fec17901ed07ce2fd81f302d537ee024848705fd37e6048808d004937de227801d034d37d6167856301be098a6f9c40d0865324e1ce8395074a324a6f8c171055203f408f46c181fa10946f7836f0d821b0c38687030c661adc08f8141078918e634786389bdf040c2d2836f07d137b623f84b89bd713ac274845484bf0b3c06f825e8de71bd43794de99492294c1b78a5a9bcf11fc25a4de58bd217526f1c2df07653786673848308a9377e16e84cf08a9376e2148dda853f0b3414f4ddd829e05640774ddb82f210ca32bc6830cad37660ba81590271375e05783889bab10ac21683828907121424185fa9ba7074414e421f82fe087a49ac207126937462d6829e870f0b7c1c34dcf81be09926e6c47f03490a8616682a09b970b342d682a09b93041c09d4dc788220daa6e2c5fd0a62172a0fdc2d103f5370e22e84909b8307dc278c4f309e211521efc3b907bd36fe0be805b039d10de1b184369b7b0c8c190834b05fd348618c83091a4136ee18c845d05cd36e63598622813f027404f8c049b6f17fc2e54db581c20f426d9c02f1b5936c60a7815901e136be0be805f039d36b623082e88c9f1184261817d00b600bc0e7864f05d11a6636486989b57053c0ac80f69b5311a42a4462f8d9218ba318c6830c61369e225844d0b71341e2438d069b4b02ec08f4da38c020b6269fc07f1a7e01040124da188be171426d4d9f8b4e17ea6cec2db085e10b417f4d9b8b1617ea6ccc05f0399365e0e981d5066d197e37d865e840300dc0c240f98402082c3da40f581ea054407c4d95816a0e2a12ac2c904a9364e30e86929b2300ac1724225804a038c11282629b1b019c1994d8781c203da2d3c5a90b4e11526bdc067066935c626583310b5e11526b6c4650b1a12d26b4c5ab081617626a7c067066d33ce2d28103052533c616685b519cf13a42fd4c858852103c21943b5830a00dc1da413f8a5202d4116413d827a053c09f46df8882363426d46d988ee00fc179461d8dfa187234ec4ef0a15115e22b846719e5184601980828c1b1304672460b8032020a269c36d075d115e61281bd19ea11a467b8c25063200ac3058ce50982115c17286930c1a1b6434a86110dbe1a74673850108ae124c2698531135626e41b189b68d3b122422b835509fe0c8c24984d30a6226aa305cd690892111419b8cf108d233dc6428d69184a0c646b686910c161a742448449088a110c19a8d7b064629ac1d783791a9e00e401e8d869a9f12242348cf71ad2309418c8d6d0d22182c34e8d7b06460cec349860d0c3a353c61284490886337c17e8049194606e40294cf188d233dc6428d69184a0c646b686910c161a742448449088a33c419a8d7b064635c26bbc033025e020a6b8ca6b080229b2678cd690892111419b4c85874a0e841ca8c8519e233b40578d709adb115c224844505ce0e841ca8d77066d35a66128457063235a434a86110c4e30940338c63004e01646b64d8f8b86136a6b8c449088e0e341ca8d709b1b1b6c37d86cc9b17130426b4d898986135a6c3c2fd19bd36160ba80f29b070b946c0c4db1aff1a546bec6ed0dbd35be2e2853c8c9f35bc3274d7b86760d1c66f846f1af300f41784d7799e20fac6764d758ada03a41314d73813201da6b6cd6d00ed35c667683eb07111a863508d6f8df61a426b6c099184935ae05280be9ad30b940158c249acf15b407483d09acb16242fd4d6389da142a6b0c4ef03f5357e335870d0ddd3576214843681570b74055425b88fe070c12d84dd808a06a226cc4dd087213626adc0ed01d605aa6a8c4c109b502ae267806f066902a605580a902d519166a8864483f30b440fc4d59885e13d41a94d3f824604a403f816b0152020c0128123025234fa1a8c42f06a1355e326869f8d921a7a352c6a50c9d355637d86a09aa7182c34e4d518df61b5a359c6fb0c9d001e00380030986073233bc0e102d5186e30d86768c27184c3594d4f88de0bc26a6c60d0db1185e30b86549a97136c35086a58df61b6a323c6fd0c8d07d616881f48c2f185c3524d498df61912329c6ed0ca5038e07280e30049351e06e80db004935162d5810907e1341e02481a88aa302b4116454b8aa2111c2a54cd3815a147c1164cc782ea32f606f80f6996f32f46638cb7047233aa663c23f0466331a65eccbd19a608d46834d4382a6056c09d4d41860e0c6418a8c3c9a130b7c68487650ed20dbc3b34d159a821d623d9c2050a0b083c3d945038a06141468a4d418e8208143b64d3f808a05aa69ec205041e1f1a69dc28101be03d269cc033019d) (ReplayFast.packedGroup 6 0x2d0616682d1097e13040ef806f168109fe16782cd1d022cdc11d81ad0a9615c41438b3904660b4c13f4ecb8b76153a764c28d1d8f130c6df4ec588d208ec16682d10a96153c14384511672077c1198b33051a0882446c0730bde0b340aa815d059e0fdc08d85c90276176444688970432221a249c62d0dc60b340f08b531666130c24982c1168f16ec23084da89272d4c316869b057e124c2a5838d1b59124e3128d4d0ae23adc5a9823b035a07145608b4f168e0c6c22c8501092504b616682d1022604b4571807b00b2016c02e8b331d872d0426781de9d8311942a64dc3825e34e243fc8fd04061f6a43ec87f10fa0aac4434b45860e11bc6e14b3f968e058c2f7815d0bea0c3c1828b45167e0bf417d83d1068e14740578dd70a9e033c20583f29d7f17d42c94ebd859a136c03d8ebb8b76044c1604eb99d620a2275bc16302aa03da759c51d1bad3abe0b1815501e508ee757823b1d663ad60b1815501e13ace5ab82cf006e06142338b4f1d6226ec144857716713ac62fa858e84770b3c2fa8ead166e3abc5ab823b046a2c3459c82010512119c2c74eaf82c6055470880f09d5b0b34167822b0452111c00a81849d570d846ae4ea9856a1b2a753c2c70b421b424cacea7133a0aac4ca4ea7855e0ad44f54ea5855603642ad821904d60954365866b0d093a8e25685088a47149c2914ea18ab2086413682529cdb00946fc8e6c833707e40fd81d50336115274fc08b1c893a761b483229d3717c42844e99862a370a74bc1110b6e0fc274ac0fd0b420a4a6e5c2bd1b9519f6337867c9d2719ec3854e9181d20f52747c5570b0128362d0859f14193a36166810702d53a2e08382a09ce703647394e89820e374225ec26b0fe112ee25d84430979394e0838e528d8b13d46e0809503f61b140cc819b05fa0d4a743c0d90ab605343388254833f02440cf81fa818b031406680249d0b0de41e84e8389ea39d2637c21919e530e66378099187139f606c8e7c9d0302b41144e7f81d20f4a73ec425058e156c10c82550ce61c3a73dc089010e257273ccdf903f539de16f82dd07dd39d604a81fa9ce7156c12a4e2f9c5e1a9a738c5a10b3e283a737ce1f024139b60e981f89cd70b1c33c86190526034410b82629cd335343674e67832e07dc0fa85f102c209926e0c0951b8139961728e6380ee3986316869a8c1f0cac351860e9cbf35343494e438bde1762341c2cd1c850ef634180ff0b3e05341de83e89cbb351c07b4e5b888a11442a64e598242395e31b868a9cab17ac7104e5383a2372a728c0e107a5393e17583449c9b17a42ec4e4b80f6136c724c62d0dc5391e2b285fa9c8b139c1a14e438b620a7c291c5230bf53906017807a9c7f16d41504e3d9c4217ac1504e3b87ea04fc14f4677885a19da71cc6e90d0d38de34183e89c6b032406180249c6706046a34e318d561b52717c6b9078d38b620184329c57038c1324e2981160d12713c5b707e903be0a9816101dd3896176855b01b20f1a711c0df04c537be2708dee844f16c40858227054538860e881f89c3f18e438442958206169414a4e1d82a605840784e1b88fe069a70cc10907e5385e24382fc9c2b04442db83f29c2710440bb4e05816e03c26f9c0df01e537be04483429ba71824348417782ee10ca6e7c4ef03f1370627a81f89b77032c07846578dd21c2a320c6990c81190e32b86429b4700dc6ccc4670309365e0a686d49b1f13b42864d71811a07d269fc4ef03ed339e33c82928e2f02d4294822e8e2b004400d80ce8e27172c22f85cc8e2300cc69f41f385a207ca360c3fb0d81089616782248e1b0b3c6e7470385a23702380c45f1b1d1bf61668e048df710a46f946f5884637ba376c02b1b7516a62d48ce68dcf0b446e940f9841a03e2365c2c51b451b262628d988d8b0b746cb468f85ba35c20e5c17d0395073e0be81ce839b05f40e642578592095a0cac17b032906460bd8190832705ec0c942538592094a110c17f04410b6616282d88687109c1a1463f8d1e18fa346c68f0d191a0634786808ce71a3c33946698d1e19a20a6c6cb029918de36586368d571b2c35546838d961b12007c683001d1976341865c8c5b1a0c31646218d06188230ac6c90c2918ae364862a8d531b9c35446658dea199235cc6f50d711ba638187008d871c0c361467b8e0619ea331c7030cc51b4638686d08c331c3430c46b58e1a1ad233cc70d0cf119ae386866a8dcb1b9437446758dca19d2351c6ed0d45196e376865a8c4f1bb431346598dfa1962366c6fb0d99182637d86088d5f1bec35745e78e26179a387c7170bcd1c2e38785e68dab1c542f346d38e22179a368c70b0bcd110636884408d9f1b3c22046cd8d9a1102321c6d5088119063698440829b19040a6463f8c86053231dc63f0299186631d814c801f186400746158c2a003a307c60f001d1826304800e85230b1c1484293858e0a4a14ac2c705290fa621183e8878710941e143c5884a0f121e4c42507910f1e21283c6868b109c1a24437885210da6dac42d1b6937461668dd09baf0b7c6eb4daf898a36ba6c6c2dd1b1936562948d949a9f0b746a74c8582ee3212679c2c719e535ee16e8d7a9ac30b446b04d45881635120fbc2d103ed0d4e217835287db10ac1f6433985ba0ce2199c2dd06650cc616e8330869f10bc1a74261859e)) (q (ReplayFast.packedGroup 6 0x10a42158ead02623abc20b85bb071a385a757c4290856106a756cd9700e607a2725c5bb17f2044c7254d97885610bc19cc06f099e0ce21e0c5d308310efe28f822e868302dc6a5433f87820efc1a0833f1b2d3a4e18b8ad49d2310b4215842f05ee0be422580190671385e215842f1b1a0cc458184bf17f211846c08db29bab05940ab80f69af32b5418b8be6952310a42168a909a9705940ab80f097ff0e941cb8bfd172a2f6230fc6270c3d2fee15f85d897bb16947498c6e974710a42168ba3175b0f6c5484ba397ce0c645674b9d885a10ac288851315f22e6e057838a870b10b42158384972b14746ea4385815e0e125bdc2df1b290e66247839900a1124622e842d085e2d1457a8dfb15ca11c42488b6986322af25b0c5b702220a8259fc4c11657118475e4b278092385a58cc28104c92c5e72f848e961b06f45864b11807e064a584c05d1d5d2bbe145822e95cf11f417d400b86ea002c17943ed86da0fdc1f683e3150d2b7e267833689ff13fc26b4adb80ba01da564c10907e92aee237830d1af1266e07083ce932315b4748432980ba13046a583288cb7196c324487b859a04c443d43eb87d6375a4c1c25115dd23fe120858091df09445cd46eb814e1baa43dc5d305811bae28b837688c707b40e54399840e064a120c68d0df108fe16881ed11dd08f6096817b0bde0b3c168852d0b8a175c47f86df0316264211bc2cd059e260c4c282a910f5030602580248143118c05a812d02f60b3416782d11d7208dc595822904563ab400f851108a2077c0508b2f16122f745bd81e7072e130c5d881ed01822e740e28adb07322fea060c2d1047a3b12050c2cd059e08a4115845105a2007c0ef851101422cac11b8eb908c604b4375823f0182079c1208ae681833ae411b8b2b059e0b34115845105a208a400f81df0dd608fc28880a108c602d42f785d713362da40608b60933704b4120c1ed074a00c412082cf05a223b405f88f0847f04b42f782d115be2c440f385d7163208fc4cd46eb859a0b3c114822b08a20b4400f81df1d5a2cac11b8eb9025a17bc2fc86eb15be2c5c58881e7038a175c58c8b270a1217140f6850112fd1bae16682cf045208ac22882d1003e077c28880a11d5a2cac11b8463016a1baa4cdc5c503da23fa375c12d0bde0b441d2899b03ce175c3758ba316d207b412185c511fd266e096817b15de2b9c0e284c315760e6458046eb874a04b40bd85ef0bae03045ca8b61038a130c5648ba907331bb4238864081830e9401882cd048617141cc899b13521bac15480c0965708dc5ff8eb916562c141d28ecf1736090409682cd059e0b441158451167e079c5bb8ecd17593b3e09682cd059e08ac7568451035a071459f8ad717ee2ddc01d86ed08e207b43488d4903253b360f68ec585a623c2231c463059a0b3c230827f17fd3b0e00a801f01053af61748d6f9afe135a1ccc3990a2635ba75cc2cd059e3a0259fc2cd05a22cfa6b5cd6b17a51c0626187009d5f0f8c1954e0180f60ff46a84b57805600bc55d4b5388de123a5a7c6e10c562cea321c2cf05a237340e18eae834700ac1738d9300a104b609681a3037e3ada262c4c50c8636ba5a5c2cd059e1f6c40082190fdd068e16782d1034524ae107820712552d1e1678eb8967f01940ef4b3b80b601da59ccd7d11f92cde16682d11667133c03781de961b1404247462f89861b32060c62f01812b061078207124d25260df820090ff25241018a2a847720243dc8205106508de16682cf04fd08c6213808b0299073e02f84c5065502d616682cf016a14a411840bf84e202fc700853a825b04b4560887f025a000c11d82cd059e078c0f38b5316662cec2618237161a3a0459b8233051a2ce40e781c50d662d3c36d8ae388b223f628084d690ff08ec0b1815510fe071407b487f8bf20b445a788fd16a61424280887e95832b8c0138ac091fb17e416888f10f9e081c28489a6825b04b475a4493934e080c47e4237859a0b3c121823716ae2cdc13fc51f045504b65a98493025a2d5c16782cd1d022cdc2f7827f1676175c11c85c51352221c314c2a9133509fe0968b5708be124c16782cd1d022cdc16085bb04fe079c5998ae30986016c26d86e10c5618a2249cb53059e0b347408b37025a09fc599811316ae130c24981e702622b8c5a5805b0e02392403d449396ae17bc1668b3b0bae08e42e2828d133509fe5ab823b0bde17e416881e116a6175c59d82390b8a26a447f82d3040a2ce44e181c50a1104b616782cd1d022cdc168849304fe2cfc089812d168e2ccc0f18ae300f6016402e8ec2968f2cec0898b530bde0b34146861b15c604bc5a585d90b92282230dc05b00f509fe5a98493071a11846d686910d361a54359865f0c3635f413f81e703c22b8c599805b09863af259fc23b02c6055459f828701ed2cfe5a982cd006e033c00f82d108d2153422881df1666130c226854b0b76006c2308d8306022cfa5a0c2870b2918a603b80991581124e5a984930c5a1b8c31486750c46197c359827e911b04bc033808284ff2cec16782cd1d022cdc13f8ae303c62ccc14684c30396073c0068059111a2d045a585c913f2081426c4b4188d20b3c1668e81166e0eb42a785111d89223616685bb09b208144f6427f96760b3c1668e81166e22345a58ec916662d041d68b4704fd) (ReplayFast.packedGroup 6 0x10b42158384813710a4215841508360e3408982e91cc201ea01cc039000a2f3402e8ad908ba026418c8e648073352c01c80050bee142404d8419071a0eb45488bce883311ac1b9842d08562f042808acb01320e1204dc5f70a12001422c80391a960dcc20c863b1782026c2898501072a0ba43bc86910d2a1b346be84c309b22d9c2e281e1174118ee002846b88b21304235862d0dc623f2235c05d085210ac03d8113082d0fb6214842b0d361a5431683ec883300141c6841908b210ec2608bc50a0236cc2ba83150d421a4a20cc38d000a11642808d6f1b650fb66be807b09b6044c2dd841887830c646c841b988e200ec0dc8192870b212442b836f109d0dde098842908560eb41e0437387520e121b8ce6105c90bbe0bf86cd0a2e145458f83a71661068e18c8abe80730bbc01c81a2867b10b4217847108de2c3c6fd8b1a83472cc400284290be62c8c2c785751539026e216842f08e211bc5a18dfb1769002e21f843b001500e62f982ef0b1e0dc40028429085e1174017863b05d21a443498d531a9a00e41b98575067a11c456781b900760ddc5d181a301360d945e84377800a1174180837706450cf6002842d085e2d246fd8321064e2f145678abb067a2f44214842f06c90dce017845d0c760ba43498d4d076a0dca193c42d085e2d246fd8bb68073001401c847108de11aa01cc00517de0c54017845d0c760ba43488d55179e0fb43498d4d0d3618846a985f30b1e10b421583730af62e7c351845b089a111c01c82df1b2a2e4c0bf86cd064e25245ac432785d610a421580cd064e0c8453d40399a9200142358bbf1b3a00e456e81b907311a8e214842b075e2f7c1f18aaa8c770e841cd8bee876b1174214843d08e211bc235863b07420ed231dc02f085a10bc1c2838d05d21a5c37285390b86134e5aa8dfb177911ae216842f16b237ec5df4373805e1174216842b06e62f3c5f7839b05d21a446aa83ed08d60b7c6ca8b9302fe1b3454c8429085e0c9c553446b88560ebc5ef83e31559116e216842b17350fb6216842b087e14445848b9b17bd0dce017845d08520e8417486970dca0dcc1dac3af155d0dce1d0845d085a10ac057838b0a22111c29c85c3006e06140d68e9917d50dc61778005085a10ac5fa845b05e20dc41c6837305d21a4c6a683ed17ae02bc5f1838b0aea3a6422381ad07690fb617784d306e10dde214842f091e13e41b44373804e2b421b8c38517ae2fd400285f30b1e2f8c1c8857515150bc6216842f08e211bc5a68dfb17710bbe00282f106ee0fb4017800508ba2e545eb805d085a10ac217863b150a2a1c53f876305d20dc41b983270d221824366803905de11aa31dcb9517ae0e3c5f143ed86ee17b422e83ed0c762e541cd8bd48c772e5431d8bda87db0e4c1f64377972a2f045e3839308522a22178c2f1164a2c741bb8b2c8d433534246437780ba0e340028459098200bc17486910d361a546aa862d1afa0dda178c38d00e600140b4815f07561a8403886a305e229344438ab18516193a526c45900b605f41d5838d156218ec5e08b830a2e00bc17486910d361abc526463b805e0ba4348869b0d2a35543168d7d0c752ac65e3802f1523140459f446b88d636745dc4a4d87562f045e2838d014e0dd400783b900722ed416d80c4910f147c358c0ad045d1a8e5b38b7108ba00bc17486910d361a546aa862d1afa18ec5bc46a187560e34178800508b236cc34a8d7d0d422f1c26088fc8d4336cc34a8d7d0d3618b43488d55005e001422c863b000a17dc2f681e10bb22e8428485c90a022a8231dc05d09820dde195805d1c010bc6214842b179a2fcc5ed83e315290466215842f1b19033601f847705e102f635c863a800b221c5e58bf9098203345f88a4d17b20f8c1c98613017a2ff42898377001a001419586a11b5902f65268bd9019a2fc44438bcb07c60e4c5fc86130dd62e3405e8b290232334a309c4c10d62184c35186970656000c6d64119817a2ca4708816502ae0a0407b40bd819a2fc45268bd90726221c5e583e317f2130401880a51b5a1a4434d8d550c622c2419580bd1606017c08c8b7503ca2eaa526c0cd17e22fe4216842b05be36545c68a4d165200c41d180a31b5a1a6c31880bd022e046458181e7175529360668bf117f211844438bcb09820e141d5838d17fa2f9c2e18e930683360417140cd910e2f2c526805d1606016455883411652032c0668082949b05940ab80f1110e2f2c5fc84c116a21a446aa832b15622a441d48bd917ce0dcc526802b15a92d46558838d17f211846bc82e295632fe454885ed085210ac20a841702262ac4581812f02662ca42eb803117fe2e546d68a8717b21a6c1b9863101792ac62158429082e10545fc8461110e2f2c260805d005e392a526c42f085a2a441dc8bbb1bf62d440bd860900762b52443c88717b22846216842b085e0ccc198801f08a20e2a443c42b085e221c6c68b0292cf16ec2a448879b2e2a442fb81690be610ac1a08b2917f2385c5f88ead110e07e428489670b862ff47088b410a95259e4b3836f14ba2acc4bac20512e9259e5268ab1040a259a443cb750bda10a40af80cb1d5e2eac15085c90236284444382a7114d3af637086991b653abe065838d0c9e0a2c1604ead97f2365c5ba84c30b762f9c01784611d26360a70bc3411652))) (q (q (ReplayFast.packedGroup 6 0x2e05b800583460464002812f085210ac20b81190016001201cc1e70bad002e1d6812f0bda10a421581e70bae106a002c119007200142f98ae1160e11640af8af5007a2c2c5ce81690b1e2bf42ba8501001505a601e8b0b000a057c57a837315f210b42f9858f15fa15d41dc8391155100f60af8af5007a2c1c1b98af9156e00142fb8169085a1084215842f08d20eb41bb894915e614240fd81e90a0237a41c28d9705aa0b5c1018af712b625ac4b983e707ca0cfa0afcb0706e62be400285f702d210b4215842f1bf62b940af850903f614046f48385040625ac4b1836f12e5057e22c838d075a2c2c5b48b9d02be1a44171415f88e205ec22c815e807b0014583845902ca17cc578803d04ca2b940bd8471036e06445858577173a124436b815f8d9a057c2608ae91b2e2bda0c8c37315f210b421583ad06ee334c5798aed046609444c6898b06de2622005c46f06e62be4216838d15fa2da41dc848d0efe1b5c6a986af00161b3201ec42f085a37ec57a8b07000a11bc22c837315f22af401e830d161a1b5c6a982f307722bf20afc17d08b218ba08cc039000a17b4216815f085e068c08c85bb0baa17642348e1103c2079c0d68dcb15d22c1c44384c308b2140457684d50db61b746a48d4d05ce2bc40c88ae51bf62bd455e846f061a2c320c8c47103da09440c842e788b2079c4a48ae5157a2bf4238831b161904660d18039000a17dc2f681690852057c08c8dd5064e079c0f1850903f20a8417382ef08d2221c4a482f116aa2ebc5bc8b9103da0a3448f42f182be17b415081690bee07e41788b89174e2dc45a68501051a07b449042f182d217dc0fc84290b922cf41788b62864f00142fb816908522bfc58385c30b922c2c579846903c225240fc8ae90a122b94178c1ed0a0225da177cc0117ea17245d942e785ce170c2e38b0703ce2eba173caff17e617140f38ba68233068c01c80050bee17b40af850905ce046457f8bf303ce078c2808ba70542299c50982a713850b9e2fb816908562acc2808b0703c607e44ba8a5c823310b421582ef0a022c1c26981e703c604645d78b79179a0b9c0be82df1b2a116c5c88511051a117426242ef88522ad2173cbcd07c62f6a0d1cb2d000a17dc21485090a022a6a04dc203124100e61788b2305e2106401c80050bda17cc04d8b310b1e15d40d18b250baa170c55141a39662365c58984c3067a116416e81a3071a10b421583b31b66365434882ef1629068e6cb8b1308b200bc0d18341073a0b9a04dc03905e2001420c83271b2e2c4c261805b08b200bc0d1809a864f0bc423484190072365c5898005067a1164192842d08562c941938b1f0a3a0e2c00a802f034613fc22081ad03090c9e1788b2506da0ec420c82f108d200e46cb8b130986001419e8459005e068c1ff8d830a223b2a178c0050072106417883ed064e0dcc6cb843d076a0e3c5b543b59b2e0ed45be8459005e0c5417286970dca365c214842b0aea14e42e285bb16c604c420d443d800a106422c802f00720bc4193831505ca1a546be869b0c5a1a4435983ed07ee365c21085f3085605f402d84c3076a122c76380771b06186c26b86cd0b1e0b1c1458e7101fa0ac40b784fb09fa11b408f86390e1d0fb6193837308b2365c21f8511005e0c5417286910d660fb42898517076a2e4c5be80ad15de3b1a1f6c459005e365c5b5805b0137360c2dd809a864f0dcc1938bd51b2e144c1da8bee864f365c5b7837308b2365c0be84c317aa0ed45f783951b661a44366847108de0c9a1dac0730c750d06261805b005e0fb2178c0051b2e0d041788b6f005e2dc422c842d085e0c541cd82e50d2e1a4c3728d4d076a10f45be8e11035a11045a2847116ca37ec59a443d8b8614e21dac02f08b210f4288844108b606b45b58e110a260ed2178c341000a365c178851108b615541da8e11035a144422d843d08b200bc2208bd50a2e2e1c4438be307262ac2220c3151d32397c17243b58d422fba178c341000a11642f984410b1e11ac1da82f088d7130c0be83ff0d9a2fd45f18691073a36ca220ce11035a130c22c802f088211c42378327062a11ac1724441898605f422c86cf07fe353474c8be287ff00bc261817d08821b3436f86270d22186c1ff8db28aab130c0be84590d460bc45eb83950a2619046d944ff8986016c017845908521084215842f1b06122c17285c10b7e1554348869b0d2a1acc3168d7d1d8e073430d8b3b09fe135c16383fd010e13ec5528e311c890d066cb8005068215d45b78be30d470e8475e87008683365c002834116de2fbc01786a306020c1c7488bb68d47130c2b884591b06122c2dd85111b510d062b8800508b2365c1a08b7117ea130c017831508d2360c3518966868300142bd84591b2e1a842348ba306822d7c1cd82e312921a4c59a8ac31a9a11c45864341974611a4002857108b2130c351854d0a920e342dd83408ec71b8434c82e28d47144401783150917130c0be845905ca1a4434a86cd1afa122c26b46a188b22df4017831505ca130c235cb390d291066002845d000a00e45968a1117b6365c5bc841909a610ac2178331097e00bc235869105c918ee1bb81e888d705f423544d3885a10bc238846f09a511ae35986cd1b7e145c289828b1722221c600441986023a445de830b17d500e60178038870b) (ReplayFast.packedGroup 6 0x1e62c280790aae1faa594c83f10460bb44264af9964a080c57c88fa964b1f64159879896470acc2aa4b1f8f8608144094b1d9a7a205a588c13f16212c2e107820712490bd617a804a944717c41128263161637aa305c0110c1525064a0820314452a662f58a98963717f453140b38bf217dc05880b2963317ac15f85d90bae104c2a644118bd610445fd4b178bd6175c2ec840d0a992c5630382d88d2701ac3494b138c0a0b62585c023045d269e68285011a05221644288b51615224e44989a713ea0ab445145558c0a1552588c5eb03ca0a7c3494b0f808a2b82522c89314892c3622b8a7a8c5f18bc62849c3862a0c5c61a4885910a269c15b89c29617299c15c88a295cb342c18c8c308d2713240ef42f385e61a4c6224a4b988a0c64694448189020bda0cec01900220674071804a948b299c45182b113e9150e2f585430bad050e2ac8142844b03941124897854e0acc15a88969473282c3c149df84ee277a50dcae514960f6c1ec8a1a941f36f42408320870b34dc22e8384823b05c408e4a0b8ef60f6c3af49c78bf217ac2fb833f14f6111427b40c18216030220cc2c502e2282c0908b07083218cc2ee8ce7138d282e07f80fd141d22ae30288ab160e03fc07e8a0a939f286c52289cf0d9628e2584c46100a110f615a843c960f05c41598e5915692c0e0b88ea495ff0acc153889495e724c45288a3f01162bca4ccc2b3054e21ba449c893110a0aa44cc489385660a9c44948b5916a081457c4afd944a295452086cb13b12be615982b510f122d615982b511692b862fc85eb0bee2b8257bc4c706692bd607e841895e7288451f86cb13a92bc628f8da895df17e42fb8aed80c601840b5469f80860bea1e3c55705da1a7c1e34ae9843239ca236c3db02871b2c509814308da1af2073c5f11ca2039c2194a4b944a0f5c5254ae594aa28741ee8a4481cf12040734ae1890606aa56ec4270aae2a1a56cc5a11cfa294256ac559150d2b461178266959f161c3694acb82e202ec5554ac38dd218f2555c59f07fa03fc5554abf84323a9c27fc661048906de4c4877c823b03f429980bb036e13fc08e4abd8a0e357255dc5f106f626246f54ab78ab2284a364c179086e13ac27685f11ca210cc073c6c901cd2ad60b882b305b12ace1bf8db4956312bc1b1850e8caf195c2e54aaf889a114427b4aad87ea02ac1514aab823e387c6e246ff8b423a9c37f4aa99d4e1a12553c4af0a1d2a9607e82ad1b492a662a185d495231c5c6b34a879d4e168415886ff8dfe172a542c6c30e1529fe23c84b494f711e42594a5d86aa0d124c6c5f1131929361ab86ca9427036423545878de6161c2968e8e94230664025498d850e15042c94975850e25d24c4c2df05b60f32294c2df0a5211524bac5f1096216522c3c55b01b217ac2f886b90cde161a4b3c5a502060fa24adc35701121b2a2c3c3c51ce60db410b852a86f70dec6da45838b0e177c2c1412582f210da073c5f105ee0bec6da8e0d0036039c1d48125019d25261ed86ca928f1c1438386f30d5616042bf830b1c5124665518533137923f604586cb81b21b2a42bc59f01fe172c3bfce1f023d1de629b89ba8d970bb42ad86ca8e03102c70c46df88461b3a36ec94712aa2464482894d084e17f42ac86ce8db3243410c891e8daf03641e246cf85922f72262c4c50c750fc60a783f08d9738bc1a246c980220bea35ac5a51cf91a8620183f28d3f05241a245399a4214e2059c0b302d51a4e1848d1a81d303a41324669861231d2322c3dd0a5e161a31dc477162118e60b882b70d9518d63178c51060a3102317c309062e348a313c3551ab917ce17583d28bdb0bec04881f48b931f8413687ce8b8f01240d345c19b26015a2dfc6630cd9163e0de847103721914247455585b209042c2438598a634dc1c28ca88a73350462745118cd21c3a27fc6650c6913f62d08e7c89f717f4298858089ab096c0b544d38d561bda262c64d0d3e1b62248c1791ab912366dc8b3a82831bbc37c866b0d1a095c0a082d8891731e404c8c5488db1a3416c422b8bf217dc116822b052e02c40b5446b85da0f1a22dcc29013231920cbc4f506d101f60cb83e680f315642c2400380fa000c03c4051805601446c98d90888314c454f443d8a6209dc66e442f869235ea215cb1705c90e162388384884300bc59f438580560c641c2839980761a4434d86931a9218846a68398833713c40cd4419884a3a1a1ffc5eb0a1508962298224807b11846c14031806200f21f6c02f05d10b8e2308d5084630b2c11840e581ca0b8a1f3c0df16310f961588e9487830af472943b582f2361a1d8c17d0d910e461d58eb2871710ac6a2438588ba0f021bbc05b098607321b9c03706b704c406740a98152033a1a0c56d1cfd0cfe23c847b0bf50cf62ac8254864f119c0e3431b80ca01840fc430d82120fc2183c1751b750c0e227844909650bce18983031879039e2fc85f1085a039c1e982f1808605aa177c83106ae2a02173c83106b62a6a171c19d04c90b5e51f835714410b5616a831306320c2468e42d585aa311c1838c3a85ab0c441818c3e848f38441008467168d087e291822e836f086412341a3899e01bc2058336832302241ac84e1068905a628a821e82bf147c2a441578d6a1bba08cc0ad019d00f61cb82e8800b05940ab8e050009)) (q (ReplayFast.packedGroup 6 0x1f1c3f88aff10062144045821908311bfe25e86ff102e206440587cf0fc21fd4406878e8dff1e7c4b186050fe625cc2988a490dfe1e2e3c589a10fbd1bfe21386050ab21bfc236c5590c0a1ff423687f694931e543fd89a181fa2c1a4b9c6050fa21f2c3ea89730fad1fce30287f31086214c41389738ab211b24b1c9bb0f3a219c3f8880316062142497c1e7023a115c28789a1023a24bc47d885f100209b42ac84ed09be22140f18963114228fc5318427057214c44b989d5957e27ca4b9c1e30bd60a84031887892c717ac26f817304062be4589895912f61a2434284270a623a9c3328245123e085c14e492f88ae047442f88130f321fb425e87d90c0a156455a868503ce243626f8813058a13b441f84270da213a4287842f121a2684430490d8bd6137c753859f0ffe21545b0811107ea019458846df8ab20abc2fe86de91eb101470c485b840618147478a5f0b011b761018955056a1b72402c99f040623d23adc2b5055e27da3a2c6050fe6210c402885b0ab2109c15386ce8e471c8c3a282030eb523ee4d2820311f522163028b1a90930224043895890032754101890c8f67270c572479b85560adc3c6467795de21e208ec85d110a384c42e845702f2221437d89350bf217ac26f860b10f2019c032806300c22bbc6e586a10cee037c4b5811d092621d435a834b07b2258a1a5c1791a2a3574507894106ce0d2c29c46b584da083c3018207125e1ad448a411d82f22bbc06f806300ca372c37d893500e61f6c3d984bd0fde1e6c40a8893109204744004879806a020a3d9c7db126a21e40bc85f90bd6137c033806500c6018457786a11b9619dc06f896b097a1fbc3d988110d6a1fd2442cd1510ba221403f80811a8e25ca523c5310bfa05cc13b8ea904823a3a4b9c1791442376a442c4571a2a21740bc823b092624d42fc860b158200d4041806300c22bbc33b80df12d621d4136888507b6283c4a04885926a115c68a885d02f2124c4bf8531110a182c52489730866291c1d68e0d141d292649a849312fe14c4442854b148f079c68749738a6217f40bc85f1086635741fb840106ce0d2c728896b1d1e1bc43748dc50b3e296c1018972925724ac4b1c9631491203621385fd101925fe533820312fd258e1018962901b14c456a47bd901a212410287bc926f26a413689da91e324dc47882af1229290e1aa850e93af143c4d0c1811616258201cc5f11c4617ac0f381e30072147c4d0495f810201fc6a385f90bee257a4d0cd3b1b560a84358486590ca206201cc5eb0071261615789f490eb275c107887492bf257c6c281c700361c42059c5f101ca388c04b80b300492586274842f0bd6079c0c081830bae17640418deb00c625824c0c5f90bee2c3c70481aa92c3150c28e83f5082d254e51a820312a523de4c0820314d1115e0e28457095e24d44b08493130a09b413b89d711ee21724c2c457095e25842498935038a21746fe8ddb01ea036c0978dc3081a0eb40f3898510e2299c29882b919b926161078203087a25fa4bbc0970165258622b84af0fb624d40e2885d1bfa376c07a80db1b8610341d681e7101210f4432495f80fe38d46c2495b8a9210f247bc0df1bf9213e20185d488af17c422b81c107cd115e22b893f02f235742838961109d115e4bb8179157a115a476c92512be240a2e4c9a1130911e647988f711f2256c47644578b92071423c89350966124c521845692ef17240e2848910ba12942838a4712ee2bf652989a5157709b44ea4a53840609dc13888ec948f13b44bb894f05ae13b44d284df0be22bcc55d80e1147e1d6c5238deb011214cc6758a530b05253e101894e948709dc13689d7963a275a2e4c83102f22af425e81c5161912f625e85c9102d12f625e827704e21f2a25ec4bd13750bbe177881a913b2274365889e92bf24a44ad892c9227276c49b8a4315fa295a451c91312be25144ad896e90e3228c103887094cf299c103893690df156413885548fdf1f8443787ee963b081c4814a87884e2a1a425c5310a66212a55bc5591476290c7398d5f09f52686478899d13422bf44d14a538dee14743558e4f07a901e63028a5300f205c437b87910f2e1e543c586bb156d1e7e3cf82b5056e1e223cfc79f05661f72585c02101052bf60458a4c94bf1564485495d9cf625741018afd14820d5c512495d9cf624444a1895d149a25b2529c6051626090403c4435829e10d2487c7231bd521e63028603102921d6101890e90df08143d847db8fb61eba436c86d10de21e427e88748927124c107820711e11f6e3ed82050f9d25864b0885c92a325441018a3290cb1f241028864944304bc07849c7861234924bec35d0921258649a89c712c22506585894092c317c41ed896102f21f06728834b1ab91ece10287b30f621ebc3df86b50f81213e49a85f1138e20941ed81791aba0d2c728884e92f305c45914825900e25f4412496b92c2213e42787be92c32584103820314a52586496820f12d5213e4078205109d24fe42e84a510be25e44b08a21040624fa4b0c3dd07b625841018a47157629424b0c969157625824bcc82307ba0f6c4238abb1099217e42f897792f2080c530485d90ba2c7452f820312ed2c761078b2c90bb2c7c42e497d840a1eda49acb1d126a2994101897c926b34f449a4b1d963a218a596c2071261) (q (ReplayFast.packedGroup 6 0x13b42f5817681b7060406d417f81be00e42f5818101b60a940f0817f11f6217c400848f0a62115a0bfc0390bd6060406d81e101be05440b08159054608ac2298071064a0a9404d81c50a1e0d5413484ed02fd036e06f80db02b207a414f81d7045a114c6a3417f90be1f640bbc7ed02b20a8c10b80d1067a123c33885310d561f2474f88428137217404d81790df600e40bb817f0d2606040f48411069905fe42e809b02f2345401c821d002605fc0388d5d0866100c1a4417f90ba026c0c1823b092624d406f806504da00e4070896b02b205dc20885bb0bd6137c59986a10d6a224c0f08b17155e0cec0bf8c5d19b63344230832882ff038406e8d15038a0d2c50789c3128105de42e817901361bec2088d15007217e42f585f7057a214204dc23b092621740bc8d1500721f7c0bf879d01361a4c0f4817902ee04c4078409b926a137c07080df12d601943a284250bfa1ad420c8a0d0ce6026c4fa417f926a08ec24987df0a6221740bc803910b205fc16081e90d26038406f896b00ca09342a58c38849b0b242ab84250a6217f40bc84df08660fdc20086b5141a195a0bfc23b0926216449a87df0a62217401c85eb108201940bf854b049a07a40c0848f069916fe633809918550d360bc85f90bee357421980f106e602a400f801b069a025a247c26d01a205641518217067a16fc122424d847600e40f08c38843b3454719417f8476124c49a826d0ab214c42fe885d02f2345401c81ad0be2357421983f70802219c0c0834900e203dc0e280f1016e0eb41d4824d09160f4433086650cc625ac33587050de2036473982570b96173c3cd817f043a11c42ce850108b20f6c734848e80e305640b080711a8d0d2626383490661219e42e8179086608ec68a803903ae06040f08d4701e20eb461c48598fbe22d415c887090a3175c0f481810306075c58b8d470a3e0a7c422c15b015203c2420c17910230a0465e46938bf217dc26481df0d2601a40b54673858e156413682190e1e19cc3408803867a1fc60a382928fdf17ac2eb85f90bee150c28f829f029e056c0548ddc8f3b17ac2fb85f102ea041c15d8e8b026a0a7c0eb80c9018638d46a3879d1d191f7e4bf820f14cd1e76020809307ce2abc116479b84d20a042c0855900c91d6e2f582bd0bae3a2428f8b188e8b10140bb470b855e27b2177c355154e0bba203c407153119de213867689a70bb41ed84d31d1d090612084fa813f027c630809918451b7640c82b90f9d19de2d085fd0ab20864385867b07c9161e2f883d089a7134c71444e98e2e26420cac03f032911b60888aac88af298c101897a88330ad44c2411d8f361e3c15887f48167085c07d829e80cb21d43f740398bee17c408e84ed0072020403f817500ca0a0406f80e50166025c2248e8d144501960f3811d08ae143c1aa84ed007205d403284370d9212042f584e91af623d4208807f09be078c7458677083211b436e87890dbe272c13685310bfa0b242ac87450432168415785868e8b1e744f846df944e295c1ed89128dbb1f8440c88110f9e1b7c3fa446d8eb6205a20cc41908da1b74402446d897a11b237fc94511460f6c4b7446d8fa61d1423687e48cef08a400d897688db14c415a8605058a156423682190b42161e5c085118a220912236c46d0ff510664dd86ff10b212f43f88867100621442cf86011cf901960f38a3108ae00e4391811d09da257c134807f0102351c0ba84190bd6137c0f18e8b00ca28842ec406590be1814418880111f6080c0b9855912b2247c4bd8ea9084e2aa201cc06501be00e40bc86768073079c01c443d830637aa01cca3100ca0a042f8885f1c46161c47d820300722bc421e897a8b0f217c08e84570a1e1c8c2f880650502388c3ec896115e210f4430441981be0a0457780b280cb079c22b841902f2047442f814f02da13a4287842f09da137c2c3880111f60b242ac826d13ae22143ef88a1147e298c21382b90a62275420c814f0bd60a8403288788fbf17ac26f820315f20b644ac897b0d0a109c36885c98b42167c48f8e3b12e1161e22b841902f2047442f816d10262c943f684bd162618142ac890d0d0910660f3892f08ae0474287887908660fdc010806300ca182c5708ec309da2ac4364848109d210bc1aa80730bd6137c1508183045237ac20c85870fbe1bec69c8a1b0b9223b404389cf108a02ec4208888908b31ec0f68c7e9083227444c47df8eb61e243ef888913b627344e289d10bfa14c456e47df8ab21f7c420889f14ae27c451d85fd0a622a1a420c79d043232fc406c3db142d1e7648a80870f391f7e47880870f8e1e744f847c7855a0abc453479d93d625244f74789933a17241ed89a28eb726ec47b89d914aa289452089f70eb60bb410c8cba8b0f17ac26f81730406161c37d85d70d4214b43c4860514a611e44cc88ab16261a243798e8f0f170f6c1ec893c8f1325744a1896d07ae25922c3c20309be1bfc3028a5308f221b45838ab501fa1a244808917123a0f6c2c3447991f223cc1ed84788dff080c0b989bb11ee24444918ea512d9106621983f70bd6137c25e86ff0df61a8420c88070f6a202c3f0880f143623f220cc4190c0a1e2452488ab0aae1e343c584270c0a11b410c86cf197e20841ee88448f1b0acc153878c8f131e243e682a912e510664dd879d1082) (ReplayFast.packedGroup 6 0x1d40d684f902f2021405984df0dbe1e24060853109d600e447680db190a041c2a58981013e0e1206dc531145a0b2c04484270bfa17ac26f855709a63a3c4e488990dee1bbc06c816f0d761aac3688619078a3a7c2cf80fb06da0c941fa8a1e818314c42fe85eb09be24a44e68a3b14320b2c2ac826d01b210941ed8ab70b02085c37b86ef0d761b441e2859f06da11b451e40b389be080c0b98a530c0a11e437f8ea90a620ad4344868b0d0e1bcc35586e910b63574219835507ee172c2e785e30b3616742bf8459016602241a2846f06162d4c39f8e688167255c1ed893a810b01d404e8059013600e425e8084813b026c02c86c909d613b455882f7007217ac20882bd0306175c0f48b1701b606040eb84530a3e1fbc6e881bf02b60302042cab10d9213b404288190f9e202c3f0880f100e156406c83db08d6055c27d408582f2189c55886c902f213b42fc85eb0bee137c04e80b30286321415d81071096036c09a829f02d602dc10b80850492199c33086ab0cd60d1441682ed1ce61f8a0a1c4df09da02743cf87f30a62035c219882d07ee109c30282c507b20f6c40f87910f6e10040b88ab5011620841de868a81af181406980d70fd61e5c2ac88ff1569035e30284d31d1e1e440b686f881a718143d887bf02861eda059c605058a210c41d87e7103a14c4212855701b20f6c74786f70dde1be435d86d10d1a0f142cf8ab506da20f43ca84051d2d02763ea87cb0f5e1f5c3e8808b129101d64a9883480b3026c27680390bd617c405981470502037c7118177030208c438b8d670496217c0c18a2300b2007c1df85d70baa0a941fb88fb1462212426f85f1058a080c0b9860504ee247c3a1895910ee25a455a842701fa1a2c3428e6b0c322c1c35585a30b4a034c06b809d00ea183c1a1424b807202cc0a380df02ee08c404d82810be2388c10b83e70bf217ac2fb885f0e46204c3ec87ff0f322c940c18de10c0a09dc0b8851f05b21754345868507ee18dc33c8aa519e6211c2038854846305d415f8230828f051c40088fb02ee026c276885f03061c8c6f58a3104da156426f85f1040605cc302891f12b21b64153842705b21b3c34489710cde39cc559896884631a4c0f4422b857e35a20a3c1770166026c27684df097a217c391883f10261f0c3f687d90ffe109c302855904320a9c36788550456060c6f58407108e14cc0a0858107b221341bf85868283156430286ef028219ac33c81ed067a051c148422b8ab2204c30280d101c2060c19e884d1bd619ac20386ef108e14cc1ec858082ef02cc04d80390bf217ac2fb82bd0306175c06d875b03021c8c6f585430a3e37440a7884482db1a3455a40b38072137c2f88177016605b4115828107ce388c0e082170e2e2bc46b3885f110a115c47d8531091616fc13b857313e6294416382af0b421094368870f0cc21a0412583e5016e3614450422b82ee05b4059809b09da137c42f888508ae23ec400855904da08ac16b89f3147e0abc126422b900209b422b888509be0ca456c89f2844727c411589d082db026c2f8816d0502388c391817e82db02cc0bb809b09da217c442845711f62004164855904da05b416b8931046213b451f8427110a17ac26f85f10b0e04fc1e982eb1c521aa42f3859f14b2044411142d78a6213b442484df0be2080c0b98ea912b21a2434586f30d5615fc24483d30a1e0bac52e423186aa2a9c16b416d946202cc47d885f100209b42ac82c9013613b44248457110a17ac26f820302e60ad4754896912b20d2c344868b0d0a109406c850f0cde1aac3688619067a0d541a180fb042e0c940b685c8844705b414f40b3813613b426f85f10166088c1408e23042e1c5c6b3885f107e221443088130fb21ffc4268427058a09dc15a85310b42155c28842238446204a115c2af0455088e059885f013613b426f8605107e21843f687d90ffe109c10ec2b5045502ce04d85f101660a0471182230306243a059c813016612f442f8177013613b443087c305de1f64276883f0c0a137c2f88587027e087415d8799156a1a2c35585f31c51087615a85eb0be2060c14f890f020e04441bd879910aa2b2c42340b3902612f442f809b09da17ac30287d9107e1f0c42687ed01b202cc15d8799156a05c4344868b0cde08c473980fb042e05b60f082a2816721343f680d9013613b40bb885f0fb2218429887c3107e12f401c85eb03d202cc0b681710f323724083829f027e02ac1838ac9082902ce15a8ea90d121a2c3328231016609120bfc223087905de06f817f10be23ec10e817702fe0d2442f434b89da137c24484af127e0d2c16b8af28697080c0b9897b148e21bc485434981be038426f88fb065222144f9845715b22002194c20302e6115c40089691d4a247a04fc1c5013d05fe0bb80df013613b426f885f0fb205fc15288130c0a20fc43087ed0ffe0936213822b8b4219ca0bfc0e101be12f442f87d9013613ac27680dd05fe2c3c0a88159007205fc09a80cb01d6152c42581c719c212bc594417f81be05dc42f809b1026137c3ec84ed058a20fc3cc88610fda19dc3ff417781be05dc42f8afd02fd0876136880082ff026c01c817701be2c3c0bf81c7013f141c04f41778bd600e406d82a501be05840a88159013613b425e818103c20a8c115845300e20c9442f87d905de))))) (q (q (q (ReplayFast.packedGroup 6 0xe545e980af071a0dcc5d285c5016a2e14230800f17862cdc5b684db0d4a3b22007c007074a2c841d08be1072a2f4c057838d06e62e9405a8b85001e145426081d6801f08e42af400788c20b34168800716da2ccc5e184c103c62bec0178db300ba1a4434d86971aaa18c4372832b001e2c84052824303c22e92052c4c1025a02945c280b51ad5029632f817b0a2a028c3668609031e05a2007c12d02f62ae416180371d722e1428a86cd08e211d42398be5159a00ec00780a70202029429d853d0bfa16f42e18e370da90296233816302ce05540ae8235030a07141e340079d6a001c0528bd2800f15940038afa8acb02bc05a8b850d46193c5f0828d0752157e1b98ba4800f1184096855f0db61b84359869903da001c17440a5814a2e1428a8461025a029c2b282e91b662bec0f680070d661b6c2af456589861184096817b0d221a5435986cd1afa157c57d805b06ee063401786088abf130c6d0851383ce2e92052c4c308c204b40bd8eb9016a02845908bd3005e016c6d980a50a261a4430486b30d9a06341bb455d889a111c25c4547885a391a018c0310a2e190227fc5e3052510f615784fe8833106421e89188a83127425484548a5f112c22284b486830d0411180e88a430b4427785fa89b7130c26d451b9cc63642288cd25072a347a27fc26d0432168429884ff0cd619e440144fd87f21bd227dc6c30d6d13ae2a3854108a90bde23e82f689bf39bc2e5429f8b9638e45894111822216dc14f42e785ce29b226ac6db1b11134e203851d0a32058c1e844c782f23aaa253ce5705b110d60888e268807100c21a824c893716bc2d98454892711ec2b28454891f00d40c243eb87520faa245c6af0d7d121e2b08db4890300cc446446f859e158c2fd42578aa617c412b818703f501be0378ade8093012423744798942125422a446f890e0bea236c56907a511ae22584450971117e60c8305182d115e26a8d60887b14bc3bc44158156105419a442f8a4a14842fd43d58aca17ec29283d488332a344d985311515105604681f888232b9c23e869f00923582203c51b0a3217ea1f2c4690a9d0f1e5cc8b9702d50f162af855d08a90f0e2778ea2877f33b41ca8cf681e7037c0bc85631bea0a1407988870b250e061b08d8e80af126c25385a680ab0e041fa400180ae000402a4207840e22fc3d4820311990ef649587bc873f09b40324349932a0d221c2c9c718a50dfe4a0882486f7124c3ed4207840e083c10287a0840f22e410387a286af2c9c0fd84f509010d3646787ab041e23aa1a5c55307cd0d2651382a713fd0cc6226869e86531a24342866f0cf21fc412a430b8bd61422177c5eb052e142216bc4970946169a163ca911ae90a6625084950b4d099e06f8266852f126425285a684e721a446882b1118909362d586a0849705e437d424989ce38a211ec5ab0e0108c62b2837a81d315b40744223890e171a10ec4c7085d075e22f823c817f09ac05f417f88460ef20bbc09d141d03960728a7c828f051c0bf8177146905fe137827b13c905de13989ca81b7036c46a40e581ca29d20b6c4c70661055e649839f071e32520a3c8e3119609c4461414380562cfa0a0c6130dd5041e1ca8b3e81cb0f6453c40db91d20f6c47340d7871e0e7462640d39b2200ac2e040c180762c22059c5570aa9027e2ac8252813b0b6c190409b85b60c7a045c77f0b990216057852a80f301e415582b7112901e645b82a9142901660bc85f10f8100e602c81791022026c01c805915621b2427681ad09be060c03a8079010a1e24045809784da272a045c4ed02f2137c04586df08221bec50d88ed0596021c5148a2d139629344f58899043205bc57a408b8bfa14c404584270446025c1ed89eb09fa272204bc557084e17f474786f70dde1aec75389eb14262712045c9ef139a13f451d408582f213b427c84df040605cc52980b308f2104437d899916261a2435c866f0de602144a582030f16155c101885b0a6624f45098908810b255c4838ae9123501e627684bd00f21fd43e7880b0fc2203c40382190ab203641ed8e731c1611aa03cc17909da137c04284110df61f4c3c68097105a027c03c808b0912290a045c0d701a614cc045881f0d961fa204bc6050ff61eec41d87e7103a20e410c855707b614cc0a08580810b181427684df010a109c04b809d10a61ff410e87ea813b05e431384df09da1814042817902863214425809d013f0f6c1ec881e813b155c2138605058a160437b86ef0d761aac36883c7104e16843fb409789be13b43028085084e0b143ee87cb0f9a1c7c3eb87d10b4215646f583db159d02163ea88430ff620ec27e87e6807301640bc809b09da00e42fc85f70be2021414080df1c4603940bf8021012e05ac14c829703d1021604e809b00b22ac4364817909da13e40d684df00ea021405986df0f12030404f8357142d027e042809b09da01643648ab1013a01d40d684f902f202cc26f86df0f12030404484270a6217f427582f7013e09b44e4890313a20bb4165855707b60d1435386a90d72179c1e1859f06da274c74b84010a96349204fc085013613b402c86c91562027403a81ad09f205e405984df0dbe1e2406085310bfa027c50d8433190a0fdc200880d13a224b450e889f149e15644a382b90b3e172a04fc09b09da01643648ab1013a) (ReplayFast.packedGroup 6 0x224176817f0c7e186434587070d7a1ab431983c9068a029c28b85e10eb20adc31c81b5023e1c4c090802d017d0b0e3ae83d70ec90a3e2a7815684fb1e143a682b50eb10426255832081a309f40848e130e560f5c0bc8727086e1c64068872e82131dc413e87290eb21d94147810901361d2c15a8d08851f14dc3a5427d881e1ca212bc5491bc506de3a8826b036d08ce16d82df18d20ee4635414d8846053431e86d50d860eea102c2db05ba0b7c67c83b919fd047e0b880ff023d06de1fb81b50e0a1c24337868d1ce618e43bd840f0e5906d62cf86010b95017e1d6805e832b0ec435984d482f700bc1748b3f0d3618b40688ada820f0cac16140fb8e420e9c3b38179024a25f41a6876d0ec21d446db808905920364561409b88a61124642854e80bf008c00b835a809f008400b8082807f189430e804e803b007404d875c803b114c22482db05ba0b7c29c801d061200ac68c8d1f007e13e43178b3f071a14441cb8c8b1c2212b42a6403f803a0c2416d809b0a72112422784b7038a337c01f8cfb0382329c31782db0056079c0f08c73196202640da403f85a61d6200ec0fb05b614e404d82dd187a310c00e82e1005e302c1f681ad038a07046128c13032a192c32486750ca635f401f8303040a079c0db845f046630c201fc2db09f2362c317401d85ba310c16f8c4b05b614e404d8449089e00740d684b709f218bc0838b3f1c220e5c607401d85b630f429c82df007e070400e8df713220f8c39b82ed0e6900fe16e8c4305b630f407d8c13032a19246be803f09f218bc2308d8a807f0b6c61e8c13032a1924329864b0cea193401f817b05ba310c16f8c4b0a72026c224844f096e0c0c0e28c25036e081422f80a704661854618805f03c23052102c2dd1886114c011822f051636bc60a81d11a2906de22980230e9206dc2b182610e7a08bc0e88e66820f0b7416f8c4b1886041c62941b78e6615c4256827d040a1d3a07dc453049e008c11682db0a72112400b8185003a071416d80fb0612330c66f8251194d03ee16d845f184a0944609401d803a113c0e081a88137118c04d872101a3083c3ac409b85b60c8423984af0962122404d87250f020d743b980890f0e11dc3a3875902e6034413888410ea903463ac8605058a0d743b98427036e16142aa86ef054a19ac068877d10821d5406c8e730c32085c14780fb0dfa1d5a068c2db05be26444c483cf0eaa03440b08256836f154c2ab81b688ef07ac68a44758bd2164a239c09b08e60d8c39c44738e761d64107871a832b11dc0ca4469992e0e5c69843e98bd2175a1ddc3bb07d10d3e16d82dd09da0d841a74463835a0fb6224801703090426202810887cb12c404e43e389ea0b6c16e809506a50f1e1e3820903fa1c721e3c71b04061cc21d3c56113110e5669783951a690e9616d82df13350e8e16f83dd07ae1e0c243877a8213042473b4391812a35621c4c52507050d361428df286570adc05142c38146225c314428d906208245184239847223820e6c1cd124e07fc404427f885e0e22121c8c9040622ea11fc7a71196080c45e423989f2075c10787a6846f082c104883283af20240eb88ca846b0d3411a820d0416205a11ac86304122992109c2b913f1079628189a68373254441941b5891a01ea0c5c451031503e607c81b90369075e1068a32839b08240fe87b8837307fc0fe8814836b1f141048932831f328c0f68cae831b13bc01c4077805e016c03b86230c5a1acc34d81cd08720b920c5c1d50e050626157821918de19f4739400181320002029c03b036a014a0b4c6510cb2084a0aec4a10789050630a865500f504de22684470965045e0d48dcd008207e205ac4e91ae9029605287ad041e2342052c20b041a2062051c87d112e1f1c447400f8562264a003cbe9059a0b3c0038bed001e09fc5c2400f800e2fb4096816302ce05540ae800f16da028c05286510c8e11a401a81e7174a02d41198185078e07145f28acd03da06e205ac1e7174a0a3409682cd047d0296051800f16da144c261812d051a118a051cafb005e003c5b68461014a044c0f4812d059a0b042dd84db01461b6a052c12d0c36188c051c6b300f707b41bb400f800e2fb4230812d02c60b340b3815502ba0b3c2fa82d116662f0c260800f174a02d4052811303c62bec09a805d00f6188c3168e111aaa1a6c19582e907c2028c1c883c707a22f4c128823306de262a05ac02f03c62bea052c00f174a001c5f68461025a058c0b3815502ba3ad40f18afb1c22028c1e38251046608da051c1ad025a07145668be5006300ec04c831900a1003e16882cd16662f0c0038bed08c204b40bd82cf03ca2bec017805d001e2c840518031016a174c5f08117074621cc44583ed0312374a018c00717da0b441668b33178604b40bd81e5001e2c842608461014a00c45e9851d02aa057409b83a70203174c1f240a585a20b34599800f1642028c0f28afb000e2fb409680a50ba602d40898141031e0634080414185a20b345998bc300ba00bc096817b0c12188c03d4101859e0b4448240b5859a0b02052cb2115f604b40aa815d059e0b4409b8be1022e21cc0c5888a801f2f0c0038bed0bde057443d83f317c20e445e983e307260502003c007072a2f4c1d28b21015e0e845f0838d001e370c57d400f800e0e9459083a117c2)) (q (ReplayFast.packedGroup 6 0x29cc21e89dc842718141b9409b8136264a099c133042511ee22884cd08f60dd224dc2990b1a175a035c06b03bd003e15c800e84e7041c1394453852e0dd2199c45306e901b60368332834f01140d34493878a3b0213dc27504f626ea246c5eb0bb1122e5a78d8888e717a4239446d88c21d8c26b4005825a00121fdca9515120fec45643d587aa11b40db447b88f615ba207c471062a103a077c0ef03e9120e217826288f310bc7114435854616c421a43b3878a0f1c1d944778be2164a22ac47d08d90e66166837507321152239c4d105b50ee62d882a2816302c41dc42ff808e0bfa237c3c7070d0b1e1638dfa88d30f146d44463808e0bf20d7c1bb035e304a22fc42f06e9010602081a888af13bc16882c306e911562d881b688a7151c2b481b6889f2aec530444986c6143221bc16102a603da21ac5b5036d034e04c80d2885f15ac2b381b6885b19a460641bd837a103a136c9c904da2892215cc1d0612333a214cc1d062e335a20bc4170852345c2bc8d0a885315dc2bd8d0e882f337466c857519ad013e0278416883f056c0a98138881f117421541ab800a06aa07fc0ff0b3e137a203c1d71b090fbe2f8850a87cb24d44b583db06fd0dbe1f289ba85bf0b7c1b741fd8f6e201c0fe87a487730ee4116409d859a02741ba43ed8e2e38545bd43e5935e0f6c4df43e398620c2467d41dd859e037c0b5410f83ba043c71e40d98472020a05ec42705920f6c06c80bd1c490116022804102d50f7e054812302d50f661d68dc283df12c4573400b801607ba023c00b008d06d600581b484ff002c13f43d580160f5210fc00b043d0f260058aec878f002c21743c58016101a1ddc00b08dd02a600580a8867f002c19f43b98016148a1dbc00b0d0507ce00581f2874f002c2d4420b8016082a1d2c00b1b35081e00582068747002c6b24399801633c21cbc00b1ab50dd600585fa82d7002c0b5437382e20aa42538df086df0b0c2c942fb8016011c17d431f863e11f425a435b888e12d21a7c44d0a9905f60d9831907321bb2005cdd50016352a0a0c05b02fa00ec0a0434d88ce0704100434588fa0bfa19bc47f096d002e177800a865705cc41843078be23a8a177c46705dd057e232858d02bd04fe09f84348607075c07842f188ca153a023c04705e10bd619b84cb0bb10016241847f00090bce049802483df0a8c0b581ef1c1d0bbe0e2820082d305a41bb40e988fe11f40258024816b02d402480e885db100421981511d0904f615f813c85d3355c31d424184ee09047544017802e39e20aec01702b9062e00b818a85c3005c2a042df802e13aa16ec01709350b6e00b849285af005c1774297802e0a5a02bc01700ad0a6600b82988587005c1e242a5802e38aa14fc01705ad0a3e00b847884fb005c72e4071802e01c20cec0170339095e00b8e6c8337005c0cd4239802e38d2062c017018908de00b84f08467005c6ff4225802e1c0a105c0170e21081e00b8d9e840b005c2d340e3802e038a0ebc0171a8d009600b8024836f005c22a41098d121a143378679021106d600b8d65099a13aa08fc2b7023d05fe21684d282f70244508405982f20162086c4290a410156086805481cf005c6fc405980b2039a0b2c27712f1055e2b38224829b17f43224133854e1f1a093c09305e904862568b408043156c010411f87fa06d2084c4ff04a9040627a8af681f7019c30840f99926055c23440d185e60c5c1878305187502fe15a88b0813b005c2d885b508f1026e15889a8811703e4103404f87ea0fbc2d5841e805b075c11b82388043008427d84fc8047155c54286f480430dbc36b401d831a142200bc01d0ed6376c1d280fb002e282c51c802d08a6008c3af83a30eee1d343ac804f026602fc2098753045a09f4135808a802f03ec016809d074a026c3c081010f060f643bb8021002e0344041410187ca047c39c409d805a008400b8083020204bc093812b0eb20c1c04e8eb501ea05940b084af08ae0f1a080c0fb0eee03ec1d2809b05b60f64084878281f700b4229844905be013c097840f1c260a3c3b2404f809e00b204dc09b0ef503462298449025e104c12b40bf825e04ac1a6409b805a0b7c05f804f025e103c04d81570ee902fe0168021002e384c04140a7873a0e3c677408b8892005c0c2828705b60b7c65a8ccf19aa017c1ef83b9014e145c245837480bf0c1418b8c2c805b02fc3b581210802103420783f70892005c01682a5030a07843ac87710ed21ca43a581710b3e053407a80b700be2aac3b785970b2612b40e085f103ee3452016c3b7081a034408082330eb205c4206877108021da42cf80ff040a05e421283b707ee112400b81850e9605340bf808b0a5a0eb407d834d005a06da045c3f7081a1dc420087690b3e05c430080ff071a0b7c1d980b710ae022c29a817a82ff1d2c3b884530892256c3b7414d8c0209a4143876f0a620a7a080c3b701a21dc415c874a817f1dac3b28121076e0404068812107b21dbc08980230892005c0c280cf017d0406229802305be0dcc080815682430e943b3411f84161d6205fc28701e9021e1768248805b085c3ae83db07ee0b0c20784010e521dbc3b487711bea12443a883550e420364164859f01fe05bc016876107c60d3c3a0876d09c6021c2ff814c805b05bc2ad80d90592167c07f83d7084a) (ReplayFast.packedGroup 6 0x149c745404d8b560e22025c04b07420e6c1c9404b872a0e741c78d32804307f426b400f8886112c22686b108f1001616381af058e003c0ba84310692141c27c80f5000a3adc6d58437198e03dc6c380c30192032c2528499040e358405881d708de124c03f804b06c2384c2198131080a07a40888275009a09b431a806d07c60b4c010406d84da286c16980c0809b029c17d8a6a8097003c07a80c902ea03dc0eb807f08623adc0658d87198e0d246d58207009a03840c7400f801e037c6fe84310a0e003c16780f504be02b410f8005094a1c3421781d90bd213440c080cf069210dc1b2832d068e0674062400f81ea10c4002818109321294025806d076a0d241b082f70a0e05e475b8dab086e03dc05480b1071a092c21a82c103d207fc1368097001e0f8a04bc0cd012e10844f240cd93760f6c4da406d8862012c1b08507015600140f081e3076a0d2417b817901ea060424c84a509f23adc6d58437086609d4054824b07520eb4036826d0c6a003c1f180c181ae13041828cf880db10c40bc843307ee3adc07a8005030210dc0548507094a12640f08dab04ea078c05b834900da084a025c04b009b06344dd89a504e2263a025c04b08620134066816903d101361a4804d0181038627880e4818329b45d68a9c809b012c07a8431000a01340f3816901c2126425283490a0e3adc6d5834108a2154421a82c1052e0e9c26881431bca05fc25f84f9071a030422d82790485050e1f582e91335030617484f11045013607a8431000a060424c84a503d203841a4850709f23adc6d583b7068209d40ed8db5015e34e41c6815904c610a2025c431018212f41a4826d009600140f081e301ea060424c84a50a0e13e475b8dab086e11ec13a8d61036e2ccc0ef83c50032007c22782fd019e0e34026800f02850136131804d060a30b2060c04b086200140f081e3093212940d685071d6e11ec0db83c5089e098c0ca80c08097137c02541439a0230c40a18d0c81af0c5c06b8c0704f230da0cacc1d01323172025c0e1086200140f081e301ea060424c84a5035a141c27c8eb7086e0d0426784cd00960dd41e583b708d2029c060845b032a0d7c015830c81830dbc06043b7889e118c0bf40c19942307466d84290181076e2f481da84eb0edc13a83be809b02640268309085a2cfc638444f840a175a010c4e3145a28dc4f689cb004228ba218c07900090636227826b04ee27a203cc18d0a15003e16980a300f2003c49b4213942e29c4454821313f51066040807f080d09b61368418885728d404b899e883310644dd442184d628d220cc98704e226721dfc3b709090df641b882b0ff21f944168021105d05fe0bf8ec085f7152c20c8cf7062e30aa036c50706c60d842188401081a02fc21481e102d20b0427882cd07320bdc17d806d08e507fe27c860b017e2b9c21581fe8677206c50b8203127106f618c81bc85d30d1c1b241af895a00120cac45b01320d7a0c7c4f9184a318c04c83651036129c1a3830919bd03361a484f9184a328c67a81af03c632bc0c7819519ca0d9419d834719be0c2417480cc86df1e7c36e878e86bf30142108c20869312bc0024243980a3164015824282d313e46128cf5035e318c04c81e102d10c366328b3f18bd0b1e0e38004854b17a41524279805e2caa121c4c3165507f66bf82e481b70df41864005800a09e416383491c0e088c29c81fc800b09e41858e9b0692061c0968dab000a090c13c8e9b0b2a0b1c70380da800b05e40868004848709e41638e07048607f2163c34904f20c8c190835f0446341c27784371c420b1a1a4c4371ac20732121c315062e309a041c3c9010507f60fe8242814f029c1df434188aa06dc16d84d484f3368c07a41db83b6020a13ac1d9036d06be0d784d28487090c3d241db80ce076c26841a7806a366206dc14706820dbc06d827904ea29820acc34903fd012e07083d51ca2266c0258473015e076c012407980f20562002c005034d118e1d683ab1c9a36d2103c47d08c506d60da8206867f0cfc0db431194960c4c1888c4e890b38fc0db411788fe045a178c4c9099a0e8a022c0451c35081e2c48207078a0bc21e6cd671a0e0f341e7848509b913c618b8305183d13ae3858a3689d30a9c15a8a0882b305644fb82b114d10d264ca83491361138e5158a8d056a26ca05fc0bf133e220415b89bc817f02fc51b82b9113502fe15980be82b301e4452415182b205421d8caf70761117e167845e87631a3c1ba435983aa0ec219cc83115020d6454d41119666044419c435b889a0d6a1c9c3931a61067e0cf8256876306840db41cf8762185c0e7415182a204d2236c0df15a102c60b180b0831711140c54185806e0612087c08d021d05ee1ac8dee81bb03740bd40558b5e0152002c187000908fe015851a832b11840ca41cd839a08fa0ffccad19b6130c23641fd83fa07fc104892484c7138c27482b5056e220a071c0e304c509ee27584f104ee09ec47144f1919609e451a44eb918209ec4cf41858d62111c0c244e9934a0ae445044e39166298c15989c084db09b413589de812f09dc04b44df953a26dc13b8a3082d3063c0b48cae894f129c3068cf489ab0f1c1e844d3994606c461244cb946a14c451b44a798c633d46728461005e135c7248ada87ab038472885f507a90dce4d58a7113f6))) (q (q (ReplayFast.packedGroup 6 0x18b435986e300f60ddc5718c9f03d6031c66540298076316c01e8ccb034e078c65581c1193e07b42338cc1005232e41698035124e00a404280ee807b00ec62d80291972122466082d303c600d401e8e9b0616175c2c8829d013601fc071842a807b3334280802919720b4c519403b9836009c66080291972333404c81bb00f2332c01d8c9f03820bf201dcccd004e01e46658467198200a465c81bb0132061c01d800516120c041848081198a11f4259803d007e000c08980be818f07040b4408186020c2425b847d198900a660d8029062e3322014cccd00520bbc6658c1b00b700ac03c4029983633340148cc103ce316c0f08cab00b602641794029810200d406380291995031e0e28d988053333460d8c83005201e2040cc831836333462d811508c2364434d862d0132000a03cc3190a0211640de843b004101be1728d9104f101ae02e82e31c923902034c321068e0c8a008c2bf00d6176c008812b025e01fc09d4011857e01e40358011007b1274254844e80230afc008807902a207146c24011857e01ac2ed807903d2068c0088e13022601bc034803d012608e201ec16107d216ec1b4846703820714132833901020c0401e4081826e12cc2a8847d196e0392037c079057e01ac2ed801100de371c09b84670966066c23e80d106fd01be03c82bf00d6176c0f481a307d20b6c0088e130b76044c180806f038207141f3803c80df084c1a8406b81020afc0378d43091a01e40f480c7096207040fd80c91cb601aa064c081019101be15f808103d2102c0378079018e104c04082bf0022384c2dd81130382071425884650a9a146424f8e5b04c20c0401e8e8310b900f61b4833901ae03a406d803d005600bc60440e998ee33a462480990979036e21c84c1060631da06bcce319fa0b4c215408180f201fc0408175038a09f2063c46500f20afc06b849d0b1a08142ec831501ae0afc03c80c70b1a07a475b82f081af004406b80c905d1035e00880d708260ba206bc01100fe020423284b3057e05d406b8dd901d204e206bc0cb05d1031e29f82e080f303c403f808100220afc709810508ca01e40978129091a036c29784bb096a11f406380f707560e2c1068d4f01ad03de078807902520044040810500fe036c17a40c7818e0bd206dc54503ae03da03cc0f10102041403f80790b1a101a03cc2bf002203c404081050222119403f8e130a5e12ec53f84b51bce01e423e8dd9041a0da40748127027200940a983531a9e16ac06d82f4822305fc7214105857e03c404085db025e01fc13140f1857e368c11240e581a226aa03cc5d1078a0cfa008c105057e01e414f85d90826175c2518497095e12ac07281b70a3e36640d3801102a203c408886431c360bfc34e40f1890606a400240e5857e01e414f85d70bb2104c2558e5a80f3384c072836501e212b403c40f1820a04f40d380f0827b04f470980e506ca1a740b4413d857e001424d855d1d82039415f8e1306ca0ffc2eb40e5820a0afc23382fb027a123c072413d857e0414276813d0826358c11b8467045612e4235847d06a6068c6a781e8846f0a6424d85d705fe190c002413d89da08ac15f85db0bb204f42328205046e11f420f8352820b0bec6d140e982b60414074431f9bda001218ac12f083101ae0ba806a862310942118a8e86070174181427f87a60f3c2f483f304fd012e1c6838700950c3e7418410861b12bc2244305875e0fb45bd832f0a510986130851f036d015e02b85d6860700bc1b88e4085ff141c1d1849285fb0b4c3d142ed88020de417684330bd20fc217dc1c50382001217cc8730f26080c44d417d9a0632940be8c2e85ef08e470e42f586b63b0216dc5eb0bad03de07b858d05b635b2179c461047d0ba609b8ec0802b005423642db88860d3a163c8e307b6236a14bc4e909d509e60178c0284eb373c02081f684e728c44a7883084db20143e9417d88ba05f2133c2031299098e0ba830284b7096c619425f8186082a12dc09918d905f6015817c81b7102406d400b859a002a12bc5f108e503fe1fe80fe848700cc1ef417d88e205f20a0c027028108de03382f4837b00ac0de42279d6a36c41908e0d05fd08960a88e028447039c11b81f88417061c096820a843f26f44cf82ab132d032620980c884270c741a9420d863e0c8a103c37b073e24d2054c1c1064500de01b80a883ff20dc51b820f154107f6107889a81af035c1b440b1815a02c20f9c19904ad0446088828883bf08940fa815b077102ae74180aa83b7074c0ac40ab815604020d7c7df10c9041e6e08106833b0d5c048809505f10656112822702b1041e0838049088617b20c7c1550865063616d8e5082ff04bc75a41699c3600446cc404584b607cc022415981ce07d20a1c107044504ee0408302826b0dec42c836e80d704ec6e4806a815702ac6b841339b8201bc1c84131937204763e9820f133d044621780b0814b291413980a5041a0472083cdc10092089419881f481e3104c09e40e582b6054c09a408583ee08940fa85f10bd6039c056808481c3039c0fc40a386220c541878317188d026e04d80a3020e04ca04dc1070136028a06bc353011f023c17940cd933e226c15689ec8193032c09e407180e203c2060ca1714de083c40d40b184ce0a22053c007062e0c5456940978aea2ea2036ce810aa2) (ReplayFast.packedGroup 6 0x20ba035c553124e28a421384e704923a7c0438ea705d60c9451689ed07aa076412b4067800e073400e84af06761224136805f00b614cc03080210072014c00884930aa60be40b280bb1462000c263871515ce0e12032ce9b00a5018602f81cd07ba0cec558827280bf008403a401d804200740e6405b90fe20aa029c00708a61422010c0630042073201fc05f07c500c60e88194805f074414d815b007d00960e8810f0542042c0c0802503320562013c4ef032d001e013802f025a06cc22e8007160a00c456b4007825a00bc5ab81b30a02103c003402f805e016c0298b73004e2c0416882cd16662f245d48bf700c216ec0358113007901860178053059a011c5d4405385a204b40c3816700a60bec031405b9d6a00bc040805a805f3ad401780811d7204b416782d108ce0bbc10081e105f601941bd806d00c2019c128826b16b62b140f680990f69019e0968b7f16ba019c563406d825a260c575406784360502017c067005e04b416681e117ee2dcc230807b0caa1acc31586db0c363aec26d4067804e2c02030c12d11de2e3a013c0811d690006000861f004d016e0e481e880af08243fc4053839a35840164027804e35ca028c4ef061901160e18044809711940da4047852e087a020c5ab109d00ce17d801c80570d5428540298802376a010c3070241003616485fd0ab2179a004c0090c0e18045504009946617fc51b400594662a7c13889e28007304464e800908ce00840d68003091e315a001c005182200840dd8c87035a06c463e816903d6119c6f3847f066e00a40068c9d08c22cbc04c82e5047e01dc34d805d190218b464781e11bbe07c40018c8900ae0ecc1d2811302360b7420e8c98804330440148c9d08c200840698c56804332742338029001a1184172869b0c42123c6088029001a07040e280208053325c18b8c10804331f40298c86801b00ac608400598223274002800980b6326a002cc9d000a315c608809908c200340208051001208fa006c2fb09f232740028c571822009c04c8033190206c40dd8c7d190e11fc0f08c890082001462b8c9d08c2304404c802709f201bc010823f0d221a6c34a843f001a197c316865d1afa000c26c82b905620adc1108215005207ac12c81a4806711842454005993a001464784c1182213e4015846100820082002c0050a1e0874284400580ce327460884f9165e119c17d81e300663244023847d063a0d1c0a184b90762162c0024047993a304427c81e31902130c230802b191a0c240104041862e325a00dc01b106d00ce23080330056008426181e3190100ce1898c10803725541018a36801f006c007806100823b0c02385bb0036003c030804103c6399c0c181e70066033c070822302b2263411881c103320314087809b02ee1ecc1b940478036003c03080410306078c0f38033008e007c18d80cf0446150c0ff40478036003c03080410c21010e6e08d871bf60d140e340418102048c094807f0472011c06e401b810200cc036820101d603b422180830486006c12f8ec30465006e036801b050a020407680eb0106090c00781e3006601840fb80e70be202c200dc1e700da03ac019808101da0f240f1800f1c220bbc1008443088a111c04185510486010406c80810486056c14d83c90036024c02180911b8613dc19085db08660cd41b582e704fe0b5402589fd14ee26b4157817c8107020403680ed006603ac065808280db003c0f181e7006601b40568185091e111c1168085054217ac0cf8060810b01b401980ad03ce078c0c2848f088e08b404280df0102053c0414085806601fc745825f054901b60198d991c22165c0f38e11001e078c6d584370536018411a81f503f2105c12f82db0149003e036800f010a3a6c711830b03c6001412f80810c1610dc6e781aa810b0bec0198d9880db0bbc2878081006603ac07683c91aee18440918239018605ac023808f064210cc1b2400f83c6079c0408033015a003c177830b01d603b403683c9030a0094745860a801f00146d5843703ce02b40f18033069a082c185811901f60a84443822f04521c5c00781850bae111c11881dd07ea055c0bc841b060901b601980eb010203b40f181e7050201b4041406180c2376c42e406384762b040dc4061825e021409780c703ce078c045818310ba12040978081081a35dc0d7813500c2018c0bc81dd072e025c23b8593058611d4268409786f624d4103853119b9020603982d10bea17e416685ef02c6020405380a103c6079c06680bf0902035c2eb84d10752022c295800701920f440c181b707ca24d404d849f012d035e2f782cd05a2175c0d783bd01360dec29b8bb0817f063c05f40cd82aa02fc097843281933afc75881c5048d02fe05380be818f3b0c6e140bf85a2217204bc0971761029e2fc850905de04b40c38004810317e4708808105f61422042cec307b102067088081038a3ada040c0a703c60b3c669812d059a0b3c168806506f602040f68b7716b62dcc280821913ea080c5a54081859e0b44032812d010208645628b8f17161164280858e81030b3416889210a0a245203cc3831bae383201fce550dcd008e2d28423004500f6066803d11220a9c440403d85520acc4cb403b85a20c3c0ce83c7079900d618f84ba805300a40f381e1199a316c65584c31836009c04c8b3b0c46)) (q (ReplayFast.packedGroup 6 0x94c0c38d3f03ee07d4055815b006a083c00a4035952e2a0c1268339068500ce10c80fd055a00ac739800b001a00cc0a580d5006a19fc355803700722ad458a8b130bbe2a7454f8a9304a6014402c8065030e0c3c252818b07a900e600581ad001a07ac51a8a2d1d42061c741818b145200e43398603146628c4277806500a21294208818c8073138427282110cb6064a01bc007043239cc005800d0bba178c2cc85a505b2094c5178a2d030e062c01b84ef00ca12941994037801a061c7418a29001606b40f58a3302f6064419284c506020d9c2018a30806b086415680fd001a0a446378293039217742f182d904a628bc0c381f703ea02ac0ad824d146100ae10c800d03d619c4336866b0d5619ec342829118de0a4c0e481cf0bba17946e082d9145220240bd808914660d0c277802a80670cf412a8a350bbe2ad2016c001050e002a00ec00b003a2a8c14380008043002c1418000803b28dc0b882ad01fa181413b82d90d121a143378679003a279c00fc00b0502000200ec00d04323a841488187039234fc0ff40199396083c4f1401582f628a2007c8af03fa1e4a000c00b001a00041e1800b00660002002c01f03b5000600a80f50016003421b8019000203041b380050316071c19381fb030213cc53d827d01a20b7c0ba871503dd001602480d08003006421b801501ea002c006800103f6066411c80c5000e070401b81791d3900061808019002a03d400581ad001a17c4080897500fa00140c0800f03ae37f419c836918c2308c671805d0001006600a800b001a004c00c801f03a603840ac801d004e0d9c0bc80430041008e22089b8800b0014215820f097900860e08320803b003400981d3003e056400580a9001a074c060810701a1005607a800d1b82074c0058e83033208e40e8803d018a00746d5802106ba00346e081d30c223a0c04a84f50016060c0c081e10382066c00a8069015e015402783fb04b634446898501106500860068e830152002a00ec0f5001a37040e9800b1d06066411c81d1007a030400e836b0182002c0e080a2803b3a0c0cc8dc103a608e40e88179076a0674362803f1c5a0b0200bc2b3054e22bc1e08a04802b07cc00b400b805a002c46f828d0017003400583630d39002e263800d09de1424233800d003a15c400584ef0a120a2401a400b801a13bc284801d0ae2002c145855d08d6119c6cc8ded085e0052005c021001a13bc01c81d11c4207dc0ad815302c2002c011803980ae27b2011c00d09de074401c81f6804300342778021118e07440fb80230073045c7034023801a13bc710816102a6056c0e881f70017068400585e90732119c284400b8342043412e800a8043234c00688cb09de00742b8802111ba008c00d846b007623941558038807701042d5846508bd00e600d84890f4e232c0b988d3003a15c4472803916261a24379814d11b20bb416380b311b500e62b8827a80471e9c006801d1186381c14588cb02e6122401488d907ba21bc155803d00222392010c28b0f4e235c044800d119605cc46984ef003a15c41f081030042051c46180bd11b605e421983f70a121574208899b06da01e44b38c850d8e00f43468b12804300347038007001a0f8414588d309de00742b8846b0aba104423384b9085e117c6d3824b0926001c1f0828b0ae20dd472885b9058e236c1258e130aae013446c803d10d61b0405b80f8803b003400e8021005a13bc255803b000e00e401188cb0c021e9c0b9801d004200b424a84a1001a13bc13a81c9009607540e8815d08ae231c16e82ab11ba0a5433c868505b209a42c9402380720074010802d092a12ac250800d09de008c023881b1012016c13a87e5039207540e8826f051e115c3fc852505ba0aac41782950cf21a1431c828d0f263214243882b105a0f5c1be405b801a00b4277801d004212ac01d4047803a008401684ab008e0034277803b8ac6027401d869d01e60d9201dc4a1092a13bc1dd82dd09563704741813300760d62023c0070412003401684ef003a008424a827503a227b425081d508ae0b74517828f0a4a05744e5804b0072121c2c98a2d04d206244cf4039804628dc41b820911c9008e010801d001a00b427784a1092a0a6422b83bb03aa09d2010c8e3106a082451a401d805a006e703800d80c60734010803900c2019400d826d003a011c02f8531001a09dc302801d156a1a1c374811f004600a4139404785f23214139400d924e0b2c00e805f039a008401c804700b60bac03082730052092c1c0850b145e006c514804906aa108c2fe859f09ce0924354800d0bce0d2c4e5405b80b63a6c030c2fb0399016e023833b124e007402f81cd004200e4029801b0bfa09cc00382cb00523944263850b06ea0c445168a2906aa16642ab84e71c62021a023c12504e5008e133882e803b001c02d806104da017c0e680210072007424484af09321294033801b0bfa01ac13984c706ea0e642cc82dd008e01bc4938a2913da28bc16584e7087a0fe4011806c80df14cc13b85830de21be4374868d1b8a2c4c1fc8173105d01b64e58a2d050202d2035c273003a122402d806100be09b42998067003617f42a9857d0dee1aac37986ef039a0fbc1aa85e9095e0cec25280210072131c03582c502ca090417c814502e61ee441484e71d3e1b4c192859f11ea) (q (ReplayFast.packedGroup 5 0x7fc011801500121a24332801f04d21f94007c00f048900460068003005a04c400a80090d1219bc00f80111c260afc1e08017106a20cc3f287f903ca3a840138369030e39d200bc003000200341e082bf005a04c400a80090d0a19e4344866f003e09a400c820f001e2a7c502809f18de061c54b8e830316102c11e848d082900560068003054e0ad40ff83c1002d0026001800104d20024709832b002900260058001003e0034016826900120b640b9883503fe20cc08e87e5087a001c3fc4017802e083c3fc4015962a2a6a007c003001a085c10c801d057600ba001c01b001e000c2dd80150261000e00d8001001600340ff801f0262009400c8003050e28d421e800713d9000e000800b050e006c007800104d207fc31c86870dd20094107801f003204c40118a9f023e10f454b80031409009600d8131003e07fc0008269001e002c3f288090c721a1c3748287004620d408f843d105e1fe4001c5b70005007600e87f88037002c17d801a800f06fc0c181810061000e00680150b76009427985f1000207446e0800b0006152c0038369005211940af81c303bd00a605183230181001e00381791b8212441b38433075a36c470e8227008a07d2001c0150046003400585bb03a237040008025005200cc0fa815b02a6024404682a3006a00ac1b48433006e03140014037883a007c09f402b8b7600340f5802b07c20ff46958491083500d60068dc106aa357419c4033801606fc000402b9966073c6934029837e02aa001c38d004600340e88dc1051607ac00180b900520da419c8d2d1966130c0e586550d3236b2014c00d1b82002c0158179005201cc0b6818100e1008e2dd84cb0a62008c1078834805716ec00482b9005603fc014882f145e083c54b4025800200340e8800b037e07da00ac00b001a00d400a82bd0b5a009200ac035005a00cc00a800b001a00f44f68a070ff205c43028b13041e1a2450286f309de019402982d70912154c2bf852d0a661754500840d140500d600a8a0903fe00340e8800b1a7e0004010c1c31c0d00761078a04802b002c006801d002a00d401083c300321f9201ac035003e272a01ac00b001a000400f87e513ca0064277806500a6122425784a50386154c0b289dd061e062c1ed818d13c100ce1348000802b093c016802b002a09ac215402b82de05c4404401584320ab407e800d03d600ac00a8809106a156419e8b131d420ca40a4868b0d0a061c2f285a50d5619e4741882f052220a40e481cf068634fc0fb8355067202ac201401581fa0ab40158219001a07ac019868b0d0a0424355867902920a4463782930392073c2f185e51b82) (ReplayFast.packedGroup 2 0xa00240008005000628dc005800d003e272c00389ed087a267a001c0050006384c5184009805a28d2002c001001a000c004800f000a358404882f6801f00340048021001500160098004801300b40008269003e04c400a80090d12199400881ff0046005c0078018802f00b400081310022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19707 : (runProg 6 (evenMask 217) (s19707,get4 s19707 0) p19707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h38 h48 h68 h72 h76 h82 h86 h88 h90 h96 h98 h102 h108 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s19707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4846 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1189 24),(R (R Z5673 u38 38) u102 102),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2375,(R Z6712 u118 118),Z2375,Z2375⟩,(R u63 Z3268 63)⟩,⟨⟨(R u86 Z290 86),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u76 Z1428 76),(R (R (R Z5792 u38 38) u48 48) u102 102),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2632 113),Z7081,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R u15 Z631 15),Z5431,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1818,Z6090,Z1818,Z1818⟩,⟨(R u24 Z2872 24),(R Z7707 u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3874⟩,⟨⟨(R u86 (R u82 Z902 82) 86),Z5508,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2128,Z6407,Z2128,Z2128⟩,Z3094,(R Z4712 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4863 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1260,(R (R Z5713 u48 48) u96 96),Z1260,Z1260⟩,⟨Z2401,(R Z6821 u68 68),Z2401,Z2401⟩,Z3359⟩,⟨⟨Z406,(R (R Z5144 u48 48) u96 96),Z406,Z406⟩,⟨Z1497,(R (R Z5815 u38 38) u102 102),Z1497,Z1497⟩,⟨Z2684,Z7332,Z2684,Z2684⟩,Z3661⟩,⟨⟨Z695,Z5451,Z695,Z695⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z6150 u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2952 113),(R Z7788 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R (R Z4016 u38 38) u72 72) u102 102)⟩,⟨⟨Z961,(R (R Z5534 u90 90) u96 96),Z961,Z961⟩,⟨(R u34 Z2153 34),Z6504,(R u34 Z2153 34),(R u34 Z2153 34)⟩,(R u63 Z3128 63),(R Z4769 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4881 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R Z5730 u96 96),Z1304,Z1304⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z6854 u68 68) u118 118),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3465⟩,⟨⟨Z484,(R (R (R Z5226 u38 38) u90 90) u102 102),Z484,Z484⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5966 u68 68),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2706 49),Z7587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3733⟩,⟨⟨(R u15 Z727 15),Z5470,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1990,Z6262,Z1990,Z1990⟩,Z2994,(R (R Z4336 u38 38) u102 102)⟩,⟨⟨(R u82 Z1000 82),(R (R Z5583 u48 48) u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2204,Z6608,Z2204,Z2204⟩,Z3191,(R Z4808 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4900 u48 48) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1389,(R (R Z5748 u48 48) u96 96),Z1389,Z1389⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6975,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,Z3563⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5282 u38 38) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u34 Z1728 34),Z6032,(R u34 Z1728 34),(R u34 Z1728 34)⟩,⟨(R u63 Z2814 63),Z7659,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3816⟩,⟨⟨(R u79 Z751 79),(R Z5490 u48 48),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2064,Z6306,Z2064,Z2064⟩,(R u127 Z3050 127),(R (R Z4592 u38 38) u102 102)⟩,⟨⟨(R u86 (R u82 Z1107 82) 86),(R (R Z5619 u38 38) u102 102),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2295,(R Z6674 u108 108),Z2295,Z2295⟩,(R u63 Z3234 63),(R (R Z4827 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1199 24),(R (R Z5679 u38 38) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2381,(R Z6724 u68 68),Z2381,Z2381⟩,Z3317⟩,⟨⟨(R u15 Z309 15),(R Z5116 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R (R Z5798 u38 38) u48 48) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2647,Z7127,Z2647,Z2647⟩,Z3616⟩,⟨⟨(R u79 Z648 79),Z5436,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u34 Z1822 34),Z6098,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),Z7722,(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,Z3879⟩,⟨⟨Z934,(R Z5514 u90 90),Z934,Z934⟩,⟨Z2134,Z6436,Z2134,Z2134⟩,Z3099,(R (R Z4754 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4868 u38 38) u72 72) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R (R Z5717 u38 38) u96 96) u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6827 u68 68) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3376⟩,⟨⟨(R u65 Z434 65),(R (R Z5148 u38 38) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,Z5841,Z1503,Z1503⟩,⟨Z2688,(R Z7391 u108 108),Z2688,Z2688⟩,Z3684⟩,⟨⟨Z708,(R Z5456 u96 96),Z708,Z708⟩,⟨(R (R Z1894 u33 33) u38 38),Z6160,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2958 113),(R Z7824 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4156 u38 38) u102 102)⟩,⟨⟨(R Z967 u81 81),(R (R Z5541 u90 90) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2169,Z6522,Z2169,Z2169⟩,(R u127 Z3152 127),(R Z4781 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4886 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1312 u18 18),(R Z5735 u96 96),(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R u113 Z2528 113),(R (R Z6867 u68 68) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3501⟩,⟨⟨(R u76 Z496 76),(R Z5258 u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5986 u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z7626 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3756⟩,⟨⟨(R u15 Z735 15),(R (R Z5474 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2006,(R Z6276 u108 108),Z2006,Z2006⟩,(R Z3013 u90 90),(R Z4372 u90 90)⟩,⟨⟨Z1023,(R Z5598 u96 96),Z1023,Z1023⟩,⟨Z2215,Z6618,Z2215,Z2215⟩,Z3197,(R Z4812 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5062 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1394,(R Z5752 u96 96),Z1394,Z1394⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6983,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3570⟩,⟨⟨(R u79 Z557 79),(R Z5308 u48 48),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6044,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u127 Z2834 127),(R Z7671 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩,⟨⟨(R u79 Z755 79),(R Z5495 u48 48),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6326,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,(R u127 Z3061 127),(R (R Z4604 u38 38) u102 102)⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5648 u48 48),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2318,(R (R Z6682 u108 108) u118 118),Z2318,Z2318⟩,(R u127 Z3253 127),(R Z4831 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4854 u72 72) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5704 u48 48),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2390,(R Z6747 u68 68),Z2390,Z2390⟩,Z3322⟩,⟨⟨(R u79 Z343 79),(R (R Z5129 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1468,(R (R (R Z5803 u38 38) u48 48) u102 102),Z1468,Z1468⟩,⟨Z2671,Z7157,Z2671,Z2671⟩,Z3632⟩,⟨⟨(R u79 Z660 79),Z5441,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u34 Z1830 34),Z6110,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2912,Z7727,Z2912,Z2912⟩,Z3883⟩,⟨⟨Z939,(R Z5520 u90 90),Z939,Z939⟩,⟨Z2139,(R Z6444 u118 118),Z2139,Z2139⟩,(R Z3119 u128 128),(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R (R (R (R Z4872 u38 38) u48 48) u72 72) u102 102),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1287 u81 81),(R (R (R (R Z5721 u38 38) u48 48) u96 96) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2495,(R (R Z6834 u68 68) u108 108),Z2495,Z2495⟩,Z3420⟩,⟨⟨(R u65 Z446 65),(R (R Z5164 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,Z5851,Z1510,Z1510⟩,⟨Z2693,(R Z7456 u108 108),Z2693,Z2693⟩,Z3701⟩,⟨⟨Z716,(R (R Z5460 u48 48) u96 96),Z716,Z716⟩,⟨(R Z1918 u102 102),Z6168,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2978,(R Z7836 u108 108),Z2978,Z2978⟩,Z4196⟩,⟨⟨(R u24 Z976 24),(R Z5550 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R (R Z2184 u98 98) u108 108),Z6530,(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,(R u127 Z3163 127),(R Z4800 u72 72)⟩⟩,⟨⟨⟨Z164,(R Z4892 u72 72),Z164,Z164⟩,⟨Z1343,(R (R Z5739 u48 48) u96 96),Z1343,Z1343⟩,⟨(R u113 Z2534 113),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3519⟩,⟨⟨Z512,(R Z5267 u96 96),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6016 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2750 u118 118),Z7635,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3769⟩,⟨⟨(R u79 Z743 79),(R (R Z5478 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2027,Z6284,Z2027,Z2027⟩,(R Z3017 u90 90),(R (R Z4436 u38 38) u102 102)⟩,⟨⟨(R u86 Z1051 86),(R Z5602 u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2238 u108 108),(R Z6636 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3209,(R (R Z4816 u72 72) u90 90)⟩⟩,⟨⟨⟨Z244,(R Z5091 u96 96),Z244,Z244⟩,⟨Z1401,(R (R Z5759 u38 38) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2598 49),Z7001,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3578⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z5420 u90 90) u96 96),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R Z1788 u33 33),Z6056,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u127 Z2847 127),(R Z7678 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3859⟩,⟨⟨(R u15 Z761 15),(R Z5499 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2095,Z6336,Z2095,Z2095⟩,Z3071,(R (R Z4620 u38 38) u102 102)⟩,⟨⟨Z1168,(R Z5657 u96 96),Z1168,Z1168⟩,⟨Z2344,Z6692,Z2344,Z2344⟩,(R u127 Z3257 127),(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4858 u72 72) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1236,(R Z5709 u96 96),Z1236,Z1236⟩,⟨Z2397,(R (R Z6813 u68 68) u108 108),Z2397,Z2397⟩,Z3327⟩,⟨⟨(R u24 Z365 24),(R Z5138 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1490,(R (R Z5809 u38 38) u102 102),Z1490,Z1490⟩,⟨Z2680,Z7169,Z2680,Z2680⟩,Z3639⟩,⟨⟨Z690,(R (R Z5445 u38 38) u102 102),Z690,Z690⟩,⟨(R u34 Z1834 34),Z6126,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u113 Z2940 113),(R Z7771 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z3980 u72 72)⟩,⟨⟨Z949,(R Z5529 u90 90),Z949,Z949⟩,⟨Z2146,(R Z6476 u108 108),Z2146,Z2146⟩,Z3124,(R (R Z4764 u48 48) u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4876 u72 72),Z88,Z88⟩,⟨Z1295,(R Z5725 u96 96),Z1295,Z1295⟩,⟨(R u49 Z2510 49),(R Z6838 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3458⟩,⟨⟨Z476,(R Z5211 u96 96),Z476,Z476⟩,⟨Z1519,(R Z5935 u108 108),Z1519,Z1519⟩,⟨Z2697,Z7577,Z2697,Z2697⟩,Z3719⟩,⟨⟨Z720,(R (R Z5464 u38 38) u102 102),Z720,Z720⟩,⟨Z1923,Z6246,Z1923,Z1923⟩,Z2986,(R Z4240 u48 48)⟩,⟨⟨Z980,(R (R (R Z5556 u38 38) u90 90) u102 102),Z980,Z980⟩,⟨Z2191,Z6588,Z2191,Z2191⟩,Z3175,(R (R (R Z4804 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨Z194,(R Z4896 u72 72),Z194,Z194⟩,⟨Z1369,(R (R Z5743 u48 48) u96 96),Z1369,Z1369⟩,⟨(R u49 Z2542 49),Z6934,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3546⟩,⟨⟨(R u15 Z531 15),(R (R Z5278 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1629,(R (R Z6024 u68 68) u118 118),Z1629,Z1629⟩,⟨(R (R Z2777 u22 22) u38 38),Z7640,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3794⟩,⟨⟨(R u79 Z747 79),(R Z5484 u48 48),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2040,Z6292,Z2040,Z2040⟩,(R u63 Z3025 63),(R (R (R Z4520 u38 38) u96 96) u102 102)⟩,⟨⟨(R u86 Z1058 86),(R Z5606 u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2245,Z6664,Z2245,Z2245⟩,(R (R Z3227 u118 118) u128 128),(R (R (R Z4822 u48 48) u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),Z5101,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1409,(R Z5775 u48 48),Z1409,Z1409⟩,⟨(R u113 Z2621 113),Z7035,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3589⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z5425 u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1813,Z6080,Z1813,Z1813⟩,⟨Z2859,Z7697,Z2859,Z2859⟩,Z3864⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5504 u48 48),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2110,(R Z6344 u118 118),Z2110,Z2110⟩,Z3087,Z4661⟩,⟨⟨(R Z1179 u88 88),(R Z5662 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2354,(R Z6704 u118 118),Z2354,Z2354⟩,(R u127 Z3261 127),(R (R (R Z4840 u38 38) u72 72) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4847 u72 72),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1190 24),(R (R (R Z5676 u38 38) u48 48) u102 102),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2377,(R Z6713 u68 68),Z2377,Z2377⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z5111 u48 48) u90 90),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1429,(R (R Z5793 u38 38) u102 102),Z1429,Z1429⟩,⟨(R u113 Z2633 113),Z7106,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R u15 Z634 15),(R Z5432 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u34 Z1819 34),Z6092,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u24 Z2875 24),Z7715,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3875⟩,⟨⟨(R u86 (R u82 Z903 82) 86),(R Z5509 u90 90),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z2130,Z6420,Z2130,Z2130⟩,Z3095,(R Z4716 u48 48)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4864 u48 48) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1274,(R Z5714 u96 96),Z1274,Z1274⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6822 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3372⟩,⟨⟨(R u1 Z414 1),(R Z5145 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R (R Z5816 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2685,(R Z7338 u108 108),Z2685,Z2685⟩,Z3665⟩,⟨⟨Z702,Z5452,Z702,Z702⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z6152 u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7789 u108 108) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4036 u48 48) u72 72)⟩,⟨⟨(R Z964 u81 81),(R (R Z5536 u90 90) u96 96),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u34 Z2154 34),Z6510,(R u34 Z2154 34),(R u34 Z2154 34)⟩,(R u63 Z3139 63),(R (R Z4773 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4882 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,(R Z5731 u96 96),Z1307,Z1307⟩,⟨(R u113 Z2525 113),(R (R Z6858 u68 68) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u76 Z486 76),(R (R Z5238 u38 38) u102 102),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1553,(R Z5972 u68 68),Z1553,Z1553⟩,⟨(R u49 Z2707 49),(R Z7600 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3735⟩,⟨⟨(R u15 Z728 15),Z5471,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2001,Z6264,Z2001,Z2001⟩,Z2997,(R Z4353 u48 48)⟩,⟨⟨Z1005,(R Z5585 u90 90),Z1005,Z1005⟩,⟨Z2210,(R Z6610 u108 108),Z2210,Z2210⟩,Z3194,(R (R Z4809 u48 48) u72 72)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4901 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1390,(R (R Z5749 u48 48) u96 96),Z1390,Z1390⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6977 u108 108),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3564⟩,⟨⟨(R u79 Z550 79),(R (R Z5283 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),Z6038,(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R u63 Z2815 63),Z7660,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3817⟩,⟨⟨(R u79 Z752 79),Z5491,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2073,Z6308,Z2073,Z2073⟩,(R u127 Z3051 127),(R (R Z4593 u38 38) u102 102)⟩,⟨⟨(R u86 (R u82 Z1108 82) 86),(R (R Z5622 u38 38) u102 102),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2300,(R Z6676 u108 108),Z2300,Z2300⟩,(R u63 Z3237 63),(R Z4828 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4851 u72 72) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1200 24),Z5693,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2384,(R (R Z6726 u68 68) u108 108),Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u15 Z320 15),(R (R Z5118 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1447,(R (R Z5800 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2652,(R Z7140 u108 108),Z2652,Z2652⟩,Z3618⟩,⟨⟨(R u79 Z656 79),Z5437,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1826,Z6100,Z1826,Z1826⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),(R Z7724 u108 108),(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,Z3880⟩,⟨⟨Z935,(R Z5515 u90 90),Z935,Z935⟩,⟨Z2135,Z6438,Z2135,Z2135⟩,Z3106,(R Z4755 u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R (R (R Z4869 u38 38) u72 72) u102 102),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R (R Z5718 u38 38) u96 96) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6828 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3378⟩,⟨⟨(R u65 Z437 65),(R (R Z5159 u38 38) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,(R Z5843 u48 48),Z1504,Z1504⟩,⟨Z2690,Z7422,Z2690,Z2690⟩,Z3686⟩,⟨⟨Z712,(R Z5457 u96 96),Z712,Z712⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6162 u118 118),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2961,Z7829,Z2961,Z2961⟩,Z4164⟩,⟨⟨(R Z969 u81 81),(R (R (R Z5542 u38 38) u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2172,Z6524,Z2172,Z2172⟩,(R u127 Z3153 127),(R Z4782 u72 72)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4888 u72 72),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1313 u18 18),(R Z5736 u96 96),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R u113 Z2530 113),(R (R Z6869 u68 68) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3503⟩,⟨⟨(R u76 Z498 76),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6000 u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),Z7631,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨(R u15 Z737 15),(R (R Z5475 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2009,Z6278,Z2009,Z2009⟩,(R Z3014 u90 90),(R (R (R Z4388 u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1045 u22 22),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2229,Z6620,Z2229,Z2229⟩,Z3200,(R (R Z4813 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5064 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1395,(R (R Z5754 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2594,Z6986,Z2594,Z2594⟩,Z3572⟩,⟨⟨(R u76 Z594 76),Z5310,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1765,Z6050,Z1765,Z1765⟩,⟨(R u127 Z2837 127),Z7672,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩,⟨⟨(R u79 Z757 79),Z5496,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6328,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,(R u127 Z3062 127),(R (R (R Z4608 u38 38) u48 48) u102 102)⟩,⟨⟨Z1129,(R Z5653 u96 96),Z1129,Z1129⟩,⟨Z2326,(R (R Z6684 u108 108) u118 118),Z2326,Z2326⟩,(R u127 Z3254 127),(R Z4832 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4855 u48 48) u72 72) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5706,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2393,(R (R Z6774 u68 68) u108 108),Z2393,Z2393⟩,Z3324⟩,⟨⟨(R u79 Z344 79),Z5135,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1470,(R (R Z5805 u38 38) u102 102),Z1470,Z1470⟩,⟨Z2673,(R Z7158 u108 108),Z2673,Z2673⟩,Z3633⟩,⟨⟨Z671,Z5442,Z671,Z671⟩,⟨(R u34 Z1831 34),Z6112,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u49 Z2920 49),(R Z7728 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3884⟩,⟨⟨Z940,(R (R Z5521 u90 90) u96 96),Z940,Z940⟩,⟨(R u34 Z2141 34),Z6448,(R u34 Z2141 34),(R u34 Z2141 34)⟩,(R (R Z3120 u108 108) u128 128),(R (R (R Z4759 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1289,(R (R (R Z5722 u38 38) u96 96) u102 102),Z1289,Z1289⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6835 u68 68),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3451⟩,⟨⟨(R u65 Z449 65),(R Z5189 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1512,Z5867,Z1512,Z1512⟩,⟨Z2694,Z7473,Z2694,Z2694⟩,Z3703⟩,⟨⟨Z717,(R Z5461 u96 96),Z717,Z717⟩,⟨(R Z1919 u102 102),Z6234,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2981,Z7839,Z2981,Z2981⟩,(R Z4200 u90 90)⟩,⟨⟨(R u24 Z977 24),(R (R (R Z5552 u38 38) u90 90) u102 102),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6532,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,(R u127 Z3164 127),(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4893 u72 72),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1363,(R Z5740 u96 96),Z1363,Z1363⟩,⟨(R u113 Z2537 113),(R (R Z6877 u68 68) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3521⟩,⟨⟨(R u15 Z525 15),(R (R Z5268 u38 38) u102 102),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u24 Z1617 24),(R Z6018 u68 68),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2774 u38 38),Z7636,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3773⟩,⟨⟨(R u79 Z744 79),(R (R Z5479 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R Z6286 u118 118),Z2029,Z2029⟩,Z3018,(R Z4456 u48 48)⟩,⟨⟨(R u86 Z1052 86),(R Z5603 u96 96),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2240 u108 108),(R Z6654 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3222,(R (R (R (R Z4817 u38 38) u72 72) u90 90) u102 102)⟩⟩,⟨⟨⟨Z247,(R (R Z5093 u38 38) u102 102),Z247,Z247⟩,⟨Z1403,(R (R Z5760 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u49 Z2607 49),(R Z7004 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3579⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z5421 u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R Z1789 u33 33),Z6060,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u127 Z2850 127),(R Z7679 u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3860⟩,⟨⟨(R u15 Z766 15),Z5500,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2096,Z6338,Z2096,Z2096⟩,Z3080,Z4640⟩,⟨⟨Z1174,(R (R Z5659 u48 48) u96 96),Z1174,Z1174⟩,⟨Z2345,(R Z6696 u118 118),Z2345,Z2345⟩,(R u127 Z3258 127),(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1238,(R Z5710 u96 96),Z1238,Z1238⟩,⟨(R Z2398 u102 102),(R Z6817 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3328⟩,⟨⟨Z366,(R (R (R Z5139 u38 38) u96 96) u102 102),Z366,Z366⟩,⟨Z1494,(R (R (R Z5811 u38 38) u48 48) u102 102),Z1494,Z1494⟩,⟨Z2681,Z7171,Z2681,Z2681⟩,Z3641⟩,⟨⟨Z691,Z5446,Z691,Z691⟩,⟨Z1838,Z6136,Z1838,Z1838⟩,⟨(R u113 Z2943 113),(R Z7777 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z3984 u72 72)⟩,⟨⟨Z950,(R Z5531 u90 90),Z950,Z950⟩,⟨(R u34 Z2147 34),(R Z6486 u118 118),(R u34 Z2147 34),(R u34 Z2147 34)⟩,(R u63 Z3125 63),(R Z4765 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4877 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1298,(R Z5726 u96 96),Z1298,Z1298⟩,⟨(R u49 Z2514 49),(R Z6849 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3460⟩,⟨⟨Z478,Z5212,Z478,Z478⟩,⟨(R u86 Z1534 86),(R Z5954 u68 68),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2698,Z7579,Z2698,Z2698⟩,Z3722⟩,⟨⟨Z721,Z5465,Z721,Z721⟩,⟨Z1977,Z6250,Z1977,Z1977⟩,Z2989,Z4244⟩,⟨⟨(R u24 Z987 24),(R (R (R Z5557 u38 38) u90 90) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2192,Z6592,Z2192,Z2192⟩,Z3177,(R Z4805 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4897 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1375,(R Z5744 u96 96),Z1375,Z1375⟩,⟨(R u49 Z2543 49),Z6970,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3547⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5279 u38 38) u102 102),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6026 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7641 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3810⟩,⟨⟨(R u79 Z748 79),Z5485,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2049,Z6298,Z2049,Z2049⟩,(R u63 Z3037 63),(R (R Z4540 u48 48) u96 96)⟩,⟨⟨(R u86 Z1059 86),(R Z5607 u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2250,(R Z6668 u118 118),Z2250,Z2250⟩,(R (R Z3229 u118 118) u128 128),(R (R Z4823 u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R Z5102 u90 90),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1412,(R Z5779 u48 48),Z1412,Z1412⟩,⟨(R u113 Z2622 113),(R Z7063 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3591⟩,⟨⟨Z618,(R (R Z5427 u48 48) u90 90),Z618,Z618⟩,⟨Z1814,(R Z6082 u108 108),Z1814,Z1814⟩,⟨Z2860,(R Z7700 u108 108),Z2860,Z2860⟩,Z3866⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5505 u48 48),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,Z6346,Z2112,Z2112⟩,Z3091,(R Z4680 u48 48)⟩,⟨⟨(R Z1180 u88 88),(R (R Z5663 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2355,Z6706,Z2355,Z2355⟩,(R (R u127 Z3263 127) u128 128),(R Z4841 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4848 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1191 24),(R (R Z5677 u38 38) u102 102),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2378,(R Z6719 u68 68),Z2378,Z2378⟩,(R u63 Z3271 63)⟩,⟨⟨Z300,(R Z5112 u90 90),Z300,Z300⟩,⟨(R u76 Z1430 76),(R (R Z5796 u38 38) u102 102),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2635 113),(R Z7113 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3614⟩,⟨⟨(R u79 Z645 79),(R (R Z5434 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u34 Z1820 34),(R Z6094 u118 118),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u24 Z2878 24),(R Z7716 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3876⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z5510 u90 90) u96 96),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2131,(R Z6430 u108 108),Z2131,Z2131⟩,Z3096,(R Z4720 u48 48)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4865 u72 72),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1277,(R Z5715 u96 96),Z1277,Z1277⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6824 u68 68) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3373⟩,⟨⟨(R u1 Z415 1),(R Z5146 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R Z5828 u48 48),Z1500,Z1500⟩,⟨Z2686,Z7346,Z2686,Z2686⟩,Z3668⟩,⟨⟨Z704,(R Z5454 u96 96),Z704,Z704⟩,⟨Z1871,Z6156,Z1871,Z1871⟩,⟨(R u113 Z2955 113),(R Z7790 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4040 u72 72)⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5538 u48 48) u90 90) u96 96),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u34 Z2156 34),(R Z6514 u108 108),(R u34 Z2156 34),(R u34 Z2156 34)⟩,(R u63 Z3140 63),(R Z4774 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4884 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1310 u18 18),(R Z5732 u96 96),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u113 Z2526 113),(R (R Z6864 u68 68) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨(R u76 Z489 76),(R Z5247 u96 96),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5978 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2719 49),Z7604,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3739⟩,⟨⟨(R u15 Z730 15),Z5472,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2002,Z6266,Z2002,Z2002⟩,Z3003,(R Z4356 u48 48)⟩,⟨⟨(R u82 Z1011 82),(R Z5587 u96 96),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2212,(R Z6612 u108 108),Z2212,Z2212⟩,Z3195,(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4902 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1392,(R Z5750 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2569 113),(R Z6980 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3566⟩,⟨⟨(R u79 Z555 79),(R (R Z5284 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z6040,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u63 Z2823 63),(R Z7662 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3823⟩,⟨⟨(R u79 Z753 79),Z5492,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6316,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,(R u127 Z3056 127),(R (R Z4596 u38 38) u102 102)⟩,⟨⟨(R u86 Z1110 86),(R (R Z5623 u38 38) u102 102),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2312,(R Z6678 u108 108),Z2312,Z2312⟩,(R u63 Z3238 63),(R (R (R Z4829 u38 38) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4852 u72 72) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1201 24),Z5699,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2386,(R (R Z6729 u68 68) u118 118),Z2386,Z2386⟩,Z3320⟩,⟨⟨(R u79 Z340 79),Z5126,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1452,(R (R Z5801 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2668,Z7144,Z2668,Z2668⟩,Z3619⟩,⟨⟨(R u79 Z657 79),(R Z5439 u48 48),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1828,Z6106,Z1828,Z1828⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R Z7725 u108 108) u118 118),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,Z3881⟩,⟨⟨Z936,(R Z5516 u90 90),Z936,Z936⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,Z3112,(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4870 u38 38) u72 72) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6830 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3380⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5161 u38 38) u48 48) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1506,Z5845,Z1506,Z1506⟩,⟨Z2691,Z7423,Z2691,Z2691⟩,Z3688⟩,⟨⟨Z714,(R Z5458 u96 96),Z714,Z714⟩,⟨Z1913,(R Z6164 u118 118),Z1913,Z1913⟩,⟨Z2965,(R Z7832 u118 118),Z2965,Z2965⟩,Z4168⟩,⟨⟨Z970,(R Z5544 u90 90),Z970,Z970⟩,⟨Z2181,(R Z6526 u118 118),Z2181,Z2181⟩,(R u127 Z3154 127),(R Z4783 u72 72)⟩⟩,⟨⟨⟨Z154,(R (R Z4890 u48 48) u72 72),Z154,Z154⟩,⟨(R Z1314 u18 18),(R Z5737 u96 96),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u113 Z2531 113),(R Z6873 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3505⟩,⟨⟨(R u76 Z500 76),(R Z5265 u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6010 u68 68) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z7632 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3765⟩,⟨⟨(R u15 Z741 15),(R (R Z5476 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2013,Z6280,Z2013,Z2013⟩,(R Z3015 u90 90),(R (R Z4408 u48 48) u90 90)⟩,⟨⟨(R Z1046 u22 22),(R Z5600 u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2236 u108 108),(R Z6624 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3201,(R (R Z4814 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5089,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1398,(R (R (R Z5757 u38 38) u48 48) u102 102),Z1398,Z1398⟩,⟨(R u49 Z2596 49),Z6988,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3574⟩,⟨⟨(R u76 Z603 76),(R Z5418 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1770,Z6052,Z1770,Z1770⟩,⟨(R u127 Z2840 127),(R Z7673 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩,⟨⟨Z758,Z5497,Z758,Z758⟩,⟨Z2083,(R Z6330 u108 108),Z2083,Z2083⟩,(R u127 Z3063 127),(R (R Z4612 u38 38) u102 102)⟩,⟨⟨(R u24 Z1130 24),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2342,(R Z6686 u108 108),Z2342,Z2342⟩,(R u127 Z3255 127),(R (R Z4834 u48 48) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4856 u72 72) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R Z1206 u22 22) 24),Z5707,(R u24 (R Z1206 u22 22) 24),(R u24 (R Z1206 u22 22) 24)⟩,⟨(R Z2395 u102 102),(R (R Z6788 u68 68) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3325⟩,⟨⟨(R u79 Z346 79),Z5136,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1471,(R (R (R Z5807 u38 38) u48 48) u102 102),Z1471,Z1471⟩,⟨Z2678,Z7162,Z2678,Z2678⟩,Z3635⟩,⟨⟨Z688,(R Z5443 u96 96),Z688,Z688⟩,⟨(R u34 Z1832 34),Z6120,(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R u49 Z2921 49),(R Z7730 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3885⟩,⟨⟨Z941,(R Z5522 u90 90),Z941,Z941⟩,⟨(R u34 Z2144 34),Z6450,(R u34 Z2144 34),(R u34 Z2144 34)⟩,(R (R Z3122 u108 108) u128 128),(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1292,(R (R (R Z5723 u38 38) u96 96) u102 102),Z1292,Z1292⟩,⟨(R Z2504 u128 128),(R Z6836 u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3454⟩,⟨⟨(R u65 Z452 65),Z5191,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1513,(R Z5870 u48 48),Z1513,Z1513⟩,⟨Z2695,Z7567,Z2695,Z2695⟩,Z3716⟩,⟨⟨Z718,(R Z5462 u96 96),Z718,Z718⟩,⟨(R Z1920 u102 102),Z6236,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2983,(R Z7845 u108 108),Z2983,Z2983⟩,Z4224⟩,⟨⟨Z978,(R (R (R Z5553 u38 38) u90 90) u102 102),Z978,Z978⟩,⟨(R (R Z2188 u98 98) u108 108),Z6572,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,(R u127 Z3165 127),(R (R Z4802 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4894 u48 48) u72 72),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1364,(R Z5741 u96 96),Z1364,Z1364⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6882 u68 68),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3524⟩,⟨⟨(R u15 Z529 15),(R Z5273 u48 48),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u24 Z1620 24),(R Z6020 u68 68),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R Z2775 u22 22),Z7637,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3774⟩,⟨⟨(R u79 Z745 79),(R (R Z5480 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2030,(R Z6288 u118 118),Z2030,Z2030⟩,(R u63 Z3019 63),Z4460⟩,⟨⟨(R u86 Z1053 86),(R (R Z5604 u48 48) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2241,(R Z6656 u108 108),Z2241,Z2241⟩,(R (R Z3224 u118 118) u128 128),(R (R Z4818 u72 72) u90 90)⟩⟩,⟨⟨⟨Z258,Z5096,Z258,Z258⟩,⟨Z1405,(R Z5770 u48 48),Z1405,Z1405⟩,⟨(R u49 Z2609 49),(R Z7007 u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3585⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R (R Z5422 u38 38) u90 90) u102 102),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1798,Z6068,Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R (R Z7680 u108 108) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3861⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5502,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z2107 u33 33),Z6340,(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3085,Z4652⟩,⟨⟨(R Z1176 u88 88),(R Z5660 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,Z6700,Z2347,Z2347⟩,(R u127 Z3259 127),(R (R Z4838 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4860 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1239,(R Z5711 u96 96),Z1239,Z1239⟩,⟨(R Z2399 u102 102),(R Z6818 u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3352⟩,⟨⟨(R u24 Z369 24),(R Z5140 u96 96),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1495,(R (R (R Z5812 u38 38) u48 48) u102 102),Z1495,Z1495⟩,⟨Z2682,(R Z7172 u118 118),Z2682,Z2682⟩,Z3642⟩,⟨⟨Z692,Z5448,Z692,Z692⟩,⟨Z1850,Z6140,Z1850,Z1850⟩,⟨(R u113 Z2946 113),Z7779,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z3992 u72 72)⟩,⟨⟨Z951,(R (R Z5532 u90 90) u96 96),Z951,Z951⟩,⟨(R u34 Z2150 34),Z6490,(R u34 Z2150 34),(R u34 Z2150 34)⟩,(R u63 Z3126 63),(R Z4766 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4878 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1300,(R Z5727 u96 96),Z1300,Z1300⟩,⟨(R u49 Z2515 49),(R (R Z6851 u68 68) u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3462⟩,⟨⟨(R Z481 u12 12),(R (R Z5213 u38 38) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u86 Z1535 86),(R Z5956 u68 68),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2699,Z7581,Z2699,Z2699⟩,Z3724⟩,⟨⟨Z722,Z5466,Z722,Z722⟩,⟨Z1978,Z6252,Z1978,Z1978⟩,Z2990,(R Z4316 u90 90)⟩,⟨⟨(R u24 Z989 24),(R (R (R Z5558 u38 38) u90 90) u102 102),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2193,(R Z6596 u118 118),Z2193,Z2193⟩,Z3182,(R Z4806 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4898 u48 48) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1382,(R Z5746 u96 96),Z1382,Z1382⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6971,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3551⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5280 u38 38) u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6028 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7642,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3811⟩,⟨⟨(R u79 Z749 79),Z5486,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2061,Z6302,Z2061,Z2061⟩,(R u127 Z3045 127),(R (R Z4556 u38 38) u102 102)⟩,⟨⟨Z1063,(R (R Z5608 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2256,Z6670,Z2256,Z2256⟩,(R u63 Z3232 63),(R (R Z4825 u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),(R Z5103 u90 90),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1416,(R Z5784 u48 48),Z1416,Z1416⟩,⟨(R u113 Z2623 113),Z7067,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3593⟩,⟨⟨(R u15 Z621 15),(R Z5428 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z6084 u108 108),Z1815,Z1815⟩,⟨Z2870,Z7705,Z2870,Z2870⟩,Z3868⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5506,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2116,Z6348,Z2116,Z2116⟩,Z3092,Z4684⟩,⟨⟨(R u24 Z1187 24),Z5665,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2358,Z6708,Z2358,Z2358⟩,(R u63 Z3265 63),(R Z4843 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4849 u72 72) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1192 24),(R (R Z5678 u38 38) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2380,(R Z6720 u68 68),Z2380,Z2380⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z308 15),(R Z5114 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u76 Z1440 76),(R (R Z5797 u38 38) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u113 Z2636 113),Z7117,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3615⟩,⟨⟨(R u79 Z647 79),Z5435,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u34 Z1821 34),(R Z6096 u118 118),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2891,Z7717,Z2891,Z2891⟩,Z3878⟩,⟨⟨Z917,(R Z5511 u90 90),Z917,Z917⟩,⟨Z2133,(R Z6432 u108 108),Z2133,Z2133⟩,Z3097,Z4724⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4867 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1280,(R Z5716 u96 96),Z1280,Z1280⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6826 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u1 Z426 1),(R Z5147 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,(R Z5833 u48 48),Z1501,Z1501⟩,⟨Z2687,(R Z7365 u108 108),Z2687,Z2687⟩,Z3683⟩,⟨⟨Z706,(R (R (R Z5455 u38 38) u96 96) u102 102),Z706,Z706⟩,⟨Z1885,Z6158,Z1885,Z1885⟩,⟨(R u113 Z2956 113),Z7802,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4152⟩,⟨⟨(R Z966 u81 81),(R (R Z5539 u90 90) u96 96),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2168,Z6520,Z2168,Z2168⟩,(R u127 Z3151 127),(R (R (R Z4775 u38 38) u72 72) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4885 u48 48) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1311,(R (R Z5734 u48 48) u96 96),Z1311,Z1311⟩,⟨(R u113 Z2527 113),(R Z6866 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3500⟩,⟨⟨Z492,(R (R Z5249 u38 38) u102 102),Z492,Z492⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5982 u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),Z7617,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3741⟩,⟨⟨(R u15 Z731 15),(R (R Z5473 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2004,(R Z6274 u108 108),Z2004,Z2004⟩,Z3005,Z4360⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z5596,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2214,Z6616,Z2214,Z2214⟩,Z3196,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4903 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1393,(R Z5751 u96 96),Z1393,Z1393⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6981,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3569⟩,⟨⟨(R u79 Z556 79),(R Z5299 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z6042,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u63 Z2826 63),(R Z7668 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩,⟨⟨(R u79 Z754 79),Z5493,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6320,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,(R u127 Z3057 127),(R (R Z4600 u38 38) u102 102)⟩,⟨⟨(R u86 (R u82 Z1119 82) 86),(R (R Z5624 u38 38) u102 102),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2313,(R Z6680 u108 108),Z2313,Z2313⟩,(R u63 Z3247 63),(R Z4830 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R (R Z4853 u72 72) u96 96),(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u24 Z1202 24),Z5700,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2387,(R (R Z6743 u68 68) u108 108),Z2387,Z2387⟩,Z3321⟩,⟨⟨(R u79 Z341 79),(R Z5127 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1453,(R (R Z5802 u38 38) u102 102),Z1453,Z1453⟩,⟨Z2670,Z7151,Z2670,Z2670⟩,Z3620⟩,⟨⟨(R u79 Z658 79),Z5440,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u34 Z1829 34),Z6108,(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z7726 u108 108),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,Z3882⟩,⟨⟨Z937,(R (R Z5517 u48 48) u90 90),Z937,Z937⟩,⟨(R u34 Z2138 34),(R Z6442 u118 118),(R u34 Z2138 34),(R u34 Z2138 34)⟩,(R (R Z3118 u108 108) u128 128),(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R (R (R Z4871 u38 38) u72 72) u102 102),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5720 u38 38) u96 96) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6832 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R u65 Z441 65),(R (R Z5162 u38 38) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1507,(R Z5848 u48 48),Z1507,Z1507⟩,⟨Z2692,(R Z7429 u108 108),Z2692,Z2692⟩,Z3697⟩,⟨⟨Z715,(R Z5459 u96 96),Z715,Z715⟩,⟨Z1917,Z6166,Z1917,Z1917⟩,⟨Z2977,(R Z7833 u108 108),Z2977,Z2977⟩,Z4180⟩,⟨⟨(R u24 Z975 24),(R (R Z5547 u48 48) u90 90),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6528 u118 118),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,(R u127 Z3162 127),(R (R Z4799 u72 72) u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4891 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1341,(R Z5738 u96 96),Z1341,Z1341⟩,⟨(R u113 Z2532 113),(R (R Z6875 u68 68) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R Z510 u90 90),(R Z5266 u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6012 u68 68) u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),Z7634,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3767⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5477 u38 38) u48 48) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2024,Z6282,Z2024,Z2024⟩,(R Z3016 u90 90),(R Z4412 u90 90)⟩,⟨⟨(R Z1048 u22 22),(R Z5601 u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2237 u108 108),Z6628,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3203,(R (R (R Z4815 u72 72) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5090,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1399,(R (R Z5758 u38 38) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2597 49),Z6991,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3575⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z5419 u90 90),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1783,Z6054,Z1783,Z1783⟩,⟨(R u127 Z2841 127),Z7677,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3858⟩,⟨⟨(R u15 Z760 15),Z5498,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,(R Z6332 u108 108),Z2084,Z2084⟩,Z3068,(R (R Z4616 u38 38) u102 102)⟩,⟨⟨Z1167,(R Z5655 u96 96),Z1167,Z1167⟩,⟨Z2343,(R Z6688 u108 108),Z2343,Z2343⟩,(R u127 Z3256 127),(R Z4835 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4857 u72 72) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,(R (R (R Z5708 u38 38) u96 96) u102 102),Z1235,Z1235⟩,⟨(R Z2396 u102 102),(R Z6809 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3326⟩,⟨⟨(R Z349 u72 72),Z5137,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1479,(R (R Z5808 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2679,(R Z7166 u108 108),Z2679,Z2679⟩,Z3637⟩,⟨⟨Z689,Z5444,Z689,Z689⟩,⟨(R u34 Z1833 34),Z6122,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u49 Z2932 49),Z7731,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩,⟨⟨Z948,(R (R (R Z5523 u38 38) u90 90) u102 102),Z948,Z948⟩,⟨(R u34 Z2145 34),(R Z6474 u108 108),(R u34 Z2145 34),(R u34 Z2145 34)⟩,(R (R Z3123 u108 108) u128 128),(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1294,(R (R (R Z5724 u38 38) u96 96) u102 102),Z1294,Z1294⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6837 u68 68) u118 118),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3456⟩,⟨⟨Z459,Z5192,Z459,Z459⟩,⟨Z1516,Z5878,Z1516,Z1516⟩,⟨Z2696,Z7571,Z2696,Z2696⟩,Z3718⟩,⟨⟨Z719,(R Z5463 u96 96),Z719,Z719⟩,⟨(R Z1922 u102 102),Z6242,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2984,(R Z7847 u108 108),Z2984,Z2984⟩,Z4232⟩,⟨⟨Z979,(R (R (R (R Z5555 u38 38) u48 48) u90 90) u102 102),Z979,Z979⟩,⟨Z2189,(R Z6584 u108 108),Z2189,Z2189⟩,(R u127 Z3166 127),(R Z4803 u72 72)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R Z4895 u72 72),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1366,(R Z5742 u96 96),Z1366,Z1366⟩,⟨Z2541,Z6900,Z2541,Z2541⟩,Z3525⟩,⟨⟨(R u15 Z530 15),(R (R Z5277 u38 38) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u24 Z1621 24),(R (R Z6022 u68 68) u118 118),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7638 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3793⟩,⟨⟨(R u79 Z746 79),Z5482,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2037,Z6290,Z2037,Z2037⟩,(R u63 Z3024 63),Z4504⟩,⟨⟨(R u86 Z1057 86),(R Z5605 u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2244,Z6660,Z2244,Z2244⟩,(R (R Z3225 u118 118) u128 128),(R (R Z4820 u72 72) u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z5098 u48 48),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1407,Z5773,Z1407,Z1407⟩,⟨(R u49 Z2610 49),(R Z7020 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3587⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z5423 u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1812,Z6072,Z1812,Z1812⟩,⟨Z2855,(R Z7681 u108 108),Z2855,Z2855⟩,Z3863⟩,⟨⟨(R u79 Z788 79),(R Z5503 u48 48),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2108 u33 33),(R Z6342 u118 118),(R Z2108 u33 33),(R Z2108 u33 33)⟩,Z3086,(R Z4660 u48 48)⟩,⟨⟨(R Z1177 u88 88),(R Z5661 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,(R Z6702 u118 118),Z2348,Z2348⟩,(R u127 Z3260 127),(R Z4839 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4861 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1259,(R Z5712 u96 96),Z1259,Z1259⟩,⟨(R Z2400 u102 102),(R Z6820 u68 68),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3353⟩,⟨⟨(R u24 Z372 24),(R Z5142 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1496,(R (R Z5814 u38 38) u102 102),Z1496,Z1496⟩,⟨Z2683,Z7331,Z2683,Z2683⟩,Z3649⟩,⟨⟨Z694,(R Z5450 u48 48),Z694,Z694⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),Z6148,(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u113 Z2947 113),(R Z7782 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨Z960,(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),Z960,Z960⟩,⟨(R u34 Z2151 34),Z6492,(R u34 Z2151 34),(R u34 Z2151 34)⟩,(R u63 Z3127 63),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4879 u48 48) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1301,(R (R Z5728 u48 48) u96 96),Z1301,Z1301⟩,⟨(R u49 Z2518 49),(R Z6853 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3463⟩,⟨⟨(R Z483 u12 12),Z5219,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u86 Z1546 86),(R Z5960 u68 68),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2700,(R Z7583 u108 108),Z2700,Z2700⟩,Z3725⟩,⟨⟨Z723,(R Z5469 u48 48),Z723,Z723⟩,⟨Z1989,Z6258,Z1989,Z1989⟩,Z2992,Z4329⟩,⟨⟨(R u82 Z998 82),(R (R Z5573 u48 48) u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,Z3185,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4899 u48 48) u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1388,(R (R Z5747 u48 48) u96 96),Z1388,Z1388⟩,⟨(R u49 Z2546 49),Z6974,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3553⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R (R Z5281 u38 38) u48 48) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6030,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z7655 u108 108),Z2806,Z2806⟩,Z3813⟩,⟨⟨(R u79 Z750 79),Z5487,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2062,Z6304,Z2062,Z2062⟩,(R u127 Z3049 127),(R Z4576 u48 48)⟩,⟨⟨(R Z1075 u81 81),Z5615,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2266 u12 12),Z6672,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u63 Z3233 63),(R Z4826 u72 72)⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z5104 u90 90) u96 96),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1420 u12 12),(R (R Z5789 u38 38) u102 102),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2624 113),(R Z7077 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R u15 Z622 15),(R Z5430 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z6088,Z1817,Z1817⟩,⟨Z2871,Z7706,Z2871,Z2871⟩,Z3873⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5507,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2121,Z6402,Z2121,Z2121⟩,Z3093,Z4685⟩,⟨⟨(R u24 Z1188 24),Z5671,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2367,(R Z6710 u118 118),Z2367,Z2367⟩,(R u63 Z3266 63),(R (R Z4845 u48 48) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19707 ok19707)
