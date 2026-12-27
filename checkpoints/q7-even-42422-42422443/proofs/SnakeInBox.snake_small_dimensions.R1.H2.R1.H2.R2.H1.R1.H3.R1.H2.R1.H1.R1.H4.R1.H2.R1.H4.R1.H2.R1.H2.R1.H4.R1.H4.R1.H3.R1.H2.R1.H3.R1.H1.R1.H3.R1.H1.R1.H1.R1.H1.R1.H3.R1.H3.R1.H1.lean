import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s34019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 972888579582279692) (lf 57349)) (node (lf 1564815) (lf 131951059927056) (lf 118760812675146) (lf 1564815)) (node (lf 57729259986953) (lf 14630715482) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250187) (lf 1044916484390510612) (lf 16846250187) (lf 16846250187))) (node (node (lf 900799099506311300) (lf 3342709) (lf 990910675210174484) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 13422362648) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192721) (lf 8265006136212335362102) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664576181) (lf 107757508788287) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9346855575561) (lf 1080971123422527516) (lf 118759201669170) (lf 9346855575561)) (node (lf 101167217918100) (lf 119857237147676) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139091) (lf 8855401035659521736776) (lf 138003542139091) (lf 138003542139091)) (node (lf 974943) (lf 14497079404) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598984) (lf 1008911880586788928) (lf 107759387836476) (lf 10330428900450345598984)) (node (lf 855786745484361882) (lf 109963242962996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 860288693024784392) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 990866690986704904) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3342675) (lf 6789167512429386874900) (lf 1335431)) (node (lf 15100813469) (lf 837748701165731856) (lf 1098997070428012626) (lf 15100813469)) (node (lf 58829979639883) (lf 1135009372356165678) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449731119) (lf 91265841102886) (lf 7449731119) (lf 7449731119))) (node (node (lf 11476770955) (lf 3539327) (lf 882796790993616934) (lf 11476770955)) (node (lf 16174817425) (lf 1008905279020367896) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222074355730) (lf 1135039059707428918) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 111057050353734) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 688195) (lf 909828284765143096) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 1135006072613273628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 8043744299713359953998) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 134148204101727) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 127557845188668) (lf 12550627467)) (node (lf 516155) (lf 131953610063926) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 860268902083624972) (lf 7047258181) (lf 7047258181)) (node (lf 3211559) (lf 909801896888844296) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3342685) (lf 8117396136133673811988) (lf 4630683653)) (node (lf 1324087980348203014) (lf 8265069165716397735952) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 13624713357) (lf 8855274923874838855732) (lf 13624713357) (lf 13624713357)) (node (lf 13577380161132323242064) (lf 105014769844266) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731940491) (lf 1008895936393117712) (lf 118758396756006) (lf 9731940491)) (node (lf 133603213631667) (lf 927851479636181016) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 8855337980866691924032) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710125199416) (lf 1044946171204460618) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 83417800140907063963435012) (lf 927848737299611694) (lf 118759604404280) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 1135017067729715228) (lf 31339772813337) (lf 31339772813337)) (node (lf 1135030266232520860) (lf 1008923970718318676) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3195139) (lf 8559955857719852957704) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230805) (lf 810727101253746704) (lf 1098986069003206724) (lf 121506572230805)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 945860934504169484) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 666609714691473420) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 9002893894868871446548) (lf 10134560903)) (node (lf 1342130966160039946) (lf 1135030261064138768) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 100949364644900102929432590) (lf 8855364995867386429492) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662515) (lf 122610043519032) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 10469531676) (lf 8560172049193664806954) (lf 5301739535)) (node (lf 7852171315) (lf 1008926169741606936) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568621101206) (lf 1008911877701107776) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9298289549712696230074) (lf 7248535632) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691175955) (lf 1008906383028650038) (lf 9002956965054864048184) (lf 3691175955)) (node (lf 12886417590) (lf 1080949680529866780) (lf 12886417590) (lf 12886417590)) (node (lf 141302345474265) (lf 1008926171352268890) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195149) (lf 828737102253850632) (lf 3195149) (lf 3195149))) (node (node (lf 221199) (lf 8043483056850111528976) (lf 127550328799302) (lf 221199)) (node (lf 15369543813) (lf 131955220676686) (lf 15369543813) (lf 15369543813)) (node (lf 132506789388489) (lf 860288693830090772) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178821) (lf 972878683977482252) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 1044912086343876620) (lf 90119)) (node (lf 2214830105) (lf 7084360451406527102992) (lf 1098993765584617552) (lf 2214830105)) (node (lf 57729796874249) (lf 16913268832) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639371844329750628) (lf 1098983322371915796) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 109960827576452) (lf 3449251) (lf 990873289130475540) (lf 109960827576452)) (node (lf 16040452267) (lf 14630469656) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771728) (lf 8265042165009354391606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554908754100) (lf 945863680263340100) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10035389081661512728584) (lf 12215148598) (lf 972885283597484082) (lf 10035389081661512728584)) (node (lf 134152566751380) (lf 16912711708) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003542139035) (lf 1135026966287302728) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105583) (lf 134154915053663) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 113262784577614) (lf 7248330812) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 123157382692916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 74773166604296) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 882780298453483528) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3408215) (lf 801722101559345172) (lf 1335443)) (node (lf 1008911880453062800) (lf 864770298930003984) (lf 1098999269853921372) (lf 1008911880453062800)) (node (lf 12175328513094792527882) (lf 8265123225404600696878) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 860285396771553322) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 107212047581200) (lf 91266713354278) (lf 11476885643)) (node (lf 32439284424723) (lf 864791188308672536) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605361344659) (lf 1135017069742981178) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 14967046214) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 14631067738) (lf 1044936275599523896) (lf 12013723795)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839366271999406669852) (lf 1135024767666667598) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8657969249) (lf 7231754255613330292744) (lf 8657969249) (lf 8657969249))) (node (node (lf 1286173) (lf 1008926174237950042) (lf 107757508804676) (lf 1286173)) (node (lf 1564859) (lf 109963645616186) (lf 1564859) (lf 1564859)) (node (lf 893029) (lf 860280996711710732) (lf 893029) (lf 893029)) (node (lf 3244331) (lf 990866690986868744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 882786895388966932) (lf 13221568645)) (node (lf 100617059360903) (lf 1008885487811330064) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 864790090139303988) (lf 120959836651660) (lf 120959836651660)) (node (lf 17248952553) (lf 97862910869554) (lf 17248952553) (lf 17248952553))) (node (node (lf 1155211) (lf 107212852920344) (lf 7231952432688632627242) (lf 1155211)) (node (lf 8929043885775664726162) (lf 1080973869248479256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12544200348022960848916) (lf 7896134310629814681664) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8255266907) (lf 1098989367538212938) (lf 8255266907) (lf 8255266907))) (node (node (lf 99516339626117) (lf 1008913530592428078) (lf 1098979471933358136) (lf 99516339626117)) (node (lf 66524279136281) (lf 8855364982673246896156) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 1080987063388209236) (lf 778327) (lf 778327)) (node (lf 3260675) (lf 8560036922513145774088) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 79170474541072) (lf 990910678431400004) (lf 121506840682637)) (node (lf 680003) (lf 113263120072776) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 122610043158540) (lf 16040911015) (lf 16040911015)) (node (lf 3326265) (lf 972858892767887372) (lf 3326265) (lf 3326265)))) (node (node (node (lf 747680011046158471) (lf 3244397) (lf 909808493958610964) (lf 747680011046158471)) (node (lf 15772016811) (lf 10469212184) (lf 15772016811) (lf 15772016811)) (node (lf 1071978770998050958) (lf 138550545383476) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 107758515421244) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 1044928579018293290) (lf 5301723143)) (node (lf 64325524332597) (lf 123153356161048) (lf 64325524332597) (lf 64325524332597)) (node (lf 123159866687688) (lf 927851480038883400) (lf 123159866687688) (lf 123159866687688)) (node (lf 140754468946164) (lf 118761349439570) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 1098997068683182136) (lf 12282159239)) (node (lf 33539064487963) (lf 102266258800686) (lf 33539064487963) (lf 33539064487963)) (node (lf 9445746397716005191840) (lf 1135039062526001248) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326221) (lf 828737103596027912) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 1134992877668237328) (lf 127557845188678) (lf 1319067)) (node (lf 47834057990151) (lf 14630469716) (lf 47834057990151) (lf 47834057990151)) (node (lf 128108541542600) (lf 1004410478975811604) (lf 128108541542600) (lf 128108541542600)) (node (lf 3293509) (lf 9002839847275296391180) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518817189505810874372) (lf 3244369) (lf 990910674673303564) (lf 9518817189505810874372)) (node (lf 2214797329) (lf 8264952072126085890064) (lf 134154915053648) (lf 2214797329)) (node (lf 128106595131529) (lf 6715425586424339398702) (lf 128106595131529) (lf 128106595131529)) (node (lf 200118431989860) (lf 860285396503117862) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 5033271307) (lf 3219847) (lf 801731997163995174) (lf 5033271307)) (node (lf 131403384971431) (lf 2064408) (lf 131403384971431) (lf 131403384971431)) (node (lf 63228026200147) (lf 8855364996966898057270) (lf 63228026200147) (lf 63228026200147)) (node (lf 2023543) (lf 990899676537126980) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 12482797626) (lf 118759201833010) (lf 10805715081)) (node (lf 65424767508531) (lf 6715425576528734748700) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003407790235) (lf 1080973869785677896) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 120953527591004) (lf 2056431) (lf 2056431))) (node (node (lf 3959644171) (lf 1080977173353726030) (lf 115454224498748) (lf 3959644171)) (node (lf 35738221977629) (lf 102266795671606) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 945830694914506760) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 972885280778911752) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3359067) (lf 9002812830075578630164) (lf 872488965)) (node (lf 19596214276) (lf 1135012668877832208) (lf 19596214276) (lf 19596214276)) (node (lf 15772278987) (lf 7084369478396991160372) (lf 15772278987) (lf 15772278987)) (node (lf 16040911023) (lf 882798991828877354) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155085) (lf 878301992559493136) (lf 882796793678037030) (lf 1155085)) (node (lf 11289920813158069854226) (lf 138550947823640) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089990970752647314) (lf 8265123232001670463546) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 7248535622) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14161436819) (lf 16107044931) (lf 882806687403638840) (lf 14161436819)) (node (lf 135801968418983) (lf 7600923335263932383260) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 1135026966689955918) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050849) (lf 630578721870413832) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 1080987068958376032) (lf 1098986069003124804) (lf 51129237020685)) (node (lf 70922862567481) (lf 131953878499386) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443580645) (lf 882810539720867852) (lf 16443580645) (lf 16443580645)) (node (lf 3457327) (lf 9002956938666584981512) (lf 3457327) (lf 3457327)))) (node (node (node (lf 882786900221427845) (lf 3539297) (lf 118757188403220) (lf 882786900221427845)) (node (lf 1035927981531652258) (lf 8265105194513416765456) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14765555852) (lf 1135012671293751348) (lf 14765555852) (lf 14765555852)) (node (lf 7852679251) (lf 105015306715186) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 105564055535640) (lf 828755797172748330) (lf 10537279629)) (node (lf 33538930286643) (lf 1008919572671741976) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248672278) (lf 927847084408291392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599019) (lf 14496292944) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 909828287046959160) (lf 98966046916740)) (node (lf 66524816023577) (lf 138548934770716) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 981902374564741206) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 765686708812726280) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084564) (lf 79172890460176) (lf 9003002007648207601732) (lf 990879889489084564)) (node (lf 1613893) (lf 123158724870216) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 105012756578316) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277117) (lf 747674509326467084) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 118757188567060) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 927827290380009496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434569) (lf 8265123228703135580212) (lf 62127843434569) (lf 62127843434569)) (node (lf 66528306159701) (lf 14497079356) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 927848736091652124) (lf 118758665191466) (lf 13892722831)) (node (lf 4094074901) (lf 98966515908636) (lf 4094074901) (lf 4094074901)) (node (lf 15034163400) (lf 8855365006862502707272) (lf 15034163400) (lf 15034163400)) (node (lf 140754468896988) (lf 115461539594322) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 13745439023113) (lf 981886984287633466) (lf 1044936275868319800) (lf 13745439023113)) (node (lf 32439015923739) (lf 11677630510) (lf 32439015923739) (lf 32439015923739)) (node (lf 942181) (lf 105014769737770) (lf 942181) (lf 942181)) (node (lf 3490065) (lf 8560117987306438590472) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 102264245534736) (lf 945866977925791818) (lf 1826977)) (node (lf 98531217821732469624815622) (lf 2064468) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 105013293219860) (lf 7449976939) (lf 7449976939)) (node (lf 3227975) (lf 1044912086343712780) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 6789149498030877360148) (lf 1335429)) (node (lf 6509830161) (lf 819734302656217104) (lf 127550597431376) (lf 6509830161)) (node (lf 127556839309448) (lf 8264961095818015064110) (lf 127556839309448) (lf 127556839309448)) (node (lf 7584211047) (lf 882796792805621798) (lf 7584211047) (lf 7584211047))) (node (node (lf 5033385995) (lf 3408255) (lf 828753596270444582) (lf 5033385995)) (node (lf 1974447) (lf 95665565057048) (lf 1974447) (lf 1974447)) (node (lf 102158438020456222141603906) (lf 981884782378696758) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 107759388057668) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422724115) (lf 13087801408) (lf 990910677223440434) (lf 3422724115)) (node (lf 65424633258023) (lf 810733700471226396) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1008919572671791182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 127550597431391) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 123156241842260) (lf 7248412732) (lf 12550643867)) (node (lf 1423171021246464028) (lf 12214501430) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 8929278100447367282850) (lf 1044909887320743944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 118756383178760) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 7453313349478921994260) (lf 1409392645)) (node (lf 160535408967684) (lf 900799098364952592) (lf 160535408967684) (lf 160535408967684)) (node (lf 15772246155) (lf 819754096281436212) (lf 15772246155) (lf 15772246155)) (node (lf 62129856946281) (lf 945860936517435434) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206973497100812292) (lf 927848735286345744) (lf 91266713518118) (lf 1206973497100812292)) (node (lf 133602945179827) (lf 1008911876090232856) (lf 133602945179827) (lf 133602945179827)) (node (lf 51132995624981) (lf 7600959383852160712768) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515496) (lf 111057050402890) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 2064547) (lf 8560172056890246201400) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1135012669683138588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 1080977168320561230) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 666607517010395144) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127537679366701088780) (lf 131952335061104) (lf 118760409792580) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 113262583201856) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 909832137485139980) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 1098997065461956616) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 882786896194338836) (lf 4764803079)) (node (lf 32438747488267) (lf 8855419019271705673744) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523106831) (lf 8855337974269622157364) (lf 44535523106831) (lf 44535523106831)) (node (lf 7718199347) (lf 105015709057080) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286285) (lf 123158389325848) (lf 93465736609834) (lf 1286285)) (node (lf 4094074931) (lf 119852807913496) (lf 4094074931) (lf 4094074931)) (node (lf 135804250415255) (lf 138551350689856) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846315707) (lf 122610311200848) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677910035) (lf 864791194952532022) (lf 101162318168120) (lf 1677910035)) (node (lf 105565532897460) (lf 1135026963334512668) (lf 105565532897460) (lf 105565532897460)) (node (lf 12986944728738600452128) (lf 1135030265761759318) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227913) (lf 7231925392399170682888) (lf 3227913) (lf 3227913))) (node (node (lf 270359) (lf 7084252365015470014480) (lf 111056043720774) (lf 270359)) (node (lf 11953940565910645915652) (lf 13825114190) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044900) (lf 860280997248581652) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473729) (lf 828739301277106188) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143287027277828) (lf 3506545) (lf 1098959680724140052) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 12080021528) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 1135009372893036598) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724918087124272185396) (lf 7248535612) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 13892706439) (lf 981874339434151964) (lf 828760195219259442) (lf 13892706439)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 104575551798932480008470554) (lf 1008916274136907848) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056863) (lf 120960775348316) (lf 1056863) (lf 1056863))) (node (node (lf 84626873552489231146975240) (lf 1080966176089964602) (lf 107757508788284) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 16912859182) (lf 102816351084699) (lf 102816351084699)) (node (lf 876611) (lf 115461539487826) (lf 876611) (lf 876611)) (node (lf 3375385) (lf 74771488800776) (lf 3375385) (lf 3375385))) (node (node (lf 1826971) (lf 9664364560) (lf 111057922818122) (lf 1826971)) (node (lf 57729259987013) (lf 14362280022) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 945837291984273428) (lf 8255266859) (lf 8255266859)) (node (lf 3539273) (lf 9002893890470824935436) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 945832893065330700) (lf 90117)) (node (lf 1826959) (lf 9664659472) (lf 118761349333072) (lf 1826959)) (node (lf 57729796874309) (lf 16913219674) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250155) (lf 105013293449236) (lf 16846250155) (lf 16846250155))) (node (node (lf 900799099506311300) (lf 3252619) (lf 118757188796436) (lf 900799099506311300)) (node (lf 11142328850567594819598) (lf 13825064984) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12396716473473078771784) (lf 864791192066850870) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 139104664461493) (lf 107764957970500) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361882121) (lf 11678277678) (lf 97863783120946) (lf 44531361882121)) (node (lf 134152768102578) (lf 123155772080156) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439131) (lf 8265123239698251857992) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 14496399455) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10330428900450345582600) (lf 1080969474624847936) (lf 5369282620) (lf 10330428900450345582600)) (node (lf 1126004372998078634) (lf 113261777895476) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 105012487749640) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 1044909887320457224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3424597) (lf 765693305882492948) (lf 1597575)) (node (lf 12953329809) (lf 1135009370342899728) (lf 9003002015344788996178) (lf 12953329809)) (node (lf 50033081278475) (lf 8043681231726390607918) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 1004423674323501094) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624254603) (lf 89619861889040) (lf 909818389160493094) (lf 13624254603)) (node (lf 131954281660560) (lf 1080962874132037656) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361377491) (lf 7379562422871689527354) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 6375997510) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 14362632278) (lf 101160438956088) (lf 10403094675)) (node (lf 101717107957927) (lf 8043600157037493141532) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398294557) (lf 8265105228598277226574) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 5460866824533992112136) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111115) (lf 1008923975214694486) (lf 14496399420) (lf 14698111115)) (node (lf 516151) (lf 12214796342) (lf 516151) (lf 516151)) (node (lf 860261) (lf 666609717040283660) (lf 860261) (lf 860261)) (node (lf 3227943) (lf 972888579313844232) (lf 3227943) (lf 3227943)))) (node (node (node (lf 565253) (lf 3318163) (lf 8560117993903508357140) (lf 565253)) (node (lf 1324114368627269638) (lf 8855364976076177129488) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 14832722061) (lf 1135009372758818868) (lf 14832722061) (lf 14832722061)) (node (lf 13577380161132323209296) (lf 93465736896554) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 801734196187250730) (lf 9731940491)) (node (lf 133603213598867) (lf 109956800512024) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 900825486644019264) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056315) (lf 111063493083210) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840614172431630340) (lf 107214061338670) (lf 990893079265853496) (lf 83418980840614172431630340)) (node (lf 66524279136309) (lf 7896134290838605381660) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 1008926169741606996) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 9002677715489687502856) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230797) (lf 819734300642705424) (lf 972892981386952772) (lf 121506572230797)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 945832893937762316) (lf 16040927463) (lf 16040927463)) (node (lf 3506487) (lf 7231790286609372577804) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 81369229738004) (lf 11208302727)) (node (lf 1342130966965346314) (lf 1080943083460100112) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131405532717199) (lf 1135020367875260468) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 105015709368376) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 13087506460) (lf 909820588586516522) (lf 3154239499)) (node (lf 64324987412501) (lf 1080983764853276696) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951382) (lf 1135030264285364288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245789) (lf 134153237332048) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838921751) (lf 1008913531129298998) (lf 990910677626093624) (lf 5838921751)) (node (lf 12886417588) (lf 138548935065628) (lf 12886417588) (lf 12886417588)) (node (lf 123709890961569) (lf 1135030266030194778) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 7231952413996934955016) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 8264843985735028801552) (lf 7248412742) (lf 188431)) (node (lf 1026930679425286276) (lf 13825409102) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080992019110461640) (lf 105013293056020) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195205) (lf 8117396131735627300876) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 76973062357004) (lf 155655)) (node (lf 2214830097) (lf 7379508356586416799760) (lf 120960775323728) (lf 2214830097)) (node (lf 12101532530700077006856) (lf 16107110512) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1639371844329750628) (lf 1098959680724262932) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1138699) (lf 3506553) (lf 9003001981259928535060) (lf 1138699)) (node (lf 11745419407) (lf 15033171992) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078722576) (lf 8855337975369133785142) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 134706416615604) (lf 118760409915460) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 9731956873) (lf 12214362166) (lf 9002893911361545863218) (lf 9731956873)) (node (lf 134152768102548) (lf 6641611578635998052380) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407855819) (lf 8855446071655795523656) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105567) (lf 134155385634932) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 963883583041880142) (lf 111056043720764) (lf 3959660571)) (node (lf 35738222026805) (lf 131953475846196) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 909832137216704520) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 7453367386077380771848) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1597587) (lf 3424599) (lf 7231925398996240449556) (lf 1597587)) (node (lf 1368227) (lf 8265006115321614434320) (lf 127557845221480) (lf 1368227)) (node (lf 12175328519691862294538) (lf 981880384332185646) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 860288695306485802) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624369291) (lf 734172510832263184) (lf 882796791798988838) (lf 13624369291)) (node (lf 63225878470707) (lf 981884780365135896) (lf 63225878470707) (lf 63225878470707)) (node (lf 1089990970954113218) (lf 1008908577555513402) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1112522164304265398) (lf 120952655151174) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 14631329882) (lf 101162318004280) (lf 14161207443)) (node (lf 135802102669479) (lf 837755300651417628) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567305453124927516) (lf 8265123242996786741326) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8657969217) (lf 630578719991365640) (lf 8657969217) (lf 8657969217))) (node (node (lf 33537319477269) (lf 1008926176385433690) (lf 118760409710660) (lf 33537319477269)) (node (lf 1564855) (lf 113262180548666) (lf 1564855) (lf 1564855)) (node (lf 7852564549) (lf 860285394758287372) (lf 7852564549) (lf 7852564549)) (node (lf 3309867) (lf 1044909887320621064) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 81368558567444) (lf 10000375941)) (node (lf 127005875364007) (lf 1080943082922999824) (lf 127005875364007) (lf 127005875364007)) (node (lf 13557596300) (lf 8265006135112823734324) (lf 13557596300) (lf 13557596300)) (node (lf 140753663541480) (lf 118760075051058) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940485) (lf 1335320) (lf 7453313361573549899818) (lf 9731940485)) (node (lf 8929061900174174208146) (lf 113255335444504) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12544308438262509879316) (lf 8043708263219759530048) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8255266875) (lf 115461539381328) (lf 8255266875) (lf 8255266875))) (node (node (lf 810733704834072708) (lf 1080971124630487086) (lf 909828285167910968) (lf 810733704834072708)) (node (lf 35737953542169) (lf 927827293198991388) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 138553498271828) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 6789167505832317108232) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 981863889643962384) (lf 1044953873959944260) (lf 121506572181645)) (node (lf 1614019) (lf 13422461000) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1004423672578670604) (lf 16577781927) (lf 16577781927)) (node (lf 3359035) (lf 8117234002149041668108) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3260781) (lf 972888580119150612) (lf 1122313)) (node (lf 12550758539) (lf 783712100156669976) (lf 12550758539) (lf 12550758539)) (node (lf 130856783569038) (lf 8043744285419708792884) (lf 130856783569038) (lf 130856783569038)) (node (lf 16309182643) (lf 5369225276) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 93465736773674) (lf 5301985295)) (node (lf 3825639445) (lf 131949449314328) (lf 3825639445) (lf 3825639445)) (node (lf 15034163414) (lf 7896134315027861192776) (lf 15034163414) (lf 15034163414)) (node (lf 1153060609606975708) (lf 990907379560972370) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 8560280143281303289912) (lf 14429642887)) (node (lf 67624059232307) (lf 105564793733166) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564941984) (lf 138554572210288) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 7748461248061741924360) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 95667175669776) (lf 14496399430) (lf 1319063)) (node (lf 98531217821735768226848834) (lf 15033172052) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131957033582792) (lf 81370236370964) (lf 131957033582792) (lf 131957033582792)) (node (lf 3342661) (lf 882782497342455820) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1044953870201847820) (lf 1106053)) (node (lf 4362346521) (lf 8855247882485865283600) (lf 1044956066809086032) (lf 4362346521)) (node (lf 128107668906121) (lf 7379508373079091216430) (lf 128107668906121) (lf 128107668906121)) (node (lf 200118633341028) (lf 860288695038050342) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 2885804043) (lf 3416479) (lf 828753594928267302) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 810743593928343576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 1008906378532257846) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147507) (lf 1004423676336767044) (lf 8121147507) (lf 8121147507))) (node (node (lf 720655664502898824) (lf 13087752250) (lf 1044932977064804402) (lf 720655664502898824)) (node (lf 31339772698647) (lf 7084360458003596869660) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 1135039060915388488) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 122610311331932) (lf 2056415) (lf 2056415))) (node (node (lf 6107389979) (lf 117660831105108) (lf 14496170044) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 105565330604086) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1925283) (lf 118756383383560) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 8560172030501967134728) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 828743699323617300) (lf 1409359877)) (node (lf 19596607540) (lf 7600959357463881646096) (lf 19596607540) (lf 19596607540)) (node (lf 13893197963) (lf 7379517383576880857140) (lf 13893197963) (lf 13893197963)) (node (lf 16040714415) (lf 909832139498405930) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559947) (lf 837759150552727568) (lf 91264834388006) (lf 15944059559947)) (node (lf 11289920815357093109778) (lf 927847081589604376) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8929206034056095482002) (lf 981886981401952314) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122617) (lf 134148203995206) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1220629) (lf 1335416) (lf 7748515317645549535288) (lf 1220629)) (node (lf 7010591510958326464662) (lf 864776895999770652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 8855446074954330406990) (lf 16980353243) (lf 16980353243)) (node (lf 17249050817) (lf 6789068426640514777096) (lf 17249050817) (lf 17249050817))) (node (node (lf 51131384569877) (lf 123156242038880) (lf 909834882237677636) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 12483231802) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 882782499154460684) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 990910674404868104) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1044916484390223892) (lf 1105927)) (node (lf 1035923583015338118) (lf 8855401004873196158992) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 7600959377255090946100) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 97863783407666) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187981) (lf 113260637044760) (lf 93463186473002) (lf 1187981)) (node (lf 3825639475) (lf 1080977167783411736) (lf 3825639475) (lf 3825639475)) (node (lf 12618104422856248573974) (lf 1135020368680566848) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599003) (lf 14967046224) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733704834072708) (lf 1080962877555081268) (lf 118759604486200) (lf 810733704834072708)) (node (lf 11511056563710617616408) (lf 8043744272225569259548) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1827023) (lf 1135026967226826838) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 972870987127537672) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489084556) (lf 138548128972816) (lf 1044942872938086468) (lf 990879889489084556)) (node (lf 11953940565910847266882) (lf 131954818023496) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 66528037642341) (lf 76973062479884) (lf 66528037642341) (lf 66528037642341)) (node (lf 3350935) (lf 972868788372684812) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 990873288056635412) (lf 9739988966106397196292)) (node (lf 1400973) (lf 1008892084880637976) (lf 1400973) (lf 1400973)) (node (lf 44535523123217) (lf 1135026964945125428) (lf 44535523123217) (lf 44535523123217)) (node (lf 66528306045013) (lf 14967046204) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 89620667334684) (lf 828760191998033970) (lf 11745222795)) (node (lf 7852236853) (lf 100066027552796) (lf 7852236853) (lf 7852236853)) (node (lf 1794139) (lf 927851482454802504) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 115455969452114) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301641) (lf 981891933633462330) (lf 9003056044246666379320) (lf 31337759301641)) (node (lf 67623924949035) (lf 123156980039726) (lf 67623924949035) (lf 67623924949035)) (node (lf 876647) (lf 105015306608690) (lf 876647) (lf 876647)) (node (lf 3522833) (lf 828737105475076104) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 105562780467216) (lf 118760812445770) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 119861129461846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255283307) (lf 81370236452884) (lf 8255283307) (lf 8255283307)) (node (lf 3260743) (lf 882782498147827724) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 747678909252026388) (lf 1597573)) (node (lf 6510092321) (lf 8264961079325340647440) (lf 1099005860212703312) (lf 6510092321)) (node (lf 127557845983368) (lf 819750797746552878) (lf 127557845983368) (lf 127557845983368)) (node (lf 7584211023) (lf 105014501097510) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3441023) (lf 972878685722312742) (lf 5033517067)) (node (lf 1581201) (lf 819754091852234776) (lf 1581201) (lf 1581201)) (node (lf 102157552558725185994768402) (lf 8855446061760190873654) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896951) (lf 1098986074036666436) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 13423370312) (lf 118759202062386) (lf 5570207763)) (node (lf 65424633258007) (lf 8043591149838238384156) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956382669815962) (lf 1080977167783460942) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 1099005865245966440) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 123158389325908) (lf 134148203872316) (lf 14698127515)) (node (lf 1423172670715232284) (lf 117659958689846) (lf 1423172670715232284) (lf 1423172670715232284)) (node (lf 1876069) (lf 105012488142856) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 1044909887320539144) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3244381) (lf 828743700665794580) (lf 106501)) (node (lf 1368103) (lf 1135017066924408848) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1135007173735530548) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722695761) (lf 118760074985514) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1206980094371930122) (lf 107212048072720) (lf 1098969576328790054) (lf 1206980094371930122)) (node (lf 102816485367955) (lf 1080969471201902616) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327135158341) (lf 900825484228100160) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 118760813355082) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46730922074117) (lf 2064451) (lf 882806689282687032) (lf 46730922074117)) (node (lf 9076653868811560468630) (lf 7600959364060951412764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1135039061318041678) (lf 15101304989) (lf 15101304989)) (node (lf 1157563658807279808) (lf 7748299118475156291592) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85837127663781805736280084) (lf 131954482544752) (lf 990899676335702084) (lf 85837127663781805736280084)) (node (lf 12953526433) (lf 12885590080) (lf 12953526433) (lf 12953526433)) (node (lf 7047274567) (lf 76971183169548) (lf 7047274567) (lf 7047274567)) (node (lf 3277107) (lf 1044909887589253128) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 7748515297854340235284) (lf 4764852231)) (node (lf 58827831894059) (lf 981863891657768976) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 1135017069340327988) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 105015709139000) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 131952334995480) (lf 7453367404769078444074) (lf 1171471)) (node (lf 33538661834773) (lf 123151745450008) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568621101266) (lf 8043744292016778559552) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16846250203) (lf 127550328922192) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 927848737836482614) (lf 1098979471933440056) (lf 1677910023)) (node (lf 105565532897460) (lf 8855446047466539712540) (lf 105565532897460) (lf 105565532897460)) (node (lf 12987084341976450695200) (lf 1080981566367072342) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293449) (lf 972875385174114312) (lf 3293449) (lf 3293449))) (node (node (lf 270351) (lf 7379400270195359711248) (lf 111057922768966) (lf 270351)) (node (lf 15369576645) (lf 117661569302606) (lf 15369576645) (lf 15369576645)) (node (lf 13282160193960349040712) (lf 1004396185324437524) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506497) (lf 7231952416195958210572) (lf 3506497) (lf 3506497)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 972892978165727252) (lf 110510650499207)) (node (lf 61026049810471) (lf 12214255640) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 7379562420672666271798) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434528969722038816768052) (lf 107758515437636) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13892968591) (lf 981891931620196380) (lf 9002839868166017318962) (lf 13892968591)) (node (lf 134702591025331) (lf 113260167282716) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 109959216529480) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 122610312216668) (lf 1007735) (lf 1007735))) (node (node (lf 10330320810210796666888) (lf 102265521111098) (lf 945863679390810172) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 100067638165556) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 12818677855) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3408153) (lf 909801896486076424) (lf 3408153) (lf 3408153))) (node (node (lf 1237135) (lf 117657408552976) (lf 1098989367538090058) (lf 1237135)) (node (lf 40136939708425) (lf 16913186902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 76971183226892) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3440975) (lf 118756651696140) (lf 155653)) (node (lf 8191210140627507527822) (lf 16912613392) (lf 1044950569250865232) (lf 8191210140627507527822)) (node (lf 44535120437257) (lf 131956428636256) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 81371108990996) (lf 15772246187) (lf 15772246187))) (node (node (lf 109960357789828) (lf 3375481) (lf 1098997066267262996) (lf 109960357789828)) (node (lf 11745452199) (lf 688152) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502259728) (lf 7600959378354602573878) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 138554908754148) (lf 107758515519556) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10035172900632860393480) (lf 12080144436) (lf 1098976173398392882) (lf 10035172900632860393480)) (node (lf 1098979476296319124) (lf 131951865233436) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 8855419050058031251528) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 14967046252) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 105564055994432) (lf 14496088124) (lf 1269787)) (node (lf 1126004372998078618) (lf 12080283700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 882810539452432392) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 74774038937608) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3539285) (lf 9002776801278559600660) (lf 1204363)) (node (lf 15100813457) (lf 7379562399781945344016) (lf 1044956074325377116) (lf 15100813457)) (node (lf 12175328519692063694914) (lf 8265042160611307880494) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 105014501408806) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 89620667195420) (lf 91264834306086) (lf 11476787339)) (node (lf 1466419) (lf 98964099989528) (lf 1466419) (lf 1466419)) (node (lf 120410953375891) (lf 8855301948771138011194) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 115455096930374) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 14362001475) (lf 118759604322360) (lf 12013707411)) (node (lf 101717107957911) (lf 7084387479601361141788) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 8855401038958056620110) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 6789032397843495747592) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698373275) (lf 1008923977362178134) (lf 134154915053628) (lf 14698373275)) (node (lf 516143) (lf 16912924726) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 1004384090159480844) (lf 7852630117) (lf 7852630117)) (node (lf 3309863) (lf 945830694042075144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 828743702544842772) (lf 9463472261)) (node (lf 1324114369164140550) (lf 1135020365459341328) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14832672909) (lf 7379562419573154644020) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132188991568) (lf 105015306321970) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10537246859) (lf 1080953530431176720) (lf 9002812842170206535722) (lf 10537246859)) (node (lf 6863008549520194945170) (lf 981894675969933336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327672045589) (lf 1135017070145634368) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255332443) (lf 111057922941002) (lf 8255332443) (lf 8255332443))) (node (node (lf 83418980840616371454885892) (lf 963877534318641198) (lf 1044936275599605816) (lf 83418980840616371454885892)) (node (lf 35737953558553) (lf 8043708243428550230044) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 119854821228628) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 7231871349203642138632) (lf 3227907) (lf 3227907))) (node (node (lf 88521223348365) (lf 864770297587499024) (lf 8117513256112264724548) (lf 88521223348365)) (node (lf 581699) (lf 12885884992) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 118760074739724) (lf 16577798375) (lf 16577798375)) (node (lf 3522871) (lf 666609716033650700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 81371108786196) (lf 11208351879)) (node (lf 12550791339) (lf 1135039057157292048) (lf 12550791339) (lf 12550791339)) (node (lf 130856783569098) (lf 1008905279020630068) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577880243) (lf 1098983324787834936) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301723147) (lf 878297595318222876) (lf 972888581595545642) (lf 5301723147)) (node (lf 4094107701) (lf 119854821228568) (lf 4094107701) (lf 4094107701)) (node (lf 123709622509769) (lf 1135039060378517568) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719069) (lf 134148203995216) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 1044953873154637880) (lf 12282159251)) (node (lf 1531963) (lf 98967723868206) (lf 1531963) (lf 1531963)) (node (lf 1153045214564942040) (lf 1080983765390327898) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260685) (lf 828737102924939272) (lf 3260685) (lf 3260685))) (node (node (lf 778263) (lf 8855139796094808195088) (lf 134148203872326) (lf 778263)) (node (lf 47834058006599) (lf 16913121358) (lf 47834058006599) (lf 47834058006599)) (node (lf 131957033582820) (lf 882810540257738772) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227973) (lf 8560117989505461846028) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155659) (lf 3178833) (lf 1098955282677628940) (lf 155659)) (node (lf 4362346525) (lf 7600869285471334072336) (lf 127557845188688) (lf 4362346525)) (node (lf 128107668906181) (lf 16913399920) (lf 128107668906181) (lf 128107668906181)) (node (lf 1639371844329750628) (lf 1099000914557960212) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1812045835) (lf 3539321) (lf 9003056024455457079316) (lf 1812045835)) (node (lf 16040452263) (lf 16107044888) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 900819989085880374) (lf 1728595) (lf 1728595)) (node (lf 1135041812513980596) (lf 122610043617348) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731940489) (lf 13087719478) (lf 97861904154674) (lf 9731940489)) (node (lf 1499191) (lf 7379481341585722294300) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1008916275747618888) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105535) (lf 1044956066809110620) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 118760812396604) (lf 6107144219)) (node (lf 35738222026781) (lf 12080578612) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 105012487913480) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 882780299124572168) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 801722102901522452) (lf 7158066364012550996100)) (node (lf 1400995) (lf 8855301925681393827856) (lf 1099005860212736104) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1008901982096457774) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 105014769451050) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624500363) (lf 10939924496) (lf 972885282792177702) (lf 13624500363)) (node (lf 11289668611578937106450) (lf 1080963973643681816) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 981902380672499858) (lf 1080966172667183162) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 122610311200838) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12013756563) (lf 15033720928) (lf 1098979471933276216) (lf 12013756563)) (node (lf 135802102669463) (lf 1135009371148206108) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 8855419053356566134862) (lf 15101305051) (lf 15101305051)) (node (lf 8657838145) (lf 972854494452875272) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477261) (lf 1080983770423492698) (lf 1044942872669372484) (lf 33537319477261)) (node (lf 1564847) (lf 119859250413626) (lf 1564847) (lf 1564847)) (node (lf 958565) (lf 860288693293219852) (lf 958565) (lf 958565)) (node (lf 3359023) (lf 74774039101448) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 909808493555843092) (lf 13221601413)) (node (lf 127005875298439) (lf 138548129464336) (lf 127005875298439) (lf 127005875298439)) (node (lf 14765605004) (lf 8855301945472603127860) (lf 14765605004) (lf 14765605004)) (node (lf 1990771) (lf 122610043469874) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 1597464) (lf 828755795293700138) (lf 9731940485)) (node (lf 8929061901273685835922) (lf 963883575726948376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544308438262509764628) (lf 8265069192104676802624) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8255135803) (lf 115455096930384) (lf 8255135803) (lf 8255135803))) (node (node (lf 85771907383428) (lf 107214463991860) (lf 972888582535069752) (lf 85771907383428)) (node (lf 66524816023605) (lf 1008892084881096732) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843423) (lf 8265123247394833252438) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 765686707470549000) (lf 3293443) (lf 3293443))) (node (node (lf 720662262378037388) (lf 1008885487810838544) (lf 118760410021956) (lf 720662262378037388)) (node (lf 1663171) (lf 117661166649416) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996326) (lf 1044940126306500620) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3522875) (lf 9002677717688710758412) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13745036271623) (lf 3309933) (lf 9002920916466635718676) (lf 13745036271623)) (node (lf 15772115115) (lf 864776894657298456) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998050958) (lf 8265105214304626065460) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 12818448444) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 1098971775352045610) (lf 9731956875)) (node (lf 7852204085) (lf 138554572144664) (lf 7852204085) (lf 7852204085)) (node (lf 14564376776) (lf 8043708267617806041160) (lf 14564376776) (lf 14564376776)) (node (lf 140754468946140) (lf 1004423677276291154) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14429905047) (lf 107214866645050) (lf 990893080339775544) (lf 14429905047)) (node (lf 33539064422427) (lf 109962840309806) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564909216) (lf 105012756471820) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3440913) (lf 972878683709046792) (lf 3440913) (lf 3440913))) (node (node (lf 1319055) (lf 98965710602256) (lf 127550597431366) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 16107044948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957033566408) (lf 122605479182356) (lf 131957033566408) (lf 131957033566408)) (node (lf 3162439) (lf 76971183144972) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 118756651925516) (lf 1138821)) (node (lf 6509830169) (lf 1135006071807967248) (lf 120953527566416) (lf 6509830169)) (node (lf 127557845983428) (lf 8264952088618760306734) (lf 127557845983428) (lf 127557845983428)) (node (lf 1957999) (lf 105014501015590) (lf 1957999) (lf 1957999))) (node (node (lf 5033287691) (lf 3359103) (lf 7231952430489609371686) (lf 5033287691)) (node (lf 1581231) (lf 819750793317302296) (lf 1581231) (lf 1581231)) (node (lf 50033618214931) (lf 8855401025763917086774) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147495) (lf 1044942872669577284) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 12886237248) (lf 97863783284786) (lf 1204243)) (node (lf 65424767508519) (lf 7379508363183486566428) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 963883575726997582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 1098999268176199772) (lf 2056383) (lf 2056383))) (node (node (lf 10537361555) (lf 119857706909780) (lf 120952453726268) (lf 10537361555)) (node (lf 1423172670715281460) (lf 109963377180726) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1990851) (lf 122610043125768) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 9002893888271801679880) (lf 3195173) (lf 3195173)))) (node (node (node (lf 73733) (lf 3440987) (lf 7231952420594004721684) (lf 73733)) (node (lf 19596607492) (lf 8265042144118633463824) (lf 19596607492) (lf 19596607492)) (node (lf 15772377291) (lf 8264961099116549947444) (lf 15772377291) (lf 15772377291)) (node (lf 8855513644349823500462) (lf 105014769614890) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 864780748316999696) (lf 118758396444710) (lf 15944059559941)) (node (lf 102816619602099) (lf 105558753935384) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995625029) (lf 1135030263882711098) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 111056043720767) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29138736029715) (lf 983107) (lf 972885284000137272) (lf 29138736029715)) (node (lf 9076653869361651925158) (lf 8265006121918684200988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1008919574282502222) (lf 14832853149) (lf 14832853149)) (node (lf 17248952545) (lf 666607515668217864) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569869) (lf 123158389522528) (lf 972888583340376132) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 16912957498) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 105012756267020) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 1044953869933412360) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543577607) (lf 3228003) (lf 81371108704276) (lf 1543577607)) (node (lf 1035927981061849222) (lf 1135024763505917968) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139655) (lf 900818887158333492) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896947) (lf 105015708975160) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246853) (lf 113262784528408) (lf 93463857561642) (lf 10537246853)) (node (lf 31339638579221) (lf 113257751363608) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415315) (lf 981890277923520576) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980598971) (lf 120959097602128) (lf 16980598971) (lf 16980598971))) (node (node (lf 98966516703364) (lf 138550545244212) (lf 990893079265935416) (lf 98966516703364)) (node (lf 11511308765289750364184) (lf 8265123215508996046876) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1843297) (lf 8855446079352376918102) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 8560054936911655288840) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 85771570872336) (lf 9003056050843736145988) (lf 990878240020267148)) (node (lf 11953940559313576148996) (lf 13422755912) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 1098983321835044876) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 7231925394598193938444) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 1044916484390387732) (lf 9740205138888510980100)) (node (lf 1392780) (lf 1080949679992307736) (lf 1392780) (lf 1392780)) (node (lf 62128917192783) (lf 8855446060660679245876) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528305913909) (lf 127556167467068) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 107212853379100) (lf 828760193340211250) (lf 13892706443)) (node (lf 64325524299797) (lf 102265050841116) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398278219) (lf 1135020369217437768) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1098993770618060882) (lf 1056887) (lf 1056887))) (node (node (lf 18143619751945) (lf 1008908582051905594) (lf 1098979471933669432) (lf 18143619751945)) (node (lf 67623924883483) (lf 131953073193006) (lf 67623924883483) (lf 67623924883483)) (node (lf 942183) (lf 105015709261880) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 9002839845076273135624) (lf 3277077) (lf 3277077))) (node (node (lf 1269903) (lf 109960827043856) (lf 990902974870585418) (lf 1269903)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 7315742795) (lf 122605479264276) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 7748515293456293724172) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 9002758786880050085908) (lf 1138823)) (node (lf 10805813393) (lf 819734305072136208) (lf 134148204101712) (lf 10805813393)) (node (lf 1044953874296242312) (lf 1135007173332877358) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7584210991) (lf 909832139229970470) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3473791) (lf 8117396146029278461990) (lf 9597722763)) (node (lf 1974465) (lf 864790088797028376) (lf 1974465) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 1008906380142968886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986798647) (lf 1098986069003329604) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 13825761358) (lf 882806686598266936) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 8264952078723155656732) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 113257751412814) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 1099005860212703327) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 131954482479188) (lf 118761349333052) (lf 12550627475)) (node (lf 1564735) (lf 119858981978166) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 74774039224328) (lf 7315726437) (lf 7315726437)) (node (lf 3326245) (lf 74774039019528) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 7748461254658811691028) (lf 4630618117)) (node (lf 30239724199943) (lf 927820693713305616) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 7379535397975390371892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084153425) (lf 990896932791222314) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1206980094170578948) (lf 963877532305375248) (lf 990910676418134054) (lf 1206980094170578948)) (node (lf 133603213615283) (lf 105561169854488) (lf 133603213615283) (lf 133603213615283)) (node (lf 46734814781461) (lf 8043681241621995257920) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164280) (lf 122610043666506) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 46732801155093) (lf 2064579) (lf 9002893914660080746552) (lf 46732801155093)) (node (lf 1515577) (lf 900805693018800156) (lf 1515577) (lf 1515577)) (node (lf 139103322218653) (lf 138552290508878) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162371) (lf 972858892499451912) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 702640708586242064) (lf 1044942872669454404) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 117660629778496) (lf 17248559289) (lf 17248559289)) (node (lf 7047274535) (lf 105012756348940) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 9003056017858387312648) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 972885281584218132) (lf 4765048839)) (node (lf 1342104577880973322) (lf 8855446040869469945872) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 43435743043599) (lf 927840484922605620) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846332147) (lf 945860937456959544) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 131954482479128) (lf 882798990822244394) (lf 1140973579)) (node (lf 64325524299827) (lf 131948912214040) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917878962176150) (lf 8265123235300205346880) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16846250171) (lf 7248412735) (lf 16846250171) (lf 16846250171))) (node (node (lf 3691192343) (lf 107214598209590) (lf 972892980581646392) (lf 3691192343)) (node (lf 105565532897460) (lf 1008892086491807772) (lf 105565532897460) (lf 105565532897460)) (node (lf 106390194929471084095471648) (lf 1135039061854912598) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326217) (lf 8560090965708674318344) (lf 3326217) (lf 3326217))) (node (node (lf 778273) (lf 7600761199080276983824) (lf 14496170054) (lf 778273)) (node (lf 13490495621) (lf 119860592590926) (lf 13490495621) (lf 13490495621)) (node (lf 13282196222757368004680) (lf 860285395295158292) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522881) (lf 828739301948194828) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499205) (lf 3178869) (lf 8117513229723985657876) (lf 110510650499205)) (node (lf 11142112669538808283150) (lf 12482723864) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 53331750363153) (lf 7600923349557583544374) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724904574675183108148) (lf 909834889686761540) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7600842263877932630150) (lf 1008895937198424092) (lf 882803388063383602) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 10469670940) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 138551887560776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 127557845188703) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 105564055699520) (lf 118760409694268) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 102266661453876) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 860264503768612872) (lf 1892581) (lf 1892581)) (node (lf 3424537) (lf 74772159889416) (lf 3424537) (lf 3424537))) (node (node (lf 1564823) (lf 119856431841296) (lf 990910678834053194) (lf 1564823)) (node (lf 57729796874311) (lf 123159932829786) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943819) (lf 118760074805268) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 118756651614220) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 990868890010124300) (lf 548869)) (node (lf 1318945) (lf 6715425569931664982032) (lf 115455969345616) (lf 1318945)) (node (lf 57729259970569) (lf 15033368672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1126030764498567338) (lf 122605479493652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 109960827576454) (lf 3424633) (lf 8560280123490093989908) (lf 109960827576454)) (node (lf 11745452175) (lf 14362001432) (lf 11745452175) (lf 11745452175)) (node (lf 12396716465226540187664) (lf 8043681236124437119030) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1135041812513980596) (lf 945863686705791044) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10035389081661512728588) (lf 13087703092) (lf 882803388868755506) (lf 10035389081661512728588)) (node (lf 1098979476296319124) (lf 10469965852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 981894677983346760) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 134154915668084) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 1008916278633300040) (lf 127550328717372) (lf 1946378259)) (node (lf 1126004372998013082) (lf 119858847760436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 882780300131205128) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 1098953083654209544) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3359063) (lf 6789203541226405904404) (lf 1335435)) (node (lf 15101075617) (lf 7600923328666862616592) (lf 120960775454812) (lf 15101075617)) (node (lf 12175256455500754599946) (lf 900815591039369262) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 1098983323579875366) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624270987) (lf 1335363) (lf 118758396362790) (lf 13624270987)) (node (lf 32439284441139) (lf 138550545121304) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605092909203) (lf 1135012671696404538) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 14496292934) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 14362894422) (lf 990893079265771576) (lf 14161191059)) (node (lf 135802102669491) (lf 7379535384781250838556) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567305453124927572) (lf 963883578008715342) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8658034753) (lf 630578718649188360) (lf 8658034753) (lf 8658034753))) (node (node (lf 8043618171440365453450) (lf 1080981571400237142) (lf 127550597431356) (lf 8043618171440365453450)) (node (lf 1581247) (lf 105565599039546) (lf 1581247) (lf 1581247)) (node (lf 7315693637) (lf 860278797688422412) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 118756383260680) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 981863889644453904) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14765605060) (lf 7600923348458071916596) (lf 14765605060) (lf 14765605060)) (node (lf 16175194345) (lf 882810542271004722) (lf 16175194345) (lf 16175194345))) (node (node (lf 10537246859) (lf 1080971122617221136) (lf 828755793951522858) (lf 10537246859)) (node (lf 8929061901273753084066) (lf 1008916274136809496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135043605) (lf 927847081992372288) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255332411) (lf 1098989372571549770) (lf 8255332411) (lf 8255332411))) (node (node (lf 99516339626131) (lf 981891932828155950) (lf 101162318086200) (lf 99516339626131)) (node (lf 66524816023607) (lf 8265069172313467502620) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 138553095569492) (lf 778331) (lf 778331)) (node (lf 3252619) (lf 747672310303211528) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682645) (lf 900799095143333904) (lf 9002956971651933814852) (lf 121506840682645)) (node (lf 614467) (lf 16913006656) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 118756651819020) (lf 15638257831) (lf 15638257831)) (node (lf 3277113) (lf 7748299120674179547148) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 1098959680724058132) (lf 11208417415)) (node (lf 11745452171) (lf 138548129759248) (lf 11745452171) (lf 11745452171)) (node (lf 122059683872910) (lf 1080962874132299828) (lf 122059683872910) (lf 122059683872910)) (node (lf 16846315731) (lf 107764957872188) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154239495) (lf 878301993364799516) (lf 118758664962090) (lf 3154239495)) (node (lf 33538930286613) (lf 1080987063388209176) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866687688) (lf 138551350984768) (lf 123159866687688) (lf 123159866687688)) (node (lf 1153060609606975708) (lf 118761350226002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14429642899) (lf 1080971125167358006) (lf 118759604715576) (lf 14429642899)) (node (lf 33539064487979) (lf 100067235512366) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764448) (lf 1080987063925211232) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293453) (lf 7453313342881852227592) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 702640714760290320) (lf 120960775323718) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 14362001492) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461640) (lf 882786897200971796) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260741) (lf 828739304498331660) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 9002956940865608237068) (lf 548875)) (node (lf 6509830173) (lf 810727103401459728) (lf 14496399440) (lf 6509830173)) (node (lf 119310502109321) (lf 2064504) (lf 119310502109321) (lf 119310502109321)) (node (lf 200118633341034) (lf 860280998456541222) (lf 200118633341034) (lf 200118633341034))) (node (node (lf 2885787659) (lf 3187075) (lf 1098959680724369428) (lf 2885787659)) (node (lf 96218744414351) (lf 983064) (lf 96218744414351) (lf 96218744414351)) (node (lf 50033618231379) (lf 8265069186607118663734) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908639412) (lf 990899682979577924) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805715085) (lf 12483584058) (lf 909824986633027634) (lf 10805715085)) (node (lf 31339772796967) (lf 8264925057125391384604) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855771) (lf 1135030264822235208) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056439) (lf 120959097733212) (lf 2056439) (lf 2056439))) (node (node (lf 3959644179) (lf 1008919579315667022) (lf 1044946171204288572) (lf 3959644179)) (node (lf 33539064504349) (lf 16912908340) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990891) (lf 74773166686216) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 7748515291257270468616) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3490135) (lf 972875385979420692) (lf 1089541)) (node (lf 1466531) (lf 864770301345923088) (lf 1466531) (lf 1466531)) (node (lf 14698537163) (lf 6863008549512073887796) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 882810541734133802) (lf 16040911055) (lf 16040911055))) (node (node (lf 7453250302387237781643) (lf 878297594512916496) (lf 8560172046994641551398) (lf 7453250302387237781643)) (node (lf 11289920815357227335731) (lf 100063611633688) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1089988771729391762) (lf 138550948036666) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393785) (lf 127550328922182) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 14161240211) (lf 16107462768) (lf 882806686732550200) (lf 14161240211)) (node (lf 100617327796375) (lf 7379562406379015110684) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 981897976518230094) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249050865) (lf 8559919828922833928200) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537050976269) (lf 119854821228611) (lf 107759387852868) (lf 33537050976269)) (node (lf 1581121) (lf 123157785346106) (lf 1581121) (lf 1581121)) (node (lf 827461) (lf 105012756185100) (lf 827461) (lf 827461)) (node (lf 3440943) (lf 1098953083654373384) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 81369229656084) (lf 13221666949)) (node (lf 819750800901554310) (lf 8043744265628499492880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120959836651660) (lf 864790092555223092) (lf 120959836651660) (lf 120959836651660)) (node (lf 8255348851) (lf 1004423675128807474) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537279629) (lf 107214061027352) (lf 972878685990748202) (lf 10537279629)) (node (lf 1482805) (lf 981897974504865816) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8855365002464456196160) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 14497079376) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966516703378) (lf 1008905283517022260) (lf 8117477220718175928376) (lf 98966516703378)) (node (lf 66524279119897) (lf 1080949679992766492) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827035) (lf 8855419057754612645974) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 7231889363602151653384) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 1080943082922508304) (lf 1098997069488488516) (lf 8117288054694580748428)) (node (lf 1728707) (lf 119860189937736) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 1044912086343999500) (lf 1908841) (lf 1908841)) (node (lf 3244349) (lf 6789149493632830849036) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 945837291111841812) (lf 13745036271621)) (node (lf 15771984011) (lf 900805692213133336) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412361) (lf 1135024765921837108) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 6375997500) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 927831143905607708) (lf 990910676686569514) (lf 9731956871)) (node (lf 64325255864341) (lf 95667980976156) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 8265069196502723313736) (lf 123159866687688) (lf 123159866687688)) (node (lf 139105000128732) (lf 1044950569250971730) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 963870385950048390) (lf 963877535123947578) (lf 9003002001051137835064) (lf 963870385950048390)) (node (lf 67624059232299) (lf 113261375242286) (lf 67624059232299) (lf 67624059232299)) (node (lf 876645) (lf 105013293342740) (lf 876645) (lf 876645)) (node (lf 3457297) (lf 8117396129536604045320) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 100065222246416) (lf 1099005860212703302) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 983124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 1004413777510744084) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 118756651532300) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1044912086612508684) (lf 1204357)) (node (lf 4362346513) (lf 7084369458605781860368) (lf 1098999263142838352) (lf 4362346513)) (node (lf 118760746287240) (lf 1135006073821233198) (lf 118760746287240) (lf 118760746287240)) (node (lf 7584211051) (lf 882810541465698342) (lf 7584211051) (lf 7584211051))) (node (node (lf 2885902347) (lf 3383707) (lf 828753595599355942) (lf 2885902347)) (node (lf 1433745) (lf 1008901980485435416) (lf 1433745) (lf 1433745)) (node (lf 63228026183699) (lf 8265123229802647207990) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 107764958199876) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 12885450816) (lf 1098976173398556722) (lf 1543675923)) (node (lf 30239992635415) (lf 7600869292068403839004) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 981897974504915022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 1099000919389798492) (lf 2023663) (lf 2023663))) (node (node (lf 10537361547) (lf 119859854393428) (lf 127550328799292) (lf 10537361547)) (node (lf 1423172670715281436) (lf 113261912113206) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1990819) (lf 1004423672310235144) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 74772159971336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 828743699994705940) (lf 4630585349)) (node (lf 160535408967684) (lf 8855337954478412857360) (lf 160535408967684) (lf 160535408967684)) (node (lf 14698504331) (lf 8855256909476329340980) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 93464864358442) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 927831143100301328) (lf 118758396526630) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 981890277923356696) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045651) (lf 138550948331578) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621024313) (lf 111063492853834) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 29139004497941) (lf 1597560) (lf 8117450199120411656248) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 8855301932278463594524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 1135030265224888398) (lf 139103053766813) (lf 139103053766813)) (node (lf 17248952513) (lf 7231790284410349322248) (lf 17248952513) (lf 17248952513))) (node (node (lf 85835946946058649289785356) (lf 138553498820704) (lf 945863679390908484) (lf 85835946946058649289785356)) (node (lf 11806492703664705601568) (lf 109964048269376) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 134155989721284) (lf 76972189859852) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162419) (lf 118756383490056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 1098959680723976212) (lf 2617319431)) (node (lf 1400875) (lf 8265123208911926280208) (lf 1400875) (lf 1400875)) (node (lf 44535523139599) (lf 8265042163909842763828) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255332403) (lf 882810542673657912) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155205) (lf 119859854393368) (lf 1044928579018129450) (lf 1155205)) (node (lf 64325255864371) (lf 138552290164760) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 1080969471202066496) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 120952655151184) (lf 16846315739) (lf 16846315739))) (node (node (lf 1237015) (lf 878304194132918326) (lf 1044936275599687736) (lf 1237015)) (node (lf 106115288719541) (lf 981870488727535644) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450695248) (lf 1008923972329013334) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211529) (lf 6789203534629336137736) (lf 3211529) (lf 3211529))) (node (node (lf 990879889489035404) (lf 6641530507245635469328) (lf 1098986069003436100) (lf 990879889489035404)) (node (lf 97926681115941660810297348) (lf 16913072200) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 860278798225293332) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440961) (lf 801717704855011340) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143286557491204) (lf 3482023) (lf 81371108868116) (lf 9740205143286557491204)) (node (lf 1433647) (lf 11677319192) (lf 1433647) (lf 1433647)) (node (lf 53331750412305) (lf 1135030263480057908) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316468) (lf 12818677820) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 11745222791) (lf 963877533110681628) (lf 972878686527619122) (lf 11745222791)) (node (lf 7852171285) (lf 105563585773596) (lf 7852171285) (lf 7852171285)) (node (lf 104576584825608357357961290) (lf 981894675970031688) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1056879) (lf 120960776134748) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 1008913531397734458) (lf 107756837699644) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 11677925422) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 107764958093380) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 882780298319200264) (lf 3293461) (lf 3293461))) (node (node (lf 1564827) (lf 113259361976336) (lf 1044946171204337738) (lf 1564827)) (node (lf 44535120453701) (lf 131955757547606) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742763) (lf 945860935041040404) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 972885281047347212) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 6567806583544469602324) (lf 1204359)) (node (lf 12953329821) (lf 1135007171319611408) (lf 990910679370924114) (lf 12953329821)) (node (lf 1663051) (lf 837765193840148526) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 105014501179430) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403029131) (lf 3506559) (lf 828753598149492774) (lf 10403029131)) (node (lf 1974417) (lf 900818886352863256) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 1080963974181027894) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 111063492804678) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 13826023502) (lf 101159767867448) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 8855247889082935050268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817045) (lf 138552290213966) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445859000902036996286) (lf 134153237332076) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 16913031252) (lf 120960775323708) (lf 14698111123)) (node (lf 532543) (lf 123157516910646) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1098953083654496264) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 1098953083654291464) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3293533) (lf 972878684514353172) (lf 172037)) (node (lf 56628540203047) (lf 8043708236831480463376) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722117) (lf 837768492375031860) (lf 14832722117) (lf 14832722117)) (node (lf 13577312605488510992464) (lf 1004423674591936554) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1206980094371930116) (lf 981891930814890000) (lf 1044953871946678310) (lf 1206980094371930116)) (node (lf 102816619585683) (lf 138551350525976) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158293) (lf 8265042170506912530496) (lf 64327135158293) (lf 64327135158293)) (node (lf 13872528070710259417144) (lf 1004423676739420234) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 46732801187861) (lf 878301994572759086) (lf 101160439038008) (lf 46732801187861)) (node (lf 35737953558581) (lf 8043681221830785957916) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 981902372551442516) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 8117233999950018412552) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 9663873040) (lf 107759387934788) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 119859653066816) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927719) (lf 76972189941772) (lf 7449927719) (lf 7449927719)) (node (lf 3359031) (lf 6789068428839538032652) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3228009) (lf 8117450179329202356244) (lf 9597689991)) (node (lf 1342130966965370923) (lf 1008885489422041104) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 100949364644900102929465358) (lf 8265069185507607035956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662547) (lf 118760075100216) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 10940022812) (lf 972885283060613162) (lf 3154255887)) (node (lf 3557187605) (lf 981902372551442456) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061571222) (lf 8855446067257749012544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846119099) (lf 12818677840) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838675991) (lf 981891933365026870) (lf 8117513249515194957880) (lf 5838675991)) (node (lf 12416630964) (lf 1135030261869445148) (lf 12416630964) (lf 12416630964)) (node (lf 12987084341976450596896) (lf 8855446081551400173658) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3178765) (lf 9002812823478508863496) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 702640712344371216) (lf 120952453726278) (lf 221207)) (node (lf 125907571875973) (lf 123159127523406) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 1004400583371014164) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 828739302619283468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79174032212100) (lf 3277173) (lf 9002956945263654748180) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 12885426200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843385361) (lf 8043645207327418089526) (lf 62127843385361) (lf 62127843385361)) (node (lf 13724918087123332661300) (lf 909834883244310596) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 97861904072754) (lf 1187857)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 8265105225299742343240) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 127558315868264) (lf 974959) (lf 974959))) (node (node (lf 10330428896601853558792) (lf 963875884313002048) (lf 1044942872669356092) (lf 10330428896601853558792)) (node (lf 138001260044443) (lf 105565196386356) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 860268901815189512) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 118756383096840) (lf 3490073) (lf 3490073))) (node (node (lf 1826967) (lf 123154966773776) (lf 1044953874362597450) (lf 1826967)) (node (lf 44535120453641) (lf 131956025983066) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 909804095912099852) (lf 3244363) (lf 3244363)))))))
set_option maxRecDepth 524288 in
private def p34019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7642685343841e21440dd87878fbe1e1a992c21b26494d060c986cd091e13ea99fc6d50705157e2a2855e87c701241f1533d8b8e17a299dc6250c46166299cc5450e4a156c35c93379092221e4448886a66b151410785250ab54cce9998a7f068e29ea999c35106922e4a998cbbb177a123c5df4f2f9f063cbc0d78f40a65f171c2f2532d80c6488e023807ea3a3422c8e884bd244512be33584aea63f4c7c547532b832e03140e653298e5e1ba2993c5510d4a1382257c131095d4c962a2872d0ab64af41db5323831a123c27c5321879a18142cc438587520e1298fcbc5068a2e8a98ec12709614c6e00d802300fd4c66023814d262f007c03f53158aa2153427553138a9e154425553118b96172438f530f879e049c257530d8daa0e1295bc72f256d0efe39983bea6170f3c257486190c21d6e421875aa613011c04253078456171c128530581be0a0a981c21d0a7e4bfa1c3c3a9070d4c061d486d5070d4bfe0cc81d2a5fb18c43168598989f023c131456d8e6a15b261ccc39239610048d54c39880e0fec8f44a9b95522a6c5528c3106a230e2552c3450692313a54dcaa9154a2a6c1a38a9ca5f700f497b52f98136098a97bc5a707b11fa642187e8a5eb046c01f82f7097e49ec93981428eef210c3bb52f38c92191c38f52f18b0e162437052ef827e06ea976c7150e221c3c125833b03f60a4a3d6c3a70e72089c1df47a98e7215aa3b7c7330dd9058624082190e52151430e83a501be0d94422884b112e21dc3c487ad112a1dbc43a92eb0506041c08486410c86095c2de8057011e00c42fb859d04c61eac3d4884311061d3442a87a3002215ec12281610d36079c38181850d860e1a975c61d25d30e9406f8280a5cf151439484810ab94b961e185a707a94b8e2d2803525254b862d28610a5bf1ce496f47b7911e1eda96fc54d044e15b296ec0f10225475e2d685a923ad4b6e09884b2863f0e8c18f52d98e8e1f8a95dc39f25754b5e01b83d4a5ab1f54969c8970f594b460f7820102254b3e2a2855d03724b36423878391261e0a965c6d10d9e1662964c5fd0c69094e1158252a58f0e9c1df52c58b621792961c6d30a6e1bb2960c18d09f911b62a980fb08d94afe2a2821b2576157495ec7db109b213c42652bb84360ee295cc3a90dba4ade311871ea56b153c1d486df0e3d4ace33581310591075e32d868a83ab07540f481d6a53b15ec94e8610846f168c11b52b18b8201741f85287815216342c5858704e206740164869846a1d5e03a874f8f2a1d1e44887568e87166c3a191650b6644d40218747256208e23a3c79b0e9e1fa43cb874710d21d0c8b285b3226a0f0c02185b122d2459c2cd83d90c224a1c2fa914ca5631d0c8b285b1251b4a348b452af8f261f8442d823707ae19d42ee52ad8daa1c7a955c45925534a043cb5287898e130425d903f22c645740939286a54f00c408180b8a54b1f94951c63b25431d1c434860ca53f1cfc3f052878b06160425d9286a53b21944478852a537131433e5299807608e294bc63b252b17d4306529385e608e2941c5f70c191d0e892928322d2166c17991670e8608ca948c3d50c224a163f29281910621a23a1d1410b361d0c1fe915290bb0bcc33e47438f2a1d0c42e91410b764a042ed5283a50a16d489a80430b3608d23d3d2830f4d4a3e3f4874f0f3608d2942c79b0e9e1fa42da913500860f0c2cd83d50b6a4a1489a528d85e64492945c6a902da0cda942c5b1250a4592944d14107ee454a943d15d09fe12c2942c40322a51fee3fd9283911e1f82940c63b22a549fe0e5814ca4fb16ac02084c707b149ee2d682f7047149e6354816d09bd49de10781e70ab61e2444b8844a4eb0514939c7990eeb21c43ba52718ff6223c3af526f836202fa936c1810d7e476e3bf884f1115184e209808682ab1efc44b8884829f1b4c28b408982aa005c0a740878112004c043460f8a9a15b222ec5c70652019c12a44598c2615bc307414b8f3e052a22bc45908ae11748f14459a3f211648ed526b8bea1842934c3cb081a0f8a931c5730bb51e7e091812104091bc62ee92630f3d11b6319846c8ddf1bbc38286f0a48308bc17e9240a4b7001c001925a88d3154c23447f590861fd2933c7030c86225444b88728fdb223c3fd473f8e7e1fb2932c12502a1498e447885aa4af223c3d350db8fde1ff23e4c5f724ad09862fb82608ea71d4c3e4481d8bee17d486d474b8e962072930c0070002497e2dd83eea4bb1d0c42e47bb8e961eea3f7c7430fdd496e2fa8428a4b30f2c1f1525790ca184292ac61124a71fec44788648f4322443d05251824a054a927c7230d754936447879e8f731ee444187a8a497049c0a952499096491e43b876ea48b059c0b5802ca48705a40b2802c99071b4c0cd8516957b153c2178468876f0e7c1db4aaf814a0a1c138468f85f2049416446898d1e16043444aa9955e2af41a7834315512af65578c8306822af2557c34d067e0d2c5575241824a1984164523f83d607cc0e9523d83da07d40e9523b898212d48b0523787f2101c7cc5235a46e48ec91a50f5a1ea0b9416990fea4770bb41699104a46f0b9491b52398e1a1c140cc8384a46b48d491bc2f305b243ea91ad0f305c244b2919d1290c7644aa87ad0f505b2448a918c04b02a53c8e01a803f00763c8a917c21b0769) (ReplayFast.packedGroup 6 0x4c020cac195032e00b23fcc19b03a51dce3b987f8a7db197c987478da48e1e329f5c23b06714fa64398640a7cf4d5c0c153e58e0e1c3c37653e38ed221ba9f0c0d925fe074c376819727bf1b449eec27104e94f6e350871ea7b3188422f53d78db20e14332c6650e3d4f563108280a7a717749e8d25d0f294f3e3ed884d0abd4f3601e80bca797180c13853c98dba0e1a9e3c6d30a5e1bb29e2c79304714f0e0c5838d03794f0606f8106a77f1c5c14953bd8a721bb29ddc7350ad54ee62da9258a76f01c408453b58da6066c9c7537b84364dea9b6d36d0c814ece2af935703014ec692e8866a75f107c22f53ad8e6214e49b853ab8f3a1faa9d4d24306714e9e36f851aa74b04e40be53a3a48e041a060c0cb018200b29d0c48126f54de630d9378a73f064c27e539d8b8e4e6e0318252a73318a432553978b8e094a9cac15f03014e4e0cd8518a72307d4089538f885e14629c6c5a927174d749c4d2a90c214dfe107937ea70f10bc23646f7844214ec2b54645834a1b7c28c463f8c8a1bdc31f5385841a1cac1db53838a6215aa9b5c7710fb514f629e936aa7031cb41db537fa5ce4b340de537d909a1eca9bdc72d076e4af42ae537981c2117a9bbc5b10bd14dd643a8642a6e7034c2285371844a15aa9b7c7830ef54db69b1855ea6d708842b553698efe1f6a9b3c48f09f54d962ae9363909a21e243dc87b02114d1e14d8086a68b188414153418e961f9a991d2e7263f492408453058442183a97bc451089610bc2a052d790aa2112967c75110894b0602f806104091e3e3a6878ea57f079c42c52b7820e190443dc77310f54abe313846aa537189c325529381c204220c4c1890e794a46098866b059505861d48160a4f716ac95752778a8a49da937c3c32521497e34b9344a45f083c9674869806a21a2450c5472645156e392855a913f00e4937489d8b4a4a6a42ec5ad10b9226e1cf92be912f153c9a348938a8e4d02448c6d1256d223e1d2930491134ccc98f47a98a9a1ea2441c3c325ed21fe1e192d690ef151c960484f878a497a421c03f24f520de2d6929287730e7c1dc4281874a0a02216c3c7085915762a2855c87d70f141f543f1878a0fc2190c3a306410a0e1d2828284fb0e9413e4429878e10a218ec3a3063909fe1d2827e8fbf0e7c91743b5873e0ed21d9c39f07650f561e183d487a70f0c1e943d987860f6224ec3c909390fb61e283ec87df0f141f743f3878a0fca24cc3c9093112861e484a089370f2424d44f98a8e13e227ec54709f9117e2a5845e89ef151c27b478b8fbe1e2a3eec7df0fb91f363ef87cc8f8b1f7c3e247b58fbe1ed23b9c7df0ee5079e42781e68f0b213c3c24809909e20223e9c84f106d1dc642787708eff213c3bf40118fa600423cec7d30f391da63e987688ebb1f4c3ae47bd8fa61ef23a6c8430e9920fe421883e902b210c40a476790861d9a40fc843103d21d643b8874900f21dc40347b190ee1ec2411c889104520ae444882a9067224c4194855912e21523a8c8970ea120c644b8830904f225c4134803912e200a3e5c8970f951efe44b87be90e321c443f483d90e220f23e8c8710fa11f1e43887c69077220c41d4811910620423ffc8830ffd1f3e44187ce8ec7220c3b1480f9122203a429c88f10a51cf6447873c9033223c40c4703913a1c0a44cc8a10e05225644c870290b3227c381485791361c0a42ac8950e0515ee42a857a90a7214c2bd479190b215ea3c7c8570af5079e3c781e68f1b1e340f3478b8f22079a3c4c78b03cd1d463c481e680231d44008474d8e9a00423a4c74900211d163a280108e831d04008473d8e7a00429b0c5a525250dde1d0837689f7151c27d44d18a921342269c54909a511862a58460884f0f1c213442b878e10aa212c3c70849127e1e4849ea6bf15142ad45578a8a155a2acc5450ab14d3e10d934ea67f0ea499f43e387960f8a0a7c54f029d15b62a6856c877f0e9c1df5321845a4c82986c3a926194c0e0689302a63b0f3c98e52e784324b9a95dc72d25754be62fd92f8a5b719ac96d527d878649f29aec5a925314ac61e292b0a6b716cc9344c838a6e320a149c3ad0525144e2a78512887b0f3421e468f845e1a3a233c55308cd11962a9846488d7154c235433587560cd219cc3ab06710cee1d5833a89570f3c255438987520e221c1c3a907050e061d4838084ab08ac12a425184560942557c22d155d0b1611782c4859308bc16444b3879e12ca256c3cf0959093e115824e89c7154427144e18aa2138226fc55109bd0cce1d58332866f0eac19b42cd845e0b32163c22f058d0b2e11782ca84e308b413844b1879e12c226dc55109b513762a884dc8ad315342b4451b8a9e146a28bc54f0a2d14562a785148a33153c28c45678a9a159a2b2c54d0ac915ae2a6856aa6270f3c98952798aa249e2959c22f25654a2e1d5928a88bb08ac22e535982fa4d5e424877d91121df29aac5b10bca1a1e2c48686905f213c41747c191121f029a9c199039903ce07b80f300590f5e1e183d6a6a3162c0118252a69f1514396855aa69b1cb42928139266a4b349a45325871a4c929a5d34b097e12ec82e534ba0f6131c8e144af879e12ba992c52526494d26106838d031606ea8e2c4bf23894d1e0d180ed04094d1639285492682123c4188833112e224c42288290ab6)) (q (ReplayFast.packedGroup 6 0x36142ec8637021a0a8a2ecc3590b7a0ea41d585db0bb20fd4a8e8e9b0cc20b3400f951b808a04340404e839d2e0d642de8793249a015c1218245006a0a94a8d84091d055476a568e870d6a194472b82f91cce54746f2551f875a0e9c151551d897e2172a8dc79524ba1e6c3ad807500ee176c2ee80df042205741a4863b0d32041c18f87c10ed93b5676a949aaa2b4aa430654d580b254521acc3590e3a1c34a6a864b2a330eb41d39260aa2f16ec31d83fd0bb5218603a88610bb5545622a83eea4c3034c151525b86ce1ee286dc45524b6436c9304da99b52537c6dc55138b76176a9d8c59d0b760ff431d85db27621832a88d0db08510d661ac94d529021c74386950f875a0e9c968864b054554361d683a725a20a8a3a7c74f28ed542e32f930aa4d316c49345509811e024471794df1cf9541e1768238aa0b00dc1eb92d900e91e9e3d383d4aa071d6ca7947898f821e22a80c807105953fea638862a9fb0ea41d594fb824a0b32a7cc15f28ae53de8ed817ca9eb13fc25554f380b201daa78c03f02ee51c21aec3ab074e2a6c1ae8e56a9df004c00f8150a9db4f442ec54eb87520eac1d6824f003e0b342c48250a9c7538c11a54a187520eac74d94a11c8d53a60508270a9cf023c05c54e5a4ba176a947d28f07a9538e200879b0fd221faa70c79d0469537e1d483ad29bb18140568270903f207c24e54db806a0b8411b4c2f985e2272a6cd3d10bb5535e2fb8852a9ab383c1ac54cf87560e9c44454c38bf610a276aced5036237c2a47c5a327a608da712c74f0469387e2a580eb03cd38764e183471389386e3c9873f109d207e40f879a9c2f1d343cd4e0f87560eb49834da7807e0bac0bb948e86b338942d48e0f24aa530c70b83590076369c7128e0f088238740018e1f0852115470d43599c4a530c70b8359059e533c6d384411c3a534e2d494d184724aa493554cf9c1e16a41ac82cf271553361ec8e130fd5532e30694c990de531e3ce8232a98b1e4c3cd87970fda1d9c9408429017211e430654c39c3e0d6416785af008608e43cd87e907aa0fdc70d54c1812252fe3cd8767017952f62dd83eaa977026c2fd842aa973024405e4caf871a32baa5bc40d0bd552d63f483d88cef1e644388676a967073422281d0a963197c34254af87560e9c1b054ad87520eaca4cc1310cd60b329adc04f26b5383e2fb94991c1d1ee6001800504c61ee415954ab8f361d9c05c54a9a6ba1e5c94085a90c19529e4398642a94b187413f94a38f6a2262a50c661058d527e1c68c42a93b4f8c05e549b811e02f2a4cc3a9075a17bc2fa8271015a3872a4bc367292b17dc62754938ec61e5aa48c1cb2461523e0a19273046d523620085bb291701641f84e278b6a0f8a70ac03f028649cc11c4e11808e375e0938150986316d4588c40f07c50d661d58359162238446eb8b7a985f21c43cc4b1187560e9c71383591c2a0eac1d38c31075230bc38a870d071a30ec58894898a7e1bb2552c41129110d661d583a706b22a92a41c8811c271e7411c4aa5a9060e9c5528e12a91316cc1f154878cbe4c72a32d24928c92a965528a78a90b0eac1d38358a907375c70883ab074e389e16983591c25375e1d483ab058e50cc3308dd705ee389aa40c3ab075a51fe031824ea86b18743204a3783da07d4a1a4a33946e28cc6778479146928ce2408475146528de51b8cf108ee342aa3ec043251e0f4aa3dc4a709c519963348664a8f340ec17b915aa8ef00fc11854758e0e13829ecc0eb27b150e610c80e12872157aa39c0d1043a074aa38c0770e9e08e2a37c6bf0b9e1062a36c1a50dbe145aa35c0ed01de00b29fec73127f94dae9b583b8a8d314e4a3447a9844e1ea2a34c7310dd9519e112860ea7e7086423b93f2a8cb086423e855ea8c7057c34b84d0a8c31e743c8545f854a19bc1844d11a48600b415b833699e7344423d847519e50c861a4815d0d320c82a2ec1b3036a3f22a2dc5d5181d51660b684e2a76708549d954578d2e1aea095c12f02560812a2ac0f9255d514e0cc8386a8a3066c21a85189a2334442378d38a89f18cc07d846aa85b058ca16544d859e50cc91a544b809e05429c0c21b27014e7e366939ea76b14cc9da544983324c32a23c33f14395116330868aa7d31f541dc45ed90aa4fa22f5c5eb0afa17b2a21d249020d065e0cc81968f1b1e3408352cf8a8a057c967855ea883015c122543f80e20602a1ec137041206eaa1dc047010150e622f9437900e212aa1ac0d9039950ce09282c4a86305b4270542f879e0f3428a542d8d3e0c7aa15c43703461462a12c42f2849202e3c5880aa853058c34f92bea84f0b2c19b54258e0a1c2428c942383ea11a2a10c77d0f11507e0c684faa83b07d428c541b807a0f54a0cc0b9282f1da43f547ab84c6015c3a687aaa82b49743f1540f83aa48f40e9940f0225504e11093baa823036497f540f808e01ec0ca540d808e0542a05c6dd04da0e1a9ebc3a927ad502602392c10059501e960807ea80b1df43eb83b8a71f1b4c9c7536f841204e40c1936f03714f9e107813927ce4cd2a01c79f02a114c60cd853103a550062bf858f0d154ffe2d8868aa7fb14e42b553fb827206e29fcc833108d4fde110853b27754fd61db81bd0f0a1f6a9f9c0e1020d4fc69d583d68a7b1cc429e53ef904e21142af419784ca) (ReplayFast.packedGroup 6 0x11e4a94d3750771549e394848125ce54969b18642a6eb4dd43ec40799c4a01e2989c65f2625548e09384aca5b70f3c96d55218dbe06941c352ad8e5e4ab2a0ad4150bb54e460f49390aa3b017412154c5812217d4a624765828a1dd43b255058e2e192aa7ec6d30a2553a617881af24eb49d411c54db8b3a545ca6ad3d1046953461428252823b024405c408d87920474046873ca99b158427854b58336146a40fc651023e207ca6d4429812210a2a50c5bb080201641f744298bea10a2a2cc5bb08025352a22c32304a94fd636a86e8a4f716f4a204f298b7610042ee449d8ca2046c42187931032127426784ec9e3f1c3c3838f1b8d061ba278ac0ab015a0e1a787c6a928b13bd604885f524aa10a23e7c23907321f3c3cb4ef1807600d47944eeb84d606841c04e3d823e0b641598dab04711ee63dc857104661eee3c992570f6e38f23dcc2af0f721eec3cc82309d8f0bf4a224e778b5e010c11a47a18f421e52728c2ff2909391632f8e4189fe4c7271ec2af055a15dc00682629c67010c2d783d89c5b1cb42ae4de58b5e010c11c4ddd8e4e0ed471c86ba9b5f16b43298239056236ae3db87929b5308349fa4da1823e196424f465587ae19547338daf1b4209cc7164da19bc639dc02185af1c8a0b7c6b6ce0904712c669408ee28cab0f5c58c8db11b56368402185af05b208e43c987990f2e4a046e887b724ae35b432a926b1b511e461ac83a9075a08fc11e87910e7a17bc6ecc08b04e12c661eb8b191bca00fc72382d91aee3a5c2d482390f261e643cb92570f6e4a0478a86558fa204641ac839d06ce17dc12f826305660e541cc82ad0c1609ec13c80970caa195c39581ab062e4afa58cc0430b5e2c6416782390f2e4a046ec8ddd1ca2010c2d782cf04721e6c3f48e3307b1376602185af059e08e43cb92810f321f443c987b724ae1e747148e3d1c8209cc6ec4e4186ce390412f825d0aee399600682b29c830d9c1e18e030bee3904131800d055939061ac823f06320c5c13c827b06ce35bc1ce85f704c61e4404b86570c160e541cc872b041a4afa71ec0430b5e0b3c11c879725021e4c3db92570232130c719836725f20acc2bb86111e1e110c7614e33808616bc16782390f2e4a0413984c30b5e38f472086110bea38ca714c2cf1bef16bc61fc04329992c661d48df71632377416c8c3f06ce399258cc3a9074e0bc461f8c49071a036458c4df79bee377417885af008608e43cb92811c5239467718e509c5338a47758e510bde18426fbc2d91bee399425e84c7098616bc0218ec729a23c7c7788e410cbe3bd47754ec79e36537c77594011d8d3c6e71e8e33888638ca77ac57f0d1539962d780431bb23bac70185ef271208e26fbc2d9075237da71cc7dd111937de1b38b7c9be31c9c6f0c6bb111a1f741dc4dd58e4e0ee26e0c7b7056136b62bf858f0d0931e61d483ab18f11766926824287af0f5c2d785a91d2d0f5ea5683a90756176478d80431be237846e08da1023612f46fb8dd50cc249ec1668dad1cca005c00f82390f361ddc3f4814307ae05dc1fa80811af937de78d85d91bc23684a568dc1008637da6f0cde1008652b4a5084bd098e3bd493d8e6504723bc43cb92810c2217bc2fb8eeb1c71528602194af29420bdc11c879b0fd249f2a50c0431cca533293fc5890b0217a2732c3a907560b3c17582c70cc2399272ec3f5010d378672e94af1bc139766f182e5008608e470182731bb238262fb93889be3533c78d80430bb252b46f88dc11b4236b46fb927b1ba937c66f88043295a0ea41d594af1cba12f46fb8e650cc20b1c16794cc9bef0bdc93f4df1a95a37dc6f0927b1c1212ec07f8359021a35fc6f88057080a541293dc3a90756198417d82c69e3717641528db11bca49ec78d527f8472194425f879910e219f293dc2cf05ee528278dce97007e08e43cb92811dc63c561398e2e9dc717dc3084e8f897e3736328867c8bb31764a5683a907564904a7e8125286619341678dcd1b623a1c119879910e2399c0258e9b10ba12dc93f8e8e9d970a7c2f34dcd87560ea4a1982cf0086520c02183ab075250cc16794fd0b02162492094ad1dc637346e08dd509763b2a771c3ab075250cc17c82cf29fa16042c48125248252b47718f1507560e9c78d88891ca93c6e326885c9e2b010c78d8ecb84721e6c3f48ecb07ad3bae1d483ad29d13b8e0258ee3009612ec260927f1dd53b8e77a84b524fe3c52765c3f50bd11766a5683a907561764021927b248253f4a19864d059e0be411b879b0f321fa443883d508063b2c7718e5b09761ad433d527b8bb2010ca5683a9075652d46fb927b0976382433082c7059e08dc3cd87e92a3a0f5293dc04307520eac93d8e090cc20b1c1679520a4f752b46fb804307860d642de83a907560eb43289523059e0b1416380250b1e09c46ec951d24f6214c2fb8e02aa47010ca90c2370f361fa41eb951d880637c2a5ac5d9296a010c11b94ad2a3a1e6c3f483d508063b2aa8ec79b0fd212f41ec54b58bb2010ca5683a907560b3c17b82c70cc23bd425e8e83846a52d43cd45d9854a0ea41d585d9059e50cca5082f71bc91766a568e8707920d642de83a907560eb42ec82c528660b1c0128de50c9a163c01f8271046e38bc3c988531b0b17dc74b45d9846636c41d683a70f321e54438925d1d06))) (q (q (ReplayFast.packedGroup 6 0x476c0c055fd87221f7aafdc5c107e557e60d2819d096157de01a9565080201643ab55f58302476c35d55f382da0ce22ecc5d90f253cc601a803b1e6157c67d692190802478aaf7d1bf07f6478aa8ec5c12a3957b60f584e0abd744c47b483fb227d57a601d8f1b29cd579e01d80bb1e37524c11a41d9807e08d20c1c7110e123c6a0bfc18303b205faaf2c1df0375578e17b84c71bed284e6308a1308ee31d261bca17068628224e1cc372bc627041a189c2abc70d241a78a06986f28745c6834113a12ab65568b8d186e0d245514aadabc60d3c1a18aacabc7327c1a08aeaabc328044fb95df88ea27faaeec06704a9576e5468bc3068a2e82aecc06109c554de3929536871306941c455d7999e11bc66f52d980ae4b62aeacccf08ee337aae9ce390d7d48de7da92371f2157467cf8fbd07f23e52ae7c7110e1214e437355cd802a007404255cb8d32057495f55c980c6018419d55c78e4a08542af55c5a50a220a3fac7a50fea4ac2ae1cef523fd134e1f284d2a69f049416447dfa69e4af43ef55c1831649da96bc6cd25ad54dea9b855e817f1a6435f40bb817e000c05d52d9806e01d496c887eab7f06641c255bd852218d2ad9c7bf2b65381e7038074ab7708740e655b98ca604641595415a82a0f52adbc145001a02f2adac1192ae956ce44286baa88b16042be8323288a007c16654cb8b52532a71ec6591c794b3e10a92cea4df169c9374f9b842e3e6aabdc51f2af556c601d94da9d1f0bd47474daf85c236baa74c03b29d150e623b9438a9e30baca784b33841e2ccaac3c2192b0d55e62909578a8e300fca3852ad87524ab2ad7c03d07b1545e2ce9516ab5b169c93552978b3a4a5a70fc3a51c3d4f0610b93c0a74308649d048a18a4622822adc5450ab556a62d795a89de3010c778547b8d4251eaa34c6d528d14e0e1109382a8a314d4a284531844214c29c7c533271d4bee1e192fa8fbf1cb43ef55ab81e24aba641c54f190556a602183d4ab4f16ec2de90b2987f16bc2618c3e84c3023c13055a5a48a1382a07c21d281d568e21980f508cd50c63549430ab4316c4209933cab3f170c2e2871eab3b198417d868aab371d1439e87630f2608c409f80bca9a3171ca68431f8d320c7aaccc2652a4129062ae943708c128ce5208a32ab2f066c28b55958442159a521c6d71485297652e840507fe46aa52ecf9907ee3e42521c19b094614d428b4a4194862904239847f1a6529065218a4108e22972ac8c5fd0879290e23e847b08de290aac7c535096140be17882d9205d3e6e1d992d5111d3e4eaca8f932b221004ac74f93ab2a3e6c7c683fd1f255656acb95912b2a563aacbcf9b1f115656ac884092351563eac791bcab231014ac855938b7a090aac8c40707f64782ac7c40907fe46b27cdcf9b1f560fe47cb4f9b88060fdc7cd558d85f20742ac5c6650595355e2a980f104093126109817c966714849af4b13841a085c10989bc903720ec40d4ab58a8a15246ab4a9d96262a74624813715692a7609f813915392c4e5368b13027a2ccaac4d07305ee485a315c62b0b315096296842f284a15ac0f481ed0a321c44234558781be1204a2192e691371cb444d558581c211e430d8460ab07089c39c8568ab031984342557f843a034496e557d843e4b1aabcc18d2af155ee44993f90ab155e610781bca78708349e155778fba4aeaabac65305614fbe392821527de518a523c521148d49d601f9274aae72f645f5847517d951c617582389a370114a384a4b9a36352423b8a4aaadb009421e5565806a553aaa5c3f524b155162da8ec68cf712fc33d547180c637b296dc0492a894a962dd92a2828700fc0a152a3a62a3aa2712c2f924c9383671280769c0f49343aa4df585f237be092804b02a137b6086807e9bd3015ca384ddfa62a3a322bdc57b1c0d376e19182c69b4b010c947457b9dfe168caa48da51bb615ec6f784411bea37a4201804324dd15ee6f68eff0b4637d46ed954b1c1a377c1e392a30af537b6aa48da51dfe37b4ab292a50b6a37a26f6cded1bb717d42fb8def2a66376a952c3f52aca37a46fdc04d24b137b6ab695491b4a3bfc38d870b0a9e154c6fd8de9088a37fc2208def09ea192c6fa863b1a5a11546f64dfb8b46010c6fa92a507a9377e2a8854f0ca2194c6fd92db1bbd55c622a8cf0a9af1674a6b556f82fa4da41da556da62637eaab5c3872a7955a6328929caacf015c434556587f237b2aa4d5492a66558e0588274aac31164954935caabf0b3c044555d85e654faaacc11f0565554622a9538a82f505c05e5549aaa255242fa8eff0b3a4e24aac555b808e4c5c0a85559aaa23bfc2ce9557807608d2aaac5bd00ae090aaa9c659061e0ac2aa8d3151e09436e1fe90daaa9f168c11a554d84361cb41dc92bd269d125e39e849710a5552e2dd8decaa934c5475e480b9016117aaa3c0472a8b018c0425543824a0b2aaa0c0b1089954fe2d19298aa7b198409282fd0595340667f84751a013bfe98a8efeaa772eec1a28b98aa7301742e083ee89d315342a8840f09d11d263a58748aa6f4cdc35f405b80b61cf2a9ac72524ed352e2a6854f16a2351c2908d4aaa67153c2a980e9815a181421e40e581ca03a439e55318aa2153c96d4e8380863a0aa97c7130e161bb29eac0eb27a954b610795250ab954ae395861b042e) (ReplayFast.packedGroup 6 0x69a79bcfb11e6e3cec25d8f429f635c0c26384bd1f615c0e7ca84bf1f1d5c06329867cadff138c27556fd80965a3ab7dc1a526195be65d8838d16095bde19d8360adeb053418456df871a5b7ab79cbc116060e345d75627a2623da42039156a1c343847a78f5508063d42870d62708124382b78d6f11f063ddc2018f7cade35bc4204840722f15bc68bf8405232d5bbe2ce85a723951d5e01a875704715ac611796b0addb17d49c556ada63a5ab418056eb8cd65ab2b74c03f1e6d46be2d48238a16346bca9c90b0a167016402b90b2adcf0e344bb56cb8d0616da55cd6cb15715b8e38887090dd2060cb7156e58e221c2437656e38d0218aab70c7292a494dd6395937527095b7e0c58da8adbb46148c991a1234656c47f756dbac62100c1fe912eaccf0d24b3356d784260d449b14ab9ad0e2ae271cc7271c720ee2b02c12b0959575eb0585d52a4941f62ea8642998341f425d905e997f575c65f96d71981575eaeb847b2c094d8e39583b8991716bc6d24c85991611d4642463fa6c618fa64dcc9b068a2b9ab6cc1250299438620290e0adaf11d465c536d8e524db29fdc20927f55b5610d872d0abe4af49c056d3885e119ab68c019005208bcb5a56cf83d607ec08956cd8796105ab65d6870426083453956c9996a0e345af569581a6112ab00d601059933ce1668308996f33cc6b38d3508e234325b1cb63071a32da3e6c71d0e3617fc1389695014a08123e2c3a10d320d0c15388990f8a1f3418f81df06ed5b1e506846f14155b1629c84509c7338e435e56c3a5223c3ab60c05d04895afe038817ea9131c443849488ad7b4c9c2cc56bb8d020c2259cc38f16715ae69608a1cad6f0bc483c49d9842608244ec50f3a0660b7c87956b5829a0c02b59c21b0abd5ac6b00802cad5f1c44ad2818326755ab609884b0a88f3dd41fd913c986f0bb4517d1c123ca0fec7d74a07940e30dc5174a07a88e0d341a38a06a88f511c5c656ab8e221c5cb3ac2b52cea0e12afdd5ed0c1d4ef638887092779387602e95fa943b01140404a17943a38741a88349142d287651789d1068a2872b54c9e907222852b53c1e90ad55a9638887090dd15a8e2378a44ad4317dc93756839f4e5a0c8a9569f9eda454c1ff9140ad3b0ae433655598ca65562b1ac7110e2e58d2b4dc3f92a255a668a0916507f244d2560d69915822b1ab4cc47b08e22b42651c38f19455a5e15a8eeaac031c7438d81292c015a560549684ad2716342c98634a22f0b6488b5691a1fe0b848cd568f824e053218ec15d06395a3633082c88b170f342c58ca581e2119a2c8c591189a32941c78b3699bf1c943938cde81df03bc0344fc9806200cc7e4568b8b5253c285ac05900ae42d2b44d6891f335a2c20483fd1f315a2e7da83ff23d15a267d391dd0802483264ac6970d323252b43c21b041e085453656858bfe09c252eca5d1f4e46e41fd91dcad0705dc83856818b62593ab3fc5b32c9d43ee077816900d10b6e16d90faac8b44b481982e321e556963409328991b5914ad24b2d87160e445964b358b7a42d255ccab904122cd2620c01d04e12ca61a68c8c963f06340c58cb28b23164458f838d188116461c8838b1651162e2c58590813f027c04e8204acfb27fc23789f6acf749647c9567994e604fc5505677856a4c34b3ac1f3066d59ce012814cacd359a43bc52d78a8a4b5c59956718a42063493b566f86923042b36c15f0d2e0d3cb2454f7a9ee1afab2acaf12c8304e45c253a584124e92560c475158156fe2078446857b0af4adf48858a4a59523e1c31f0f861efc426877f110a156c0be84c50d7518c60b68f0f0c5a18c438b83cf2c824bf4115833aacd70494a4855fd869a57f2b34c18d0ea157962c4858f0c690ed610483b50fae1f6c3be87852bc9599e0ae86992c5959961a58b8cacc70cdc19a816904a559860ae93588b23164431a52ef83160e3c977565fa6ae4d7ab2ec1392c59596e0cc9659856a0e12b2bc22b045e0cd2b2ac20926be2124423877d0f065796af2817caca720cc44a56518b861792b27c5c30bc518ae317862aac9b0af41c245598a4a04e42ac935702f5592e38e871b0f3e0532ab7c34b2add476e8ed8c48aadf084cab75649827a19d4b16556f826e0e44ab7564780960532b22c3cf09b5590e2e88852ac8308bc1e7866b0b3158fe15c8336a6b3085409c9359266958f6366819309f51b0632f868a8d7b1b0437a86bcac7703f410256398cea2fc2b0ac4e12c2a136ab1bd20d23720fe48ee56358a3607cc2715633827a2bf2b15c21502ba58aa44bc16d112d58c68ab913f07f244c2b17c19b0a6a14629c9c537272558b6a7b86baac574d642ac5629856a4a2ab13d0e9080e4372b12c16d0675588e11393fc82c7058c2684b4fac462d3c58f5623826e04e46334b4f827a2d3a9a1d3430ab9588610a821113fd587e3928c0aac3b402435a900caa3b3cac80484071fe51fd63fa951cac370ad4184561983d2145aaffc48f09a102fe0ae83492bfe02fab0bc4e5286158560b384b0a76705749d95613856a4c32b08c2b5261a07cc19d560f82ba0c7a3a0c7470e81583628c8513033e4c2ab05c7290abd58260ae817ca46f14bc28c4c39987248dab03c5bb291d57beaf78facac0b11c466656038d320d2435f4079806a01e2a10d42102f958060968204abff)) (q (ReplayFast.packedGroup 6 0xfdc7595771991610242028f1d1d3a4d6c784418fa4ae025c131818f0e790ac632c82b0aedf14fc377442b8bea10aabb6c03100e95dae3fb97698f3a5592bb3c43f19495d9630d852508ea54b2bb1c7290ab9182e2d2860aac7f03acb1f47bb861e1eec1185761890211e462f575f8e6a189cbaec56b03da11aa815c2f705c240aabadc9ed00e229e2bacc5870afe17a2babc665058d5d5633386630e3d5d4e350871f0cce138a09ac073026a51daba8c5c704a94d1640887e48cb7197432d871e9cc303ac9a24e5f9cc2397c102574f8772078c3eb877d287d5d3630d84790c814dae10b936aae9745748b484bb22695d2634b86beae8f1384ba2c1fb08d549c608e927108514dae9b58108ae871f5c95d574182be1a5c39383b90fae1df441588871892518c25f86baa87f0844a1f5369a6d24d8a37ac6f50771157e394855e8d731c8c240855f1092212c44388750d725cfe37f86428abf0864240855eae7b0d4495d573b88b24f8c05d5739809a5cde2d99258ae6b113421e857f24b21142b1cd639181d511e2bf843ca293511c8a4572984560a4ab8fc43d0da21bb29dfd3bf06755c4e30e907cae23085c1db507d8e4641f2b1fc62127b258fc14154a38a960e9431094a305051db6443876ca4e700fc11c927302815bf632f84aaadef16242f156ed8602198416656e38106017c23556e18baa3002ae9d5d307715b6e38887050c955b262ef85e12595575e391847b2bad5aae1d782a2ad331c9c9e7c21b279e4aeab49c363066d592e9ea93d92c7f20243d94e179c2e08c2a96c7292a5958c6b648ce285230a44b974b018a4a2c02b07d6312db644e41fb91449d1f1694747525f8a3e497ab00c26b2e5157ce0e596fc93b308444ec4cdf8e46337a91bc6d3246d569636795a4ab871a8cb1f54e98692583aa52c035046d51ee2d49556857b1b6415e53938da64e4aa28c6a92be54fbe0b3947aa7c31b6ca2844978792125a24ec4bf0939202e2a5880a9f330e94a524abb8a7e4f822c5cabb0b164cc49f781831f320f8cae69711059e043414b82752d0a5aac44491352d324eaa998c7110e12170c99886e8a7df162c9d684f0a6631a0c2f445d7adc2582a2c5cabb2e223e6407f87110e121c5c2c5946726620f2c20882970dd21bb4b978445087e3294a4485d71112595cb3b83352d5e0bf430a93ef0b5253a4acdd00520e2464c0d795e6a9d316a4a7497172de618ec23a95c3202553a68d0863b2e2d4fbe80a9083234606bcb8945d79f324cc438887090dd21a042c586ed00fa060ca44843f194a111428e83cb052e104455d807b07ea5c4416780ff0e3a1c6c14f82752d26042c08885ff0b3216e4943820502ae454c2eb9166a663060c2c5829f2ca210522c5cf9900f60444b81810b081e2aec03e87110e121c5c14f82970dd2162c34093ad29125a54275964b2be65804180511ba50a0f4a55dc29f1575335e00b801f01092aee38887090dd20bec14d8abb1f321c5cae683612b920214b8180cb2c220a5cb42827495772aec319858b1f325b8c0868b37845a09d255dcf9900f60fd4b72851d2e3e0cf416780ff0e221c2438b93ef28ce0a6c0c197030dd25bdcb28836102ae07ccb08816d082a111421f829704ea56ec29985ff04e218d404585b92236175c8c993312de5175e2d485d720265bb48ff45d78c7611644368867102a497424585d72a9a1c9466b8b3726b22aea88dc7110e121ba417d971f234648ac88d91eb202a430484185a302320f1402e803b2b3653a29f7cf9900f61c44384871705361ba4b8193ad27dd5cce00c802101095cc62e18634ac97011cb2543b383024da41d9572f80c65c1241dc52710761f92b96c0ab0a1a069ab00c7112d623c54b00572b897e3fd2b94c1a1070d5c8e29297218a462ff2b8fc7110e120bfc3744f99853e3e62b56d54d15ed4b7611292dc9f334eb47cc567b831a062c5d655bd8b9209429b2c72926ca19029f7c2fb2e453e66b3d8f9909e24fba5eacbb717aa0d4454053ef83065944069829704ea17fc116829b059e03fc38b96cf0b165b8cade833927dd59ee06987110e121ba434081832ca21bb47cc87172d9e106c27584e30a665ab29f7c88922ca3db4b8e91409f330a6c06987110e120cf49f781830dd21bb413a82fb0a3a0a5c7cc971f0bfe593c0699391261a09c400a967a9f3317fc11687090e221bb428e86e905f6060cb27833d05361c5c2c596e32b7a5c84b918f98ae4f0ad499f53ef8e221c249f785c3258a1ba29f7c0d30e221c24374827505f608b42ff82970b165b8cade841b05361c5cb915331aa9a29fc5e28bbd26624fbab92cf0f09d55c8e1b0962509d55bde17d96f6adf35be45e155bd8b9256f2865c5f50bee432ab90cbc917a62f4423a971f976e226c5e8571d8b46100402c8756ae370bec19d43b582720ed2b8ccbc917a211d45e9571798162f0c1a88a8cae2b2b0456451ef880e0fec8f754c38136530ab89ca6916062c1457d821508ea4db2580c51f16015c4611183be9c0f015c703570f80ba1e3a9f8cde50b5e010c9f85709ae120d8281ed035208e12ec81e53ab9bca4eacad4570d86165b64181570b86165c261918308ae0f111437651d38b4616a42d791d2ae0b172412957038b920a341295161ad1e0c1a7d8cfb1098e12f48b04fb1a27a12fc8994f3b8a66) (q (ReplayFast.packedGroup 6 0xb3c6eb4a1d9d8217d46d28e0a903f0ff440f8ea11a5a382a41cce0b199e149a40fc40907fa110440f863b1b6e36247528e112ac1207e1fe881b087e3aaa3fec80f0ff9204e3f783eb1072207c31d88130a9615142208483101a1cfc3f68eb31c163a8240fc8131e0635ec2a585470a8a287440f8e05088a3c442628cf919ee50946744a1d8b36103c6ce8eb1006a3acca7087f6903f01342228f11143a36742a4968f029a3bcc09284b7103e394a50ec10d143a37ae00f814c9af735ec40985431e063a446f58e05037e071473c82f3294a3674086840f2d7137ae17b94a51b3a043459dc40f010d204e409863b1ba63ac475987f70f3a557473c4813967606a42a585470a8a0f6c2418e69102620f46f5852b1e212cee59d8dd30c76152c2a28483101a1cfc7598db6967737ac59d8e918f2639fe39f8eb31d612cee6f5859b25320b3c17b82e11c0a2cec7294deb8a961514748483987d61fbc6f588389677013c92848398b66373c01d859b0a96151c2a4854507b60f8459d81a91cd23c34295883910821cfc3b480bd00124d02734c5470a8a14d429d8d029677373c01d8f19167610fc76094c526ba210c16780891c012cee6e7854b0a8e3c34226881b1dde39a459d842f167d39a60d8968f1c0137ae1f585b31e32166c2208e691d81379e432926a9b4b1fb443292e087d70fac6d287ef1d32379c6f58865088639fc2fa92e09bd71fb470584431cfd379e6d28e9907d61fbc6f5854b0a8a36cc6f38e951d2318ec744c483101e219c22c4de79bd6152c2a28e911bce210c3cd88151d121212748cdeb0a8e151474880ff0206361c98c85350a7614fc6b14e918076152c2a28485102e1e7494b4e31802a01fa1f5cda50fde151c2a28e9129ce3a5474c8e311b660fac436886f107e1e74295935d108606a416780891bcd0fae74c8deb0b36152c2a485450c2215cc7448485101a1cfc1f58e7a9d1303fc0818d87010e104c7454e699c1617d492a4e319b4a1fbc7488e9910363a242cd85470a8a39a46c3804504e638c42fb861110da21bc41f879d0a56210c0d4968f1bcd39a66d287ef1d32166c01a82731cd238c47049360a9cf36943f78deb1d32152c2a2863b0906203439f8eb31cf552f62a585450c76120a213c7f10e7e1ffc3f0842700060f52764c54b0a8e3b226d2c7ef1bd63692721c2731c85149e2a385450a4d4d061f68eae9e3b3c446e984431d8912662a385490ca212626f5cdeb1e3a100c1fb8eae9e3b37ac74a8e1987fa39ea6f5cdeb1d320fd42cd8e7b07fe3a2c6c38f1d0f261e6c3cb873f0ece4a0470c8db3021a184a70cc3ff1b0e152c2a4803b2682539c05c8e3100120fcc2e08e1900c653429a0c54b0a9211fc30692830ae638c41f9805300ba534470c4f1d9d323c746d9803b252f4d847344f1d9aee16142c185810a8601144218de7252e3a4440d8e89024e5a3c98581c5037e135c04f94089037151c2a48651096e3c7440d8498a52f01140e58f2199ae053278ec5470a8a12dc2934f09814600b26f5c40507ee3ac46f58d889a9f151c2a48d4e9bd7151c2a480431bd63a946a7c4bb0ca2353c4414deb808616042cd8f091b6e38446f28df7298a13042638ea11d5639046f54e11859e0bdc7088dea9e13151c2a28e9d11061f843f387ed107a382c75084430a4e3aaa74ec4c1098e3aacaf98dea9a9f4d0424c4d398e7e0fb23f7cd391a9e1fbc78e4e0b8a96151c2fa84249b3f01d43ae88169a9f353c74e8d390a9615146cf87f11022120c31b85eb081a3c226cfce0b1b3e34e42a585492ef1382e6a78e9d1c162a9478e4e0b9a72382c406873f1e413ace2a585492979382e6a78e9d1a72152c2a2848501fe382c78e8411010d382e69c87ef8a961fbc70585491d6616ec1f587f70f3a168c0ec4d4f9e1234e4ad48d4f1a72152c2a487e10e7e3c8478e84132ef53c862a58549252d353e69c8d4f1b4b166c6d24d4f9a72152c2a28d4f0fc21f8c39f880f090618dc790863b1e3a3acc2a5854907d616e42f34ec98122109a6a7c7ef1c1634e402092e51e4134e669c97731d3934e669c8d9f07fe3aca69ccaa51e3a0ff4759449b8a8e152408d849a999f1fb441c47ef9e425dc474e8d391e3a333c764854b0a8e15242fa84250ffa1fbc6a78aa52ef5353ebb88e9d1a723c742d98d4ea52f52f47594d4f809e552a69ccccf1d92152c2a38f210bea1094696c7ed10ca4a5a667d7711d3a10fc6674d05824e00b2667cd05085e333c7848f212ee23a742a585490a8a4d6c78e863b09e20fd420784831b3e3acc4068d218e7e5232667cf212ee23a740278d2126b63c7431d87a902661c042a581dd03ca1be46969413199e2b4c69c83512c5934b6b47814d0246145c0a787050e22192c69d4d218aca56542b387052d1e5862682cf092f025dc474e84411e42013c2a585470a924d6c78e863b1a0a348469684e527ee59ccb9a4d059e425dc474e935b1e3a18ecbc085470a923414bbe8d4e9a0b3c84bb88e9d26b63c7431d84e50a8e3accbaf83fd1a095e0679097711d3a152c2a385451a563c249ad8f1d0c76357c313864b0e5e358abbfc7350ac95df639a929aaef7367cbbcceb32eef01641f65771aeee5dc46cf5777aee6011c2a585452b521f843f1873f101e121407f807f0a96152402983ed1d655dd632c84a0aee7) (ReplayFast.packedGroup 6 0x1c44a1148d387e6152c2a288d31a6d2b66a62935c95a306949d348d387e6234c05384270a6615142a59393168e1b4c28c81e90a8a152c56881391a6a34fc19e8351077e3332469c3f30a8e15144698d429597151451fc54717f90556b01815529d1234e1f9854b0a8a3464053846507c2029c1f988d30a8a26644cd9635094618aa469c3f30a9215146a046dba84a34a21f9c3f3084e151c2a486db1aa2333c56f8d530a7a1cc45a981391a7e0cf41a88cdb044f089c96346db87e6029c36d9425103f152c2a48d288db71cc456543f3884e0f843f784e507e6337440f85eb0fde0fcc1f08427014e139451f8ad919ba207c2328cb10a961cd42b581e9285e146436d88d31a79337656c87ef07c2109c05384e507e628fc296846519612b663f783e1084e029c27283f3147e2b6440f852d0a8e300a658c54b0a8e34c256cc6472c9d28fe29c93ad27fa1ea440f81ed19ba28fc6968468947f152c2a38ced147e34bc5678ccb00e20d446584acb8a5e5a9c91b43f387e6151c2968be88daf1b5c36d859887e7109c2a587a915b20fcca128d1c87e7109c27287a907e62b642a59425198e2b2c1a88cb100e228f49d68d1e9977189c23443f399f61c040ee86f9158634ac65d417b8b5a12dc1798dcc814f152c2a483f302f610bc05385451a4633746944cd586a234fa1f9c17b085e029c2a583f319aa337469e4cd587e605ec217854b0a8a34d21f9c17b085e029c21383e10fde152c66a8cf709ca1ea440f8cc715960fcc6744cf78a9615143778d3699ab05ec217854b0a8a2f7c0bd842f086a029c1e6854b09ca2f64469c3e119ba1ea421387ef0a96234c6698cf506a232c469f83ff19a9337639886d30dcd234e2a5854315ae234c9fe87310da6120c0f795cf0e3d05ee05384270a96151c0bd8cdd09ca1ea467b8ad91a8a351c5674d458f52109c2a38d451a12341c65e853d06a22cfc09c8d3e9a8b1ea42a585471a8a34bc6a3d75f0bd5351621385471a8e35146584d47884e1fbc2a383ff19aa34fc6a2c351177d34fe38081dd03ca1be4a7b4cd5898a3aaa56cc7010a8e077437c8d4515b23354695c3512ba533de053817b19ba1ea4272842707c21fbc2a3881f1a8a2b6467b8cd507e70d441f98cb099f33abc1fb8e9499bb151c2a280a70dde358a64bc0f108d5207e78684c1098a1dee74a8e010933013c92c417b8a92151c2a28d4d0f52336c2138d511a7e151c2a285491a9a1c040f286f91aa614f456f8b5302720d448ed86be814f151c2a48545014e05ec6a685391aa505ee2a585490a8a14b42178d22814f029c213854b0a92151421f84431d2a36cc0bd83f5082639ec6c3810300b2121440883ec82f710fc053817b084e17ac74a442d8f3a51ea0bdc0a7087e207c216854709e214e46848e7b07fe361cae680872b5610f2053c81f085a109c1f085470ef6029c0fa80ab087a05ec27285391a120fdc2358d2d1d5d05ee40f877b014e110c3f785ab084e152c2a385490a8a2b840bd806b080a21fc9c88d030fc2295c39f806d07da351a0bdc5470a8a207c570877b014e07cc21387ef03ba079437c8499025e350c25884c702f61dfc4458d610cea32c4b018c71067a570c64b4cb18e0207740f286f924d92d5638b84e28ef7207c2a585470a8a158c69581ed08d61c4438485470a8a158c3748d62814f207c21687ef0a96151c2a185450932135c3bd843d1a56345c00a80a70a76131cb478d6f04091dee3bd82010e3a11aa3bdc81f09325bac26b851d084e1fbc2a3854303ba07942a282051aae118c07c8cf91a86131c5708d611ac614fc9868b5519621dec0be833d06924a2c64b477b8e02151c37c85450ef61dfc3c1888b26921afc66e833d077d351e7578db70826040c6c44cf98a8e150c27285610a725d542588017010234241fb84051b11126624c881f085a0f3421383e10fde152c2a38545088633e425d8eef1b86351c4d48d2b090610cc2719245008e5b3c6c8810314ad351e1e684e50a762034407843d0906138c0fd846b1a5b189cb274cf98a8e15146a185391a8d12663f785ab088633e425d84990e961f9c93e83d9007a368a67cc81f0fde151c2a28df9098e350c2728cf707ee3a9250ec4051b31207e2a585450a5a14cc2178d36901f0064014814c901b0054b3947e3ad9e138a241c5c50d421662216c4350a96151c2a284311a5614e46984427884e18ec216854b0a8a3a22216c4830fde109c21683e107fa102473d8b111b11120e21387e30c76152c2a28483101a1cfc50e8ea68fc70ff4753442d8b3e100ca5e880d101e1cfc3f18a1d25ca00f46db83d309763a7475244278fde167c2168e99080633e42608eb11d661cfc21387e11d8a0f5401e881e99f3167c74c840307a61f8439f8a1d1d61333e2a385491a7d109e2a58547084d28761fe8eb28a5320f4294442d9e060f845888d9d081228746e984411d8a3ac475987f10ffe10b250ec3e11e062c446ce84090a96151408184851cfe2032216c42d1c85204640887f0903f107c78e4813807620da216c54b0a8e026c2fd842c87d71cc4a3343e18fde0fac2d9881307c23c641fe8eb087e70ffc75743e18b66207c2cd854b0a920f8450e8441087e373c786803b10363bbc66787930f361e5c39f87672502184422c857308fe02e400483f31d5d333e421935d1c02))))) (q (q (q (ReplayFast.packedGroup 6 0x261c2b287311a61207e4c38a1d03d629442b2870709c2207a528c52d130d28764c3852d0acd207e4c38a1d0032207a50ec7310a5e15923dec52f029d068e30787bd0acd067e0d1819e935f01147844987803233523f7cb5b08fe278a3dec6e50d090f86397868480330f8400c443b805213aa113c5b50d09006600c8acb0e72089c19e89870e121c1c2a38aa90fde4a2cb758028844f151c2a28bfd0a92151c5f980190e721cc44c387bd014e19bc380854703ba079437c843b09ca1aec342888d0b6a16c43ee89af156e32f4afa806b044d26be0ee86f9077110ee21d8018930f151c60048d3844a159a3f7c7ef06a20d1c55547ef956e0d2463f47bd80321fbc39c83e10f7a15242a38d5119b62aa4053866f0e02077437c8de08fdf0f84053865f00321c2438385470a9215140148d4c87c3006438483e08f7b0064053865f0e121c1c014c8d308d500662a2801900522faa251c13718c900a600c8547284a2fa200cc0190f7a261c29e87ef0032128c3de8987014e19bc4d7871114a215ac3d481e9156a50bc28b865f261600a431585b50b62287255ac7010a8e07740f286f90a922aa4b2e8ade94a31ef429c8986935f261c3de84a30032151c2a489af067a2ad429787ad14a12ad6bae87bc9553151c2a48a5199b60d4456f4a1d8f52151c0f286f90a925b2ca128c6b19b655bc56f49af930e1ef4b1189870f7a00642a38549135e336c297975c935f1c0425186f9014e19bc35d888d0fba07741dc49878f7a509400c85470a92354a410c3570f591fbe2a38549284a2d4a32ec65d0cbe565a3dec0190a9215146ac85470a8a152400c8d4d014e14cc2a385450a923534369842f2c1a197c6674749834a1b7c1c244a380322ad400c85470a9250946a844278da614bc38f813b83de15aa00cc13b00322b2a1f9c5b10c95006600c81ed014e15ac1f985b5087e14e4a5889b687e700640f6860f09ca04ec07883f3084e128c1fb80871b11128e0438d86884f10141ff8e7a87e7151c5e74227844e287474a413b82760f86217846482771c5c00c81fb09c61294053865f079e118c07c80f503ea4e3c09d8685005a16d406b844a80335b4c00c4227880610246c3413b8b0a165c342401988ce0f842a385450946029c09d8cf70032151c1f987491a0e2b1411384268ef716c43424227867a0d441138cbc884f151c68380a70cde1c040ee81e50df2109a3a4c46b014e189cb4086db99f2100c70c44a9838205321f9c4f107c104ee1f085470a8a119c25185450df207940ee85470e02029c1f9865f0cc219342a18549095226bc572877b0cb60eb41d583a906b2537c6bc8d731ae21b6c6158c99196608f408f84a1027609643a4477b8a8e15146b080a70cbe189c5aa96811aca07ac2b5843f2dc233e2254c5450df207940ee85470e02029c1f9865f0cde150c25484f10db6196c3138b552d023c3c0f5856b0ef658b457185d5087e33e23bdca8906922e7236dc65f0cc219342a38549074e0eac1ac8d791ae635bc08f84a11ca220846ba87bd1552554a254c5450df207940ee85470e02029c1f9866109e212a42a38a888953151c09c84a9067a0d441a4928b18fe55f459144a9814e19bc380854703ba079437c86bb11161dfc0c0943f00d61bdc4f0937108864b72251c4e517f90fce330866f1a062b1468383f3084f58b409c86f7167d0fce19e83492516321a1f0c0a72da611ac1f0865f19950f8638b961480330f342da925900321dea053c3e1159e029c1f9842707c2029c38384a3159e14b41f044a3abda159a21dc7090e0e5d1a213c3e1159e029c2a58549084e10ec2b2860f0a5e07b455e8d2888770f84567854b0a921cc436d442787c22b3c053870907e714b42b243e199aa1fbc0538acf07e60f844c385490a8a1194233871703f613846768d5887c30f8466a80a70a92151421343e199aa2b3c05383e10a9215141e78d410946266421d4427999635021f9c3f3014e109c2548a5108223bf2254c0a7159e3354217846508ce1c5c0fd80f501f2138466a83cb07e62b3c1f085490a8a268c31584a907ba00b2528c0a7159e33542178ccf088a371c66a80a70a9215146c997670206332c528419f833e00b266ac5450a962f7a4c3ce8b0976130477484ff1df10fce05383e10a9615141f98cef19d20f8c75383ff1b250fce56780a707c215141f983cf19aa128c67d8987087718ac232846b087607ecb5e4cfb87e62b3c66a84a3079e029c1f08ce924b210bc00c862b08c933a674583f71d4d335656785490a8a33fc21785490a8a33a21f9cacf085e15242a28cd5159e109c1f087ef19f6146c0fa84690c4e3504b2783f299f71c442324cd5814e332e26e84db03f61c5c2354cb18e0e183c0f584dc959f029c2a3854915962b3c6a98b458e6214e42b24acf814e2b2c21392df0a96151c65881eb03da0884270871708d6345c6658d2f159e2d1409c8cd49963183c38387090e621384ba28cb099ef18bc2354a3f808e5a3a3bdc4310b310fce77784bb097e1dea053c545014e0fcc51f49b788ca119c38b88d383f6138a053c0a711a626dc23284670e2207d428d49b791a6029c23280a711a6337429989b699db14cc66e49b791a60fcc1f085490a8a35641e784a3136e18aa674c465194a189c528847f1aa9337623284670e225072667c5130a2a) (ReplayFast.packedGroup 6 0x1dd43cc947695530b3c571808d088a371421f8f0118f23aea375cc7d0dd61eee571808d088a09d2375c6eb1dee07bc7388c7d1c760d9c0fb8dfd03a206cc55446eb9ce231f471d836706b207f438a82010e1a07bc0fb86eb05fe1bb46358e5e8dd71eec01a813303de1c342b48e7118fa38ec1b382a50e2a0ea41d383030dd60cf46538cb515621cb456247bb9dee07bc38685691ce231f471d8367059e0d640fe8715075208040fb87bb1cbe0bfc78386eb0ca620dc2d68799196a21c43e8867d0a4a0e6263ecc7d007609cc6e24c7d875a0ea4a6e8ebb1e020b3ca694c798bc63b3a615c4c12b5d2b8e78083a907562b8c7838c2b1c9652b4a9e86611dce37f416384bd1c5130ae6158e3b0b4e010c6b68c7901620f4432a8ae31e0e07f410081ef03ee0b4c7288e5e98f330ac71d8dc51ce2313ea4b82d924ae1e4c9ae4c2b9ce20eb41d494dd1d76169c1398dc5184317d416c938a95c739c40218c2b09763b9ca568e4b189e194c33785a707860d6438a83a90e1a0eb49b086e90f261e5c3db92812b5a3aeca6f8e3b0bee0d9c5718853047e3082635c30f18f1313e16e8e7098570ea41d58df7059e0bdc1708dfd2866392a5f4c7db101211e430d80e1275e038423c87db0ee255040834bcf8aa24f6a145c28b04a52e46a2483850db21a325a9c0471a091f6639187d70fb2221c43a973f0d7d2d2e1d1815d0f152d0e0f98384967f1a8c19c833b05720d8a27ec55d27f213f2598c6d92c992c8e36a876e8d0f15f4343463f890218fc9734ae58cde1baa571c65306ce0aba38dc7110e361c24acf92c495bf187456cc7290abe1204a9245e38b52178a56acfb120792b3eb758f0e959b0be41b14acb891e518a562c17f04265012158c11f05612af608f8dab05612ade2d18232956b1c5cb9783389567084cba04aabadd6521c18147b9a056442c16f90608e1716bc2d191388bf300f497240b7807608e4a4980b68bc700ec56c456f8b0e15fc2f243d7a30a464c22a918c876316342c285e4873b161c2bf85e286bb08b4b944315856e0cca12ec72702be476cba4423d832a0732046ce6706ba0b3c1d483ad011a38bca6e82731cfa3a5c6d881ad8bea4e32046c257011a0d9c723956307ad0236a5783ab075215bc72394991d0e0f5c01d950906ba0b3c1ac8d77073a395c11887930f32495c3e8825d04c609ec13c85f90e1608f418a8313011a0e640d681e710b20ec41ca470b87520eac5c8456f86ba0b3c1ac870b295e395c18782330ade1ee2385c35d059e0d643c987b715561c2c72b4aab861e1eec00282ac8e171e4c6c287b724ae0d741678c4f04c6195400682ff0e160aca554c3a915e929c601c81af017928ce2d4951528f528762de85da90530ea41d582f905891c2e3298e9a8e03084c10b89cc80033ab40008eff0e0220a474984411d7e3c4c76c8553a1b6536a000c0010e0220a4749854d0aa63b64756870b1b2e10440868a328e171c044148e9308823afc76c845507fe00042a9870b143a33c2385c70110523a4c2208ebf1db211541ff854d0aa61c2c50e8cee8e1720a47498ed907fe1c2c2d980010902559c71185c70bce28762068efa80030004385c5a91e25000631b870110523a4c2208ebf0002365c01a82350f2e4a0494a8f12800320a474987010c6e1c2c0008eff1db2110475f855308223ab44c3c4551791000638088291d26110475f92a50bb6216c431873f0f3a08d40008ead109e115476c470b8e361c2c325870110523a4c1fa9738905320a46cb8987191520a62d7804310523bfc11a879b0fd20f541fc8eac90531c0408688291db2154c2d780430a9a287475f95331c7e3c4c1ea87e525024a0c31b8a3308263bea50ec8291db228747564a51803a38c2389c48117bd1c063808d971b961534aa48efb082613c2380cdcb0e023c5c2d687131d7e54cc71f8a512bd11d8ea0c887e8e271c0478b85ad1b96024401d82350f361d9c53847018e02016475647019b961c4c0fc8aa91d7e54cc71f808f26263bb41e487630e02047c6ff956b1c9d1d8e01d87450ec629c2554c41f089929c605c8a5182063b6250ec4552b521f8439f87ed2a72388c2e3806304a6530c1428e3e930f0fec75648299db20fdc756481f881a4cf23dec5ad29063732380c11b0232393ca988eec8df3168cab293d11e5117662ec82348db708842b645438abe4af49b144278a46507a0f2c0df0f1907764198828814f59a40be40198a96029c00c854717b9029e40f89870032029c33787010a9607740f286f90a9214b43d4842709ca34546648d27159a0d44b2e962d168604cc110819b03a1109e4c3852d0f520064053866f0e02152c2a181dd03ca1be452887bd1566334466386db166259741a48c7d0d52334c39884268db7152c00c89870a5a1ea43de8cb9014e14f432e86850b6a16c436d47bd930e14b405387bd0a7a197434285b501b211423dec9870a5a1ea400c80a70cde1c042a581dd03ca1be43de8cf514e22d2c50e8ad494e3261c2968019014e19bc380854b03ba079437c8aa914e20d44afa84091c712aa64c387a90032029c33787010a9607740f286f9143a2b5a3dec987103e29442a1873127fa07a43de84d5084f4ef42134a5189da207a50ecd1f1a7a334c1a8965c903f00642a58547103e28746988539130d28762a580190a8e)) (q (ReplayFast.packedGroup 6 0x26d449b84fb117a35cc493861b0c3a26244a0925f0a3e350c4ad8945868e5532493c9b5126e0f3c49389450d2e1a64596494587424b5c47a84498a7e1122493c9b509f622f44a284750d9a151c1d0893724be147c2ab884510aa1a6449349459ae60e8449b898924be256c34c92d715c623c245ec6cd0a8e0e8449b83cd079e22ec92f88bd11621a644a28855108a26ec23a89b71171251630d861d117234b445744fb83261b342a383a1126e0864240855f108a13ec34b957b128913ee2af88450a8e24dc1e784fb13263c3c4ae8699128b215430d861d1b32262227dc55f108a20c424082190a8e147c27e84fb0922381470c869910aa186c30e898b1a5a251270cc55f109621d442284810782386442a86412a4e1a542fa8e118ba64a72702c55f10a2211410c83cf1c0a386442a869109c6055c3c580df01c2384270cc61b0c3a38464ad8d2d127d38162af884504321a6442a861b0c3a38146a183470a8538161e683cf136e25026ffd32512311e3e1a392ba892b0f3c34b869913410f9e1f384950f1d34c623a8d30863f230c6d185471b661efc3a88dff063e064c152944912ed38066a3891896671c945994dff91fe36cc461818d1b461d426fed3570ab537e680f82e12049378610c931e9ba70ad41804dcf8c3a575a6e5d5771119371e39b957c9aa30f3c34b86991aa1368e07080df1b45256e1e7895b1e1e262a458c3cf116124fe1e7893f1e1e2512493c3cf124e3c3c4864d3f879e1a5c34c8d3e9b8b5cf448c4dc381b207524d0c9a11e1e257a6dbd6e711fd03c607884689b670e7c1d28d43129136c612b82749b4b186c30e8da3931e34b44a44d9d8a7e23fa6cccd2d128506ee106818d0375349e0fc871e933f0f2c1e7899f1a4e12e426191c29b2f0bfc0a8499f87960f341e7905d20d641ec84084f5096a267a6c9cd4312851fee1fb8455194e1fec2144095ac6e0fdc20191e880b7025402d4d358b5217d4a30823882a716bc741402382a60fd43d38023003602124cfc9971a6a267a4a6c2f305e2421248fc29d1231054e1e5815322fa56a43f29281079a46341e5917d2b5a468a0a9c91f1b26253416c82f11b2e56a43f292810056006c1e6815320d656b4841494d8b2a00ac2c1801b129a054c3458d7a9b2f0f2c00d910924a241726c9c91f0b2a00ac2c1801b0892364c29f894d0d1a05446bd4d9385e60bc42ca802b0b06006c29f868d02a2421248fc91f059e4eaa48fc7a726360f2c1e691b5235635cc48f84552371364601a85a92a2a08d23d3c3cb14ba1e9a48dc2b5066a0ccc3878b428f4f5b3448d4261807a1e9c1304d89842638e26c3c5a70c1a4a1443f4d858b825b026bdc3cb079e35e69a591cf210a12f49104d778e1e1ba26bac5331a6935ce1e68ca49ae3037c6b7c219020d35b610c94430ab9359610c848126c935661e68d1695c70f2c1e680d10a7e113a554cae31551355e19582549aa70f3c0ae815f1aa3258c78789a4916322c478788bc9a9b07a496349bbab8e22a24dacd4d136a1ca44dd4d4d8e461c944d84d47843e0efa6a2d23d0525350e14a89189a8311dc24089909a7f239c78788f69a6b0f341e794fc9a63186c9b64d2f856a0c0a696c633079a03ec23441d183e607ac0e84d2ba43e472425d92289a4f0f2c1e7921f239212f48404d1d889223d268bc62708c9341e399821f1a0d34561e7815d02be2cb2683d58d2af9112606c83cb079a1122596c95d1e1e264a38ac715165a527a682d15b05ca466a681c2f315512c065808c0899ff1c7c2858c3a99f74d142434cf9856a0d8a678c475179133be8dc9211098e41c2676d079097a4822674c533087902ae055843c99b711bc63a4cd5813e58ea668c34f16fd333e2d7947c99930bb417291a495472d3c53a813f1545331e17f8362997b13fc2a04cb997c211dc6024cb598160d3c5c54c1b8682306a659c73327e9329e01e83d499335604180404180820f52643c5a10b7a505263fc3671cca098a375c18d0dd531f610785210ab931e63a185e522c9134629f845088bf1a5c0af84790c36038422f950109a131be354962498d713fcb754c43870a537261dd755096130862da868c982f540c3cd4b398cbe2c9627f84b095c70b8417982f720512aa655482df05e24412554d05705b240c23c4c15d0f1253a24aac38d27091dd6b61928a8dd7083c290976327f213ea154ce7115c602340f781f7055237f4a5986eb035e06cc6e284451ded1bae3758af105520bc46fe471596422cb459c8b2485530ea437583ab2866392c571808d05523bdc222843f1e02371475d85a918410aa6571808d055216d41d486eb075650cc72582d90e2a1c340f781f70a3a15a43ba87bb8e2a1c3437647758a3a1a346348c770cbe147c28b8c7285531bac571808d009e07bc0fb87751dce049c0a982a90f2303640e942a98eea3b9c0938f070b5a0ea437583ab2866392c32982d90e2a1c341d694911e021ba46e28c43007620dc62789551876305c15487930f3a1e4471d47759e0e0ea437583ab2866392c16c81fd0e2a1c3438c83ad074e123426f8c6b1dee1ba46218c5118d231bc1c6848f0f762c8463994dd29691bae16786eb1c9652b47738aa91dee39c43ba8dfd05fa3c1c635c17b0b5a531c44047758dd6392ca568ee715523bdc25c8e710366046c167803f028a) (q (ReplayFast.packedGroup 6 0x22be48a88f3115e0e3446f48af91e624b410d93810fb61e1446e822d045e430c31b827521b202c42d4845910de1e7446f8233031622ba479c22f045a24e499f890e91e31f6c3b8835d045a558c9e048eb803239ba473c29f11b92396929845891c7036413a48dd86ba09dc116926104e9236697c92571bcd235e32c925b1c7922ee06c87f9843e1fe245bcc6f09d50d76481835d052e22b218cc3a3045e08ac11690ff21aa0c64852435d86ba240c14a891486bb22ec10c80ff1206224c46c835d116e4e0446b891c86bb0d74481838d1272237c115822d0a7e522406c8d4491b30a64497435d86ba240a46bc51d17d10d761ae890e917722ec496431986e20c5e1b9831706324afa46ac72f0c95233e292897c919b23f41c68974919322d4459838d115522de9d0937b08ea22da463c8c91352231c47e48c9919223e428f88f2919314842928994918f148c4cc48c3821a2c442254217842e4d8a45fcc6f09d922f629d923c86bb08bc1168381070607d4388835c9177240c49c93fd03da4ef41ae48b98a5a10f2449c0fb0c660d720eec1dd112522c623e9698915f0b7c0db453181b214c2454c0d9166d203e6a3880e8fbf08bc116933e8c5b18b414944618e1e1c1c6a6838487cb0f94401882708c21bfc26947c38d3205743be87c1110e05f4a7486bb0266517a3d3c2450aea0aba3a0c4c3097a457a365c629156918866328481141d020e02480828b2b1704b874583806e49ba27dc5230a4a358a247cfed232a06c482743cf98d20e445a843cd89e250c21e5c72b2a510c7e9c881cc8543084c9b48c4884471cb49e741638d3e058a0e8c52525dd00ae0f592c68047087406892fe803724dc466801b06a20c7a00dc3cb11c60f2c49e801b0a7e347200dc023127a512415286d5079e0f3456888cd0446085449b81d10036596c247895f0fb6147c426855a80370a842ca802b0b06006c1e7868b02a20b24b928d7a891f008c0cc893d2892088c46689370a7e341c6e241d1842a1c9434c815d0f85008e1e588cd0446085449b8725054224f401183cf12da23ac2478d750a7e25cc28f855b10921df4443862102fa04cc4cf84eb099e074427d84e30d321c1c3878ae50d751886466893d126e0cf41a88e00879724dc1118725119a24f401183cb12da4cd46ba884912e620ac247935906922b2c27d448f919a008c0ae815f09f50f2e1e783cd15a224dc466848f06a20f2c49b88cd06a2088c4cb85212a99123e1e783cd15a224dc1118725119a350c18f83cb0c42265c68a89432ce2037c075848e879724dc1118725119a0a841e583cf266a2124443935927ce055c03587a709e213ac271869128dd0c7e6a188cd004624dc19e8349069e24349a886ca84472334150893d004624dc4cd89771b66354c6ba89ab0446230c1088da3063e24643998741014e0cf41a4834f258e258c4a881e92c251d0615088bd12790c7e15082231186368c4668211127a35d44d5802312ee1b546a989371aa236cc4cd872706a259244a880a711fe596c4b1831f27d1029e2a380a684470a8449e8d751356151c4668d531b66008c4bb899b126e35cc981898f11fe082409c818d04460d44a1080eb052e2522111c2a1127a35d44d5802312ee4c0c47f818d119a266c09c82091ae6263c2a38d531b66350c48c89490e66088c07592c7067a5082053c139014d0a86150893c8d97244c48d89068c430e7c1d28d928aaf1b5499444fb879e25bc78789568047008c49e44958e0a15aa247c9891ae622ea011cd75004511263a08076884f1a5cb2988928783084c9b143b58e4e0d441da402380460a861e583cd0a72111a011c92b078224dc011819306ca0f2c1e68447089614746ce853f0162247c3938db71b51008e49b83cb079a008c22488f5166614844238783089602c49e1891e80470f2c1e680230a7e111a011c51f126e497c3928d590d9a151c1d083cf004634fc47888f71e1e239c4a28d4311ca188442a88450ab60854464402380464c946a14023926e497c6ac80231bfe083c49b872503261b342a383a1091e0a84213448f926e2ccc428820f0326151c2478941127e03845a588ce891f24dc39283a1079e037cb388157091e256c31092d70d225bfa247cb3310a2083c39281930a8e0e8434c8b4b25ae188446a4427917222bc45880eb0c42572c45443c1926e0f341e789b5078226744d889ad24be147c4d38f0f12ce109c24785571092221c24a8d43129618844db8990892b1a641a387df0d760e34337976f1201123e1e683cf136e26446a08621118e252c5718d4311ba4d344804427879e497c4d38f0f12ce1a6436685450a3e0e8496b8855120221142ad821915c6231a1e0c9b5074224dc1e08427132e26ac24a8545091e26346968d73128e22fc30e82190902157c56f884526da17442e988550d8e1b2c94e448f8a8a12541d083cf0c3611d424788550d861b1c36584fb11f6083c0c5933510a24c946a1894701d6235c9678b4b134113ee23a861b09f65acc425887504360f049b686430ba2384227dc53f0ede2462247c845266a157c47d8ae3117d109e4da83a1126e0f3c2a386cd09f635444cd8da510b21f4c46c89631e1e2694247842691b3151c4da8da5126e354442a8779133622f446c834902ba4e92213c427117b36741e583cd088d058e247816289f7) (ReplayFast.packedGroup 6 0x118623c8d1880570d5c2309675066e1c14015492388ee11e46a4491f808a501a48ec12505fa0542477c8ef02ce137248cc75f2935245606f88f68f9352ec3f687c8922714e422641a5834a1b7cb2c48ff8a4a2bfc47f8bfa921f22d40e7490d832a073a12dd65b056a22b412d48ff8a7e23fc6e149098a7a13aa483c8510fba5cf247fd76f11fe2fe44818a87198e240c5de821b0e5a04cc337966717360d4448386bd0d76173c34889090efa05f40ab83372a7a4c0c4fd854317ee522446a490992065d0c5de49079206372c5de4903843e1ccc14a8aba920303e401648ff8a7a2fd247ec26d1e3e166247dc0d5018a22aa47cc65f2bf24c3227ec18d041e13f247bc48104324c8a478c4792bbd23be26d94310d420b22476c29929b923a67db91cd080a483a2c6c58d0b8e01a401648e78da61ba246fc0c3022521ee108807110f641f246ec04f1bad077692695930e7a09dc6ec416383ba058a00dc01b16a5236e00d89ae8daf006c36b44838036120a0cfc01b033d08f600d823c832b006c0ca48d180364ea2467c01b2d91233600d96b09197006cb57462b803618aa464c01b281d231e00d946a918b006c68848c180364bf245ac01b2811030600d80c09167006c99d48af80364b2a456c01b248522ae00d9244805b006c016459980361662454c6670a0212ca1d9c15f0765229e2018ca68767084c1d9425984b2112a452c1f71a4d228e275841a83a3083c0e847fb8b4e1fea414c0471b2d1c561d787148e371c7438d45438436150a407c5a32a0d1f0e39696b28f1f16ac61547898b4651c2380c21b0e010c560b283148e8b04944144019803237ca363c0191d091a7600c8d8e8c3f006476d458580323b5a2acc0191c4114de00c8dbe86eb0064770437380323ae21b8c0191d990db600c8ee486bb0064751431b80323b42079c01b04ee0d7407943198746572a18bc20f26850aae1048558854f03e4034425b8e1e0cea12cc4510a6a10f2003c8a9000d08fe29b947283b70a741b041b7ab8e0d243e18848800f06dc0039623127106de49c80070b2e16140db85390dde0d84b68868a837b1cc49e341b79272001c398822f045614e49f2856b03d60cea0c9c0191c6d039e00c8e48800f24b40de81db0a8a06dc14d80e70326001c457822f045a24e499f835d074a25e4462836d06ce037c4dc878911b506f60db829b045a0d7413a80b1037a561c45641bd836e24e428e88c70edd06de0db800711da08bc1168939267e2604073898306ba09d405880d31192233cac341b7845a09d4117822d12724cfc00388cd01ce064c46f838d12f2034c464848111e21e3c4bd40e7800e08bc1168939267e228c07388de832708bc1168939267e0d741d2822b032606f40db829d0e5e0a7c4ac88ed0e8a22d463780df12fe2404468898502be54d20dec193000e08bc1168939267e25d447e896113020e3c0de894e836f064c003822f045a24e499f88df036e25e44b28983071e254c0dec357101d06de46e8007115e08bc1168939267e0a6c484822f045631bc456872906ba0e9406f8481121e248c465836d259d064e46f822d1272001c117933f01cf0e34487400783262424117822d12724cfc48788af06ba08bc115825b047e424415582a701ce187c85485a90c224a7443780071c25039e117822b047e424415388af06e60dc41ae825b125a076c2a283a501ce06dc14187b304b2079c0de815d053a234212cc7b30f62079c18d8702836f08ac1ae88af01d608b413a90a90b521844432886f0fda1e74a618de52146110485040e7845e08ac11f9091055622bc1b9837106ba096412d892d0a8a0e943969381062e1f6c3ea80df01ce1e1442a869d215216a449681db115e4a740db88a4862f4e0496a8282847f22bc1ae825b125a076c2a283a5045e09ec13c823f062e0c6448a872d27021f54363818b06ea229442a91030d3616a494e46c7a7021f543e5835d047e0ddc363822f220616a4453929c8633076c2a2829b053a24bc456872909020c6218bc35d04f209ec2a283a506e20c5c39681bd11470a7448a41db8436086410788ed053622aa0dec7250e5226e20c9c8f70326260447e822f045631bc4d18549041a08b449c933f12ea062c1ae82750162034c46080df037a1f6cb888727136506f649c835d074a08bc115878503ce06f40ab88fa832723dc117822d12724cfc0ed81850e8a09d405880d327021f6c3b888a311d222ac0c993f311f24e3c47748a3830a08bc1168939267e062c0c688b312e24fcc9c7896a8e8b25a40c588ec83b723dc1ae88ff01be076c47388b483b70d7447f80df11ee076c47388aa83b70d7445788ff27021f6c3c2827901c6039c06f81db036f08ac1179091045a09d485480b101a617dc2d481b71146184408c803f25021d1247fc8f7045e08b449c933f11fe23a44b4872d04ea02c446e8da90e5e240247fc8f711fd240649c851d0dda231e36988c691ff2454396968711be151449c835d074a08bc115822d27021f6c13a81e70162055cb6f88fb867614749f248f7845e08ac637822d12724cfc1ae83a505360a7448788df125a24bc49188cb115a062c39480df09024b3a407c939045e203c18048f58a4221da457c8af053a22bc49c835d11be24b4497829b0e5222b424092eb0f6621349738c7d0a3a24a4479c6d30edd)))) (q (q (ReplayFast.packedGroup 6 0x38be1bd83029c4705b435482b506751aae2e286aa9c43196c33283089c330bac17690789c0b0d244f74e019aea0cda630c451183714b40744a999aea0cea54acc61152a0d3c60d4a95952a2a626ffc6070b3137ce4b592c499c31c8c35f495f87521c7c4af8ce09bdb1c640fe84e09bd3181c2414ddf8e1e377a6a6d13b1a9a3dca6f3d1310d6a470254ac3431529377e3038d7487131b7c1c44dd98896114421a85409aaf17342cc4b4f803a355a56ec96d261510ce219846895472d3c5518adc9b97264412741cf843a073a6e4cd750e3d358e6b190449b8b25044f94dbf868a2e92477d2b311dd36de26189849b67261426391d099c31b642cc4bcf979e1a942cc4aa195420d2461a4c5998b2338251eca3d08ea29226d4d21d0d6a48626d2c4ff01d1368e4c28f3702ee2b526cfc4bd098e403a6cec12b261536667e18fcd09763f1a6cbccbd089536566ca84c3098a44f26cad137098e45ba6c9c4c12081363e26384c5239135ee7b49157080244fa6bac6a70d4616626b9c6d7033e1462300c6010e3d358e16f90f89ab32f3c9904d57804a05ba6aac13d02fd354e1708fd69aa3199434744d989b205ba678c6690dc1330e6788cc31ef20fdc7bb4cc387fe10148bb4c7b98f60d0c6614d4d880a45626a5d1231ec2101488e4d499e96433420290c89a8b029407e4d43a24a468435a91a49a83100c88e4d2d9a5a3e0c6a08f7c9a5b34b48c383ff232d34b66a08d2c931f263c8954d4187fa10247bc4d3fa2523d8420491229a5b10048c14d27ac3a3f7a691c0070e5e347646786e89a33172c6ab498f931e469a67dc5a719f621fa68ac1c903860812310c62118cd3446b848362902320442434d078b6219849904cffa25a0bdc81942c3858616624ddc9bb233533c68c18f7d07f645e266dcb3f06c1218602b85bd10c1335623e8c4a9983049401649c980be119a4e0c9c91982270409f89bc998304e409e89d693932724507813713bd32462d185a9202d320636b89b298c32e34b378a9298b30d0c6404c4997361e6a61dc19f0a2d2d4e23d8b52985709b43034be18dae144a5efc1b316412e6e01c87770ece56da5acd4bf04612d4e2378c90966f17a41b183610b8a5c6a599c1b10b52579a596d2810fe12c46a498aca95cb16a42d6908e95c700ec78d8aca95a322ac26e4acb8076047255dd32108992a1eb638a108ecb046c0d780390eca02ea4f0c37904e926ee17b904e93730bdc8d249b78cca0b224dac47108de35a24d4c9a9136a11c466d49b59352318423d8c5e9367180421e450f8a1e22924d8c9f508ee2f224d7c9af1a6e11cc53049af88fa5a8a4d6c273089926ae36b851886ff0dfc13844b38122255a057c8c7005a12cc061819f086e02ba4d4cc5918a611d462b41a18342269e0ce802c934b145c21e49a3acfa11cc23e8bde9343159c2b281eb28e9267e4638112920f241cae3499daa425baa4cdcc972dc526664cc899b13ea2f4464b8cf0933711ec23889ff192e2f7a4cccbd3180a28042378c9717c1265e2418c8c910b04f41a5872d07222212015c2b500552656990844a932703cc149499180ce01941024763806e1d8a4c7d0551f0a46244c787470f2a1e224c7c059080205dc0198076931b5144257498b85c656d24c4c02502a1052e023814a930b26144c4907f0982416a4c4c4b5096e41824c2ccc12115260e054820493035bdc342497f8b5208ca000c001280d247e000891e921f0004487497d80025d5a4bdc00119a925e60008cfe92ef000461d49758002500a4b9c0012c0925c6000975292df0004ac5409f8002027a4b6c0012ea9196e000865a829700040a5496b8002567a4b4c00125e5259e00092ac8ccb0004332412b800204aa45ac0011169259600093d692c700049604891800222424b0c0012621257e00092b88f3f00043cf471f80021c7a102c0010409257609c9666929f01146f6466387fe115402c8d9f090d13ee0068005017113a6986868483e31624331939b06750006274800103e20fdc95141f183e24eac00044e9a62a3b4a000c4e91bbe13ec0008445087e253a49ccd5508e2348a274cddf09d224e24add4ab2a7d25660d780b692af4d7401d94aa92a70a7c50549518b82214a4a7c1f11e0a3af46e485e31da524e698a89391d1a3b4c27d8001129e37244a8843f1d7925460f885e31e09253e49c8e8d09f611140004939927207c49d5494b8f2a4974a89493992723aa232cc659056525261428274928f16042f24945806a523a4a1c0351bd1250623b8bb8927f1944a6b457ba65e0cea2a8c4170bd515369cb8299265d080e14e85ea83f3162434541f183e2250416784fb000207e4aa4857b262a3934b358dc883f315342a882f103f107febb4886283e307fc2d881f11282567498a8e4c83ff07fc98a8f0a83ff15342a882f303f313ac73941f1927e080c0ff81f103f24c5472f494185b24c54739493fa62a0b94739493d95020d2c5db49399b2a0ffc76945e78b8e179a46bc36711ad1d8e0818762926f16b41709700925f0bcc11987990f2e21c4940867d0aee4b82496c3fd2ae124ae2ea8b0692530a641284923882e4cf23c8c9231a3113ee27d851d2a5d153e28f89e089f71e446a5854d0a9e13ec494851f16bd24a62a7854d09f62d62224c0550891249e01f948e8f2314740f881f90f21) (ReplayFast.packedGroup 6 0x3fdc2f191cc948b232c325495b94ca256c53084791a6d256e23a8481148920a602381c7038200020e4c1c920ed02de05b8362902307cc19d8285250e4e6a05bce37000e01f403d8111021643f401680a9040a20a41b0816d0652043446480ad01160b3c07f80b70a7613ac88540b7821a06a407f83f508962a9420780b7202a404c4089000816f255c05b48119ffa20447e940b7807602dc4ad85ad245920a6088810b1c6e01f403d8828a217483c4ab90049c6f043413a4829800e0d841b18e3721fa5bd211ec07d047a1e7c41450fd8f3e04a418442b1a1fa0ac48bd51098a6603a2881c2b92d7538de19281291c6e081287cce9d089543c60c684f8839b07cc0e650e591da09d286fc5eb1112583a71dcbd117a62f2423a8e3a902318ec40850db833e146a86cce8b2bb611d45cb4b7b971a2dec1a48a789ad32b3c2754a6594ca35a423b8d3a9ddb22ac271412982523bb2866c6a5218725dc36b871ea183111c85ec46b015536de02281bf038a00026d9c6250b9926166d98985098a36da76bc5a327a608d273dc50f1dad3156b468661025a04a473d82c686830d045d14b3d8daa1502561cac318aa04dc59e4ebd8e663af2300d5e50cb517f62fe8600a15b27b45c5848117112b4e5f58bed090227e2560d71515822b4c2378ae6942718ac64b44ad89fe12b2506ca132ec2283423a8a10a14b08749a9417f82fe0854b2f50a38b465352718cb89170611d45c54c6798ba319423a8c6699a338c466883512cc933466688bc4a143322c8dc47cd88ce1194a2781ed03f61f327e1c0431f85403e8078bc29bdb37b45e74dc987563722848d195200e06bc839508b856a5bea808d011035e4202148cd1905221c7a5aacb5509d536fe6df8bc6a0ff0ea45da507d8b0e15fc2c78994a0d713ac9458c6b1e1d41760da973aa0b7251c3bd4fc3807600fc7e1503d83323b6a817d02f29b940c68d191851fde121c8c6466d8e2e1c44336862aa05f1d240744da588963694228502b917211424a3c589128d32e625a9220972f2a0c5cb8345177128a62d195e688c3292c514848108c128a6514954d149124ae4958b0496932d244f2847716b523c69d591b88e27578465c95e111e21c4a80fc62b08d5405e15a8e00a01f17545e24fc7856a0e147d8c70f19f13e76296856125e22582790c03912b53c761a88a829e3735d44684f1988f22f621ebc017262d0ece5da83d707653c5e9968acc9e270bcc9d54acd94a2011c03f88d1159a57220e6c1eb03991d8e202876292bb08244ae495985e2256227ec52109f9016e1e2805a847b001c11e4d55869e3552788c47f2e2507c633581f09e1b16a4771425d86a20972785c47926f10df6334837c9e131604258496184762582783c5492851029e10480a69b0f17dc6c34b9183322e42464c00711912316b2b88c4924f001c46541c98b7a249a0e1c1c90386247a782d0ef23ce42f4905809b23f93c0e17882f3208d0b0e0ce82c29e0347248e784c520b90f4e7808f030b4e0f4c3f2928125064a548724f03a18248048f5920f013643c2780d0df236a42b48d5809b237122e645c844a9bff001c6ff4e199c3251e2727ce4f08953bfeae48e909dfb062ca1e4efb97822e241a58a8a9df30cdcb2b88ac9c03380411583329b6f12e46db91c69def0d4457b4ef397de2eec1a88a849ddf330c5eb4ce39782301c1a88a8a927b24f45c04b5f96be338c1c88c7698f70ccc19c822f1ae92346b2b88d0965331ec19f8b2889bf25b426f4d419a8244a2161c00705860e1a776c12d04093ba688e912307ee447a773d53b1509231e00388c6976b2ed45844dbf9b7e2a425dacbc7071a2ed2772c2bb07013b86817905105be4402161c26d05860e12654c38d195137fe4598dfe9db702a41384db3a3a236cc8e289848e2b1c545e34ed9915601a276bc12b12ed3b4e27882a8979f2f3c38f4ed1a7a239da767c72f0dd93b3631495bc9d8b26441294ec18bc2166275fc65b27fd3af6369871e9d771cbcb6d86ec9d73051c0a4802c9bd31c3c6f44eb1856a069a757d1931efe0ffc8c24ead9f1e0ac47ac4eab8b4e446c3064ea98076256a753c0471e413a96a8a82389d4737dc89a4389a8da12bc1c4496186b22582750c6531a6b0f1c69a4e9d8c964a6cac84e9b84a600746404e99844a044a74bcd7519f13a560cf85149d2712bc6bc437d86fa04b41664e91875622b40168205025a0cea5a7cb4f04093a3607594a2839f4e440e74e8b95162f041a28b9e9d131e7c0a64e878a4a2c22742c7272dbd3a0e6078a91178e2fc45fd8ab386a22aca73fc65b0d090256b1b809523560ff48e54e7d8d42257a352c6a50b990ece5418bb907662f6a73dc3a9040939e6397864b0e225c1a739c70d0e3a192a738d6271cd339a42048405227139be383950499f7101467d4e699ec6100c7b84cf9867233e419d4e678086321a1e6c3cd09dd399619483609cbf1e7cb234e57915a0d82729ca8317c60d445dc4e518afa16243424e4f887a141c2284e4dabe239348f684091f3939361fe83ff1f75392e2d792d89023554422a88109c93427c8a39151013717ec04d84552a225542723c069033d390ea2884ec9c7f001c01647fd875616646ba86652cc516561e28594890f115421487fd090d38ee5db822317a138de054802c9c6329e453f834d151d)) (q (ReplayFast.packedGroup 6 0x532c9074663853a334416786370cc6532c7db4663a99640549008f3123d6040c3314abb8532192432385df000e178414e88890ffa163c66885df0bc2001c1ee8abb089a37fc06c88cf1b6d239620b83f50c6e121e7b6916722a64504243916311ca11047f0810320ba4492472d15322ce11348a6827308aa433c47294c2890f111421f8fe1090e4532818c5a925052aee1398abaa02711dc6324ddf81ae09cc06484431bbe2342731cc8b2269257e14e827301b2110c4af8bb51c57322c88e495f800e0ea44af870f1bfe19941c14d8781fa1e7a673c08d1c56398c6c38d8096c72d8c6734cc7803e331a7fec6030dc13f4e39a93989e43333c88e4cc999924a3278bc73725353bfe2da94b0936326c45e846ab8b321aac2fe480b8c36202a748d3ab226939ee73d82049ccb11ac07c93969c7725ac2cc4df98b664cba6f5cd75067136de342970c9acf26fc501835113e534269e4859899bf028c4d944878206121a663c01d034e2642657c0131bd531866ba833496a3598c9834a7b8b42169c8b8467f809e5cda33cc3dd019a0142270d5dd09c115c633f85710cf10d0e179912286830d04547834314f50d061a7834081e318ac0784b4393224e5a532d27909b613742e595dc933749fc9ff4995a862093c128816b264d23c630e936c918304a416548b98c561192408cc070902280a282d3630772337c6b343cf879e33621f5c3eb198902de05b83ab06c10f8e6fc82df05ee4312148c451089614144d940b787c602dc713836307c60bec1678361016e021c14b810d2b9a204413a88b90b0e1a9c72882712b921cc4b0886d5052122e6043829f0bd604349cd8c6f09da234ca3380950e1222e464b8c1a90230d8c1f182fb198e0d8405b8087052e0434b99827510221a0c2c584512d2a1b9437186051b912046228969529ba40bc21790a50a810f8e1b18361016e021c088810b2b9a5ccc19e8811008e0be4aa38eff18de1c1c38b899b2b9a5ccc0238087053e17ac14b810d1d4e13b412d930511820f8c04a48c1810e0a7c71d481186c60d8405b961b010e0a5c08695cd10220f8e1f1857f27b92046043961b052e0434300c27529ba5a521f9cb5119b10fae1c88b4087c3537413a43b38a3e34220f8cb450ef502de0f8829f016e0d841b182fb07660f841f58aa5009239bcae4807e87d709cc20a85df0bc21924323865b13290f861b182fb06c20a6414f8a510c2639bcb6d95c907c213ac39a864b05225a145a1833a87c33c3c637865f273625842be83e0876702dc0f8836305f60d8414f8a51000e09d40228d1b00fe395cae48b3f0e0e1c3c38b8e6f07e6377c22186ed0ef508f6630844a83e302dc0f8836106c623c4085810d022201ec11e82fb198e01f419e806b052e29946378601118232bca3383eb0e0e1c144088385194a0eca657c1f10216044403e8361016e0d8c17d88f1052e01ec53288c1081e5a52460c007205e02b464b87171dfd180645b810d02160b3c0038297195e16d4552807d00f6044407f83f50c021a042c5901f205e113437186e50e3e1a9c47e8db711825be481891929b6f483491590130bc647fa460c0ff118216a431d959a9183480480a908301223c82300c73b0d0a1a8c4608600995f001c20a89470b62407c817969494cb0444085832b1cca204410248f19c6e07c2125d1a304964682460d5a31d21118687f82df209d092e31d919283e302dc0038a5107ae0a8ca27836106c60bec12581f108c209a4143828511822a9402485b52002395c59f48c186c60b3c20a894707ea22e4228843d0a661dea230c00714a20f5c151836305f609d4125c361008a346c1398e5714c907c620780b70546513c52881f104ea09a481541f186c60bec1b08275050a22da05bc0b706c5070e17996b6816f02dc0e1836128621aa40b68f0f0c26103c12596db0b6e3c5c1eb8007053207c425888b308c2346c13985cd0c63166421a8dfe88c323c4225424b86c250c4309840f0b6e1aa478b8f0f2c2e0f5c00382a31182092c39d910304ea5c2c1439000849705b4354846106760a3412590c288c31aa419182b90c6243321e9c0451a36264a0e1c0b714a2001c1b081c31fa6104420985df0bc211840228d1b115a2cfc2cc8db707a52d466578b509b6f36dc98c43d38c9218dc1fa827306120c9c74985fd07a52b364ca827488c302dc0e18fd308c24e742f085df082610441b083f51ffa0d8456682750d4626527fec2cf11e222e27e9c1c32db64ca47414a61a342468c9d8918491e309d418482b511d9118614c81c386c20b3c05b83d714a2001c1fa833d0546070c20884130ade251c23080451a3609cc46088ad01e63f4c9df82931d26060c5f844618546513c23048b994c223c2230c3d714a2096422893192616147445c8d7908c223c20e1c0b705460d841eb8a51000e43f40e148c19a362302758c4af0611070e05b85b7221610547fe83612e16070c75888c185460f5c5288007008a09cc45680f3167e23041494eb1816e0a8ca278451183609d20e1c3d714a256fc2258563038614b448f8eb10611442e1518361000e4cb45668fd304d235d27fec0b705460d841eb8a51000e3ff487ec04907b601fc45680f300c62cfc800c8c1052609a46ba8d569ffb13ac20a4fd387ae29440038047265a0be44568a6581e64efa530d3ab236a) (q (ReplayFast.packedGroup 6 0x372c1be89609a9304bcb9641e5874a0792684c2f3222d2d1e5a489e308f22d1a681c70f0e2e1c645e74ce786ae02da64ed347016d318625b91c2933b2674a4c49bb8c5e1a920e1c1c3137531660b686a91cf63c3a61acce70c192df65be8af1071a2dfa5bdd5d123de46c420091d48a371b5c28d4a43ac722e3a19fcd991b3e5cac7fc42efa7c2290c2cc42d7867e2e34625834718690b5616a82ef05ae40a216ad05705aa44124b2c96516f6318219fcc59067e0d3464e4c8180b25a2a5afd5c508b126c65af847d136130ce292954c96532ca46194983814a260a619cb8d18660d1c6224c6192ca3422566c459255225fa020c12512dd00be020802f1f2501065668041053a2f52020cacd005e010473888e517ad2b36017841891cb14e475d46ab85723182017c29d005e222402087350c8e424ca2884ed0bc2001c2ef82990ffa163c3558acc805f239493f86ab00824fdcb62877b005e022479196c50c6e2f5c6a68d4b229226969559360805f001c02087350d56191c472909309da5b1493f877b08a214b431b82cf1b0226942cd93f72e1a00bc5eb8d4d255608e24d2d7590bd22f3c9788e2f04e9239635586470bbe178414c80410e6a112c13a823d29ba4c8488f846a8d57424c14e86ab1112514427685e10bbe33440208735000e191c14c87fd0b1e001c9fb80d71e7a377c9f28db68d57424c35584ed28a209cc32380b100821cd431b93f70192035c4d2970d01123204472923528d24acc8414c81970235346a485f72995269693f87350b621a1429c81bd088e5d7cb8f46ab80821cd432380070bc21aac1d5909309ca4fdc06480d720fe377c04488ad1d7e1bbc1998a91095e368c5f848e58caa431475f897d1a051aae020909309ca17842ef864701621cd400393f7019241fc044865511ca111c2b5975f0d5607a4640858f12da2692472c0b10caa110c4724fb989aa25e262dcf6d18b644d27cfc3f71ec9335666a8a089e7b032406b88d09e2b4c2c56a4e7d99ea28ec23b8d0e9c9f0dec7fe4e4782d60a9a6ecc07114fd36060468e5b1b0210149d54d9587ee3e7a6c9c5f71d49356679e84c71f713476179913c98b70fec8a049b1ad5228c21f5c3eb18b517f60f981f51c8d07fe6ca90351b26411a020c5fd053a0104444945109de424a020c0410bfa18dc27881fe808317f427880409347268c4d84ce7a50a0f522fec5fd08312916003872f148925c6a2884ea92bf112c78a8e4f070d198e16e82f5204d17f62fe80d90bbe178432386490532424c275844b04ea001ca6e8e7d264117f614e909309d6514444490c7011217842ef86490c8e0fd431b85fd08a2112c3318d5919ce3afc9948dd88bfb424c2f085df0c92191c1fa80070162032406b865511563afc4b885991a3a02c432a8bf112be2b5422384d50bf9431e14e909309d6514444485e10bbe1924323907f04ea114422586631ab3537c6ac507f859e0a742f085df0c92191c1fa800704e6035cb8690c720fe233cad286ed088637fa83fd07f1cfd447e0fa8964a237082c4e6510b8432083c4de4dd98bc2001c3318dd9179d440e30280ad19022f3a87ed3ab226143369d59136a18f4eac88e50c5a1e639544be42bbac020e0c15d8387005a430e0f981f500d1424e8618041053a424c85a50c3808245947b69167226a450401b96ef29c542d661c8bd4a127010420e41ffa2ca3db48b3909b226a16f4b77840703fe176a491c0d5018a234226fc007115e4ca21f7c29904a5010602087350c8e183c98281ef07de022426f804f168a3d7cb8648ffa18e448484991230136447a26fc29d0082137c4448735260a0fbc044860f03d6159432380070c6e248c2f088fe9247570c4918ddf0672112c2e28fa7a64209d226fc0410e6a191c30781ef168a3d7c2b2852d1f4e4174ba583ef00821cd49828089059e3a8a243d3270b32120c26f43ef80821cd430781eb260a159414e829f07de11142438cd11112570c5a281f1060a0ad46b38bb51fde464c0818f7e9d4b16a4752448787de18dc24350a587e644921f7c29d214a105c1f750a580822d1402087350c8e183c0f78f5f0aca14b47d3905d21072b545f8505d92da12aa7d3c74300821cd430781eb264e105c2f44f5f8cb61dea798c2ed05a63d7a78ed1a522fa12ec8ce4b7b84da1662270c30329f60c2a1a0c34116f50976a1884e080830974324829d0c6e010433f88ff91fe0fbc3a148ff855217a499e896b14ba2f5489a8f6d22ce454c84d91410b4e21fc3f087e50e7e4a04aa888ff2a7137162d48abba55608d2020c0410b66097414e8299053e18dcbac9259002a121c671888917aa33446b38dd308fa09c47d3920f21ce2a262fb8d90890f5a7c243404184ba192414e863700820fbe52e8bd480830aa489a8f6d0e86459c8a9903f0b4e17a499e8405008216e44b5909b0fc21f948a090b50e7e4a041f7955111ff4a0c229914d219e09cc056829091cb177c2f083f50c8e1924003844b04e6257c46793290cb637fa331c5df0bc2001c46786d70a8109762ef85e10c8e192414e82990b9e0a7c003841711ca338c44494310ffa198c55d858f086210d477984ab1b8a482c90188ff0a3e12e45448c0104ba2efa6e2cd671b8a11dc78e8be28cc710fc14c86490c8e177c00385e1053a22243fe85ef19a20b3c31b84450cc6) (ReplayFast.packedGroup 6 0x11c552811102160434003898902960e9c1d59485011a2a6c6428e5b1cb231e61fb93aa98ab2a94088810b021a001c4c4814b075a1c6462a414b8f3e052c45a81c108a131566478989273a011c38d8aa50222042c086969511a23154466d02f04e91c6e085829f08d6568c91b8c8f0e36513c9ce810b08d61c5c03e88d1022201ec46684130b861c742e7829f076200b43cf8307068231e2647c29b016d3226a5691608cef16b433b4c85859e47f25a9c29f158232fc1a28c8916a63212644c29f15820d1464d8c8f191138368b491352bc640fa4c0c5b113012c46588947a9b3f3a2c6cf499d806a38324c6c98d13390b8e17195b8966b14fc0ea45c18b822cd48f4432b865609420dbc725036d34065e1954d180933ae2788fb4918f340467541d3843a074c0a38149118d3fbe7f7945d20213fbe8288fef0362467a727c6ff2a6d349622286ee863f087418f446f88de3492430c63b10c136762008ffa89af135c6ce46658cca393c38f50bf81d20e022e0c5bb0b8242fa92fc5bd048944664a393fe918f231c8144ce18b524e24a3d4b2f8daa2c9e39886e895eb2bd45978391164d0f3e8da83ce947b28f458348a580b244621bfd33719c102a605488a50c060dfa495c0910855044e4958af8818303040894acf959e4a2a92ad3890465475e2d791d6a4a71034b9c4d99aae636622c8c63b0b2149168f18fad2e3a486279dc6ef267e3cea921c5b50931058e2918162a46f0a7c2f5522da26e1d04820522b86ca54f20fcc57d03f1487e2da959ca0af340c2714ca38cc2415a597cca3165d44662d68868a1df43bc8cf9119244e487c46bc5f711ad323e2388c8e8fb317543ec518da31a5884545511b8412446a900d39d082d44a646796da820b078c082501384220792666c6250d4923bea1888ee944f289caea84811999317680682f71f8926de89489b6962727b45c184771711283e62e9013141d2506aa68940813b027407e4a6d962629b2896c4b9226537b6681912d1bd93a1e7438c088587009416182709db7093446249a787023bac4d34b4f86c200ba052c2711db602945a751d58e3e173436b4dd782a2375c8ea428f851e35128ced1a5233a12fc8284d059a0a329a64ccc990615361e3ad800b00ed17762d194ff0bb931ce4068d87029931a66348c7318ed4546027970c9a3b0b9468e4f0799fe550c91a4ed9a89a33fa254c123095108fe0cd823e9d7b01948a84cc1874e3af2117c22f19810f9e1e483e69d37004c76c4b378b622cda6f4c7171bd124be1158e9a91fb1694497487b88fe21ea3efc7df11f9292e1d18f0691af0b6446b4a0d941a43f251ecc010a42301a3c8ca4b0f2228f28ffc633225547f667f92652469442e67f934f24692d2606c9646968f442c2ad49dd96922d1c24089dca3df47ac0da81b31f7d27765a489dd168d1e46240879096b300ec5ac51eda75645e2848c19503a5123e2479090a3d740cc89381b11fb1476e11081d2a3ab048427151d1a47644f28e7d28b09d5472629d81d480a3035c02851c7980e2e7c1a48a8aa2170854885505785920b1c09693009e07162435196629b9b12ec6e64cffa0ae3c0c67f517385e645ca681c7071a05341601e941686870d0c1768d04a38b29dc5bb835116d50d0e1a18d04a3870994aa1505785d60b9417690569bcf379c8de51b59eea3d8c25d8f6a85ab0b54b225195a46a3bac38a8d43171926e68b4912505ea40fa4a6c94d13712d565aa846aa31b58848854a239462288c1c689e8a2fb11942338709145545ee4ce83088c5f18bc23249b9937241428b1c0b70835020e0318082936326c41f540f988da03e2658ccb109b540b601f803b1f89123e816848e93fb27fc4fe925f13e1456e8409229097e487a8a8c28f049d45269059211096e480a896c66709b544ae480846aa2530ea41624433805a24042194a27944e28b233bc6770465236e48088db08cd4486398937096f72decb784b0196022fc288fc391178d3ec615a8fb10705445e66382529a27344c0ea510586f601022fec52d0bfa145a6b5cd6b08f234f2515c1ed0ad51f36a6e87cc944f289c515502d836606d47e2446188c20bc416c902c9d0f3a1c5f841b7842a06da35dc7250d75431e110853b2821431617c87489a27054409181d2995330245e38c3d981e241c5484b41a05232ba06ac0c501aa00b257acc3d188a0e3458a438b87162bd207cc46708ca03e4b824abf99522d02558cabf07162ac2513c4750902289a67acd131a1e11d467a4bd193ea2f4c2408bd0a12711f423d8a00999b11e46664ffd9ffa1c7a480c0f512012c9e1c58b269ab74cbc20c4d2b9a560d824eec47513b9327e34c8df0992b0a6c1b1469f992a327c34f8d5a96df187430d8b6e96f70bcc5bd50839a125a4283fc29506c540a60e381c10409262600a89889ffb258431a4ff98b5a3cf633b8238917f22fc1b043c387860f248db4e7b8b7a1762334c66928a5377e456833a9b6f11e46694d2ba5da0a8a662c96d261d0ac66d582b09973516c6064c6198c234aa654cca9198915ee6ba857a98c332e42608c60997332e48e74c738a3e31ca149c2930545352e3838d4a9b475484b7583830702199cafc4d9f973e2a2c6028bc102ba0a8245bc8b706c10df6a75837c9b332fac1118bba9b0310642784d4b8e1e1c5c5e7437d84a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x65474445918222043414b947f045601f4085948100f64e6c9438205115a02b42258111052e51fc115807d0216520403d939b250e0814456832f0536023420785910d0e358c8ca459189a2044414b947f045601f4085948100f64e6c9438205115a02b4135857d053603ac046829f118644948a991650b22459a0d0c1a126011aae8929167219e3f8462790f686ef0ddcb198af086ef04dcb2040eb853603aa0cac28509a24e6c728830281d70a5c075829f2e2e29fc03e807b021604443558e3b0476001c6688889067a352c8e2939b0afa407c5418a911cc223ec9698a690faa2552075c07d00f6042c08886ab1c760e8411d800719a20a7cb8b8889299e0cf40ca8bc50e460a5c6a591c5273615f42c385cb203e23145dc80eb1cc21ebc4158377177a1a5c0af94631d1a123436186cd1ffa2f1c5df88fb0e62067c0a78af719c61474ae04377912e2b3a0cac07d00f6042c08886ab1c760e84003829f2e2e222419e83510e56387c0c281f3033e06546008b070a8e1b341c689550faa1f2c1bb82a5066e1a4435388552736186ca278be29c3f084c1a8810b0222533c102815700fa01ec08581110d5638ec11d800719a2222419e82971a9647149cd857d203e2f8c73087b31c3e062c5838e5989a2303a71dce3b17662e9c1a88a7c9c77001c6688889299e0684102969711591aae3558c0f0d562f1c355835115211aae0038cd111120cf471d858f0b021aaa71dce3b1c6d109e1d084269c7701f419e888919a20c5403d802d0b16023447d826f1c7617342cc86832e1938ee78f8d749a970ae4781432b8e1e1c1c4b0832a936f1c1c19389b68cf7194433d48df83d607ec46f44278d9a151c213497d816236c24a1cd4b09b51ef62da8dfa8ebf17ac99e802e8e8f00ec176897d0aee4e32019c0330d330bdc3de445f9e52544ca50948d08be53ca31ec40900ae168ca7885bd294a250c4a287930f2a493492e94410bb653a434c863d2b6504d61e3803f01222b2c3af87610ece1cf43a3879b026937f6031951a9297168cab28401129507662d1894b03b137c63b392a69b87191c8954613811a184a430c10310c126464c897509aef5daca5044d181b223242684663812256b49f193cc85b7198c16d90469ac726249954923924648fc19c4d5791f6351c6684b35a6fa4baa47dc53f1669073600388fb0399321689894db225d2cd66e180d90a7e1bbc17e827528921a0c34088c9166a0a5ca6e844e966b09d4b7293e51a8e05440038b3505460a141348d56966b5b940a888d488cf240423348c981b22cd4bb785b502a2013c06c853f29124f9491e891d2892113413a94dd050a197623585cd01d2197499047018e020ee2149c27305251f8e3838d7682a303640a885b12edd1636a8f882882a3321459a87e32a3e16340a88d6310521bba0a8cc850bd616342098b35008e1f8c13a85e50b8a0fd499788c91a8e0a8c9118267003e23440a88889059e3a422c6cc850fc6547c13a8b351be2351c151828704ce5dbcb2885e50ade001c88c8e0d0292051c91f858c9be33214a8f8df08fc732142f285c50bd6251c59a88c90a7a08fc046931d082e02343f184ea99071b94371896b0bc923262d980d91192126459a48c981b237f46a38c85081a09d446482a304d2099ca278c831669383637286e30cb638ea641c5b301b2001c027853f2ede11344cb80e927da320a464c53f119137f606c8275190a2a94139950d1be35dbc6b1d11905fe075437286e31be532c614c9396990b036429f9489247a4f944b38275053253742348c849937015c4ce4c858dde4f94b7289671b860364a9e8275205e113262ac29d06c51b9e043802e8bcf16cc2f344d789ae0812367d487263a1b3c37349b980765304aab497d8b5a0bb479e495fa9364f8c771493fa6163182201c63b080630d243dc3c9127d1f6623f83e28ecb06349b3471b8396397a300c29f010d085e3ec82168907084c34b83511be10f9606f861d10f50f8e10880710e4e0d44ba7936a873b038494983e50ed505be384871709ca57ea0a5c14b0e52587a0a5cc050e46301a094c2151bfa05f2057c29108964b2438f408d853e0e74552810d08961c6c09480e902960f8c14f894700fa120c03d856f087a009405782a90222042c055820502de315404686010eca16c437186e52ca237223b2c10d154a04446bc8c8f01fe0efc779912522ba40fc4dc87651fc1180638d812901d2052c1f1829f128e01f4241807b0ade10f401280af18aa18040468aa5021a15043bd92df28ce35e405b8ef30e0a257c852459385363bca241c593004e10f20a5c29f02950f8e38d8129053e251c2b7843d004a12c41f144378bee098a1f1c71b02520a7c2b780ab0bd60fd41d8943101d2315430082a9011a2a940868cb109b61c1c38b84830b6235e42a0829b016e3b9c185930112fa3a8c89a83e31ac63f0cb504129855204440858c55154a0434225850712c610d421b8007053e32143a48129005a01f42f54c85821a0a5c9ee4c55954a0434228460185360234552810d016e180414f8b3526aa33447064601816e02340868b3506160c042d89580811b0a6c14f808d073b104c2f5414bab9a0e7421e408d816e0234552829f0c02052c1fa90de8c03043414b939d016e2a9448d8600829702dc04682cf154a2224748408d98aa) (ReplayFast.packedGroup 6 0x3b9c3dd8e55059e197432a8359075207bc0fb83a706160c0433794b3176a0a946f18e751b0618f47364e559dce39543ddc655088a1eea72acee71ce60eac1d394852a3e2a6c06788c71ca93b9e38e86550e1a3b9c154840d2a1d3b9e32a841114db39cc03d951e93b32a6c38a8e54936b26d44ec8a6c9c1316bc01e8e090469229e2d088a68cab19541d483ad04ea53742254ee587ea0fa2707c5f718691956058865d0ca92d0e7078b429d471b8c372896096a3171c5a84e9b845622cc3148f031d993a36031954700f6488a73dd6a511a9399e7c0843f1ef5398621f918a9cb717d404892e127c629c2643c407190d0046059806d002132e665c8bd6995b03a42264a6b95be29aa655c211042a278a60fc4810e5235b2510ca21195632b456f8c1e8973456c26284b9244139267f981af22f138ee1068dd49b1f3c046c784c3245138de03d807e9c3f0fd42f54d9da4ae1edc6ce4e1b86ce23626cec65318fd25461e2895086530ca46e54d87a72e10626abc61d050535460039129265122be45786ec90bb21c442e48d78b52235a6a3c005047132fe01f88431c2a361c3cd4745803a32fa385c7451aa1068600381a08bff17fc3854d3b8b4e4a5269bc5a12d351d962918764996f1a8cb4e4021804232da4dbc717136d0a2e032828a9a670cf46ab419d833a3b92666c5df19993486107911a851f019414743e9811a021a1f3c3e907cd0aee00382ba9a1707d4860422d845a440a282d2bb0a0933d6003900091b7011446d4cdd9f722b7261ac5a7186925960038964997f008474d4cb7802644aa62bc0072121314e29c8f9c917714d445d4b5399163f6a564c5390ddd26a642292d310a20e943c5828302ae4faa4a9cc5718a626a423b89529583013c92549c59bbe0d7a4dac209041608344e24939927245141ff8f7092730ff42048f64918f2f1c5c783911611209e8f791eb1fc606bc82046f5acaa29e2269c9b519e911be03d8c9d05360a7c237971909a62d4c03d97332b9a023414f80ff1332583c38b804909e23232269c07b193a11bca28807b053e03fc14b972f133111be237807b05360a7c5608cbf06a232da237c07b053e11bc560806b053632fc10993950efa1f5c95d806b053e01ec560846f053632fc10993950efa1f5c1e0806b053e01ec560846f053632fc4638213272a1df43eb8779104e057c69986f509a5231e03d829f053632fc0358ac1042611bc9ca877d0fae0f0495d8d0a88df231c49c847b08dd26d64da8d3b08f634da040c049081e0202563c035007e3ce24e3c63b1b2112fe56389c709022b22019c4bf0065333e2d185af2379288e511963108fa2afa578c47d28ca35ba553d09317a124b62178cdc885713cc215485fa0f2217c578906090bf24b442f840d2109217e496885f0bd51f2627a87c8925b34845538f430092423484790790c76333c042906d20f2217c4e4892d20cd333e66784411f9934865538f43081e4212667d08d20f2423cad89066989f17d46704aa7954e423a572c4010df12a9e8468aa71f9a55943ca925d20f22aee2048c84954f2aec8468aa720f12aee139908f1512409242fd08f10be3d0c31b8c4f1f9a00c45728aba98bf4a0422c4c4f98be423c2fb885f1e86218e31b8d9090bf313c8468d2100c640748338ccf0c6e423c42f83fd20f1217e2d18a1d10c6217c3ce92812aae4a547e6844120d9348614f9067199e012403f4ccfa0c2010c627908d0b4618dc851969a933b0a7405b46f980b200d44ce823510d21be44a582110f261c8ca7c8d20990b168c31d92631465317e1399024989f2a94830907915e3419c558c3f719152a9e31d908e950f3cac6ce900894f72ac455348fb950e11cc23e8c5e91df22ac82b48c5a2b2392486848c382d20cca45ac8b523a245ba45ac8b522be12ec89b48b5a47612dc89948979dee2c1a3fcca91174a0d2460746ab824e524232ed5191ce60aa41ac823b07560e9c309935b169d163647182730b1a1974228458d8cba001c0e081c70d56163403d8cd72b9a22d413a94df2d291aae14f8a5110520eb41d484d104ea36b4138465d808e2a94921807b00fe018402f865d205239cca8f465d808e490c03d807f00c24cb448e833300be29446188aa50cba4abc6e38007089a5b6c7378c8d27da2224acb80e90d551976023924300f601fc02f806107ae4cb42da8aa52a3e11343fc82a309a209d4144865d0e0e39fa3fcc0072afa351c10f87f90e121a14102912b0b1e02aa42ac72b07291bc6378927a905723bc25747cba52a0244a4e476184e60e1a385c2892e611b363858ccf1ec6559c84a46879eea0b847ab45aba246465c35a919a8b2316ac33e407b991e01ea0cac2d9275503ae1fa8c8a80f703ac2c8840f22ce1644207807b01d6043404683f51fc203fc0ca8687228a425c31d859d0b7a5364a3d4687ab6245920cad09922ae44fc2ce805d032a00ecaf48e7b28f60244b258e1a8b2301ec075810d011a0fd42c88fe51fbe3f9c7e78fdb0c76399a2c8c0eb00f60fd4343808d0b22000c53d928e8d0f01ec1fa808d01d61644001913b190a44e22c8c0ff0b2244ec89c90950d0e16742de803b017253943b04687a26244ec31d91388b2329eca0d4195807652aca3d407d99fe2e3203dce3702220a5c9cd947f2902042c03d807d250e081419785910602)) (q (ReplayFast.packedGroup 6 0x149c41e88398fce38ca40dc4290a6e16140688375088220e41b940d186ea0db42148537096e130426283710d8e0c6c00c881b0d3a28fc06881bf038a258c040481b806a11041b9878f8bea296a214c36d06ea10a42c2878f003213140d8884305ee31223c7c35d10360dc43c786c70636152c9ad88410c3e35dc34e442986da0dd440d837108521b1c5fc837318d6039c170835d275620ee1fa883a885310fc1b9854b085220043ce876910360dc401d884326ba52e45608018903730ec3638bf906e6206c21f858497f3152c5fc4c3b807a353a560c2cf03522b025fcc5a51de92f9e2a585491c391d1e35a87469083049c2a38545147e50340d482cf0a5621049ae4bdd90524c6257fcaff25c9140e28184d692db25b4662931d09aa140438f483b87f20fec30f83e90d3914a63f381b10a511e3e2a385450f1e130441d4affa53e3aca420c79d10812b6e1fc8eb287db152c2a4805907f60fb23d3c30f05a61e9a3bdd75924fe001c3bd85b127fe4cc46bf4a4f850a53724e5cc8b1ec51c56270871487530ea4344480f8d6a53b440749558f5a0a8a489ccc1159d1c36206863d082600ba251cadb09462d3233cc07b0cf1129601684a518751a7e12480688b9b0e3c77e43a9a2321cbc1d445538b6617ac241c0070c8e5d642f48d7f089a17144b390e482c72d1439885391592058c2418d9b24d20054a34873126ee17ac4b5829927bd120e929856482c714e43988a4f0dda4eb40038ac91b1a22bc0de93bd11ca51a4337853d2c4636d4489804d1bf603242b284e50c5e173413981632b3a34aa0b1c70d111226d434f8aff02c6154c2418523175a2f745df89cb17d22552241cbe7150a120c5dd4553a29e450c8aa916b0aa645b20b1cbb318022e8c5f7816317f11a7e34f96f9181637745e14aff95ee2bfc5348483160d244e4898db58a721cc40038d8d115e06f4220856b04ea07b467b80e894b716a49c482348b9b4f942e688ae949f14e456487311b1a1a2cb72865a9397296c5278ab31395366e2068564945728ac80f45698b8e2a6463781eb09da15a225cc4b922b6217c25b907a9b1b14e42da86ee982f529401a8c16800307cc0004d8bac461a22194d5c906bd04d609a83289b0704d4744471b826a1c6a4c1c135130535fe09a8e0c815f04d40574c83826a320a4a1c1351285264609a899083a704d40e94d7d826a397a332c1350cc935ee09a8ec498e704d46394d15826a4752052c1350149337609a9116998b04d46624b41826a2d0262cc13518b1331e09a9028991304d466e4c4f826a37ca243c135090d2f4609a905c979f04d47af4add826a3452116c13504592aee09a8adc918304d44604829826a20a2558c135198d2a9e09a8bce94db04d473f49d9826a38824dbc1351b95000609a8000923f04d448f490f826a243a4bdc13512f525e609a897892ef04d44bb4973826a25ca4b7c13512dd027e09a809e92db04d44b6465b826a196a4b5c13512d525a609a8968825704d40954963826a258a448c13511211e7e09a879e8e3f04d438f4205826a08124d3c28d2e5d261e24096d4927324e46bd44d7826a135a4bac9f3176e11cc5dc4965a4fe1dea412c2fd24a11f3e2a0844321b50e9e26183a68f7704d44c182708f0f08449db471d97a22a9c4ff847f18091c6602392508e1b172c76d468f9e36222207ec13529de03f44ba4463a01e2eda1bcc2092c11010609a82f9024a26dc385868f064a09cc38680410e32251c2b7954306f60de438f82052ca25cc42d9846308951c6609a8647220a25a2386c2f9192a19241de894723860a8a347c2f90d1e0ef41ad470b87760d8a020c13504ca0a24020468f8d1e1c2c32389468de3575c2ea847b1c9d0afe00b82bf1df11b66178803f0f9d197616c92988cab192432380071b86345c235804503ea09d44b288ec8c7b189ca278e64875b0aa482483ad20a616cc31e8dfb075a414c1549049081a414231ec3ad20a60aa48248fc10c7a2a9479a463da0aa51ec3cd876720aa413c95380090b52040c43483ff20950f8655d93d128f50eb682a82a920920eb47e08441209a17d482793b120950eb682790552b62412a154c2a9209d09862d382608587001c2cc82710db20b0a1d5d4a1294d0ea609a8ebe874f130442f4359851a4e5a154cab120950416038877f0ee20414a1f4201809e012c22841fd8b7a1bc20fbc00704e6035c4d341ef8f0e209209dca8514d204fc53c41358e1a1c7432a8135027607bc222950e83df07bc32a813b1c4e52bc38c8049040207f41d483ab074e07dc154853909da138c64489d8840304ec29d81f783de3b4a09dc1ef1da61c3409d41358c7a1974968865d0c7a195453687bb075a04d46be8d9b087e362c0fb85e2826b0eb432a843f026a18f46da82010e3a29b423481350c7a36e40f783ff130d04d609a85a906b2015c1d6865d0c7a1eec7918a6d0caa040ca3d8869298a10fc1ff8e9e826b18f46e8835900ae0eb43dd8a6d0caa040c21f8e03026a3b0a1d6c3ad075218f41f0844c94db0eb41d38edf054618dc3dd865d1b1a18f46de947b0f2e4a0401a85a914da195421f92951d6d29b66de947b0f361d9c6278eb707520eb4a6e8ed51c691eee0f7867f0ca9197655286548c7b19542d981ef1bf507de6bf82f11b0507be32a81ef081a0aa20f7d4af14da) (q (ReplayFast.packedGroup 6 0x4c4b75866b095e1914a1882cc8c5f3c1458089ab218635ca304cde9191911562d984410c5e345c2f24407a89e1f321fec0351f5906563da840681a340ec068903507fa06547df9253207d0ff682190450b3a18ec0ca8fbf01a240d422084450fe240e42fa860910ce49741fe8273204220f4799810d01050ff682190450b3a18ec80c83fd143906560ca9043208a56c481b4195832a3ccc0688aa52069065682281952072034481a8103016221643cd8767017610fc4134195a08a040c018927108aa40da068d0450b4e0654799840510fe1fac3ce80d0832b1d8c0ca863b1dca410a3b1c1950c76410c31b95a927561f84167873f0ec64064471902119fe40dca9c84530bfe0ea2471d5a90fca229e9408f0c8ec74eac2e392c519fd06563b19021032a09cc7df4763808641142fb88e3186906564758f33032a408404785af0ec506564758f330206101445390431c9656a480c87eb2066171c3b481951e262b2c813885f1a0e40e2475c8a720860fa4209903e91c70fdc81b48a7914e1f94940845920891fc68229039088e1fc481b486b806a296a3f8c63b0b3a21ac3f894591e66103c81f486b8bea4a821fed04320760ff481b48598b52034241ec5fb138d20ee16786892c72022442f483990b221ac53743ff87fe10146ca47fd820616a4aab88690f3600246f847a188ee2e5a32aca9106a22f1a0b4c33d0c9255f4444816928a21954309802f081a13b232ac649067a23acabe930502d21b9c444831528a20c3414f82cf0ffa0fa455285df0caa20e485b91b923ba36143d08de49073338c47d8d668ffb191c19e829902d21b9c32488eb2afa222414f800711c6177c3fe8d6701b217bc31b88391076040c41e48e3867a55f4444891b1a6617a42e2896b124614d497846e7853e17842d986e682d3192419e957d0b8e0a649ce88e302d22f542f485b314b905a6324833d11d655f4471930519c60a6444494310b8e094c0b4863d05160a7c6b386471a66178447c8cc7198a29b477988fb229123e619e88f9061523ee23b885691f334cc53648e38c920cf4475957d1112171c14c825302d2007c14586471a66238c2f088f914da0cf418548f9800e331c28794132e49238e2e38253003a5d649bb8d2f04e2238a475c29d19a122ce0af95fe91331b8c372871e873b057c10880710739203e2de880e873b11cc1ce48958e4e2b12440cb7f2a9a2e2243ec2191a6121ae09c813f153d216609c813d1629167e2fa83c70b3e16f494e485797b22ee45f18a8315662f6a27ac04f0cc2209417e853f1841127e02f806116810dde17985ad0ca205ec27a887d110220643ce8d47093d04ee1bb813a90831c94578483d9b22405241dd20f1466401241ccf2d14663eda219c0070865206e2c78dec900300d4b7443ffa38246c41ff8f948fff46643f9cfed035a462a34cc03f0d31143e6448abb12ee26ac26a850e85af2ca4503847d05ad1f164c181a68f1b012c06c96d88f17432c6c8475191f6254a3a5c2d3157a25fa381d6eb11f11b1e14a8b6487172df41c58af7071e2e9a1c5c39107151a7614d82fb06c5198e21c844c8c572584129461fa492157a2f6c0071165006600c89a88b0b006480941e5803207922acc0190bd9152e00c94208a930064933454780322d2a2a2c0190f890c6600c83188a6f00647cc452980321e3225ec01910ad079e00c81e6893700643a8442d80321e2a214c0190e05101e00c889887f3006444a43ed803221621ecc6810d0618aa1bac22f1df10dce92c944708990dc68aa916d0c7645aa1b6c6890a7a13c21aecf011b1e0e9c840431b8c523c0cade802e832716c432d859881cf0884b47401986ba006418d40d1806a08d200cc0190d8e039c34e80d107f2184c30f40d181ce1a74068873f0fc20db2073c0190d8e00dc1fd819281a3006436380d117ce2b6c073436d803256a4363419387da1cfc3f092e506e900660c980d10b6a37ec00c419380320fd41b684110c3e064c759436d80321a741b6819388821fc41ba83d906e5039e2ac95a10c3d006621480d1032600641b880e7024a198417e93ff0c3e322c203940d0d390dc629b83750936034425e8115023e0dc459c842c897b14dc1ba849b01a2064c00c88eb0852169c32e8793085a206425e8e4506e112f62a385492ee9126e47585850a6e06d4214835d107610a429b854b0a9216bcad48d050fc2002469c41938a6e10a401e85470a8a0dd40c98585098614a4441419386ea064c30f835d0a6e10a401e83f915fd064e068849b06e214dc21483750b4e197c01e85b129621b8c372896b000e23ac2cc81af12be198c0c9860506e5126e21484bd09361d2c41c442981a210a41fa86c70fe6187c713869d08020d723f9c6c708520fd429b87f301a2490c21f80190b0a0dd40d885eb0c6e151c2a2852b107a21ac22c47f386ea14dc216c42d06e5149e178953e885b3b242168800885314dc1ae86c70a4e187c2148eb28a4f2a9434e836d08531fcc3f8883d0ffe3b241b9843f0b0a23ac2a38545036a14aa1ecc7ff1c150db62a585492eed0346214836d0a6e03441ec852706e2206c36384c72be6006240dc4290a6e111406845278976149a1ecc0d1085214dc1ec8527888a1b1a1ecc0d106da0dd42d284290a6e010c1ec87e10fda382c221837281a31614068881b0d8e) (ReplayFast.packedGroup 6 0x2a3c12b9301267e5c9c0c282a517460c740ae81e68e5b162c9ea8c9717c51a9e14d833d19a22224351d6772e4e1a9c35187de83fb39645838bef0a4a2ecc3808c0b0e5a280c97388510fba07f45e2838d270107f672c8b07041e2fbc2928bb30e02302c3968a0325ce212c43a9247108a4b4c42885551022062c0a58a8f052a2ddc06f8adf1aae50d447b87870a8e16740fe472d97de2ecc72c8b0705362a3c9a68bc48e030a7c3978e59160e24cc547829d178a2fbc9a6888517662e342ab86d511961a0c34f88892e4e09b46e4469f8e5a4cd442887dd0aaa1c020efc16d0d3d05f642488470efa1e0c0be81df0371148e9fb8b0717de1e0429189808f032c1c3c0818d13011e063c08981980206f460741ef83de132a3c0cbef160e2a3c09c829f1406082c60781630a725b1422380b1083e06e43c08831273e51a45d9496f951a2a3c2ea8a8092c72a34500807117a52586bad8b808927258c41c43e789260f9a4afc04f1b05254e929802e929b16b42d4921c85530bac17282a8924742ac6c291a8923f38f4883491b964a112a47dc16125cd23e69e582748b0717d42c148eb8bbe3b02471c26d0705064e3238192914f010c01d8ff290b70a5c1144467800e119a415cc9708dd0fde2da86610bd90f3e1e78f251ee609cc7a583cf1e4a3d8c2d3802f0b8e18dc941886d0fd256a441583f71c6520ae1fa937687ef3d8c31b8f75236a13042638f6f01a21aac16780431b250f3e01785c71ec6001c31b80b10c92191c14c829d1ee63da49838f650c7a1fec1fb8f671056181407494dd1b4a064c4738d2f079e3d82415cf4b007a383c7b9466da72e5c14325462189de09822e0cd3f000a35021b9c5890b02094c54c4279ab7a11aa0f3c27903cd0d6e18483628653323c59d42d388ca119c092866c804716ec76b400580460012125cc990d11008e011840f05a6092a187c0491071092e1878023081e2a948c2807b0092092c00f80b7053a464c003871308ce1104b6e424ba342168c167807b07ea488c1d6803f046e1e5492e824b2a250c3e011840f00920b4c18792651056464c90f807b233a25343108a0f28aa20e2187c02300f6556c024802300f60c3c2da81d7065201fa187c3ad0046103c01f91a5220204641af830d1b5d0b4e96f80b680fb0a741ad40058046103c03d83f5154a012403f806300fa0b3c0028d4305a500161fa91850496468400281d9123a0eb203ecaa5004601ec024807f00c6103caad807d0b6a1a2c330800480fb350c03e42d38b8217748d0400584c2464c85391852342468c88083732a2e536c169830f0aee216c0028dc08fff10c445c437394c2464a011c023075a389c1b98c9d0deb33fc18586f486e7021c0248e270046335c086800703aa472421f846708de070c3ff40239d4e03640248085003a018402f8cc7010e51cc011819b06e6101c13a4883893e20e2404c3ad05d643ca1f6c80907d9219e02188828aa7494c2a9486185da1ad4b03485986922af241ec40d26ee39440b184f0907338dc042481f852a4f723a1c08901a217fe41c8ac2886f13c413043a981122a7406842e98e0e1c3c38b945312dd0b9e17482e710bd098640f8f6d07522a948b28261224a09cc86791671e1a219443792570f3a17fc001803f086e03441b2836721ee54f46648ab68bff098413990cf22ce17dc52d43a984c209cc86791670bee44d402183a924dd09861308fe1007645948b3914129b6454a1d4d2892269098640f8f6d04c22a9489a4261a2ce454c1308637075209cc8679141008617dc1fb8c3487533f848b385a70752329c62f87e487530fdc8a04261a2a6207c7b6874322820fdc8b383d1000e3a44ad487e10fca1cfc9408261052a4e7484d95512a72453422983a908a20b3c13a8cc90bfe18146bf93548753169c1398ee3219d09868a9914107ee56a43f2928122ce09841398f0d219d098640f8f6d011a0a8ca27827707a2454c8a083f71d220b3c8b38fe104c2433c2ff83a91991207e035879100d65a7c73147b58062167420488608f23454c7b680350f2209cc89290cf22ce1ed48b488370fe3229c3cb47b58f22459c2d48273219e44940268f6d006a3c34437879d04720b6417890f7123a03423c8cfe122ce3db4b4f87fc8e8348b43a0912c851b019cba8832f02ca05b43f887b50f220a3422e8df9128e3c541838b848fe3019c65847cd8b66207a3dac5b100ce15323c8c06729a204840fd81eb045609d406a8d7c851b0b3c0339397051a0ea42e38255065e117491a43ff87fe28ba3a7c03f0e9e01da2a9c55313011d8e61788428cd3049417c944a8c8b043448f45138882144a162c2c50cd20b22304d0831c4a0d0a22ac03f05e2534a149d47b27a23212063c4791a3d02860699739081a16cc22280a108aa560cbbf85671bf259440f68292814316cc22080072e7210340269431018e18240508de909b620348bd4609800e01342d982730c11031e063899715a2163c9f096eb263a0c2222ac0d90b66111422080072e721044026862f0ec61152317d68f1d6111561398d25088a5ce42068b0108aa0c24a91922724521694877445584e60134b8685b31a4a1114220800708aa5ce4208840d2db219143178791241518be1fa85df053a344431747638ec6145474a85c721851d8e6b98be1195e3ac2322c3090972)))) (q (q (ReplayFast.packedGroup 6 0xd72033c1a100ce254c14641a180ce16cc0d0833701ae0544b86433784ea293c225428d80ce171c14586ef0342054422e944506120cdc2998ac9045208143cf87c504ea0324408406793be16040d096a50fc6019c2e3828b02a20a3416588c1003e4e5c564885a851b06842c08f072d4a1f8c03385b316a20a6414b85eb07ea0a3454d944f159228324efc58103425a943f1836300cf171c0a8829519824e5c9838cdd003e019c1dd942692a70a541ab9306866f11744a9428d866e334414649538b8e0a2c14b8b41272d06862c093f52d4a1bbc4ef827303424c040f987e3165e57e4b7f41a18aae4fd4b5286ef13be09cc2f585b301ae0684031841689070fd424185c726ee0a649cd933d0b66254c52e448395460fd42418647000e5d6414e8ab703261e042b4c5b12eb2001c397836306c20bec2b484f0956f0fd45518953959213c2241c48315460fd4300895295472a8424183f52e722972550c3f50c0123e6668862089070fd447c85b1090523e639783f50dd2155c47c90e5089523e6b9b8015053223e254fc56312c52a760448aa301a12a3e1b180d08baf08542eb4a8d8de61bf43214a6f82720eb2536cd53201929868de90ab2aaa3e32521ca430276217a523c32306f9280674b8360938335d43328a98930717540f34963877608a2498d6f11915064e324819290773484655469f81122704068412d83ea07a43cf812d0611156e23c92928a972f2c4fc8071150914065e489f508f22f4a13cc24f00ca09e2232c00711d508fe17d868882fb14044b440a78882119200cc15d0a9500460088bc317da303441d8b05047e5c5c34f8c05168a2a3411f8bed00222f0c606883b160a5c5c0f3869f180a1c9c09c8ac51566258c2728bf680232a345f68c0d10762c1409c823f140208440538c050a4a05f40f4893103ce052c2ad801110921df41bc8ba12c262ec41d0818b052a2dd406f927702be2fdc35494312516006430a8cc11ad124c6606883b01122a345f68b050272079c65a801101a105f66068733258e079c008c33d181a20ec5828bed014e30142928a8d027208fc500821112621c942ad812927ce05f40ae815900de040c5d0801106ae21bc044845920ed20ee481853d180a34cc5f6823f17863404111851f0e264ed45ff40a7847e280414a8b7501be0e943d6833d10762e2c4108ba1151a05745f680a7181a06f45ff483b859e2a34b118b8b026e06a441d423f847e0a6c5e1423f847e2fb23bad0c70ee908fe11f8c05275a260a11fc23f075e5c5a11fd54d0a4a147c6068b05047e2ffa106c20d0a4238b251fd47b2aca4862124c013003a0924468449f893e50ea51ec61b0e5250e2507c3f51f26021c503cf93191e3e4c086829b2c1e22247c98a07141e0fd4ae689a7192e0a5c9cd8a2f8b0e40aa507c09507ea390a503c3f509e20252501c5b11906416a160c58f058209c24e6c9cd08fa11fc57349cd939e11ec4e649e789c20b1a452d183233622947be49df8c9237e42e3828b08d609d4884844a938f292452389de8b230494a2542dd8ca60b742c845cd842a4d7c96685cc86f30d241bc49ad95422e3216dc52518ed0b5616d82d493570d3c0f343e387c62a2a47bc3bd016d221614f829b110a1474b8b8d00910b0a6c28e872908f611d447b8885176e2f54aa6488581a60a6c03d939115720a7c9af88510fba26ac4428afa9357325c2c58c9519a20ee41d4488597b22ee45419325110a55345d58b832c264362459cbbb14fe2efc4598bbc91ef15045f2842f19491eae44787ab05010aae24082ab03c623da459c7650df622ca4d4c3db1b6616620f7c1ef03711ec63d88db125d5265e444836104c1260e14f8c0c91bf3c6c46f8dea8af715bc2bd4981a4220bcc8c947878e0e15aa21ac0070bbe1b5c4758631086a26b23b9d457266e156a205c0710f0e1dcc20540ab815642fa36ec6dd18551a6625b86988867189c219400183d60002173c4811ae100de01b8c86826b07cc09a42db85ce0b6a396c57d0e59238e36e88e29003010c40042bf804a0afa360c5b50d81008600f8020926b058cb62493385fe0224344853d09d60d8c1af87332586521c78748ff8fc65a94377896d2dfd232e5b089e716ba4b9c422883116564e7c5ab48939dd223fa408d76f1e7518c600386308fbf32bc63947a180563ec22d0c02b1f8d100e2d08402842f11fc10b47818b6235fa0e9c1d32b751cb62c4901e8e030b3c8854523912647fa282ca170f423a2a03fc07b008e01fc24f941326310e7e6688889056a0cca1cec42f01f10e4624f9308863b1eb427541fd952228145f2839d17f5079e0f38c0703fa1ce4547831d171a1eb41ab829b052a0cf45d18a0316ee0e8c0ae80df17de1bdc58387a9014e14b4600431d951e0c745f7813d1cb220ea18ec1fd03ce588c60341fd83fa079c6038c0f0e624eb40b185390546111c0de84510dda028ca2789b283fb079c2918c0683cf303c0b0ce59160e15543808c0b03fa079c4088161178a0c74acc8265147a226c9bd8391171a5c9c444431d82c21c040f382a282c3079c50181fd0daa1c046058935052a2ddc0b092e70a3a1dba0f3c29b178a2a3c72c8b0703ce2e344428bee83cf0a6c5e287011cb22c1c107855503fa1a9c28287d525a60a5c5bb872d052e2ddc3eb87c10fb61a9c14d8bc5073e) (ReplayFast.packedGroup 6 0x42ac00b801f061a08d43c9924d24f620e47c645699a36216a2b2c36706ca54f482c8027237a1fc43c44367a20e0d9c8bc409582660cf48e08027237a24cc8d480950df1154e35786b30d6a15222a8d2f50cf646e442d86131bcd145e538905889af110c8dd4495941e10644fa442593e637645db4401861a0c8c4c59106804746a48de8a0f00450fa6785943725cd0f4e671847b17a90d767849258866b13cc212431b8802305a18cc047195e20e2101c9730971059614a83bb12f505860448a42804f080c14d816504061ccc05192df004e16c40b080a5000e0a541df96510bca15bc0f581ed0f0217144b593270e5a2c8c66093cb13661c4c5e891f3241e482c87392030b521f22101c0070636009c10181610bd6029405183dd0632098218dc16502c216c455296510ade1e04228827302c216c4b288203011a0f5c1e982a28633058405285b10ade4cbc347420382c2028c2a84165800e0c62013c0270632080c0b280c90cc60c6a101c1610dc61b94627416582c20cd439981650dc6313a0b2c1f101460cd41018d33101a029414d92df2b4605842e780c9052a3fbc4ee968302ca29ca19ac02706310c6e10181f1004e009400a8161014a16c4b28932f1112237c15182671325080e05280a304c107c600e80151071068e14f83d714a2001c32384470896253c030805f15ba09cc14e86dd1bfe08a436b81a70c89058632486470cb616c4342864902c2068c00386470cb61f9447541618c8e145c0d180a5053e001c32486470cb623ac18c829d02a226d444880a30b9e1a4428e866f04c2338c99c81608347001c32480a5014616c41f485e9267a171426b829d0aca265ca28833511f2188415a8bd502d22a8c5da8eae832729dc56f89be82cb26f45358a74827b59e409c813d1639053e8a58fdf035a4562060c8cf1d9d029606080a3014a080c2ef80070326163c0f840c18146029496f80070b62251c1b1836105f615ec0f581a2814b001c2d880a5053e023434e932f05360d842bd90fb03d607ec0b280c0814b173c2d880a3067a0d74101849505f602942ef800703260c6c2f78637059e0a7447180b706c250c40a791a31efe153e01a8ea4829f2ae428e866f029e14cc417414f96c6053cb18431b8b1e1f94342414f8d7a4cdc5a340a5892a0bec003835d067a16c433785cf265e251c0528ab906c231bc2bd81f302ca0c649858c83029e20ba052c5b10bca39441de8c4f092a0d5c2d885e50b8a15bcb28894705f60d744b180a31906330436a9615052a029413a831b0c8a2a94685431b928e16c42f285c50146585425596510406105c05387130635145e0518b450e6a2f3a27bc58f0ffd135e2d885e90b865d643c08e50840717ac10184d713360bec2d8933d000e2cdc14c84f704ea40bc3bd844c89ef035c0648e5689af17ac2d885e90b124cf4003829d203e07ec59b44958b6244640fc868b2802165c0c9435d800e054418c431ba222439c901920f11ae464a18cc5b11ca236b40c985e483df07d40f684950a2d03363a080d08187186c1ae40a3907a028c0668a030185033606685df000e07bc2c7819283df033441e80a3000e23ac139907c819b184c2d8883d0199030e139845081470c6c06180070b6219bc2e7855314064b14b288947265e15bc82d91190b8a111c228841f0146054406b854f09ae07bc19e959d00224cfc6ef85690ede330414a8a8509d61b0c21e8a2115fa23bc80f818b091a036c0f38b710c3a20ec27b87230632271c35c8c928a9f06f43988a2b087907be2a98a030636030c82d84510b62111c96285c50146035c0a89651223215bc997866f0b9e07bc26b959d267e15a466081e70022181c29286b90a9d181eb908b028ad30cf416783f5018619bc2e782a3289e079c35e888b111a21343ee8569002247b4b7996872c1515a64ee8e3b144d135e00384eb11de5a3c26b41ef8aa6280c18d80c3000e416c22885b1088e4b142e280a301ae0544058841f22320b3cb28856f265e251c1fa85cf09d623bcb478da31a9207bc19e84d7931a0c020f7c48d0cde4334ace8963116e135c3b78cc101b61b0c27b88cb163e34840f7813915d62ba460f89d089ef1af4445884d0fa62d1c27b8bfc8aa70c6c3238649179e001c2ef819311221b4430393e50763110c13a431b8c2616c4066d3770bd61d7c4b2877b053a15a2061c553053e02342d894b70bd60ec450192c5128e4cbc2b786790636284c22380cd018610f472888b30da613ac07784a491674eb427588ab800e22aa33cc29f296e280c22845538d3a0a7c2a986790b62001c4598451019a030c46093e5265e27122a9c40d0aa522ce14f8a028cf30a7c2d882fb05fe001c91b840d0cf2280c9629651265e15bc22884470b8a325c061843d1bbe0d846608e50905f079c35e8e3911162bdc41787d31165230614f905a86370a7c50191210635216e7c6817720b10c6e209840d0b62416c34295810e6a0c6c32d47e5a7ca2242321c61d06bb1c8c3214337866e20f41304337866e0d747b1840d04c10d761e8835d07a21f921aec35d08a120469158f5686bb2044221835c9023111c3f2ca030c8e0f3c324853f179d0d767b78f631ee60d7425a84c31ed603443e2c12716910d767b185a71c661f949408ee304e63d2a19bc5b10ebd0a367b99567213d068649f8c61024e)) (q (ReplayFast.packedGroup 6 0x133c279850b2856129402982452426477c2ea83f0848b06d41cc839b0a560e842a9822284874d6c80690072012402c47e897f096e1e4c3cb90030e7e4a0498786111ff6133c2bb948d0cee3cac1948d2682f7090c0279215248648740fe86090932166c119879910e205ec3e292068487110402792430c1212642cd897f0f2e4a0478686110bea090613990e283fb0654921804f0c124d6c8cc81e50dde465c8cc8acd0c6e32e20f2c445087e1fca0ecc6770ca2400c33b803b0aee194452d92068367487480681ad23f506ae90d921302f648120cac1952486079c33f9193130242dc908920d241e23f43388acd0b3e18dc8f98cb9087e1bba0cac67f0476490c0f3819513024844906920f200a1ac43568ce1159a17dc2f985d521ce14dc1428b6c832b490c06c84450882034c692920b01f23a1c5eb89a103f905162d985e88287199c4b44141864e0d82087c0152e6d038e2d9933c8127019c19195bd148e192c08782a280cf0c8c1dd83bd06f9008e8df8067237a008c86e827322f23fcca3d87930f3649343b380e304ee0a1404990ab0b7a090c00480530a2e04c6023883881c7008c86e8273089653741b28451028204c40d48e4920b2557c01190dd04e6112ca6e91bf1fe651ec2288365028203fc3cc87d122f2038cb558394828346fc01190dd04e63fcc670857728f61e5c94084590f361d9c3c987b7114e45e403391bd145213ec05c81a91c92002482c81430282441c16c82b28287008c86e82731c9241640d488a722f2019c6678047028647047228825123e46da0a1d1bf004643741398ff328f61e643e8917900ce46f41798747072a44c41d780b6828346fc01190dd04e63fcca3d879b0eb6019c8de8f8d2eda175404482cf05fa19dc8e0413181fe46fc01190dd04e63fcca3d87990fa245e407196ab072d024e033802301264372071c067237a038c7c68637129646a2071c02321ba09cc4538067237a553c3ca925d0c6e3fcc14f91bf199e28cc2b980979cba176a049c277050a2982033d1bf004e470401190dd04e645e47f988130f2e4a0403380738c6e1162033c0670bd6104c8dc406780ce171c8558f8d216616e401a91bf004e47042d680230bb245e417980730b9e17ac0f3801107ea024a033c02723823e348df917905e601cc2f2802321ba46fc8bc802723820bcc97180730f2649342d685cf002217ac0f383f50126019c14a82852156015c64d8241061a0d241b0913080cf009c8e080350b5a2de403390ab00ae176404ac57314b5024e30e864310e64b4c13f92eb2acd01ce31b8acc8047008c8df402d8ca6496c6ce93c4804700b47c68db10046036418c402da2f20b1c01a85a900e644c411a879324ae4be454485f704be18741318093001e00243cc87d10f6e493439f8023005a3fcc74082e510aa025c883812501c602542ba82452c7e0a0c96983ab2351025689882e5006a16a411a87990fa21e4c4298141237a009c04a8130828316ec8d44131873206a491840e3824a44c417280350b5208d43cc87d1061a49048e0809505920e5432683471ff1025e172826301260034004825f18fe0ab43d383110cae06541414095a2620b9401a85a9046a1e643e88871073206a41654073806a008c2fb85a922f201cc16782f905fe08e488391c11b3a1e4a039c0230b520254011802d1fe645e406c804b006a17dc41b82f30f2636749289106805b00d4163949524ae1e4cab291bd004e470441b917880470b1c2fb85a920b200fc0118f8d005a44c4175885b04721e4c3cd87990f2e495c3bb875b0f8e4a04a4a826304be002400680e3012e53c4039814104160794083876b0ee24b4c43c860d1e22355c1898354805b416401691bd00463e34ab282c70bee1e4c92b82630012097c04b94950b5245e41788a0f0e9e21a40b88584805b0cf416385f70b52173c01391c105ee210c3c987990f2e495c3e8928104be45e430586d9072a18740d583ca8047416401f82c70bee16a4016833d22f20bc411c87930f361e643cb92570eee1f44940826304be003413b80230b9e009c9ce8613238233bc855860b0286051413d839504120f2a011c2c7007e16a48bc82f104721e4c92b94951fe617dc12f8263001e002497c924d0e7e0cf48de8d1b215609ec2de925f29ae1a6c8de803f1d0246a40118a0f109e4ac40ec872327b2201440387c10852195ca16402da0b200fc16385f70b5244c417582390f26495ca4a826325f23fcc004800d011646cc0168027237a45e482c81310366135a098d059007e0bac11c87990fa21e4c9269273072615a41a2925f215500b6003804520b200fc89882eb04721e4c3db924d23820bb417191b7220e04c4016806312460c3418592b285db470482c88430f3221c489882ed0aa10b2e8bc804b23820d9cb4791bb02f646da163c2c723820b2c89882ed12fe1e5c94085f725c10d9e0e5804b2e190b2e1b3897d1fe637d482c82c723820d9c1b28565236e52640f3830d058e47044218797250217dc1b383650aca46dc94891790c161c8c1b787930f6e526420090ab19ce3e349268e81059651042df86950a911596421879910e23a3c8bc42cb858e470442187930f6e49341b38365080242ac2de927b10f63e348db8ce725210b1e1b383650b52009ca9e8661237a416401f856522620bec6ed82cb058e) (q (ReplayFast.packedGroup 6 0x5674b7e900909da3f5c80183f501220f247fd818b2942544c072880a815304d40548204856718cc55a42ad8c7a17aa141c0b10f6103f64c480fc84ff3cdc081833e84f73f7c7fd900910c24032131cbeb17b211dc4fc425f939a12fa12cc4eb04c1091694584ee841b293467e84731a3d073e4d78e7c82fb202417282f101a1056618382d51701053e83e8258823b513c13c411387a20032067c15902b61d32065c4c7097641ba02ecd591f21014e55d897709aa05f2007c0490925002e14f800b0bd6003c03a8022801f003c069800b01fe014c02e83d1001a40240358ac7041a1e6c3b3811d087e47da02ec00f00ba03fcafb91e280bb003c00583d1001a03fc02e95f720c5017600780d301fe0174afb8ffa80bb014c2ce80ff14522b8c0d78e6080a7002c06983d1001a0174007806b01a6002c029405d81964862029c00d039e0a7c2478112801f034c029800b001a03fc0078f391e56017451481af1ef90176029829f001e0044795800b001a3ce414b829b004603fc7d585e7004e16cc765967f1e8e3ebc7cb85b9192e01745b780390b5a176457195e92bce592c0d793751771003e04680530046002c00680ff019e402c90c90771452168c0d88ae3001e4852067c08d00a6008c07f80cf087e053c8048b1123ed053e029802300160034024814f053632747ef8cd127720c2a0a7c05300160034011859d019e10fc07f8ae3145241a40d7918a819f0234029800b001a03fc06580cf029e401a067c00b00a6003404680cb01fe033c7e2814f891e28a2067c00b00a6003404680cb053e0044005800d205a553c3cd876701fe227c14d8c9d1fbe260c5ea40cb81fe40249098b3320e902ee83b92070d324852029c053011a01e61e88075941e322a029c053004e3eac14f8c8b13060042029cfaf00a60bcc7be405380a60f447d68f2b052e4e447d780ff26ba12cc4ab8df70f363e8404784bb09821d9c7a88fa51f5202eca6e8da518d606a498692dd25ed014e06580cf1f5a3ebc2d780431efa0bcc9b0879910e237347d28053098e5a3c79c405380864d843cd87e910cd002e069807b07ea03fc0a7800b20ee3ce42d4886900b2418a005c0eb00f6053c563829701fe002c7d68f2b28f61e6c3b3811d113e3e8421f8fa880170fd407f8075129a08d443480790f26002c0298059216605dc3db913f23ca093c19182f7061a55d4886407587ea03fc013820d0f361d6c03a800900b247847fd91e30b3a25648c1420d846a28fc648414f829e03ae0758022829f01ec14b96cf272209d404a8257041a16d4aa2824303a60bfc657880d029e2cc4274414f859e01ec14b829b2d9e5374138858704a6079c0a783332665090e2da8089280226245c88270841b0f44003804f053605ec1068b8f118e342410e8125133d08361e8817b009e0a6cb67939103a62ed4b6c96cf2722074c584829f00220a5c5bc861d05362f1c3958a9104260c0c3a4833d18060ee43ed87d5109a4b4c10682811812036c74c41fd8bfe0eb20f2ccd104c1077631084ef187224f209ec08901a204f425141d98bf221fc79241b38a0612c20cac343171d05ee011800d02f606520d6d70d0111065669288c90dde013c13a8195165e2c9c3018aaf0632360c2b1841a832b065446487e3009e06ae0a6968f02425bfa0cac6ef087e40148f9920f130206b20bdc6ef0a6616cc21f8d2326b617944a385b9263a48448ee91f3241e480c1e285f50b4a55a204ad19302f646642d480051efa00d411a87930e7e079c04a893b1cd60fd420686691266465c5f891832336420c452894b0ce216eca5086b10d5a18e469a88531e1617cc1f6417b812a46640028f7d07ea079c8c9840d232e460c0bd85aa812b00147be80350356448c0ca919723320fd409980951dae1ad42d585b51d8e43fc87a918314b617d40164095800a3df401a8094835706548cb83f502660cf4334918321fe00147be91990b3a1be433782e103ca1bba0cad35b232505ee2da85bb2b0252c434490ff23220b3c17f9123006a46bc4a288590635024608f8658805b1674a52971d0636581c37c87930f361e541a4873f0eb649743a5845e801f10fc8fc400d80460654921804f0c1207f40068445001e10fc0d9851d0932166c9ad813312fe23f43c987970f6e206494086110aee17c42fa85f30cee3ad48fb86b10d6a1ab48a584bd07f219a44118833221e13b4264811f099e55649cf84a0801f490c222843f036612642c0857f0b364d6c805921923f208cc4dc80910f2606a4754873f249a1edc07f849f1f5a00b4875800f06ca05ec98791e3099e52320bdd35b03b2481c6d4955922b219a488a402d84661e4c3f6935b0bf600b4a5d911509e619a498e91591b520762007d35b2432003c13b82852aaa42e2007c80d04e100360fe81952486013c30484990b0215fc2cd935b02f6113412181ab243a485490c8813036a00ec3c9879916b21f44004800d001e023c1cc90eb06ca53740ee8285217106ae0ca804f02f6490c37781fd0c12001c92184990b361604121844d0afe4d6ca3d938d00761e4c3cc85790bee1f440d59217243643b40da8b5907320024006836503ba537414290ba835751ec3cc87d110e21e6c41f87930e7e2b3431b938d0be617c42bb8573093216049ad92430cee091465c81aa848b4d6c027930f263a) (ReplayFast.packedGroup 6 0x1cc9ad80970c6e2b349074073818202f401180e700e5030604180c10c2602f401195ef1915030690780bd00460304221863723e634ec073c86f0f3a39da060c08b241502f6045808326b61114905408b8106001c28e808b017a008c073800d26b60304bbf80d91d0d039e04180e7004e022c05e80230106147437780a10329039e05e80230116147404180a503861bbc0508b8e817b02f4041802701ce022c02580d90359039e0a9851d01060294377808b01b2012c26084b51d0e482407393ba8313009c04140bd817a010c041863720ee2d7c1d380a320e102f60418133187e0bc40e182a9014a448a045c02d0076025c05e808b0ece1e6c11840bd805a18dc0da8dc52331022e04b8275053200b4a5c80bd011606241b280970106009c31b894d04721e6456687d1073246620c4c63711da09c48fc85ef1d49025e13a8083004e075c1a1408380f2020c13a9197012e0b3c17882d920ea37bc889409780f2020c90c90e90bee18dca65408380f2486431b8273031101e614c81c90466020c31b809700f206448118a891e71064603c80d90b9e0a7411980830c6e064404185cf0c6e008c0068e7904f6025203cc0d9053a173c03c80830b9e18dc0118e79000a09ee584911f159906461e882c6812f173c11980830c6e025c0c882c7004506462d1803f046a1e5c94082330106168c31b844104f5025e2d1803f046a1e5492e829f0c6e064404b42c79cee1e5c9408c8b2062438213dd2952062438a119c273039300b42d180832aae1e5c9408072810709ec11982c922b2483c16380230b9e0a7c2078c31010600346d48e19039242e2119c2c922b2483c16380230b460a7c31b83f5001a41dc01f82331f5a30c4041921d101e42e2164d20f058e008c194827b84f63eb2163d1e307a2173c50785a30c6e3b44a89427b8c6e252c8f1423380d6173c7264189831200b2072c3d101ca08cc03c802707fe322a119c3d100ea322c2d783d1005a00ec0728637046608e43cb928108b257ba119c66f04660bcc01681d721aa38248cc423399160f44072866f0c6e57acaf78c371599039614f8e5d01c9075e0e18041210503960728aa51916008a0c8c5b92736569a072caa1053200b431b80e524320626955947a81cb168c01d954f0f2e1e54940925d143a176c2b985b90c1a4e6c85c4033912e29a2016c189201a0394019802d1cee1e5492e86371a6e3fea0c4c033201618dc01683d1114e26947f64175a6c23a943cc857710b90246751939a806700cc2f59009012225ba08dc00b010d02460f3802d07a2229c2d780911fbe0d3c11c879b0fd2046cad4411f808e220a08dc02d02363cac1fd8ffa823700b41e890050c26283a048c02d07a2024408d80a52a3a322a08dc0911e5600b41e8811b07ea547403885eb246e120c502411ba01a00b47898fec81233274019c3f5191600b680280331fe602449ad9009001a3fec2dd840f1e56402c1fa8fed026619bc2da95451fae03747ef82d102361a1432680351a6a00b208dc0911fda3fccaa28fd7001a03747ef82d126b640247fd85bb081e3cac0b184eb20160fd4267948b0fee1e744bf40dd8b6a013c17f808903ae1a246eb890881233fcc7e280330b6a028c61890091e56168c7fd8a8700b253c47ef959d1fae0b7c08c8090806740347f98189200600cc9ad840d093a3f12019cff3201200cc06e82cf0b22317206ed0090066046c13d4033a01a05d40c490030ca20f242d68ff31fae29b408f80331f8a00347f6840f201608cc33b8f2b1ff61e4c358803500b25c7418d894b0e7e36bc71e8e17042218e4a46819106d603745254189a01a16b47f9848d031240240ba82c700663f14006840f1ff6402c1198f2b0b761e4c3cd8795006a5c7413d873f0eb6497422f8ea11fad0b1e16788dd18b909ee806900902ea3fcc0198fc50cd2349c2ee41899fe640349ad840d154a5cdc7e28c5d1e56005c42187930f324934438827b095e5bac33584d501c605147e885b90b8651041868189059a131495a94cd200d09ee206973700263fec3db935b1f8a16b47eb86531316402c44e830d200e10fc7ff85f512a25d447e84189a01a06248054175a01605d40c4c8fd1fd905d61fa800d1f8a3fcc2629007201600fc21f878f1ffd00ce80680330312402a019d00d200a3fcc01f82370f261cfc2e78ffb04f6581c1948f2b0066168c65f971d291a52840ba946301c24e8c41641899fe600fc2629007087e3ffc1e385f51ff608dc3c985a30b76581c338885281233fcc01f82370f361d6c3c9873f0b4601ac6dd85b5012206247ef959d1fae0b1c03b8757027205d40b88fed0db20da429480e129423fea163c5cf150d06262d185cf00d62a1ca7840919fe60b24048900481cb009c80440919fe600fc09985b5014640242d182371b4e49d43c98fdf0e7e2064ace8fd7012213cc6d090032962123c29784eb099e0b1a048c0a3201200fc11b87930b4638540b89275041202440728ffe823716ec7fd40e5878e028c8048dbb1ff60164b8e805b031214a2048c03f2012107c08d82370f261cfc048900901ca3cac163d48d1ff503961638ff281233fcc26780e501220b2679582c79862401208dc5a92015039608a811b2a16400a048c03f04721e5492e84cf1fe616d43db873f1b7649d470a820902be05dc8028fdf0146))))) (q (q (q (ReplayFast.packedGroup 6 0x9c024857d0b0e001c00796cf0b8e37ac27085c3192e03bc181830b05360a7c13a8e2f04d625ac117804f20560804b4a843d0a661cea046c0490b0e021400782972d9e09d40468097044a1eeca34800f2d9e4e440e980e525ba08f41ee8e512e19039600792dd053e004400593ad17ae11c45f24097801e15f42c380072d9e37ac14d939103a6001c04b858b0d4a13ac4cb40978afa284c072408d84ea01242c3857d010a003c14b96cf2722074c005829f01fe172404682251332106420d83dd2e1a025c34240e59d0e0a7c008800b21b230244428370812f19bc00796cf27220a5c2be8587011a089410385cb0536074c75181e703561134a6e96770d4e209c57b8c9f15e502363dd9017136d0126042800f052e5b3c9c881d3000e0234a058599009209441298caf1ba5012614d800f2d9e0e7c2cd800f2d9e4e440e982cf012e01242da807ba2a20c2a024c00b001e012473493ab00f5025e2cd800b001e0a7c07f85b30bd60fd45a989cb0ffa0a32046c275001e0a5c14d96cf2722074ca6e808d0afe1eec5578271044a007412980e701ca0ce438b8469012d039e007829704ea15fc13880152d9e4e440e980272e190236007829704ea5374042829b2d9e4e440e9829f000e179407880e5011a0a2c74c809780160a7c0f3844d110a55cc28e8b032de62a2c1da8bc0811b0c3414f85e5001e5b3c9c881d3001603fca288339002202340738bb5000a260c31d8f85215200d404b40e7853e0044005885708ea4eb4671408d853e00440059233176a4eb404693e481cb002c14f8889002248cc5da93ad017b1134046c8852de5021600793911662163c2c4829705365b3c042827504e200741298cda810b09d4007829727222cc42c796cf03a609c400a80252d6a1984b86407b8016003c7ed8f63212a1ed489c4049801e39c489d800f01fe3dcc96c909e801f02340078a07001e01ec9a38c8f01ce01ac14f8bd500222a045db872b04260ee43eb877d00922e540ae817902660212024c00f00f6323c073829f010a3a34a2884ed0215003e03d9347191e0444005800f03e60124237882b056613c405e4049821a10fc088800f00f6012441c81f111a615ac0728707192e012492c84ed0afe5764286843c821b0444007807b191e012441c92db19ae07c49a3810d01ce002c14f89c9089a11bc9d6853b0a5a0c640d389e111860c1416a8a9b153a03442ff847118c5039e03d810f01ce023427893ad140e2f5a087c0e7191e042e130829b00f602345038bd481cf01ec71340e58222012441c807b19ae1c5c384856b0c1e13b4296835d2bb1032ea6492e0812f381c93d4075876633f2002c097000a01d204bd1a71a5a03942d480971f0600d48cb801101ce09cc86b82350f261fb4065886908f2530c220918e81cf465c3fe8ff081cb24c48bf4097a34e3e0c04b8ff104e6435c2fb8862819b31ac22540cb80b2461a04bc0b1234e3fc48cb8075000a3e0c69687fc80eb01d48bf407f812e01fc14e81e4812f180403f8061053e001c2098e6f053a13441eb8a51012e189ca2a846b1a2e236c8958cd103ea07b4023890f0a3a1a2421d906b25660b544404097853e1804528840f01b2053c13a407f80fe0a7c74682991a362944180939b28fe09d42c382b504e101fe6e3807f012e011c14f8a5104c2265c0b48e6f11a1025e268830b012e16d41254097861601fc01384150c0101fe300807f00c213aa03fd451053e001c2078413199a5b6c7378a51012e1474065807f008e163477694990605032e00382bd28a60664139826d070a07542cc92410b6d025ea2884cf1b8e0a7c30083f508265b6c737888907ae025c0e6807f09c60af4a2982732b1e075204bc29f0c6e20a484e916d2286116459692b080ff073427194990601018630093f700fe0a7439a829f2632025c022883900c23344185802711121b2c3254097853a032c04b807f053e4fdc98c8a5107ae1cd4815844b126a11442bf858f0c462c94342864b11123bcc66883050c263c3c749407f80fe025c06686132efe306c1d840cd8e6a01fc309930505324e7414f83d707ea032c225964704e6039c068407f853e29441eb809701961cd432589a701ca01fc06887350c9605bc31183f5053a4fdc81588e501ce110c74e80cd07120fcc79040e7912600fc17880e6819b07fca8580cc81cf18dc46290cb1d49039604b80cb04e608f2065c29d0e6a001c30083db081e10442b6864b03d6188c4d38deb017b222413040978e6a4a6c386856d011707b495740858236022c0438063010a00546fe810b2e060a5c2358253145e20aa045c5eb0236022c00880870536025c05e88d30a5a5bac060cd791de6098205ec3d304c1025e08680112d2a13b4a2884f103ce4ccc2288723054a4eb46358bd715aa260c54281551731022e50781588107032c67640798532480499e407380e6020c0038097031201e414c829d0c8e192404580a10612276413a814112d20dec30193cb11d6043a045c29d00f20cf40c480730386022c5bf889b17122b245c74079812e020c05e840d03120f440398079053e0a640e1830b13da2e045b280df081629e205ec18901062a94039968303860c2c53c40978106009c01181530106322c0398cef0c26025caf183fe812f01cc0e18637159a41da039c073012e039401140978106) (ReplayFast.packedGroup 6 0x23657a808c8017002c08740a9801602a212fc00b04bd073e00581ce841b002c10642638016098a07ec00b01f91096005842488eb002c24a416580160592003c00709ed064e005819288df002c4b0445f800e2702214c00b153d104600585008817002c4b1440180161a7a1ffc00b0a090fee00389a885a7001c16943f9800e1ffa1b9c00706e50fc6005895487db001c40d43e1800e143a04ec00b0139035600380d487b3002c3a842d780160b5a000c00b00010f5e00383d887a7002c2a543cb801625d21e4c0070f9d0f160038eb88783001c45743b9800e2a621dac00b1445020600580808767001c47743ab800e370a1d4c00712850e9e0058d208747002c3ef439f800e3452147c00b051d0e660058b46872f002c8c6439580161fba1c9c0070bf90e2600589fc86fb001c895437b801626c21b8c00712010dbe0038d0286d7002c38e436980163512177c00705dd0d9e003848686bb002c66a43558016268a1a3c0070a350d1600388b8867f002c6b343398016256a18fc00b15a50c4e0038ad08623002c8564307800e37a2180c00b07ad0bb60038aa685c7001c72b42e1800e243216fc00b1c090b6e005871284b7001c12d401b800e006a16ac0070dad067e003819e85a3002c50b42cd80165882165c00b13850b2600388ac8547002c1514229801608a2163c00b139d0afe0058a14857b002c50442b38016282a14fc00b14210a6e00589fa852f002c4f5428d801627b213dc00b13dd09b600589d4847b002c4f94233801627c2118c0070b3108be00589f68457002c4e942258016297a10ec00b1449081e0058a3a8403002c51a41fd801627e20f7c00b149907660058a1883af002c52941d3801628b20e6c00b13fd072600589be8387002c50d41b5801628e20d8c00b1491065600589d68323002c50241898016287a0bcc00b14cd05be00589e482d3002c4f141598016276a0aac00b14c5053e00589e88283002c52a411b801628c2069c00b14b1012652b800b81a6002c14d804906c5044602581ac80170a6c069827502223344005814101db0224007c13b01a1002e08d811119a203b4005829f0d12053c0078089075204f454e8cff08ea319c58b82db2a99053e34480ed00160a7c91a8e30801f003c10e831f1ac616440a74141801e55fa08dc11b0222334208dc4d102220ea4076825909a2003c06980ed027a5b3caa6851d26e61bbc9f286c109c50446069804881ff169c0ec40ed81a60a5c14d80ff044a003c96e9391136e2d0c088856701da046c49c804909da1dd43a1411b80160a7c5ea971708e2394a076c11101fe003c74c828b0b0e15f4b678225052e4e444db8e0101da4b74b0b84af03de10f4226411181fe003c74c828b044a0a5c9c889b700ca2d0c0888d870836172c1158225001e0f7462982bf133d044607f800f052e08949c88b430536012466889390a761d0a07fc0ff02220a7c008829b1112034c9d68a9102362f1c1e087d70efa2e940ae93a51611046e00788bd1d310446a28829b275a3a0a07fc5930016003c14f80ff0022046c069811108e21b340b18bf082370984069829f0022002c00792dd1d3204440768471179610342b7902a8223003c96e8bd8821b422479f908707c23f2a043c00f010d042e3358e4081e303c47bb8cc3191503c67c2810d004e3e1c0888f271efa16a401d810d02160eb442182f70f3653140788e668217042c08641119f0a04340138f870b5211047bd926b10de1e74421810b075904367be811104e63e14002863b25560432088cf851e9a3df42fb800527623de2021c0430805043e13a80a9850a0cac151835707760ef475e95bd015104362d195652aae3c9a078cf2703622e6c26280f082174d6c7bf40f1804e3e1a073c6a9122502f6073829d0179039e01380e6817b039c2418d23016202f428e84d10aae03c2073ce7901ce0114397929b017a0a7c29c8073148a23545898273053a5a9414f8bdd000202dc3658ca302f9039e20c80bd0a72039a078caf903ce2edc7428ba881df0d340f340e780e61cbc14f929b134503965228362817b1bbc0138eba812f111c66f845080eb01d4687408d811207f2042c43f1ecd00661d180188093003c9c88297010a012413a808d012e02f42be857f051609441298323003a09c41c2871108d60a4205ec00f053e001c5098d5b04ea0a7c005823d089641f422884d3015a33a204bc049052e023413a80850536025c1b0800f27220cacb6781d3053e0c8c99780bd1a221264027968f08363c3cb9281631d0502f6007939109d21a14a6e858b1132113204bc08d0092003c14b829b2d9e4e440e9857d0b6a094c6578d10811b01240468097017900961388025101a33ca05ec275001e0a5c14d96cf2722074c005829f06c21684a6e80e50022079c05e800b001e03fc002863b0ba6260c7c295672151039614b827529ba0a7c2f285b32d29025e13a800f052e0a6cb679391012e089414f83610ade16843dd4097801e5b3c9c881d301fe0d842d08097275a2ed40028f852bee462204bc29f0022002c31d8005275a2ed2046c04904ea0214007829705365b3c003857d0b0e02341128a010f7502362c3857d04ea0cf4007829705365b3c9c881d3000e28042c3857d00160a7c00394dd04e203c42268d99101a22145458b032de629ba024c085011a)) (q (ReplayFast.packedGroup 6 0x3d5a042cf730c761164042886e819b00f47b1935b04c102163ce8812808700f47b180431ee20cdc22080f11eea0bd401c86ef1ede04cc0ea830b17bd010e078803d1ec63dcc31d84411e4a1164437879d0a4d00e601e8f631ee6010c22283371e4a3dc42ce863b019a034401c80f1035e1f2c04240cd81e200f47b18043087e3d9c27a8f57088a3c947b982d90bc5010e01e8f63088a010c01e8f63009e03341679265061d0336792803d1ec63dcc2f18084808703447ba803d1ec6010c0428f251ee6396c0784043807a11147b1403d9ee600f47b783ef09820ec201ec153019a0f448da8043007903361e88187031e3dd4792810b25f603343f38f5710e20b740784187830e1aac1678df70217061c7b4810b07da1aaa085cf691e4a042c7b387fb1ec9063e33783ee807b042c7b385f51e4a00f41e8818f2369042e7b483d1030e0fbc33791b502163d941878c7887df0f447ba83371ce2322a0c3c3d1030e3d8c06883ef1ede130c6fb82f101e10fbe7b180432bc63dd2021cf6308863da419b8f7104e6432c02143ed859e3e7c9d543b19bee0dfe17980f0831f0cdc7b884031ed1061e7b181870c6e063c0138f7501e2387c789418f9ee218ec7b441879e4a3d8c01e80f108b23d8c436886f0fd21e74ad4936118b639c40518f7480df4eec2f5406d8c3a037c1d282192c1608b44788adf05862114428806d00de4b4c975888f0bee023c067818f030e2462067c547093649ec06787a4830f037c0c581870f5501de018807716321d62016c44500590d7656c960b0dfe0dfa15ec2bd0262314215ecc4b06ba311403982bd08ee1204623801b18990d761ae807287573c741e980f0875305cc93b43958e4a1dca0bccd6b02f102ae3a480aa83bf03dc0ef437780e60a8a19bc0a5066d0dce2bf8006826b07ac09a41058422041218ac58f06e50c4e17b8762861f3cc43434307896e0dda177c35111290b8600d84f082df0e5423d816e8587120430f8d6e84f3064c545426f97060a3443e8b88845b12046f0855e83c312bc9878308834748bc0f08d6c82df11f40b7405187ba01420b5cb31281608c20a1d70b260d04c605e8934821b513c16d40838106008a07ac455233502061d280df085901fe743819112823022010c5df00421034209802f125217842ef8acf0d52121a010c5e12862008403f8081296203d496f86db11121bd406840f5a862006c03980f5053a0ffa07ac07f053226543c8802e81030a644ca802f0bc20ea426e84db02d6059c1ee80811c7d01fe2f085df00c207c4552807f0c92191c1f6846501ea0c4c26d80450e1e114483e86310a8103d632485e10c8e0fb4232801b154a018418085df01ea068c11683b081eb178421a84b0804317842ef8021026201fc657402185322654017804f00420ea418984db010309bc21c830680430a644ca802f009e5a3c177931d0d42050a00dc6270042020400d80f5061e106a07ac01b01ea189c01082c300fe253cbbe862711aa4bda07ac08100363c5c8b1401b80360a741b092af0c7a07ec59f83ee81833a94913401b853a020400d85e10c4e0084130899719a2030407a894f08a1030601083dd0a9a0c541be401b803610fc68b401b8c4e008404085e101ea345c01386490602006c086829d0181043666583ed1649030655d80c081eb1534017408181020ee438640818c4e3c5cbbe8e6f11aa006c010807301ea02049578d17289e13ac21d81ed087e10bc21883dd014e5bac21982e127de2c041fd827925160cf40868a9117e2302409c96ac81eb3c5cbbe8e6f0c4e2354010843b1b02345c05b807f129e32f4228401b8c4e008409880f500361cdc383862700420eac02784330242049420d89970c7a0cea1d5c0f50036192420e401b81ea1cd4383862700420bac21d81272b460df400d804f1b010b0e3138021005e0a646c340f581ea189c32580210bc2153414e82eb0262105c02783f881eb0a6414e86270c96009c2f085df06c6123c24980a1255e345c1d5827501ea181416144938c4e192c17580210262105a247c6270c960bac0108131009e105a1fcd2af075607ec0928333132d0fbe2f083f908c90ee605185e10bbe0bac1dc8c5507de13ac26a83092dd6121e16a896887df31541dc80a305d6139475843b998aa076c1dc80bd06ae0f867878e828773191c0ed82eb01465c9439a830913b20c9c232871f0c0609d2175c0a300e618dc9ad861304aa0fd42ef85e1053a0bac1b18361059e0be41868d230772192432383e12e4a155477891d707de121c081848b1c26205a243d1d7275608e47ea8abd1fe90fbe77891d7275608e46d58eac87730d8c17c82cf06c2184c9ad863701b2012c657880d05c60a640fb9397077217bc5da80f1006a4eac752918085d7192412a85df0bc2184c9ad802f05d60fbc24383e1091d0bae17585ec87c3049c4b683e0891f3c3c4944487a7ee13aa1f7c2550c264d6c01785df195e0fba12ac29d04aa0d8c17c836109da13c445f816d0b8e0a2c2438cc72825121e12a836305f222fc3248caf053219b2175cecd0c523a6c19795c329de094a12ac61326b600bc2e380a309da13c412a82eb009606b40e5941284ab1cd404494ef27062b3c12a42eb8b8e5d6414c827504a2094cb148c4085531cbc9cc866c821f043c17882eb224d043e82f82a901a1) (q (ReplayFast.packedGroup 6 0x1024344917280bb01cc0178029171a0f6494d873705ae0af45c4828d11622e02017c07300fa00a493f80270e020a7416b808708de000a014c29d005e017404380a100525dfc77983d31a2e000c21f83631c523e42014c73501424a6cbac808b005213b2045c73501424a6c12a805d010e04c401b84511de60f4c0a1800280bb021c39a80a125365d640138073006e0174017808b04aa13b4014827e81171cd404580a0805f1cd4050802f0117022c307405d810e1cd4050929b24fe5d6401394250c4e114c03981310aaa00dc31b8489102e1e7405e80a7263a5bac4bb801702ce5cdc103802f06ce23a402e859b19f63f243dc8238805f1cd4050929b284a189c4bb80172e6e5bac04382ad117e00ba053c0bd01420cfc39a929b2eb2009c098803719960954014845102862b52014c6270f9a029c01440bd810e02840988d1709da081cbbf843f14b9029e354836f06c21b9a050c07327ee0284053826d08e62bea053c0a1053a01cc098820d032211cc0538071027234f41778cd2814f11cc54140a182622f5a04fd27914ca2d3a049c0370c6e3edc7968fa30bea52a203cc0370c6e3f744a58fe480df009c14c802f0b8e4c1c497896900f20cc4175830480cb09d401bc037010e00dc032806100360fd414e807305e600dc0358c8b019901964ce803680a70c9c3324037853a014c01b806500de0ee420b406f806e014c05280a106c5019601b806524a60a7406c80370c92191c029806505d6029405e806f08520d8c1b0844706120adc1938979130a0f4c049406f80de00dc03282eb00a602941b1836106120c9415a82b7064e027c10281a712d21424288844680df00dc029806505d602f40f680a700de0a740a1d75924fe02941b1836106120ad419389690a5a1b82053c4f100c9024e07882eb014a0a741b0961b07e5019603280a714b9019614c829d006e019431e807306aa00dc0328053065625a413986490b8e09749838323272e007c00980a5017a5dfc30793052e6e22a40f483810125019614e8064814f5ce401b406580a60d8c1b08037014a0194b4b82b50612012c13982e30f41019601b805300ca01cc05e80a680d301a471f40a7814a0d8c05080d9076a3bba032c053006e029405e87352efe183c982844503d207acbac836106c6168403283092be62974049cabf0755019619389690a5a33c201bc0bd006e019420e8c3917ad00de0328a0f0832024c05387350c9618540298fd304e64fdcbbe96db067a02f414e80d7006e2afc15d83ea806f0a74039863701e200140a18037129645da049c0a70e6a192c30a80531fa609cc9fb977d2db601cc032833d017a08ec0498419141e0e0c14e8abf0287283c20c847516da3e6c1e540a780ca106403982e106a901ee149922480cb0364222807b277607a4032829d04e6014c05e863706c60b3c5da80f1000a252c01a91891b26434a03dc0c9053a01ec02682732db611142208053017a029c00f814302ea146428981f52c8e0d8c77f8d110e8a18ba0bac01f0256102c16496db1cde01cc5588db319b637fc1ed83548287013403d80c905920a7413996db1cde014c1c1832319f104ae1b88cba814f04ac31380a6825701ec02680c91c7e014c205829900e602740958f0f11460d5203dc1db00a50196b6d876080a7050c026806500a60a7473780d9019205d439a864b1112334477c83f700f505d60a18441019201947378073009a014c14e80b102ea2f541aa862708d203e406d88d103ce3a2c42082d082eb006c179414380ca014c14e814308322f520a1ca0f00cb014c14e8299004e0194017817517aa050c52e4175a402050e175814319a101960138053053a0284668405380a601940ba829903fe39bc06c8caf061d07fe0298273000624e422086370f1623120bac05300ca02f449c8bd707b6092c64c8cff171d0196929826080a70a640178065049a191c3248027272e07fc0ba801f15aa014c130424d9ce202f420c8bd680cb00bc14c80bd009609340328e510d12094412982fd003a39bc77c424d85d60982032c02f053a0a64139806504a6036465740659ce238ac0178003017a18dc2c385890b92172c187801d00ca093406c87151b465484235843d066e22d417a8306866f02f42a087350c950c3e025824f01920dd20ffc1ff02e90c1e0018637227635348a38f13129645d4013917085eb432c7558d1d0a9d05d6400800319fe0bd431b8307227a05d488e4307a7e2101403942f5a27635349f842f3867e338c23b8e5285bb338c23e833e85b310dc01082588527479c4a58fb2844f196c1134099813214a20c7cc8b2271061e17e91ce82a741f413a410bab320a8a07fc0ff04c2028c7f4935b01a20bdc206935b01460c2c5c040ff804e3fa40018fe71fb603fc3f5879d25c63f62066c0030086184c13040438006010c0438085a27244ec1fa802305263f6c13990c90bee4ec489740438006098401ec40f010d00e620783911d4e036422640039ed202147ba803d1ec63dcc0218f670bea00e47b780f108aa0bcc97080d1060e534c4328f6b00061fb446e842b155502167b980431ece03c4042845501a1021601c8043089a3dcc19b8f710b3a3d9c07882731e96386c40888d8808703c401e8f631ee6010c068804f08823c940668f710b3a18ec22c886f0f3a02147ba891d0cba) (ReplayFast.packedGroup 6 0x3e40088d0d0402309406f92eb0f5e1ecc3be87711aaa036c08440f9a89e09d48e98a0f083e105407c8c4303e607d45aa40f9831a04fc13a82570cde1c64b928fc32d1a045407c84f910ee124437986fd0d9203fc08592e9185a3064b338a9682171ebc3d988230f0a13340dc926f016641942ca901a81ff08940e19667039103e641a8823251e133200ec43f141e106429c84f100390396180968c8013002408540e380120432005c009001502a600480a881b7002412f40d380122a72066c009082100460048010818f00241f840af801202ba060c009029502f60048462817300240bc40ad801205ba055c0091b3d029e004836a814b002419c40a180120c7a04fc0090621024e0048946811b002416d408b801215ba03fc009155901f600485e480f700242f54079801218d203ac009058d01ce0048b5a80df00246af40658012075a030c00903a501760048c7480a300240aa404780122bb2021c00919c900ee0048d5c806f002465040318012034a014c0090545008606381ee803b00241b590a080370024b8b401388ce049c16940098026002400e829d01c9004e0098009053a04c4039801b05e6007400488d5124e00a40764009853a004c00e80210e6a3f4c32586250c4600dc030841907a20f6c118803b00860024018403b9112352c6684031803a01e2004c0130042155403983f50c6e00c4081848b102e1d743b480b900125db201bc013003a02dc20c801300420d841b18735003a192c31186252db600a41ee83db04620ae401b8cb72d1e0c2201bc01306c20f6ca5883e08043004c039801b05e6004c0148073003601fa00fc1e707120a6a00ec29d0026177c2f0802106c60ee400e856d03d205ac052836105325dfc296873509be0b3c05b80290c6e191c00f806500a60c2440682710bde024c01a80371d4a468a01bc0291769007e0098021077200742ef85e106c615b40f4816b006e439200ec0130bbe178401080a506c6137c1dc8361006e00ec00e81f5051605ac66d90e50026177c2f084df005200dc2268541068e50c40f0401d8042004c2ef85e1014a0d8c26f803b005208a400d8037040a007417c895f0116112a00ec0210026177c2f080a506c6137c01d8299016e0d8401480371e460144b0d8047003a007c0d382d512d20c9c184404780260d8c16783b9005218dc9cb819f19b6150458084650bde030201dc0290452004c05280b707720d842ef85e100e6006c0fd832d02da25a420b82d512be098c2a082028043008401d8013008e0b640138d50808f004c01b844b0bc200a4039801b07ea01841e7806f0802040c07f403b802600dc010844b0bc201cc00d8cd105e601840374021802600ec09880211d0500ee009840d00e6006c0234029802601cc00d93f7007600a414e815105e60b62014c01300524fdc01d83d100e6006c14e84d105e6033403c81030321011e179826080770a7401d802927ee02dc02e8363148a3bfc1b09725008d01761b1801300ba00ecb6d93f7006e006c1b084eb2cb65c940b6827511da1134b1796eb061222dc1478cc680bb265cbb794311d05011e20d80128077004c014840d053a0d84a1880a52ede3a0a014c013006e112c00d84510a6a00560748274802700540098029086d005614e8bd500520b74039401383b6004c0148037002a112c14c803b014a0becb6d8a4504ea022c6218dad207a4bda01dc037002a112c2288013005209d483e88ed015a0ad40d285570156586c2a0814904b648e431e929a802b00a40398355002a004c673803b008e0174637843f07a600a4278842f00ea49fc052867f095612e203ac047053200540098ce700ba39bcb6d833b03e6310c032405d887e00a4278801301c62914045839d2d1201d431b807a808f00a40398d1706a90056014801300e600dc15b82b504ea0a644768047002a09c41b98354808f01cc014812b06a900ee0098ce7005213c418682cf006e18dc0498f2d1f6e011c01d8d93056a23b47a94047806e18dc0498f2d1f6e3d6c9ae803b1d4a364c3c985771ea61edc157836511d900be0f3842504460f8c0e64013805200bc02e801300fa4a6c39b804680fb00a41aa8072808f0d8ca2888f8802701740178029006e01cc7378047002639ec03e8451089a022c94d8737011a027c1bd923f2d25027e96d800501e210245c0408d80ba00dc226808b25361cdc1b19234811700dc045407d8026011c039802900fa10fc07c83d9246a2aa4385804f053203f203ec037089601f4045c299119901f602e802f00524a6c39b8363048a0792009c05d0d125b6c01b872f05523b3c009801d0a664ee487c404780ba01cc014804706aa189c46a8688808f01f402e802900e60f6494d8737057a1c8407c84310c4e39ec017832f047600dca27846b01b607b413a80470f764d4c12b8ab906f60edc3ea92d304fa2d9203ec05d1cf600bc1918073005233fc14e81cf008f00dc13a805d0532049401783230052189c1ce95a306fa0b04023804f263a0774278809e80bb01740a285c50c4a009c03e829d0906259cbb7808c80fb01cc324805d028a18942d980e324fe5d64017802906aa00dc1a2846b085e07ec22f827480bb00bc014805d010e0f3452e405d80520a745ea8363086d00be043805d005e01cc03e802906aa189c94d88d50e6e0b5c5eb80030b82)))) (q (q (ReplayFast.packedGroup 6 0x19cc35c401d8ba21864a96400f9712083c00880510a4a5d8c0318905001e212c43a9247108a20c440192d3171e019435c85cf00ea0074308886510de1cfc3f6875300c22e0ca27837716ca0ebc036835280c3083c51e95850ab64fcc495948d00c21d9200ecb8900220144bb1884b10ea1ca4478864104de2d9430a80fb1b5211a400e921480eb2e24008872900a2185c32085f70be617d49758a3d09fa2d945c19387170d019629286710d6a18fca9686172539018e14680111712083c028835d0ba617440318b8f0de21494bb1884b10ea21244438729120a0194337924f0dfe1a4c320929d14f217d40368a3d16ca513c5c14065920a1ccc5c4801111ce2e1c01d86c680c72dfc6198b88801f0c340d4808906820d7c00740618be61b1494e405b8a6a066c02d81d480bf14cc496405b8a2a23742274051813e013601c8b8e808b2f5c01cd623007214f4044804519a22a3a022c0390a7a04ea012c8210f5a09d4012829506c100e69fe81ed0a72058c0de873115921a0c37683c119ee025a010c05100ea019455980608003103c0758039081e104c000808d09ca1eb4010801110ae11e419f4001a89e00e420783010052013402280d904e62d24000837d06e2119c3d687090e222ad4b69844301420174963972303d2043c1c3809f2dda0c2a026d44f005200e420784510896047c3d6804d08d607b451b83bf25ed01363d687092afa4bdc00a96a4807302dc1dd8011060207c4207806b07ea322c011803901ae036413980b1129e191418c805f030a013404687a90a3a016c78c81fc80b70234b118011067a2f9423c81c926de09b2026c46b08ce5b4c3888443034e1dbc3d483831b46028411f89848073103c1fa84130072322c01191d300221144225811f1f8608d43c9873f04ea00f422990b10c7646b4a9c90ae807b306c046403983e223dc05b840f1a363a340318d19134e112c38f8291289e11ac08e939b04ea019c09a800b29ba28dc18a857d0daa1a340b0402187ea322c042400d89fe53d4256858f2ad90016010800d1862001456380dd007200d400140398042003461887bd000a0ff45638095088200e47d082e50b5217d492a4039806a00160068c310042110401e80051f5a3ce47d0845501e1001601e800d0f7a0fd46188021004e19bc22080b100720cf490f8461009a16a48d787930f361e5439f875b24ba001402d918320c611548ec405ba9e65c74108805a800b47dc002845520e9016eb0394a1291a544c0708697249e1db4083404da0ee3b748fc921923c6445492283c7046e016418d81190f261cf4108817100b6026201cc03920ee48648f19159131e05dc178831a807300e41d691831902448a01ec00d0f7a0fd46188021004e110406e8095007302c401c91f924323eb48f191590b4616ec02c82e5291e1d5c11c831b0d6e08443c987950e7e4974a5085db08ae116c95b403994b617d42fb8240801b0084220800d23f648742fa803d007221ac7d7403d8042003422091fb10be03d490e400d807a013422083d1004200341ed8013012a05ec06c81ad0cd202240a68caf03ee04b40908165176900f60108441088a253401e925300fe0204ac491f50bea032a040c08120d217d49358a5b10de2b1c3ce83291c3225fa040c03f062615dc52d407f929a41dc8fc92152432131417b88430f261e643f6887100223b742b8867d126e1c8c35685770c9e44542ac96eb0c360cd201ec021088a02ec2228021088201fc04085f514b600f45634081a0d21a648f8407fa3ea41cc2fa803f14b5008603f84410102008400880cd08fe11c4117408188da00a203fc021088a1ea4053402188821114010808d009a111422083db0042119c1a293ef09d500860b187a922fa1394010407381ee00a2037c2690c5901560f7801119b254ac68f404385064f0201dc4810e5231f44258875248e21149698851031a148410c83a50c3a037c0408d5725d60b9c48a94352a4e015404780b50b3a033c03b40218172010c010803b008e08ac23c8ad6804300840084043808636dc08d403b84260d446ea8ab3028200ec5f48d2880bb0044581848104d901264c18010802b1b8c3728539087e110c00e82cf0d06009c024801508620f5c17684e7141e42849d58ff72356472cad891cc802b110c29980148093009c21f84190886007434086831f4e14e4013843f0a66161c751841509d626ec0f8843c803b009c00e843f141e14fc22185330a72107c371851d23a609d412b80e9080e513c3818091009201740378415011213ac787835f01ca05f2037c06b0cde01bc0ac81b52bfa4d1c10e406f80224b9c2408915108a008c45383c318462c345b88c2710620f5487888f50d721f8424886c92c8501760358a0f00ba00441598915182501765c6841507324df403584eb1e1e0d7c02e806f05961002037cb8d0e4a4bac2408a93152a4ecc608405d80fe034a024c27501d2513c12b841f0cde01245c68c6500ba31c458e8c15053e4bac3d787b3110e1f4c450887718da1bec78789ad249d012613a80e9289e095c0358049169a2c3c5ae807302d24bac3d7877d1aaa29ca024c3a704ea03a4a27825700d601240088b710362037c97587b30ee20284084404984ea03a4a27825700d6036c6b08c2900de012497587af0efa355457040dba89e09d412b806b141e) (ReplayFast.packedGroup 6 0x106404995430e0206645a18970808700fc344800f007e022401082950012038c02381330b6e48d4092804904ea252413482651db231ec0ab8053069629ec02140538022088c1508a8a809309cc06a82c505d20922023c02706850086019800f000a164413a806121ea090c01080e28087002477d80e32da900fe26880888067022401980052896048c278853b23b500ce043800f00660db403d8b7b0dde2f5a01bd1d3031e322c572912e806714ec2784031803a00c40f383f5010e007403d8049007e3ef40218003006600a4004836104ee00dc00481c90072085c0234037861a1c9c00182ef0426210c6ea87930fae49343db877d110e262c0c086bf1eba056c34a8323048e3d22019c3f5010e010c0018033003a00e41ab8295152200dc1088190806f012401b80bf0e46004201bc03703120f9460e4043803a0cf401c8042807f007401c803f067a010e3d68654807f19bc024803307ea021c03d800305fe0bec7ae83f500f6021c02480331e8200fc1678fbb0b5208e43cb9281023203c47d58043039249cc23f8f2f206209cc7aa404380921af444687dd11160fd40438f410086014c6c4800880a73d0401f82cf1f7616a411c87990fa20ebc1cd40438efe0fd4043800300ea04e40d78e3b03020414004815d06ae0762019c3f5010e007401c807b001e00cc024837f0d123ef2019c01d006300e45488071032100be01c87a90d1214ec0b0401d87ea01ec024808719d6007401781e70092004414a839704f201c40e68dcf052d00761fa802f03ce0124014803119c600741fa80428063002401889072d325b5419e8cd1111200cc1c68ca90d4629f2018c00907ea02b416e835508f611f49c3954d0a4200c2028c29516f100be017804907ea0a540218011014e09e403881cd052e18742eb404380f6021c675402f87ea01ec024801b010e33ac00ec0a7005d00360068043003a09d4010d44f052a003400e828705120a140108053009e0f7c028835b06c60d8415c8cf480a70074a278289050a0a1c14a800d00421394000803907b60154074844d0ac2158c29d8d8300a20d84029835a80ab14c402a8393095e5a3c1ad806080ab1c3c382839e8043000401c8eff044e0f743828561072632b2006d44f0b9e00e414a800d1de60152006c295289e022c20680a3003a002427280010072112c228902b0a760034406808304fe072419f802100c6053a00ec01d0146016200ec0d9052a00e406b80c904e600740449647033a2ed414a800501ae032400e8001035a0d841868089059e5a3cb6c91d707ea03c401a823927560ac202cc0050087000420c401d80020144688836306c20b8c18482b701e601a200dc043003a0cf4444801b09e213b42988ace8037006c00e8bd5067e11fc089801d00f6021c85a401d801203bc00788890086051c0a4801d037e03140e280d5059201cc102401d80b20024077800f008605247798889003a0cf402f923f247a570c0148949066601bc48e8c7b07b6068202fc00901de003c0218889005205240a380f3198e0b24133827480b30024077800f0086222400e833d09d6036429d81490052088462b87870491010e06c81d50a76002400d833f1a66338c2408c3c803b006c444833f286213940008ce30902157c425924711120cf494582b728a20cfc00d80090086020406a81df238900260048bc100722f1a004cbc70012025c00e4009978e002400ec4d115ed0026008823d25ce21244118009035201645da801d177e017c2998bbb17721bbc1f4866f083e53f42468a7f0272132a00ec059174e004411e92e7108a20c49cf841f2c7a212c43a848101220fd40f38723122e007401d8b6b08da2eec5dc976509225d342108e1080b3004411e848103ce025400e9521177e4b9c4258875122e016437e86c50d922a347088d6480b3004411e848103ce025400e9521177e245c47d8b6b25ce212c43a924710921f0410c809107ea1c8c27e86eb083e12342368bb901c2186c52080c327e64a4c211842100b2174c05a849707ce1d545de87f529e63c3c1908b928013004411e8029011e2e9c1328009177e027c97388470f06026457b95632af102660478ba7013200a204fc08f174e00245df80290a422bdc04cc197178d023e04c8af7012e00440f38723047a026457b818b074200a4240821901220fd448b92e7062e4dfc422884b016a02cc923809f0ab6023a04fc101093605c408b8448813313445e340978a4a2eea04ac257047a0044132808516d5024611e8011176e11fc05e807b084a021c7d5408fa89e2ee2042cb350abd02064a4802880ff09aca0583b280eb082c10481c880cb568c1b98e47137610641ed83dd04620ecc2538e3e80c704e4150815f028101861819235001d016e4d5800e80a333fc185800e809b0d342a14015859e1a2409f81a9011241c4839907709e2000400a83f51e72160c834400f809a2e145c4805b16fe003c0288cd11135016e14a806116c9003e0078b890a3a147c02d806500c5016e5c4851f00c2003c0088b7f00b606545858b1b130e56641c5405b971200440288b7f0f8621443ee821b00ea0afc63480d900b6107c2178a3d18c501d65bf8b8d1a663752032c76f0da6240c58d4063964222ec6344061802201445c4828d120a01b453c400f971a0a345c4801100a2149400e800f0ba6)) (q (ReplayFast.packedGroup 6 0x426880090072001c0f383630016241c00b805c8017001c007800100120d2c1b1803909a204f2000c903000e00e40058b0300b6079c060800f026e0b340088295000a18740098b230dde1dbc5d7866f0d860e3ca7c83ad0a8a2fd40009431173d004e01c800b1606001c02d81e70182003c09b82cd0a662fac044813d0cea59b41d6835f10be2fd41c78baf0e063c3a005c733000e00e41668021164632cc36a801d03ce016c28e85330a7e19bc1cc839502761c0c4248013110e0d7c35d86910e3e002c27892791799002e33781e7000e016c28e83991092221c35d86ff027604a40f180110e5205fc035884525a60b34b338013011250040fc8395004e0a5400280790016355c140806500360a6a010c903004200e400e81e7000e016cb72802506be4f94660802d006200a60148033852a0012018c0392dca4f9466086ef0cde0044394800f059a04dca7c829500220014a188bf30536249401d402d800e003c008800102760eb414a800500520e3c119891100762eb2014c01104da238402e806c804b001c02d80ec8043147409d80110e52003c00381e700b604a41cc817f03c6057442292d3052a001430e8d570502006c11985cd04d9006e30e95271aca174c93d8b190f45001e003802503ce00240108a8b039200440268543001e0cf400d8889152229a4351838d14f900960048011039200844c38a8a800f0a5400380311501008e0088481238d001e01083f5000a072406f80111516187400384810326157c11682c3010a4db42ce884525a6355c02b8076804300e45484017801e04dc1a78012802b157c42387830a4a4fec15581010751004e130800101a1003629988f28017019c1de83bb001e3b8455481f90d12362c1af84eb1af60a2c787812f18b2197c0d996e4800f086410a81c8800b00145b9803916f100160148b7114ee0a5c008848104321ca40028aef0a4a157442387831092208c2aa8139000e003c0e88b6916f232cc33780150999001e14b800515de14940088729090204e40d182ab020208642ae88450aaa002c5b3835700562da41d0818b16f2126c399815702e6098400380d080170a5c0028aef0a4a00443948481027208642ae88490efa0de40f3400592062de2001c11f0006001400b84190025001e000818711fd000e009800d03ce0084657800b007e005c1fa811f0a3a0004167813304ea095c0128295000658a4127802300ca023487e804f07b612a4b47807e8007004c005803f004204cc28e800d03ce009414a827504ae32bc406801707ea047c000881f0bde161c2bf858f000e094c046945109c219bc0118003005a33848ac40238022471c01181c9010a29da001c0370005009601480091292514405593332a99008e0f38011238e0b7c1a4808516cd0036009800b007e13aa005c021002e004c08f800105fe10a400584e50a5a548c011800d0896013c1ed82d30745008e21f84188017008401183bd0002203417f800b19661ba4368881e80170004010802309d632bc4068429002e004c08f8541218a0a54005827504e201941b4895f02a5008e00082f9002600a4040800d116d008600081470292008401480f3198e055c29180090a7614fc0998275011a099c02982c91b7d008600081470292071c01192c70e120df429d808d000214ec27580230a6a2aac787853f0a3a04cc3fc8020804700041ab853b00020cf427580170026047c00580650a7614fc28e8133014a00865d28a912c56302200bc11f00024d6c01082f9002e05240e5853b089613ac01e88b7052a09d4a6e8eeb205e0f1445582a6802f004c00b800d0052008404984e5261e047c9ad8555101a022c00082f9004e0fd416780331de20094815836508a600d401182cf2756475c16782390f36205424281031faa3fd471e8fea806b3bc48eb80f127563d6471e8f8e8067000400b8013001a008408f935b195e361c214802707ea0b3c13984430e360274229802300664eac7c48f451e9e026c7c54033a3ae4eac01a82390f261e5c39f9281216220743084017804232bc40684290116024c00082f926b613ac01988b70082011400b879f03560ecc3878f1f0792010a022d35b0042024c00082f909d600cc45b83bd008231bc657880d08522d2402285c50b8625ac21d8290808b112c275808b00fa010c02284d9008e0a54057404788d6060c97b404589c6081438b85072179010e0fa81fb09c61c3c1c2881e8083049caf9891a806732bc214809308ba34642e384e30516049c0d94021802600fc0108033007a009c9ad84eb022232bcba883591e1e039c6cb403d8b8e0a2c0e381c1198e13ac0b689908067004c01f80210052009c030878d12910086010802700c2024c4b889e68043009c9ad80010042012c0a4827504ca00a465992f700650086000802700c2049408f802104e609ac71f80331c8e13aa019d35b00260fd400082cf089600f4011d3ab0045008613a95210576072c59e401389e200c402240018112008483f802101b224cc0198029043e000402780fd1a2610fc1ed8012800300841af804301b200a44c483bd04ea53bc275816d1e1e000463783150c564c7436f93ca8003008406c803304ea00040204043804200a41de86f68083010420c40218066008401fc00d018d00860108033007e0224000800f008600a410f8689246a) (q (ReplayFast.packedGroup 4 0x443ec800500022f5c74184e52c2e265a002c001181200240038005120e079a002c001002212040c8400189a2002c0048005067a000401c80070022079c1b0800d1606150c136400d80120cf40088015001200e400896d70fb62fac3c2813915662fd4006908b0a665bcc37782ff0759003609c803900122ff4b9181bb2de6388c15a80a9267d002e002833d0002001c01c82cd001a0d5c0f3800b001e07345fe8beb173e063409c801901be00ca007c0c106ae0cf4008800f09020284b30827a801f079c1ab833d0022571c0db884912162e745cc827b0efa04e4b5f801280172c0c02e81b715e5001601c80070022002c0f3800504da157c42887dd2dae00a400440058016001c0028261002e1ccc00683bf063a003c0f5813901a2000c36793e509c5005e0088009002b150c61981fc800b002c00381e706a20024002800e802700ec019400f8072004449081fd014201b401940058002001c0f38351001200e4006800b052a001c0f38351001200443948005074a003c0158acf2cf6005400f400f800e079c1a4801105be008c485806c8017000401c800700222c0c06081e717d604e40058ce3238e003414a802b17fa5c8c0028baf0c3a109c5678bf4801700e40f380c1000e0b3412c826101a2000c377866f05fa599c9458b9e8003) (ReplayFast.packedGroup 2 0x40018c0903220044240893b000e001403680508007001439c800d001600140048001000e003c5f8866f1042079c09c8ba506f21de43df94e9054a4b7c0018308801f20840f380110e462e944ae8bf0801b000437b8b08801700bc00240098f5200160028001032100160f380070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34019 : (runProg 6 (evenMask 217) (s34019,get4 s34019 0) p34019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 39] [30] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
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
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h38 h44 h62 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s34019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z7011 u44 44),(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R (R Z4781 u20 20) u84 84),(R (R Z7810 u44 44) u118 118),(R u79 Z754 79)⟩,⟨Z1828,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2743 113),Z6159,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3849,(R Z7163 u44 44),(R Z189 u76 76)⟩,⟨(R Z1153 u24 24),(R (R (R Z4927 u20 20) u76 76) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2050,Z5604,Z2050,Z2050⟩,⟨Z2998,(R Z6541 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z354,Z4180,(R (R Z7583 u44 44) u94 94),Z354⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5068 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,Z5776,Z2327,Z2327⟩,⟨(R u63 Z3242 63),(R (R Z6682 u44 44) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4538,(R (R Z7695 u94 94) u118 118),(R Z590 u44 44)⟩,⟨(R Z1494 u94 94),(R (R Z5225 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),Z5982,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z6835 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3706,Z7070,(R u65 Z26 65)⟩,⟨(R u79 Z788 79),(R Z4842 u106 106),(R Z7836 u44 44),(R u79 Z788 79)⟩,⟨Z1885,(R Z5453 u62 62),Z1885,Z1885⟩,⟨(R u63 Z2826 63),(R Z6267 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R Z7343 u94 94),(R u65 Z226 65)⟩,⟨(R u88 Z1228 88),(R Z4975 u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2109,(R Z5651 u62 62),Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z6571 u99 99),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4227 u20 20) u84 84) u106 106),(R Z7635 u94 94),(R u65 Z434 65)⟩,⟨Z1366,(R Z5114 u62 62),Z1366,Z1366⟩,⟨Z2352,Z5823,Z2352,Z2352⟩,⟨Z3264,(R Z6711 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),Z4676,(R (R Z7724 u44 44) u94 94),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5244 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6030,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3500,(R Z6856 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3749,Z7114,(R u1 Z44 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z4879,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u102 Z1957 102),Z5529,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2883 u24 24),(R Z6342 u118 118),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u86 Z276 86),Z4034,(R (R Z7390 u44 44) u118 118),(R u86 Z276 86)⟩,⟨Z1274,(R Z5013 u76 76),Z1274,Z1274⟩,⟨Z2153,Z5714,Z2153,Z2153⟩,⟨(R Z3097 u44 44),Z6619,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z480,Z4340,(R (R Z7655 u44 44) u99 99),Z480⟩,⟨Z1397,(R Z5156 u62 62),Z1397,Z1397⟩,⟨(R Z2397 u106 106),(R Z5839 u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3319,Z6745,Z3319,Z3319⟩⟩,⟨⟨Z704,(R Z4737 u76 76),(R Z7753 u104 104),Z704⟩,⟨Z1659,(R (R Z5264 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6078,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R Z6890 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7136,(R u65 Z116 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4900 u62 62),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2002,Z5563,Z2002,Z2002⟩,⟨(R u113 Z2947 113),(R Z6476 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4123 u20 20) u84 84),Z7450,(R u15 Z309 15)⟩,⟨(R u18 Z1297 18),(R Z5047 u76 76),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2240 u99 99),(R Z5748 u124 124),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3175,(R (R Z6647 u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z524 15),Z4454,Z7677,(R u15 Z524 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5190 u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2492,(R Z5864 u124 124),Z2492,Z2492⟩,⟨Z3373,(R Z6818 u94 94),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z732 15),Z4763,(R (R Z7779 u99 99) u104 104),(R u15 Z732 15)⟩,⟨(R u102 Z1757 102),(R (R Z5289 u20 20) u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2685,Z6122,Z2685,Z2685⟩,⟨Z3632,(R Z6977 u44 44),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R Z7019 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z759 15),Z4815,(R Z7822 u104 104),(R u15 Z759 15)⟩,⟨Z1837,(R (R (R Z5309 u20 20) u62 62) u84 84),Z1837,Z1837⟩,⟨(R (R Z2774 u38 38) u62 62),Z6166,(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3861,(R Z7168 u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1159 88),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2054 u38 38),Z5613,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6547,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4202 u20 20) u84 84),(R Z7592 u44 44),(R Z378 u24 24)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R (R Z5072 u20 20) u62 62) u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2331,(R Z5782 u62 62),Z2331,Z2331⟩,⟨(R u127 Z3250 127),(R Z6687 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4624 u106 106),(R (R (R Z7703 u94 94) u99 99) u118 118),(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5231 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R Z5995 u99 99),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z6839 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R Z7096 u94 94),(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z4852 u106 106),(R Z7845 u44 44),(R Z810 u76 76)⟩,⟨(R Z1894 u38 38),Z5499,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),Z6298,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3976 u76 76),(R (R Z7351 u94 94) u118 118),(R u65 Z237 65)⟩,⟨Z1247,(R Z4980 u76 76),Z1247,Z1247⟩,⟨Z2128,(R Z5671 u62 62),Z2128,Z2128⟩,⟨(R u127 Z3063 127),(R (R Z6584 u44 44) u99 99),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4234 u20 20) u84 84),(R Z7640 u94 94),(R u65 Z446 65)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨(R Z2370 u38 38),(R Z5827 u62 62),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3272 63),Z6721,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z671,Z4694,(R (R Z7734 u99 99) u104 104),Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5248 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6042,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3521,(R Z6865 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7118 u94 94),(R u65 Z65 65)⟩,⟨Z960,(R Z4885 u106 106),Z960,Z960⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5535 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u88 Z2903 88),(R Z6423 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4052 u76 76),Z7424,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1285,(R Z5018 u76 76),Z1285,Z1285⟩,⟨(R Z2158 u44 44),Z5726,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 Z3138 63),Z6627,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z502,Z4356,(R Z7659 u99 99),Z502⟩,⟨Z1404,Z5169,Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5847 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3323,Z6776,Z3323,Z3323⟩⟩,⟨⟨Z712,(R (R Z4744 u76 76) u106 106),(R Z7759 u44 44),Z712⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5269 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6084 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3587,(R Z6896 u44 44),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3813,(R Z7145 u104 104),(R Z139 u99 99)⟩,⟨(R u86 Z1053 86),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2027 u104 104),(R (R Z5571 u62 62) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6495 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R Z7471 u104 104),(R u15 Z318 15)⟩,⟨Z1301,(R (R Z5052 u76 76) u124 124),Z1301,Z1301⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5761 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6655 u44 44),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R Z7681 u44 44),(R u79 Z555 79)⟩,⟨Z1453,(R (R Z5210 u20 20) u84 84),Z1453,Z1453⟩,⟨Z2503,(R Z5870 u62 62),Z2503,Z2503⟩,⟨Z3380,(R Z6822 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4767 u62 62),(R (R Z7788 u44 44) u99 99),(R u79 Z742 79)⟩,⟨Z1783,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1783,Z1783⟩,⟨(R (R Z2697 u84 84) u124 124),Z6132,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3639,Z6981,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3691,(R Z7027 u44 44),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z763 15),Z4822,(R (R Z7826 u44 44) u104 104),(R u15 Z763 15)⟩,⟨Z1860,Z5418,Z1860,Z1860⟩,⟨(R (R (R Z2778 u22 22) u38 38) u62 62),Z6242,(R (R (R Z2778 u22 22) u38 38) u62 62),(R (R (R Z2778 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z201 1),Z3868,(R Z7321 u94 94),(R u1 Z201 1)⟩,⟨Z1168,(R (R (R (R Z4936 u20 20) u62 62) u76 76) u84 84),Z1168,Z1168⟩,⟨Z2089,Z5629,Z2089,Z2089⟩,⟨Z3018,Z6555,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4207 u20 20) u84 84),(R (R Z7613 u44 44) u104 104),(R u88 Z396 88)⟩,⟨Z1345,Z5102,Z1345,Z1345⟩,⟨Z2341,(R Z5786 u124 124),Z2341,Z2341⟩,⟨(R u127 Z3254 127),(R Z6695 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4640,(R (R Z7712 u94 94) u104 104),(R u15 Z632 15)⟩,⟨Z1512,(R (R Z5235 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2535 113),Z6007,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z6843 u44 44),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,Z7106,(R u1 Z36 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R Z4858 u62 62),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1900 102),Z5510,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2850 127),Z6311,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z247,Z4000,(R Z7360 u118 118),Z247⟩,⟨(R Z1259 u17 17),(R (R Z5001 u62 62) u76 76),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2134 u106 106),Z5698,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,(R (R Z6595 u99 99) u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4243 u20 20) u84 84),(R Z7645 u104 104),(R u65 Z452 65)⟩,⟨Z1382,Z5140,Z1382,Z1382⟩,⟨Z2378,(R Z5831 u62 62),Z2378,Z2378⟩,⟨(R u127 Z3293 127),(R Z6729 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z689,Z4712,(R Z7740 u99 99),Z689⟩,⟨Z1619,(R (R Z5255 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u113 Z2569 113),Z6062,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3540,Z6873,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3764,(R (R Z7123 u44 44) u94 94),(R Z87 u82 82)⟩,⟨(R Z965 u84 84),Z4890,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z5541 u62 62),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),(R Z6442 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4078 u76 76),(R Z7432 u118 118),(R u102 Z288 102)⟩,⟨Z1289,(R Z5032 u76 76),Z1289,Z1289⟩,⟨(R Z2212 u44 44),(R Z5730 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3152 127),(R (R Z6635 u44 44) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4408,(R Z7665 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5177 u62 62) u106 106),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5855 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,(R Z6786 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4749 u76 76) u124 124),Z7765,(R Z720 u94 94)⟩,⟨Z1712,(R (R Z5273 u20 20) u84 84),Z1712,Z1712⟩,⟨Z2652,(R Z6094 u118 118),Z2652,Z2652⟩,⟨Z3602,(R Z6925 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R (R Z7153 u44 44) u104 104),Z159⟩,⟨Z1075,(R Z4913 u76 76),Z1075,Z1075⟩,⟨Z2036,Z5577,Z2036,Z2036⟩,⟨Z2968,(R (R Z6514 u44 44) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),Z4160,(R (R Z7481 u44 44) u118 118),(R u79 Z335 79)⟩,⟨(R u18 Z1305 18),(R (R Z5059 u20 20) u84 84),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5765,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6666 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z567,Z4494,(R Z7685 u118 118),Z567⟩,⟨Z1464,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1464,Z1464⟩,⟨(R u49 Z2511 49),Z5895,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3397,Z6826,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4772 u20 20) u84 84),(R Z7797 u104 104),(R u79 Z746 79)⟩,⟨Z1789,(R (R (R (R Z5297 u20 20) u62 62) u84 84) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2701 49),(R Z6142 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3645,(R Z6989 u94 94),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7056,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4831 u106 106),(R (R Z7830 u104 104) u118 118),(R u15 Z767 15)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5439,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u63 Z2811 63),Z6255,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3882,(R Z7336 u104 104),(R u1 Z212 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4964 u76 76) u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2104,(R Z5645 u124 124),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6563 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4212 u20 20) u84 84),(R Z7623 u44 44),(R u1 Z414 1)⟩,⟨Z1356,(R Z5108 u106 106),Z1356,Z1356⟩,⟨Z2345,(R Z5819 u106 106),Z2345,Z2345⟩,⟨(R u127 Z3259 127),(R Z6703 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4658 u106 106),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z647 79)⟩,⟨(R (R Z1525 u22 22) u62 62),(R (R (R Z5240 u20 20) u84 84) u106 106),(R (R Z1525 u22 22) u62 62),(R (R Z1525 u22 22) u62 62)⟩,⟨(R u113 Z2540 113),Z6019,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R (R Z6851 u44 44) u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,Z7110,(R u1 Z40 1)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R Z4866 u124 124),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R u102 Z1907 102),(R Z5519 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2860,Z6326,Z2860,Z2860⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4020,(R (R Z7381 u104 104) u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨Z1265,(R Z5008 u76 76),Z1265,Z1265⟩,⟨Z2143,Z5709,Z2143,Z2143⟩,⟨(R Z3092 u44 44),(R Z6603 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,(R (R (R Z4250 u20 20) u62 62) u84 84),Z7649,Z472⟩,⟨Z1392,(R Z5147 u62 62),Z1392,Z1392⟩,⟨(R u102 Z2388 102),(R Z5835 u124 124),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3300 127),(R Z6741 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z693,(R Z4722 u124 124),(R (R Z7749 u44 44) u104 104),Z693⟩,⟨(R Z1631 u24 24),(R (R Z5260 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,Z6070,Z2594,Z2594⟩,⟨Z3557,(R Z6877 u44 44),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R Z7130 u104 104),(R u1 Z92 1)⟩,⟨Z1037,Z4895,Z1037,Z1037⟩,⟨Z1984,Z5548,Z1984,Z1984⟩,⟨(R u49 Z2932 49),(R Z6458 u99 99),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4108 u76 76),(R (R Z7442 u94 94) u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u18 Z1293 18),(R (R Z5037 u76 76) u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2225,(R (R Z5737 u62 62) u106 106),Z2225,Z2225⟩,⟨(R u127 Z3163 127),(R Z6640 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4426,(R (R Z7671 u104 104) u118 118),(R u15 Z513 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5186 u62 62),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2476 u44 44),(R Z5859 u62 62),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3353,Z6808,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z727 15),Z4757,(R (R Z7769 u99 99) u104 104),(R u15 Z727 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2669 u20 20),Z6110,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3617,(R Z6971 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3831,(R Z7157 u104 104),(R Z167 u20 20)⟩,⟨Z1141,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1141,Z1141⟩,⟨Z2040,(R Z5597 u62 62),Z2040,Z2040⟩,⟨(R Z2988 u62 62),(R (R Z6527 u94 94) u118 118),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u79 Z344 79),Z4170,(R Z7576 u118 118),(R u79 Z344 79)⟩,⟨Z1317,(R (R Z5063 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2317,(R Z5770 u106 106),Z2317,Z2317⟩,⟨(R u63 Z3235 63),(R Z6675 u44 44),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z586,Z4502,(R (R Z7690 u94 94) u104 104),Z586⟩,⟨Z1490,(R (R (R Z5221 u20 20) u62 62) u84 84),Z1490,Z1490⟩,⟨(R u49 Z2519 49),Z5931,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3432,(R (R Z6830 u94 94) u99 99),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4777 u20 20) u84 84) u106 106),(R (R Z7801 u104 104) u118 118),(R u79 Z750 79)⟩,⟨Z1821,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2718 49),Z6147,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3660,Z7000,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R Z7016 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R (R (R Z4782 u20 20) u84 84) u124 124),(R (R Z7818 u44 44) u104 104),(R u79 Z755 79)⟩,⟨Z1830,(R (R (R Z5306 u20 20) u62 62) u84 84),Z1830,Z1830⟩,⟨(R u113 Z2744 113),(R Z6162 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3854,(R (R Z7165 u44 44) u118 118),(R Z190 u84 84)⟩,⟨(R Z1154 u24 24),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2051 u38 38),(R Z5606 u124 124),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z3009,(R Z6542 u104 104),Z3009,Z3009⟩⟩,⟨⟨Z366,(R (R Z4194 u20 20) u84 84),(R (R Z7586 u94 94) u118 118),Z366⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5069 u20 20) u84 84),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2328,Z5779,Z2328,Z2328⟩,⟨(R u63 Z3247 63),(R (R Z6683 u44 44) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4542,(R (R (R Z7698 u94 94) u99 99) u104 104),(R Z591 u44 44)⟩,⟨(R Z1495 u94 94),(R (R Z5227 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5986 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R Z6836 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R Z7075 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z4848 u62 62),Z7839,(R u79 Z792 79)⟩,⟨Z1886,Z5468,Z1886,Z1886⟩,⟨(R u127 Z2834 127),Z6280,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3895,(R Z7345 u94 94),(R u65 Z227 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4976 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2121,Z5653,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R (R Z6575 u99 99) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4230 u20 20) u84 84),(R (R Z7636 u94 94) u104 104),(R u65 Z437 65)⟩,⟨Z1369,Z5122,Z1369,Z1369⟩,⟨Z2355,Z5824,Z2355,Z2355⟩,⟨(R u63 Z3269 63),Z6713,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4678,(R (R (R Z7725 u44 44) u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5245 u20 20) u84 84) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6031,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3501,(R Z6858 u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3756,Z7115,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z940 u17 17) u20 20),Z4880,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1959 102),(R Z5531 u62 62),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2884 u24 24),(R Z6343 u118 118),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u102 Z277 102),Z4036,(R Z7412 u94 94),(R u102 Z277 102)⟩,⟨Z1280,(R (R Z5014 u76 76) u106 106),Z1280,Z1280⟩,⟨Z2154,(R Z5715 u124 124),Z2154,Z2154⟩,⟨Z3124,(R Z6622 u118 118),Z3124,Z3124⟩⟩,⟨⟨Z483,(R Z4344 u106 106),(R Z7656 u99 99),Z483⟩,⟨Z1398,Z5166,Z1398,Z1398⟩,⟨Z2401,(R Z5843 u106 106),Z2401,Z2401⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩,⟨⟨Z706,(R Z4738 u76 76),(R Z7754 u44 44),Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5265 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6079,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3578,Z6891,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R (R Z7138 u99 99) u104 104),(R u65 Z117 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4901 u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2019,(R Z5565 u62 62),Z2019,Z2019⟩,⟨(R u113 Z2952 113),(R Z6486 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4124 u20 20) u84 84),(R Z7461 u104 104),(R u15 Z314 15)⟩,⟨Z1298,(R Z5048 u76 76),Z1298,Z1298⟩,⟨(R Z2241 u99 99),(R Z5749 u62 62),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3209,(R Z6650 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z531 15),Z4456,(R Z7678 u44 44),(R u15 Z531 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5192 u62 62) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2493,(R Z5865 u62 62),Z2493,Z2493⟩,⟨Z3375,Z6819,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),Z4764,(R (R (R Z7780 u99 99) u104 104) u118 118),(R u15 Z735 15)⟩,⟨(R Z1762 u106 106),(R (R (R Z5290 u20 20) u84 84) u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2694 u124 124),(R Z6126 u94 94),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3633,Z6978,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R Z7020 u104 104) u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4816,(R (R Z7823 u44 44) u104 104),(R u15 Z760 15)⟩,⟨(R Z1844 u44 44),(R (R (R Z5310 u20 20) u84 84) u124 124),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2775 u22 22) u62 62),Z6167,(R (R Z2775 u22 22) u62 62),(R (R Z2775 u22 22) u62 62)⟩⟩,⟨⟨Z194,Z3863,Z7169,Z194⟩,⟨(R u88 Z1161 88),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2056 u38 38),Z5614,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6551 u44 44),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4203 u20 20) u84 84),Z7596,(R u88 Z385 88)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5088,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2338,Z5783,Z2338,Z2338⟩,⟨(R u127 Z3251 127),(R Z6688 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4628,(R (R Z7705 u94 94) u104 104),(R u15 Z621 15)⟩,⟨Z1501,(R (R Z5232 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z5998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3463,Z6840,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7097,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4855,(R (R Z7846 u44 44) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),(R Z5501 u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z6302,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3978,(R Z7355 u104 104),(R u65 Z238 65)⟩,⟨Z1248,(R Z4986 u76 76),Z1248,Z1248⟩,⟨(R Z2130 u106 106),(R Z5689 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3068 u124 124),(R Z6587 u99 99),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4236 u20 20) u84 84),(R (R Z7641 u94 94) u118 118),(R u65 Z447 65)⟩,⟨Z1376,(R Z5136 u124 124),Z1376,Z1376⟩,⟨(R (R Z2372 u38 38) u62 62),Z5828,(R (R Z2372 u38 38) u62 62),(R (R Z2372 u38 38) u62 62)⟩,⟨(R u63 Z3273 63),(R Z6724 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z683,Z4696,(R (R Z7736 u44 44) u99 99),Z683⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5250 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2549 49),Z6050,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3524,(R Z6866 u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7119 u94 94) u99 99),(R u65 Z66 65)⟩,⟨Z961,(R Z4886 u106 106),Z961,Z961⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5538,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6430 u44 44),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u86 Z285 86),(R (R (R Z4054 u20 20) u76 76) u84 84),Z7426,(R u86 Z285 86)⟩,⟨Z1286,(R (R Z5029 u76 76) u106 106),Z1286,Z1286⟩,⟨(R Z2159 u44 44),Z5727,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3139 63),(R Z6630 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4360,(R Z7660 u104 104),(R Z506 u76 76)⟩,⟨Z1406,(R Z5170 u124 124),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5849 u62 62) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6781,Z3324,Z3324⟩⟩,⟨⟨Z715,(R Z4746 u76 76),(R Z7760 u44 44),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5270 u20 20) u84 84) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6088,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3589,Z6897,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7147 u44 44),Z141⟩,⟨(R u86 Z1057 86),(R Z4906 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5572,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z6505 u94 94) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4144,(R (R Z7472 u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R u18 Z1302 18),(R (R Z5054 u76 76) u124 124),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5762,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3226 u94 94),Z6658,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,Z7682,(R u79 Z556 79)⟩,⟨Z1454,(R (R Z5211 u20 20) u84 84),Z1454,Z1454⟩,⟨(R Z2504 u104 104),(R (R Z5872 u62 62) u124 124),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,Z6823,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4769 u20 20) u84 84),(R (R (R Z7789 u44 44) u99 99) u118 118),(R u79 Z743 79)⟩,⟨Z1786,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1786,Z1786⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6135 u99 99),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3641,(R Z6982 u94 94),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R Z7028 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z764 15),Z4823,(R Z7827 u104 104),(R u15 Z764 15)⟩,⟨Z1864,Z5421,Z1864,Z1864⟩,⟨(R (R (R Z2779 u22 22) u38 38) u62 62),Z6246,(R (R (R Z2779 u22 22) u38 38) u62 62),(R (R (R Z2779 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z206 1),Z3875,(R Z7332 u94 94),(R u1 Z206 1)⟩,⟨Z1181,(R Z4952 u76 76),Z1181,Z1181⟩,⟨Z2095,(R Z5634 u106 106),Z2095,Z2095⟩,⟨(R u63 Z3019 63),Z6556,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4208 u20 20) u84 84),(R Z7615 u104 104),(R Z401 u104 104)⟩,⟨Z1349,Z5104,Z1349,Z1349⟩,⟨Z2342,(R Z5787 u62 62),Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z6696 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4652 u106 106),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),(R (R Z5236 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2536 113),(R Z6011 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,Z6845,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7107 u94 94),(R u1 Z37 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),Z4860,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1901 102),Z5511,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2852 127),Z6318,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z249,Z4002,(R (R Z7363 u99 99) u104 104),Z249⟩,⟨(R Z1260 u17 17),(R Z5004 u76 76),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2135,(R Z5700 u124 124),Z2135,Z2135⟩,⟨Z3084,(R Z6599 u99 99),Z3084,Z3084⟩⟩,⟨⟨Z459,(R (R (R Z4246 u20 20) u84 84) u124 124),Z7646,Z459⟩,⟨Z1388,(R Z5141 u106 106),Z1388,Z1388⟩,⟨(R u102 Z2382 102),Z5832,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3294 127),Z6736,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z690,(R Z4714 u124 124),(R Z7741 u104 104),Z690⟩,⟨(R Z1627 u24 24),(R (R (R Z5256 u20 20) u84 84) u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),Z6063,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,(R Z6874 u44 44),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3765,(R Z7125 u94 94),Z88⟩,⟨(R Z966 u84 84),Z4891,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5543,Z1977,Z1977⟩,⟨(R u49 Z2921 49),(R Z6443 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4090 u76 76),(R (R Z7435 u94 94) u99 99),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u18 Z1290 18),(R Z5033 u76 76),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2214 u44 44),(R Z5731 u62 62),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z6636 u44 44) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4410,(R (R Z7668 u44 44) u104 104),(R Z510 u106 106)⟩,⟨(R Z1415 u20 20),Z5178,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5856 u62 62),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,(R Z6788 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4750 u62 62) u76 76),(R Z7766 u118 118),(R Z721 u94 94)⟩,⟨(R Z1733 u38 38),(R (R Z5274 u20 20) u84 84),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2658,(R Z6095 u118 118),Z2658,Z2658⟩,⟨Z3613,(R Z6927 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z7154 u104 104),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4917 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2037,(R Z5580 u62 62),Z2037,Z2037⟩,⟨Z2979,(R (R Z6516 u44 44) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),(R Z4162 u106 106),(R Z7567 u94 94),(R u79 Z340 79)⟩,⟨(R u18 Z1306 18),(R (R Z5060 u20 20) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2295,(R Z5766 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z6667 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z573,Z4496,Z7686,Z573⟩,⟨Z1465,(R (R Z5218 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u49 Z2514 49),Z5903,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3399,(R Z6827 u118 118),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4773 u20 20) u84 84),(R (R Z7798 u44 44) u104 104),(R u79 Z747 79)⟩,⟨Z1791,(R (R Z5298 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u49 Z2705 49),(R Z6143 u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3647,(R Z6994 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R Z7066 u118 118),(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4834,(R Z7831 u104 104),(R u15 Z768 15)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5441 u124 124),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6258 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R Z7338 u44 44),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4966 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2105,Z5647,Z2105,Z2105⟩,⟨(R u63 Z3031 63),Z6566,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4216 u20 20) u84 84),(R (R Z7625 u44 44) u118 118),(R u1 Z415 1)⟩,⟨Z1357,Z5110,Z1357,Z1357⟩,⟨Z2347,(R Z5820 u106 106),Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z6706,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4660 u106 106),(R (R Z7717 u94 94) u104 104),(R u79 Z648 79)⟩,⟨(R (R Z1526 u22 22) u62 62),(R (R Z5241 u20 20) u84 84),(R (R Z1526 u22 22) u62 62),(R (R Z1526 u22 22) u62 62)⟩,⟨Z2541,(R Z6022 u118 118),Z2541,Z2541⟩,⟨Z3495,(R Z6853 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3745,(R Z7111 u104 104),(R u18 (R u1 Z41 1) 18)⟩,⟨Z917,(R Z4867 u62 62),Z917,Z917⟩,⟨Z1911,(R Z5520 u62 62),Z1911,Z1911⟩,⟨Z2871,(R Z6330 u44 44),Z2871,Z2871⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4024 u106 106),(R Z7382 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1267,(R Z5009 u76 76),Z1267,Z1267⟩,⟨Z2144,(R Z5710 u106 106),Z2144,Z2144⟩,⟨(R Z3094 u44 44),(R Z6610 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z474,(R (R (R Z4251 u20 20) u62 62) u84 84),(R Z7650 u118 118),Z474⟩,⟨Z1393,Z5149,Z1393,Z1393⟩,⟨(R u102 Z2389 102),(R Z5836 u62 62),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R Z3316 u124 124),Z6742,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z694,(R Z4724 u124 124),(R Z7750 u104 104),Z694⟩,⟨(R u88 Z1649 88),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2597 49),(R Z6073 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3559,(R Z6881 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7131,(R u1 Z101 1)⟩,⟨Z1038,(R Z4896 u124 124),Z1038,Z1038⟩,⟨Z1989,(R Z5550 u62 62),Z1989,Z1989⟩,⟨(R u113 Z2940 113),(R Z6466 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,(R Z4110 u76 76),Z7445,Z300⟩,⟨Z1294,(R (R Z5038 u76 76) u106 106),Z1294,Z1294⟩,⟨(R Z2236 u99 99),Z5738,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u127 Z3164 127),(R Z6643 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4440,(R Z7672 u104 104),(R u15 Z517 15)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5187,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2477 u44 44),(R Z5860 u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3357,(R Z6813 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z728 15),Z4758,(R (R Z7774 u99 99) u118 118),(R u15 Z728 15)⟩,⟨(R u102 Z1750 102),(R (R Z5286 u20 20) u84 84),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2670 u20 20),Z6112,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3618,Z6972,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z174,Z3832,(R Z7158 u44 44),Z174⟩,⟨Z1142,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1142,Z1142⟩,⟨Z2047,Z5598,Z2047,Z2047⟩,⟨Z2989,(R Z6535 u99 99),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z346 79),Z4172,Z7577,(R u79 Z346 79)⟩,⟨Z1318,(R (R Z5065 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2318,(R (R Z5772 u106 106) u124 124),Z2318,Z2318⟩,⟨(R u63 Z3237 63),(R Z6676 u44 44),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4506 u124 124),(R Z7691 u94 94),(R Z587 u44 44)⟩,⟨Z1491,(R (R Z5222 u20 20) u84 84),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5947 u118 118),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3433,(R Z6831 u94 94),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4778 u20 20) u84 84),(R Z7802 u104 104),(R u79 Z751 79)⟩,⟨Z1822,(R (R (R Z5302 u20 20) u62 62) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,(R (R Z7002 u99 99) u104 104),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3683,(R (R Z7017 u44 44) u104 104),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R (R Z4783 u20 20) u62 62) u84 84),(R Z7820 u104 104),(R u79 Z757 79)⟩,⟨Z1831,(R (R Z5307 u20 20) u84 84),Z1831,Z1831⟩,⟨(R u113 Z2745 113),(R Z6163 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3858,(R Z7166 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2052 u38 38),Z5609,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6543 u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4199 u20 20) u84 84),(R Z7587 u94 94),(R Z374 u24 24)⟩,⟨(R Z1337 u94 94),(R (R Z5070 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2329,Z5780,Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R (R Z6684 u44 44) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,(R Z4546 u124 124),(R (R (R Z7700 u44 44) u94 94) u99 99),Z618⟩,⟨(R Z1496 u94 94),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z5990,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z6837 u94 94) u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,Z7081,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),Z4849,(R Z7843 u44 44),(R u79 Z793 79)⟩,⟨(R Z1892 u38 38),Z5469,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R Z6286 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3903,(R (R Z7346 u94 94) u104 104),(R u65 Z232 65)⟩,⟨Z1235,(R (R Z4977 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2122,Z5660,Z2122,Z2122⟩,⟨(R u127 Z3061 127),(R Z6579 u99 99),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4231 u20 20) u84 84),(R (R Z7638 u44 44) u94 94),(R u65 Z440 65)⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨Z2361,Z5825,Z2361,Z2361⟩,⟨(R u63 Z3270 63),Z6719,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4680,(R (R Z7726 u44 44) u94 94),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5246 u20 20) u62 62) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),Z6032,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3505,(R Z6863 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7116 u118 118),(R u65 Z62 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z4882 u62 62),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1968 102),Z5532,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2885 u24 24),(R Z6406 u94 94),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u86 Z281 86),Z4038,Z7422,(R u86 Z281 86)⟩,⟨Z1282,(R Z5016 u76 76),Z1282,Z1282⟩,⟨Z2155,(R Z5716 u62 62),Z2155,Z2155⟩,⟨(R u63 Z3136 63),(R Z6623 u118 118),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z484,Z4348,(R Z7657 u99 99),Z484⟩,⟨Z1400,Z5167,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5845 u106 106) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3321,Z6769,Z3321,Z3321⟩⟩,⟨⟨Z708,(R Z4740 u76 76),Z7755,Z708⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5266 u20 20) u84 84) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6082 u44 44),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3579,(R Z6894 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R (R Z7143 u99 99) u118 118),(R u65 Z126 65)⟩,⟨(R u86 Z1051 86),(R Z4902 u62 62),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5568 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u113 Z2953 113),Z6490,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4132,(R Z7463 u44 44),(R u15 Z315 15)⟩,⟨(R u18 Z1299 18),(R (R Z5049 u76 76) u124 124),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2273,(R Z5751 u62 62),Z2273,Z2273⟩,⟨Z3215,(R Z6651 u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R Z7679 u44 44),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5208 u20 20) u84 84),Z1447,Z1447⟩,⟨(R Z2501 u104 104),(R Z5866 u124 124),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3376,(R Z6820 u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z737 15),Z4765,(R (R Z7781 u99 99) u104 104),(R u15 Z737 15)⟩,⟨Z1770,(R (R (R Z5291 u20 20) u62 62) u84 84),Z1770,Z1770⟩,⟨(R (R Z2695 u84 84) u124 124),Z6130,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3635,Z6979,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3689,(R Z7021 u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),Z4818,(R (R Z7824 u44 44) u104 104),(R u15 Z761 15)⟩,⟨Z1858,(R (R (R Z5311 u20 20) u62 62) u84 84),Z1858,Z1858⟩,⟨(R (R Z2776 u22 22) u38 38),Z6168,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3864,Z7171,(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5615 u124 124),Z2083,Z2083⟩,⟨(R Z3016 u106 106),(R Z6552 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4204 u20 20) u84 84),(R (R Z7598 u99 99) u104 104),(R u88 Z391 88)⟩,⟨Z1341,Z5092,Z1341,Z1341⟩,⟨Z2339,(R Z5784 u124 124),Z2339,Z2339⟩,⟨(R u127 Z3252 127),Z6691,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R (R Z7707 u44 44) u94 94),(R u15 Z622 15)⟩,⟨Z1503,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z6002 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R Z6841 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,(R Z7100 u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4856,(R Z7852 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5504 u124 124),Z1897,Z1897⟩,⟨(R u127 Z2847 127),(R Z6306 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3982 u20 20) u84 84),(R Z7357 u44 44),(R u65 Z239 65)⟩,⟨(R Z1256 u17 17),(R Z4988 u76 76),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2131 u106 106),(R Z5690 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,(R Z6588 u99 99),Z3073,Z3073⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4238 u20 20) u84 84),(R Z7642 u94 94),(R u65 Z449 65)⟩,⟨Z1377,(R Z5137 u62 62),Z1377,Z1377⟩,⟨(R u102 Z2376 102),Z5829,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3274 63),(R Z6726 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z685,Z4700,(R Z7738 u99 99),Z685⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5253 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6054,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3536,(R (R Z6867 u104 104) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7120 u94 94),(R u65 Z68 65)⟩,⟨Z963,(R (R Z4888 u62 62) u106 106),Z963,Z963⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5539,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z2912,(R Z6432 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7427 u104 104),(R u102 Z286 102)⟩,⟨Z1287,(R Z5030 u76 76),Z1287,Z1287⟩,⟨(R Z2162 u44 44),Z5728,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3140 63),(R Z6631 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4396 u106 106),(R Z7662 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1407,(R Z5174 u106 106),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,(R Z6782 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R Z718 u94 94),(R Z4747 u76 76),(R (R Z7761 u44 44) u118 118),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5271 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u99 99),Z6090,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3596,Z6900,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z146,Z3816,Z7151,Z146⟩,⟨(R u86 Z1058 86),(R Z4910 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2029 u99 99),Z5573,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2961,(R (R Z6506 u94 94) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R Z7473 u104 104),(R u79 Z328 79)⟩,⟨(R u18 Z1303 18),(R (R Z5055 u62 62) u76 76),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5763,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6660,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4488 u106 106),(R Z7683 u118 118),(R u79 Z557 79)⟩,⟨Z1455,(R (R Z5212 u20 20) u84 84),Z1455,Z1455⟩,⟨(R Z2505 u104 104),Z5879,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3394,(R Z6824 u44 44),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4770 u20 20) u84 84),(R (R Z7794 u99 99) u118 118),(R u79 Z744 79)⟩,⟨Z1787,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1787,Z1787⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6136 u99 99),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3642,(R (R Z6985 u94 94) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R (R Z7029 u44 44) u118 118),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R Z4825 u62 62),(R (R Z7828 u104 104) u118 118),(R u15 Z765 15)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5427,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨Z2806,(R Z6250 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z207 1),Z3880,Z7333,(R u1 Z207 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4953 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2096,Z5640,Z2096,Z2096⟩,⟨(R u63 Z3023 63),Z6559,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,(R (R Z4210 u20 20) u84 84),(R (R Z7616 u104 104) u118 118),Z406⟩,⟨Z1350,Z5105,Z1350,Z1350⟩,⟨Z2343,(R Z5817 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3256 127),Z6698,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4654 u106 106),(R (R Z7714 u94 94) u104 104),(R u79 Z645 79)⟩,⟨(R (R Z1522 u22 22) u62 62),(R (R Z5237 u20 20) u84 84),(R (R Z1522 u22 22) u62 62),(R (R Z1522 u22 22) u62 62)⟩,⟨(R u113 Z2537 113),(R Z6012 u44 44),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,Z6847,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3737,Z7108,(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z4864,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u102 Z1905 102),Z5517,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2855,(R Z6322 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z258,Z4006,(R (R Z7365 u44 44) u99 99),Z258⟩,⟨Z1262,(R (R Z5005 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2141,(R Z5704 u62 62),Z2141,Z2141⟩,⟨Z3086,(R Z6601 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z462,(R (R (R Z4247 u20 20) u84 84) u124 124),(R Z7647 u44 44),Z462⟩,⟨Z1389,Z5144,Z1389,Z1389⟩,⟨(R u102 Z2383 102),(R Z5833 u124 124),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3298 127),(R Z6737 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z691,(R Z4716 u124 124),(R Z7743 u44 44),Z691⟩,⟨Z1629,(R (R (R Z5257 u20 20) u62 62) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z6066 u99 99),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z6875 u44 44),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3769,(R (R Z7126 u94 94) u118 118),(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R Z4893 u62 62),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1978,(R Z5544 u106 106),Z1978,Z1978⟩,⟨(R u49 Z2927 49),(R Z6450 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4092 u76 76),(R (R Z7437 u94 94) u104 104),(R u86 Z290 86)⟩,⟨Z1291,(R (R Z5034 u76 76) u124 124),Z1291,Z1291⟩,⟨Z2218,(R Z5733 u106 106),Z2218,Z2218⟩,⟨(R u127 Z3154 127),(R Z6638 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4419 u62 62),(R Z7669 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1418 u20 20),Z5183,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2454,Z5857,Z2454,Z2454⟩,⟨Z3351,Z6790,Z3351,Z3351⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4751 u20 20) u84 84),Z7767,(R Z722 u94 94)⟩,⟨(R Z1735 u38 38),(R (R (R Z5275 u20 20) u84 84) u124 124),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2664,Z6098,Z2664,Z2664⟩,⟨Z3614,Z6961,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3829,(R Z7155 u104 104),(R Z164 u20 20)⟩,⟨(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R Z4918 u76 76),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u82 82) 86) u94 94) u118 118)⟩,⟨Z2038,Z5581,Z2038,Z2038⟩,⟨Z2981,(R Z6522 u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),(R Z4164 u106 106),(R Z7571 u104 104),(R u79 Z341 79)⟩,⟨Z1307,(R (R Z5061 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2300,(R Z5767 u62 62),Z2300,Z2300⟩,⟨(R u63 Z3233 63),Z6670,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z576,Z4498,(R Z7687 u118 118),Z576⟩,⟨Z1467,(R (R Z5219 u20 20) u84 84),Z1467,Z1467⟩,⟨(R u49 Z2515 49),Z5907,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,Z6828,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4774 u20 20) u84 84),(R Z7799 u104 104),(R u79 Z748 79)⟩,⟨Z1818,(R (R Z5299 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2706 49),(R Z6144 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z6995,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7067,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R Z4836 u124 124),(R (R Z7832 u104 104) u118 118),(R u79 Z786 79)⟩,⟨(R Z1870 u104 104),(R Z5442 u62 62),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2815 63),Z6262,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,Z7339,(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4968 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2107,(R Z5648 u124 124),Z2107,Z2107⟩,⟨(R u63 Z3036 63),Z6567,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4222 u20 20) u84 84),(R Z7633 u94 94),(R u1 Z424 1)⟩,⟨Z1362,Z5111,Z1362,Z1362⟩,⟨Z2348,(R (R Z5821 u106 106) u124 124),Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z6707,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4664 u106 106),(R (R Z7718 u44 44) u94 94),(R u79 Z656 79)⟩,⟨Z1553,(R (R Z5242 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z6023 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3496,(R (R Z6854 u99 99) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,Z7112,(R u1 Z42 1)⟩,⟨Z934,(R Z4876 u106 106),Z934,Z934⟩,⟨Z1923,Z5522,Z1923,Z1923⟩,⟨Z2876,Z6334,Z2876,Z2876⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4028,(R Z7388 u44 44),(R (R Z272 u22 22) u38 38)⟩,⟨Z1268,(R (R Z5010 u76 76) u124 124),Z1268,Z1268⟩,⟨Z2145,Z5712,Z2145,Z2145⟩,⟨(R Z3095 u44 44),(R Z6612 u44 44),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z475,(R (R (R Z4252 u20 20) u62 62) u84 84),Z7651,Z475⟩,⟨Z1394,(R Z5150 u106 106),Z1394,Z1394⟩,⟨Z2390,(R (R Z5837 u62 62) u124 124),Z2390,Z2390⟩,⟨Z3317,(R Z6743 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z695,(R Z4733 u76 76),(R Z7751 u104 104),Z695⟩,⟨(R u88 Z1650 88),(R (R Z5262 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2598 49),(R Z6074 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z6882,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7132 u44 44),(R u1 Z104 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z4898,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z1990,(R Z5559 u106 106),Z1990,Z1990⟩,⟨(R u113 Z2943 113),Z6470,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4112 u76 76),(R Z7446 u104 104),(R u15 Z302 15)⟩,⟨Z1295,(R (R Z5039 u76 76) u106 106),Z1295,Z1295⟩,⟨(R Z2237 u99 99),Z5743,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u127 Z3165 127),(R (R Z6645 u104 104) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4444 u106 106),(R Z7673 u44 44),(R u15 Z518 15)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5188 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2478,(R Z5861 u62 62),Z2478,Z2478⟩,⟨Z3359,Z6815,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z730 15),Z4760,(R (R (R Z7777 u44 44) u99 99) u104 104),(R u15 Z730 15)⟩,⟨(R u102 Z1751 102),(R (R Z5287 u20 20) u84 84),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2671 u20 20),Z6118,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3619,(R Z6973 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z180,Z3842,Z7159,Z180⟩,⟨(R Z1150 u24 24),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2048,Z5600,Z2048,Z2048⟩,⟨(R Z2990 u62 62),Z6538,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨Z349,Z4174,(R Z7578 u94 94),Z349⟩,⟨Z1324,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1324,Z1324⟩,⟨Z2319,(R (R Z5773 u62 62) u106 106),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R Z6679 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4526 u106 106),(R (R Z7692 u44 44) u94 94),(R Z588 u44 44)⟩,⟨Z1492,(R (R Z5223 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z5954,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3434,(R (R Z6832 u94 94) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4779 u20 20) u84 84),(R Z7808 u44 44),(R u79 Z752 79)⟩,⟨Z1824,(R (R Z5303 u20 20) u84 84),Z1824,Z1824⟩,⟨(R u113 Z2738 113),(R Z6150 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,(R (R Z7004 u44 44) u99 99),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R Z7018 u104 104),(R u1 Z7 1)⟩,⟨Z758,Z4813,(R (R Z7821 u104 104) u118 118),Z758⟩,⟨Z1834,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1834,Z1834⟩,⟨(R Z2750 u118 118),(R Z6164 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3860,Z7167,(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2053 u38 38),Z5612,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3013 u124 124),Z6546,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4200 u20 20) u84 84),(R Z7590 u104 104),(R Z377 u24 24)⟩,⟨(R Z1338 u82 82),(R (R (R Z5071 u20 20) u84 84) u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2330,(R Z5781 u124 124),Z2330,Z2330⟩,⟨(R u127 Z3249 127),(R Z6686 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4574,(R (R Z7702 u94 94) u99 99),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R (R Z5230 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),Z5991,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z6838 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7095,(R u65 Z29 65)⟩,⟨(R u79 Z794 79),Z4851,(R (R Z7844 u44 44) u118 118),(R u79 Z794 79)⟩,⟨(R Z1893 u38 38),(R Z5471 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),Z6290,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z3907 u20 20) u84 84),(R (R Z7348 u44 44) u94 94),(R u65 Z233 65)⟩,⟨Z1236,(R (R Z4978 u62 62) u76 76),Z1236,Z1236⟩,⟨Z2125,(R Z5662 u62 62),Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R (R Z6583 u44 44) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4232 u20 20) u84 84),(R Z7639 u94 94),(R u65 Z441 65)⟩,⟨Z1371,Z5128,Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u62 62),(R Z5826 u124 124),(R (R Z2369 u38 38) u62 62),(R (R Z2369 u38 38) u62 62)⟩,⟨(R u63 Z3271 63),(R Z6720 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z669,Z4684,(R (R Z7730 u94 94) u118 118),Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5247 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2547 49),Z6038,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R (R Z6864 u44 44) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7117,(R u65 Z63 65)⟩,⟨(R Z943 u17 17),(R Z4884 u106 106),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5534,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u88 Z2892 88),Z6410,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u102 Z282 102),Z4040,(R Z7423 u94 94),(R u102 Z282 102)⟩,⟨Z1283,(R Z5017 u76 76),Z1283,Z1283⟩,⟨Z2156,(R Z5725 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3137 63),Z6626,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z491,Z4352,(R (R Z7658 u99 99) u118 118),Z491⟩,⟨Z1401,Z5168,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5846 u62 62) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3322,(R Z6772 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z710,(R Z4741 u76 76),Z7758,Z710⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5267 u20 20) u62 62) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R Z6083 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3585,Z6895,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7144 u99 99),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),(R (R Z4903 u62 62) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2025 u99 99) u104 104),(R Z5569 u106 106),(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6494 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z317 15),Z4140,(R (R Z7469 u44 44) u104 104),(R u15 Z317 15)⟩,⟨Z1300,(R Z5051 u76 76),Z1300,Z1300⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5752 u62 62) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3224 u118 118),(R Z6654 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4460,(R (R Z7680 u44 44) u118 118),(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5209 u20 20) u84 84),Z1452,Z1452⟩,⟨(R Z2502 u104 104),(R Z5869 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3378,Z6821,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R Z4766 u124 124),(R (R Z7787 u44 44) u99 99),(R u15 Z741 15)⟩,⟨Z1782,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1782,Z1782⟩,⟨(R Z2696 u84 84),Z6131,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3637,(R Z6980 u118 118),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7026,(R u1 Z14 1)⟩,⟨(R u15 Z762 15),(R Z4819 u106 106),(R (R (R Z7825 u44 44) u104 104) u118 118),(R u15 Z762 15)⟩,⟨Z1859,(R (R (R (R Z5312 u20 20) u62 62) u84 84) u124 124),Z1859,Z1859⟩,⟨(R (R (R Z2777 u22 22) u38 38) u62 62),Z6234,(R (R (R Z2777 u22 22) u38 38) u62 62),(R (R (R Z2777 u22 22) u38 38) u62 62)⟩⟩,⟨⟨(R u1 Z200 1),Z3866,(R Z7172 u118 118),(R u1 Z200 1)⟩,⟨Z1167,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1167,Z1167⟩,⟨Z2084,Z5628,Z2084,Z2084⟩,⟨(R (R Z3017 u106 106) u124 124),Z6554,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4206 u20 20) u84 84),(R Z7605 u104 104),(R u88 Z393 88)⟩,⟨Z1343,Z5098,Z1343,Z1343⟩,⟨Z2340,(R Z5785 u62 62),Z2340,Z2340⟩,⟨(R u127 Z3253 127),(R Z6694 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4636,(R Z7709 u94 94),(R u15 Z630 15)⟩,⟨Z1506,(R (R (R Z5234 u20 20) u62 62) u84 84),Z1506,Z1506⟩,⟨(R u113 Z2534 113),(R Z6003 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6842,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7102 u44 44),Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4857 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z5509,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2849 127),Z6310,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z244,Z3992,Z7359,Z244⟩,⟨(R Z1257 u17 17),(R (R Z4989 u76 76) u124 124),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2133 u106 106),(R (R Z5692 u62 62) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3075,(R Z6591 u99 99),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4242 u20 20) u84 84),(R Z7643 u99 99),(R u65 Z450 65)⟩,⟨Z1381,Z5138,Z1381,Z1381⟩,⟨Z2377,(R Z5830 u124 124),Z2377,Z2377⟩,⟨(R u127 Z3292 127),Z6728,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z688,(R Z4703 u124 124),(R (R Z7739 u99 99) u118 118),Z688⟩,⟨Z1606,(R (R Z5254 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6058 u94 94),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3539,(R Z6868 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,(R (R Z7121 u94 94) u104 104),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z4889,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5540 u124 124),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u49 Z2917 49),Z6436,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4064 u76 76),(R Z7429 u44 44),(R u86 Z287 86)⟩,⟨Z1288,(R Z5031 u76 76),Z1288,Z1288⟩,⟨Z2189,Z5729,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R (R Z6634 u44 44) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4406,Z7663,(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R Z5175 u106 106),Z1410,Z1410⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5854,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z6783,Z3326,Z3326⟩⟩,⟨⟨Z719,(R Z4748 u76 76),(R Z7762 u44 44),Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5272 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z6091,Z2647,Z2647⟩,⟨Z3601,Z6920,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z152,Z3817,(R Z7152 u104 104),Z152⟩,⟨(R u86 Z1059 86),(R Z4911 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2035,(R Z5576 u62 62),Z2035,Z2035⟩,⟨Z2965,(R (R Z6507 u94 94) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z4158,(R Z7479 u44 44),(R u79 Z331 79)⟩,⟨Z1304,(R (R Z5058 u20 20) u84 84),Z1304,Z1304⟩,⟨(R (R Z2293 u76 76) u124 124),Z5764,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6663,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4492,Z7684,(R Z562 u76 76)⟩,⟨Z1456,(R (R Z5214 u20 20) u84 84),Z1456,Z1456⟩,⟨(R u49 Z2510 49),Z5883,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3395,Z6825,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4771 u20 20) u84 84),(R Z7795 u99 99),(R u79 Z745 79)⟩,⟨Z1788,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z1788,Z1788⟩,⟨Z2700,Z6140,Z2700,Z2700⟩,⟨Z3644,(R (R Z6987 u44 44) u94 94),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R Z7034 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),Z4827,(R Z7829 u104 104),(R u15 Z766 15)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5430 u62 62),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u63 Z2808 63),Z6254,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3881,(R Z7334 u99 99),(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4962 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2102,Z5643,Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6562 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4211 u20 20) u84 84),(R Z7617 u104 104),(R u1 Z408 1)⟩,⟨Z1355,Z5107,Z1355,Z1355⟩,⟨Z2344,(R Z5818 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6700,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4656 u106 106),(R (R Z7715 u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R (R Z1524 u22 22) u62 62),(R (R Z5239 u20 20) u84 84),(R (R Z1524 u22 22) u62 62),(R (R Z1524 u22 22) u62 62)⟩,⟨(R u113 Z2538 113),Z6016,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R (R Z6849 u99 99) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7109 u99 99),(R u1 Z39 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4865,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R u102 Z1906 102),Z5518,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2859,(R Z6323 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R Z268 u22 22),Z4018,(R (R Z7378 u44 44) u104 104),(R Z268 u22 22)⟩,⟨Z1264,(R Z5007 u76 76),Z1264,Z1264⟩,⟨Z2142,(R (R Z5707 u62 62) u124 124),Z2142,Z2142⟩,⟨Z3089,(R Z6602 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z471,(R (R (R Z4248 u20 20) u84 84) u124 124),Z7648,Z471⟩,⟨Z1390,Z5145,Z1390,Z1390⟩,⟨Z2384,(R Z5834 u62 62),Z2384,Z2384⟩,⟨(R u127 Z3299 127),Z6738,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z692,(R Z4718 u62 62),(R Z7748 u104 104),Z692⟩,⟨(R Z1630 u24 24),(R (R Z5258 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6067 u99 99),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3553,(R (R Z6876 u44 44) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7127 u94 94),(R u1 Z91 1)⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨Z1981,Z5547,Z1981,Z1981⟩,⟨(R u49 Z2930 49),Z6454,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4104 u76 76),(R Z7441 u94 94),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1292,(R (R Z5035 u62 62) u76 76),Z1292,Z1292⟩,⟨Z2219,(R Z5735 u106 106),Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R Z6639 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z512,Z4424,(R Z7670 u104 104),Z512⟩,⟨Z1421,(R Z5185 u124 124),Z1421,Z1421⟩,⟨(R Z2475 u44 44),(R Z5858 u124 124),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3352,Z6806,Z3352,Z3352⟩⟩,⟨⟨(R Z723 u94 94),Z4754,(R Z7768 u118 118),(R Z723 u94 94)⟩,⟨Z1736,(R (R (R Z5276 u20 20) u62 62) u84 84),Z1736,Z1736⟩,⟨Z2668,Z6106,Z2668,Z2668⟩,⟨Z3616,(R Z6964 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3830,(R (R Z7156 u104 104) u118 118),(R Z165 u20 20)⟩,⟨Z1129,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1129,Z1129⟩,⟨Z2039,(R Z5583 u62 62),Z2039,Z2039⟩,⟨(R Z2987 u62 62),(R (R Z6526 u94 94) u118 118),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4168,(R Z7573 u44 44),(R u79 Z343 79)⟩,⟨(R u18 Z1308 18),(R (R Z5062 u20 20) u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2316,(R Z5769 u106 106),Z2316,Z2316⟩,⟨(R u63 Z3234 63),(R Z6674 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,Z4500,(R (R Z7688 u94 94) u99 99),Z579⟩,⟨Z1470,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z5915,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R Z6829 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4776 u20 20) u84 84),(R Z7800 u104 104),(R u79 Z749 79)⟩,⟨Z1819,(R (R Z5300 u20 20) u84 84),Z1819,Z1819⟩,⟨(R u49 Z2707 49),Z6146,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z6996 u44 44),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,Z7069,(R u65 Z25 65)⟩,⟨(R u79 Z787 79),(R Z4837 u62 62),(R Z7833 u44 44),(R u79 Z787 79)⟩,⟨Z1871,(R Z5447 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6266 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R Z7341 u118 118),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4969 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2108,(R Z5650 u124 124),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6570 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4224 u20 20) u84 84),(R (R Z7634 u94 94) u99 99),(R u1 Z426 1)⟩,⟨Z1364,Z5112,Z1364,Z1364⟩,⟨Z2349,(R (R Z5822 u62 62) u106 106),Z2349,Z2349⟩,⟨(R u127 Z3263 127),(R Z6710 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4672 u62 62) u106 106),(R (R Z7723 u44 44) u94 94),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5243 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6027,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,(R Z6855 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3747,(R Z7113 u44 44),(R u18 (R u1 Z43 1) 18)⟩,⟨Z935,Z4878,Z935,Z935⟩,⟨(R u102 Z1955 102),(R Z5525 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2882 u24 24),Z6336,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4032,(R Z7389 u44 44),(R (R Z273 u22 22) u38 38)⟩,⟨Z1273,(R (R Z5011 u62 62) u76 76),Z1273,Z1273⟩,⟨Z2146,Z5713,Z2146,Z2146⟩,⟨(R Z3096 u44 44),Z6616,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z478,Z4320,(R (R Z7653 u99 99) u104 104),Z478⟩,⟨Z1395,Z5152,Z1395,Z1395⟩,⟨(R u102 Z2394 102),(R Z5838 u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3318,Z6744,Z3318,Z3318⟩⟩,⟨⟨Z702,(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7752 u104 104) u118 118),Z702⟩,⟨(R Z1655 u94 94),(R (R Z5263 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2607 49),(R Z6075 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3572,Z6889,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,Z7133,(R u65 Z115 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z4899 u124 124),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2001,Z5562,Z2001,Z2001⟩,⟨(R u113 Z2946 113),(R Z6474 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4122 u20 20) u84 84),(R Z7448 u44 44),(R u15 Z308 15)⟩,⟨(R u18 Z1296 18),(R Z5042 u76 76),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2238,Z5747,Z2238,Z2238⟩,⟨(R u127 Z3166 127),(R (R Z6646 u104 104) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4452,Z7674,(R u15 Z519 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5189 u62 62),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R Z2479 u44 44),Z5863,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3372,Z6817,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),(R Z4761 u106 106),(R (R Z7778 u99 99) u104 104),(R u15 Z731 15)⟩,⟨Z1754,(R (R Z5288 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2679,Z6120,Z2679,Z2679⟩,⟨Z3620,(R Z6975 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3847,Z7162,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2049,Z5603,Z2049,Z2049⟩,⟨(R Z2991 u62 62),Z6539,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z353,Z4176,(R (R Z7581 u94 94) u104 104),Z353⟩,⟨Z1330,(R (R Z5067 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2326,Z5775,Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z6680 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z589 u44 44),Z4530,(R Z7694 u94 94),(R Z589 u44 44)⟩,⟨Z1493,(R (R Z5224 u20 20) u84 84),Z1493,Z1493⟩,⟨(R u113 Z2526 113),Z5958,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R (R Z6834 u44 44) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4780 u20 20) u84 84),(R Z7809 u44 44),(R u79 Z753 79)⟩,⟨Z1825,(R (R Z5304 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7009 u104 104),Z3665,Z3665⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34019 ok34019)
