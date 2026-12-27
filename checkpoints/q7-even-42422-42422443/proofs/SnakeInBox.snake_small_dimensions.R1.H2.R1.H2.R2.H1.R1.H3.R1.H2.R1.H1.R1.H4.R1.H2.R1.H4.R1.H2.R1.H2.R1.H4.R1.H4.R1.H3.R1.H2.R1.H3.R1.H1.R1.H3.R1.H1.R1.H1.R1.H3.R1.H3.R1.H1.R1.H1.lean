import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s26552 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 131953878499386) (lf 1368227) (lf 1368227)) (node (lf 1071978770998051014) (lf 107761266884616) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754148) (lf 118759201833010) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 109960357789828) (lf 702640708586242064) (lf 109960357789828) (lf 109960357789828)) (node (lf 63225878470707) (lf 1008919572671791182) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159866687688) (lf 129751768203276) (lf 123159866687688) (lf 123159866687688)) (node (lf 974943) (lf 990907372917112892) (lf 974943) (lf 974943))) (node (node (lf 9731940489) (lf 10469212184) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 860285395295158292) (lf 3825655861) (lf 3825655861)) (node (lf 1153045214564909216) (lf 990883183660941348) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473695) (lf 15839461484) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 981870486714220572) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 990907379560972370) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484331) (lf 7231889380094826070054) (lf 16980484331) (lf 16980484331)) (lf 3391829))) (node (node (node (lf 1597579) (lf 123156241842200) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 13825114190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396716465226540187664) (lf 14496628744) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1693423836756623476) (lf 7748515317645549535288) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 13624369291) (lf 8264843985735028801552) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1008923970718318676) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029609626) (lf 6789203541226405904404) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 990899676335702084) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161436819) (lf 14630469656) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 860288695306485802) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 882806686598234148) (lf 1925315) (lf 1925315)) (lf 3440943)) (node (node (lf 121506572230797) (lf 102266258800686) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120437257) (lf 5460866824533992112136) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449731119) (lf 882796790993616934) (lf 7449731119) (lf 7449731119)) (lf 3318163))) (node (node (node (lf 10000375941) (lf 13423370312) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 14362280022) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045651) (lf 909804095509135372) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 1098979471933440056) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246853) (lf 9664364560) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864357) (lf 9298167939321234718810) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218715) (lf 9932603412) (lf 139103322218715) (lf 139103322218715)) (node (lf 3211529) (lf 13288210502) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 1008923970718318616) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658900734477227950108) (lf 882810542673657912) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6912794663) (lf 491556) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 778267) (lf 123157382692916) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 8707529810309797806088) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13577380161132323242064) (lf 14496874534) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 983107) (lf 13356032135) (lf 13356032135)) (node (lf 11745452199) (lf 9298086864632337252424) (lf 11745452199) (lf 11745452199)) (node (lf 12618104422856248672278) (lf 945832893065166860) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224719085) (lf 909834881834975292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745222795) (lf 927820696129224720) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 860288693024784392) (lf 1499191) (lf 1499191)) (node (lf 1827035) (lf 115458653700116) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 134154915053648) (lf 3293461) (lf 3293461))) (node (node (lf 10330320810210796666888) (lf 113260167282716) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1613893) (lf 13154902084) (lf 1613893) (lf 1613893)) (node (lf 15906726091) (lf 655396) (lf 15906726091) (lf 15906726091)) (lf 3342667)) (node (node (lf 1318945) (lf 8855446060660679245876) (lf 1318945) (lf 1318945)) (node (lf 15906414733) (lf 801715505831755784) (lf 15906414733) (lf 15906414733)) (node (lf 16846315731) (lf 882798990822244394) (lf 16846315731) (lf 16846315731)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123156241842243) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 981886979388637242) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 8117477194329896861704) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135041812513980596) (lf 129754318340146) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1006739467) (lf 79170474541072) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 8265105228598277226574) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357961242) (lf 882786895388770324) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 134154915053628) (lf 2105583) (lf 2105583))) (node (node (lf 1204243) (lf 1134992876326060056) (lf 1204243) (lf 1204243)) (node (lf 8120639543) (lf 945837291984273428) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 93462515236900) (lf 876647) (lf 876647)) (lf 3195173)) (node (node (lf 1286173) (lf 8043744272225569259548) (lf 1286173) (lf 1286173)) (node (lf 127007083520135) (lf 1098993770618060882) (lf 127007083520135) (lf 127007083520135)) (node (lf 16980517101) (lf 93469628776486) (lf 16980517101) (lf 16980517101)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 981874339434151964) (lf 1409359877) (lf 1409359877)) (node (lf 3825524745) (lf 131955220676686) (lf 3825524745) (lf 3825524745)) (node (lf 102158438020456222141603906) (lf 9003001974662858768392) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1693423836756607032) (lf 8707746009480191049784) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 9887580933094851559428) (lf 98965710602256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579221) (lf 1135026961187029076) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057755) (lf 97866467393556) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 8117513256112264724548) (lf 8657969249) (lf 8657969249))) (node (node (lf 29139004497941) (lf 16912449560) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 118760074985514) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 945857082320945188) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 121506572181645) (lf 11677925422) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 7231754255613330292744) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194287) (lf 11140562982) (lf 16175194287) (lf 16175194287)) (lf 3473761))) (node (node (node (lf 1105927) (lf 1597524) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 14630715482) (lf 15771984011) (lf 15771984011)) (node (lf 64327135158293) (lf 6272640659568023879692) (lf 64327135158293) (lf 64327135158293)) (node (lf 9298289549712696230074) (lf 9002956965054864048184) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1171471) (lf 131951059927056) (lf 1171471) (lf 1171471)) (node (lf 64325524299797) (lf 1080987063925211232) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053766813) (lf 972885281584218132) (lf 139103053766813) (lf 139103053766813)) (node (lf 3244301) (lf 134153707094086) (lf 3244301) (lf 3244301))) (node (node (lf 1677910023) (lf 1080987063388209176) (lf 1677910023) (lf 1677910023)) (node (lf 516143) (lf 118760075100216) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 118760409694244) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 1319067) (lf 7600959377255090946100) (lf 1319067) (lf 1319067)) (node (lf 13893197963) (lf 882780298319003656) (lf 13893197963) (lf 13893197963)) (node (lf 17248952557) (lf 134151559610406) (lf 17248952557) (lf 17248952557)) (lf 3457393))) (node (node (node (lf 1140924423) (lf 927851485340483656) (lf 1140924423) (lf 1140924423)) (node (lf 16040452263) (lf 1135017065582329928) (lf 16040452263) (lf 16040452263)) (node (lf 119311441748119) (lf 972885281047347212) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153060609606975724) (lf 990899676335603772) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13892968591) (lf 1080943082922999824) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 945830694914506760) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695248) (lf 1098997066267262996) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3424537) (lf 15838576720) (lf 3424537) (lf 3424537))) (node (node (lf 10330428900450345582600) (lf 123155772080156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97926681115941660810297348) (lf 1098986074036666436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 14093533220) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 2214797329) (lf 113261912113206) (lf 2214797329) (lf 2214797329)) (node (lf 129757137682572) (lf 7748461248061741924360) (lf 129757137682572) (lf 129757137682572)) (node (lf 2007157) (lf 118758664962090) (lf 2007157) (lf 2007157)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 8855446063959214129210) (lf 56628540203047) (lf 56628540203047)) (node (lf 62128917192783) (lf 990866690986868744) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 909828284765143096) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033287691) (lf 1080943082922508304) (lf 5033287691) (lf 5033287691)) (node (lf 102816485367955) (lf 981897976518230094) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003542139083) (lf 990873288056274964) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056383) (lf 16375513148) (lf 2056383) (lf 2056383))) (node (node (lf 10134659219) (lf 98961684070424) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119897) (lf 1098983322371915796) (lf 66524279119897) (lf 66524279119897)) (node (lf 1925349) (lf 828760191729549348) (lf 1925349) (lf 1925349)) (lf 3326245)) (node (node (lf 51131384569877) (lf 981870488727535644) (lf 51131384569877) (lf 51131384569877)) (node (lf 7896134315035445444742) (lf 129756869156972) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941733) (lf 7453286337776762372134) (lf 1941733) (lf 1941733)) (lf 3440987))) (node (node (node (lf 2483134469) (lf 12080930868) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 14630469716) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 6789068428839538032652) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332411) (lf 8707755016679445807160) (lf 8255332411) (lf 8255332411))) (node (node (lf 1206980094371930116) (lf 8264952072126085890064) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64325524299827) (lf 8265123247394833252438) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 828743700665794580) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304157569248) (lf 14497120324) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 46732801187861) (lf 113255335444504) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 1062954526829281322) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852564549) (lf 1062950674377408548) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 990879889489084556) (lf 6863008549512073887796) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 972888033719779464) (lf 666607514057605128) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911023) (lf 107763280150566) (lf 16040911023) (lf 16040911023)) (lf 3228003))) (node (node (node (lf 9597689991) (lf 14631067738) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 138553498501216) (lf 15906201741) (lf 15906201741)) (node (lf 64327135043605) (lf 91268860657676) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329235005) (lf 1098997068683182136) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5301739535) (lf 900799095949033488) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 105013293342740) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980353181) (lf 111060607123476) (lf 16980353181) (lf 16980353181)) (node (lf 3375377) (lf 990910678834053194) (lf 3375377) (lf 3375377))) (node (node (lf 12282159251) (lf 7600842270470639566876) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 1098983324787834936) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 118760543928356) (lf 1925227) (lf 1925227)) (lf 3211591)) (node (node (lf 1269911) (lf 9298059832039456702516) (lf 1269911) (lf 1269911)) (node (lf 14832722117) (lf 9127100424) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 828755795293700138) (lf 7852679219) (lf 7852679219)) (lf 3178869))) (node (node (node (lf 4899086345) (lf 123156241842260) (lf 4899086345) (lf 4899086345)) (node (lf 1433745) (lf 8855446071655795523656) (lf 1433745) (lf 1433745)) (node (lf 8191327264458147414166) (lf 118756651696140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153060609204256988) (lf 118760812396604) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 44531361882121) (lf 8265123208911926280208) (lf 44531361882121) (lf 44531361882121)) (node (lf 100617327796375) (lf 860268902083624972) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450596896) (lf 765703198936973348) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3375389) (lf 1098997070428012626) (lf 3375389) (lf 3375389))) (node (node (lf 6107144219) (lf 7600959364060951412764) (lf 6107144219) (lf 6107144219)) (node (lf 15369543813) (lf 13557555274) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930667) (lf 129756868476964) (lf 68727060930667) (lf 68727060930667)) (lf 3211601)) (node (node (lf 15100813469) (lf 8043681236124437119030) (lf 15100813469) (lf 15100813469)) (node (lf 44535523139655) (lf 74772159889416) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306045013) (lf 972878686527619122) (lf 66528306045013) (lf 66528306045013)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 286744) (lf 1335431) (lf 1335431)) (node (lf 127005875298439) (lf 123158724870216) (lf 127005875298439) (lf 127005875298439)) (node (lf 53331750363153) (lf 8117513223126915891208) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 12348522552) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624254603) (lf 7379400270195359711248) (lf 13624254603) (lf 13624254603)) (node (lf 6863008549520194945170) (lf 9298167932724164952142) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 120410684874907) (lf 7748380189865518874644) (lf 120410684874907) (lf 120410684874907)) (node (lf 1958079) (lf 972888583340376132) (lf 1958079) (lf 1958079))) (node (node (lf 12013723795) (lf 13422362648) (lf 12013723795) (lf 12013723795)) (node (lf 12416630964) (lf 14497079332) (lf 12416630964) (lf 12416630964)) (node (lf 1990887) (lf 118759201587236) (lf 1990887) (lf 1990887)) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 9298239962830412316700) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1646665) (lf 15839256684) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 972878685722312742) (lf 7584211047) (lf 7584211047)) (lf 3178845))) (node (node (node (lf 4630814725) (lf 12483584058) (lf 4630814725) (lf 4630814725)) (node (lf 10994736881380318601250) (lf 16912449620) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 981902380672499858) (lf 747674506507878412) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 945857082321141816) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940485) (lf 102264245534736) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286629) (lf 1008923972329013334) (lf 33538930286629) (lf 33538930286629)) (node (lf 68725718556701) (lf 9002839851673342902292) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227907) (lf 9003002007648207601732) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 119852807913496) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064504349) (lf 118760075051058) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 111055640952868) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 270351) (lf 837768492375031860) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 666607517010395144) (lf 1663051) (lf 1663051)) (node (lf 70926084186193) (lf 111061815083046) (lf 70926084186193) (lf 70926084186193)) (lf 3539303))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810471) (lf 8043708267617806041160) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762974726246480931749908) (lf 972878683977482252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 114852675792889672121417788) (lf 129754720993336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5301985295) (lf 9298059812248247402512) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 115461539487826) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778331) (lf 9932767252) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 14093533264) (lf 3490065) (lf 3490065))) (node (node (lf 14429905047) (lf 8043591149838238384156) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 516156) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 13556596772) (lf 7315742763) (lf 7315742763)) (lf 3162443)) (node (node (lf 1237135) (lf 1080962874132299828) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 8117333079141820743688) (lf 14832722061) (lf 14832722061)) (node (lf 16443662547) (lf 882798990016872490) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 110510650499205) (lf 119854821228611) (lf 110510650499205) (lf 110510650499205)) (node (lf 1466419) (lf 9298239987019668127816) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 990910674673303564) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056863) (lf 120952453726268) (lf 1056863) (lf 1056863))) (node (node (lf 10035389081661512728584) (lf 1008885489422041104) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 12818939916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564942040) (lf 882796790993436708) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522845) (lf 134154512400466) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 9298059818845317169180) (lf 12550643867) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 655423) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600868458) (lf 15838576676) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3277139)) (node (node (lf 303139) (lf 109963645616186) (lf 303139) (lf 303139)) (node (lf 131405532717255) (lf 1098953083654209544) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 118759201669170) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 12483231802) (lf 1400995) (lf 1400995)) (node (lf 999912930287337614) (lf 9002893888271801679880) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 11946033202) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 109960827576454) (lf 810727101253746704) (lf 109960827576454) (lf 109960827576454)) (node (lf 92484965266054652776169490) (lf 1080977167783460942) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 15034163400) (lf 801722100888141844) (lf 15034163400) (lf 15034163400)) (node (lf 115457138689183988937637950) (lf 14093533244) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715085) (lf 900805692213133336) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 860288693830090772) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 11140382756) (lf 843877) (lf 843877)) (node (lf 3490079) (lf 16376332404) (lf 3490079) (lf 3490079))) (node (node (lf 14698111115) (lf 1008892084881096732) (lf 14698111115) (lf 14698111115)) (node (lf 113812943986823) (lf 14093639762) (lf 113812943986823) (lf 113812943986823)) (node (lf 1941739) (lf 7453250308979743342630) (lf 1941739) (lf 1941739)) (lf 3424597))) (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 117661569302606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396716473473078722576) (lf 1098997065461956616) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13872528070710259515448) (lf 972885284000137272) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624500363) (lf 8855139796094808195088) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 1135024762163740756) (lf 1482805) (lf 1482805)) (node (lf 9224371956382669815962) (lf 801722101559345172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067553) (lf 13153992772) (lf 8658067553) (lf 8658067553))) (node (node (lf 7748434236364146507923) (lf 15033171992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 32439015923739) (lf 882810541734133802) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990851) (lf 891813885987192868) (lf 1990851) (lf 1990851)) (lf 3457327)) (node (node (lf 88521223348365) (lf 9297996778346138517550) (lf 88521223348365) (lf 88521223348365)) (node (lf 1477220814650114056) (lf 630578717038575624) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194347) (lf 909818389160493094) (lf 16175194347) (lf 16175194347)) (lf 3375457))) (node (node (node (lf 13221601413) (lf 13825761358) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 138552827412566) (lf 15772016811) (lf 15772016811)) (node (lf 51132995624981) (lf 76971182948364) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 972892980581646392) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537246853) (lf 117657408552976) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 1080983765390327898) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709890977949) (lf 1098959680723976212) (lf 123709890977949) (lf 123709890977949)) (node (lf 3326217) (lf 115462009143366) (lf 3326217) (lf 3326217))) (node (node (lf 810733704834072708) (lf 1008926169741606936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 909832140437930040) (lf 1564735) (lf 1564735)) (node (lf 13208400242012120989734) (lf 134148203708452) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178821)) (node (node (lf 188431) (lf 131953475846196) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 9002677715489687502856) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723024) (lf 120957419880486) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3375473))) (node (node (node (lf 7305658333200028598407) (lf 1597560) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 981894675970031688) (lf 11745452175) (lf 11745452175)) (node (lf 12618104422856248573974) (lf 118756651532300) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 141304224719069) (lf 107757508788284) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 13892706443) (lf 9298086833846011674640) (lf 13892706443) (lf 13892706443)) (node (lf 31339772796967) (lf 882780300131205128) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827031) (lf 9002956945263654748180) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 14764703824) (lf 3326229) (lf 3326229))) (node (node (lf 10330428900450345598996) (lf 10469670940) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940565910847266882) (lf 13154115652) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15906726059) (lf 134148203872292) (lf 15906726059) (lf 15906726059)) (lf 3359055)) (node (node (lf 2214830105) (lf 9298167918430513791028) (lf 2214830105) (lf 2214830105)) (node (lf 129757137682628) (lf 7748434226463977652232) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315699) (lf 972885283060613162) (lf 16846315699) (lf 16846315699)) (lf 3473785)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (node (lf 3691372583) (lf 1008908577555513402) (lf 3691372583) (lf 3691372583)) (node (lf 53331750412361) (lf 111059801817096) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554908639412) (lf 134152364916786) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812045835) (lf 963849490866044944) (lf 1812045835) (lf 1812045835)) (node (lf 102816619602099) (lf 963883578008715342) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825608357357895706) (lf 81369229459476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 14764703804) (lf 2105535) (lf 2105535))) (node (node (lf 3422724115) (lf 11677319192) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136281) (lf 118760074805268) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 93463857414180) (lf 942187) (lf 942187)) (lf 3227941)) (node (node (lf 33537319477261) (lf 8265105201110486532124) (lf 33537319477261) (lf 33537319477261)) (node (lf 127008023109831) (lf 120960776134748) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974509) (lf 8707628905994274553894) (lf 1974509) (lf 1974509)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 1008895937198424092) (lf 2483101701) (lf 2483101701)) (node (lf 3825508361) (lf 13825409102) (lf 3825508361) (lf 3825508361)) (node (lf 102158438002440724053245970) (lf 129751499767816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2056315) (lf 9002893914660080746552) (lf 2056315) (lf 2056315))) (node (node (lf 1206973497100812292) (lf 7379508356586416799760) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325255864371) (lf 1080987063388209236) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555816989) (lf 9002812830075578630164) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050865) (lf 115461874925636) (lf 17249050865) (lf 17249050865))) (node (node (lf 46731190542357) (lf 109956800512024) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 990896932791222314) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 118759604289572) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 720662262378037388) (lf 9298122879135705120814) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 119310502125705) (lf 630578719991365640) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943823) (lf 1062940778772791334) (lf 16040943823) (lf 16040943823)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695749628042) (lf 138553095848026) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045637) (lf 747674507984289804) (lf 64327672045637) (lf 64327672045637)) (node (lf 2072701) (lf 990910677626093624) (lf 2072701) (lf 2072701))) (node (node (lf 1140973579) (lf 9664659472) (lf 1140973579) (lf 1140973579)) (node (lf 64324987297813) (lf 9298240000213807661152) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980386013) (lf 8117450179329202356244) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 118760812445770) (lf 3260685) (lf 3260685))) (node (node (lf 3691192343) (lf 1135030259721961496) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 122610043519032) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 990899676335603748) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 1319063) (lf 900818887158333492) (lf 1319063) (lf 1319063)) (node (lf 15772377291) (lf 909801896485879816) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541484) (lf 801734197529428010) (lf 140753663541484) (lf 140753663541484)) (lf 3482023))) (node (node (node (lf 1677795333) (lf 1008916278633300040) (lf 1677795333) (lf 1677795333)) (node (lf 96218744414351) (lf 8265123239698251857992) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415303) (lf 8117450174931155845132) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153060609606975708) (lf 13153894460) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 7600842263877932630150) (lf 79172890951696) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 12818907144) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600452128) (lf 120956211920916) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473689) (lf 16375513168) (lf 3473689) (lf 3473689))) (node (node (lf 1269787) (lf 131951865233436) (lf 1269787) (lf 1269787)) (node (lf 11953940565910645915652) (lf 13289119814) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 1098993765584617508) (lf 15772246187) (lf 15772246187)) (lf 3490127)) (node (node (lf 6509830169) (lf 12214501430) (lf 6509830169) (lf 6509830169)) (node (lf 1062970471896088716) (lf 101164197019656) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 66528306159701) (lf 11409162282) (lf 66528306159701) (lf 66528306159701)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 900809545336029200) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 113263120072776) (lf 100617059360903) (lf 100617059360903)) (node (lf 53331750412305) (lf 9127460872) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 101160438956088) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 79172890460176) (lf 5033517067) (lf 5033517067)) (node (lf 133603213615283) (lf 9298140911126400680014) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733373595) (lf 9932406804) (lf 121510733373595) (lf 121510733373595)) (node (lf 2023663) (lf 972886384317087812) (lf 2023663) (lf 2023663))) (node (node (lf 10403094675) (lf 1135006070465789976) (lf 10403094675) (lf 10403094675)) (node (lf 8120639513) (lf 105015306240036) (lf 8120639513) (lf 8120639513)) (node (lf 1990885) (lf 97860561813540) (lf 1990885) (lf 1990885)) (lf 3424553)) (node (node (lf 51131384569869) (lf 9298140883638609985564) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486430125394151096454) (lf 134154915668084) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2072813) (lf 8117369124431514189862) (lf 2072813) (lf 2072813)) (lf 3473755))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 32438747488267) (lf 15033172052) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 7231790286609372577804) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255266875) (lf 909828285167910968) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537246859) (lf 8855247882485865283600) (lf 10537246859) (lf 10537246859)) (node (lf 29140480991253) (lf 981902374564741206) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057749) (lf 7748461254658811691028) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 1062968272469459012) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840614172431630340) (lf 981897974504865816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1126004372998078618) (lf 1098983323848310826) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564517) (lf 1098979471933243428) (lf 7852564517) (lf 7852564517)) (lf 3359031)) (node (node (lf 990878240020267148) (lf 100067638165556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 110514207752328) (lf 666607515668217864) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 8707745999584586399782) (lf 16040714415) (lf 16040714415)) (lf 3260771))) (node (node (node (lf 10134560903) (lf 14631329882) (lf 10134560903) (lf 10134560903)) (node (lf 1941645) (lf 16107110512) (lf 1941645) (lf 1941645)) (node (lf 12544308438262509879364) (lf 97865930522636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68726792364093) (lf 120958627840056) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154239499) (lf 8265042144118633463824) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 105014769737770) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 945837291111841812) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3408145) (lf 14497169482) (lf 3408145) (lf 3408145))) (node (node (lf 14429642899) (lf 98966515908636) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 107758515421244) (lf 581699) (lf 581699)) (node (lf 7449976939) (lf 13288128548) (lf 7449976939) (lf 7449976939)) (lf 3227975)) (node (node (lf 1269903) (lf 927840484922605620) (lf 1269903) (lf 1269903)) (node (lf 15906463941) (lf 747672308961034248) (lf 15906463941) (lf 15906463941)) (node (lf 7718199347) (lf 972878685990748202) (lf 7718199347) (lf 7718199347)) (lf 3277173))) (node (node (node (lf 4899151881) (lf 123158389325908) (lf 4899151881) (lf 4899151881)) (node (lf 1974447) (lf 1008916275747618888) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061571222) (lf 990868890010124300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056891) (lf 13556596796) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 981863891657768976) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 860288693293219852) (lf 135801968418983) (lf 135801968418983)) (node (lf 141302345474265) (lf 801731996492808228) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391773) (lf 120960372670546) (lf 3391773) (lf 3391773))) (node (node (lf 6107389979) (lf 900805693018800156) (lf 6107389979) (lf 6107389979)) (node (lf 1026930679425286276) (lf 13556768842) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68727060930661) (lf 134154915053604) (lf 68727060930661) (lf 68727060930661)) (lf 3342673)) (node (node (lf 15100813457) (lf 981884780365381686) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929465358) (lf 945830694041911304) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528305913909) (lf 101167015591986) (lf 66528305913909) (lf 66528305913909)) (lf 3441021)))) (node (node (node (node (lf 1597575) (lf 1335320) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 131954818023496) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 62127843385361) (lf 115457848393736) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 1062950674377441336) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476787339) (lf 7600761199080276983824) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273753084066) (lf 1080977168320561230) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029675210) (lf 91269397528596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 111063828348996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161207443) (lf 13825064984) (lf 14161207443) (lf 14161207443)) (node (lf 1515702) (lf 1564708) (lf 1515702) (lf 1515702)) (node (lf 1892547) (lf 11945787428) (lf 1892547) (lf 1892547)) (lf 3260715)) (node (node (lf 85837127663781805736280076) (lf 6862999539014284247086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453701) (lf 15838576735) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584211023) (lf 8117396146029278461990) (lf 7584211023) (lf 7584211023)) (lf 3244381))) (node (node (node (lf 9463472261) (lf 13087752250) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 119861129461846) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089988771729391762) (lf 828739301008506892) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 118759604486200) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537279629) (lf 8264979093723850162192) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286613) (lf 9298167937122211463254) (lf 33538930286613) (lf 33538930286613)) (node (lf 12839492374438441861204) (lf 882786895388966932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3260675) (lf 129755526299716) (lf 3260675) (lf 3260675))) (node (node (lf 810733704834072708) (lf 123151745450008) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860085) (lf 12819251250) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 5369200676) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 778273) (lf 109963242962996) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 7748299118475156291592) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242064) (lf 8707773021182350671910) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3178861))) (node (node (node (lf 13355835527) (lf 16107724912) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 8265069196502723313736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544308438262509764628) (lf 8117396131735627300876) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139105067245805) (lf 134152767569976) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 9731956875) (lf 7896134284241535614992) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319124) (lf 120959097626716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 778327) (lf 1098959680724140052) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 1098993765584617552) (lf 3522833) (lf 3522833))) (node (node (lf 963870385950048390) (lf 6863008536317934354460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 1564732) (lf 1630403) (lf 1630403)) (node (lf 7181262891) (lf 115454224498724) (lf 7181262891) (lf 7181262891)) (lf 3195211)) (node (node (lf 1564823) (lf 1135006070466052148) (lf 1564823) (lf 1564823)) (node (lf 15906463885) (lf 93467615510536) (lf 15906463885) (lf 15906463885)) (node (lf 16443662515) (lf 909820588183748650) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 79174032212100) (lf 1080987066810892384) (lf 79174032212100) (lf 79174032212100)) (node (lf 32439284441139) (lf 1135017065582624840) (lf 32439284441139) (lf 32439284441139)) (node (lf 123159866687688) (lf 14496661516) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 655420) (lf 1007735) (lf 1007735))) (node (node (lf 10035389081661512712200) (lf 9298167898639304491024) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 9076653869361651826838) (lf 9396019212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1013431976714764448) (lf 909818389160312868) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 14765719644) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 8265069172313467502620) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1564752) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399517284) (lf 16375513124) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3293523)) (node (node (lf 319523) (lf 113262180548666) (lf 319523) (lf 319523)) (node (lf 113813078204559) (lf 882780299124572168) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676543674628493180980) (lf 11945869362) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 3383707))))) (node (node (node (node (node (lf 90119) (lf 3539327) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (node (lf 1071978770998050958) (lf 108860778528776) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754100) (lf 1098976173398556722) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 109960827576452) (lf 9663873040) (lf 109960827576452) (lf 109960827576452)) (node (lf 92487031319406406334308386) (lf 113257751412814) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1794139) (lf 828743699055018004) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 120960775323708) (lf 2105595) (lf 2105595))) (node (node (lf 10805715081) (lf 981870486713761816) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 81370236289044) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 1062940778772611108) (lf 876645) (lf 876645)) (node (lf 3522847) (lf 134155183489116) (lf 3522847) (lf 3522847))) (node (node (lf 14698373275) (lf 1080949679992766492) (lf 14698373275) (lf 14698373275)) (node (lf 127008023060679) (lf 1062964973599031378) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177957) (lf 7748398214159633039398) (lf 16175177957) (lf 16175177957)) (lf 3539285))) (node (node (node (lf 7158066364012550996100) (lf 13087506460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825524773) (lf 119860592590926) (lf 3825524773) (lf 3825524773)) (node (lf 1728595) (lf 120955406614536) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583224) (lf 8117450199120411656248) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 7453250302387237781643) (lf 9297861653864642740240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286643) (lf 1008926169741606996) (lf 33538930286643) (lf 33538930286643)) (node (lf 1810525) (lf 7453286327881157722132) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 1098986069003206724) (lf 8658034801) (lf 8658034801))) (node (node (lf 1220629) (lf 16107044888) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 909832139498405930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990819) (lf 909828284765110308) (lf 1990819) (lf 1990819)) (lf 3506479)) (node (node (lf 121506840682645) (lf 109962840309806) (lf 121506840682645) (lf 121506840682645)) (node (lf 1477224663142154248) (lf 6567671468958578475016) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16175194343) (lf 91264834306086) (lf 16175194343) (lf 16175194343)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 13826023502) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 123159932829786) (lf 12550758539) (lf 12550758539)) (node (lf 64327135158341) (lf 118756651335692) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250171) (lf 8117513249515194957880) (lf 16846250171) (lf 16846250171))) (node (node (lf 1155205) (lf 119856431841296) (lf 1155205) (lf 1155205)) (node (lf 33538661720085) (lf 9298239996915272777818) (lf 33538661720085) (lf 33538661720085)) (node (lf 16980353243) (lf 882786896194338836) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 14497136710) (lf 3178765) (lf 3178765))) (node (node (lf 98966516703364) (lf 119854821228568) (lf 98966516703364) (lf 98966516703364)) (node (lf 516155) (lf 101161445752888) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 107757508788260) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 778263) (lf 12080578612) (lf 778263) (lf 778263)) (node (lf 14698537163) (lf 801715503818375176) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200706640) (lf 8707854085975643488294) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 3408241))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (node (lf 16040452267) (lf 1008916274136907848) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748167) (lf 9395732492) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224653533) (lf 945863679390810172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745222791) (lf 981863889644453904) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 891787499385962504) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827023) (lf 990910675210174484) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 1062970465587003472) (lf 3375385) (lf 3375385))) (node (node (lf 10330428896601853558792) (lf 117658213859356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11953868501719538221060) (lf 1062957277017636932) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040943819) (lf 118761349333028) (lf 16040943819) (lf 16040943819)) (lf 3408207)) (node (node (lf 2214830097) (lf 102266795671606) (lf 2214830097) (lf 2214830097)) (node (lf 120959836651660) (lf 8117369107938839773192) (lf 120959836651660) (lf 120959836651660)) (node (lf 16309182643) (lf 107763548586026) (lf 16309182643) (lf 16309182643)) (lf 3506553)))) (node (node (node (node (lf 1138821) (lf 10939924496) (lf 1138821) (lf 1138821)) (node (lf 3154436103) (lf 8265105217603160948794) (lf 3154436103) (lf 3154436103)) (node (lf 62127843434569) (lf 8707773004689676255240) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147507) (lf 882806686598266936) (lf 8121147507) (lf 8121147507))) (node (node (lf 2885787659) (lf 981863889643962384) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 9298122896727891165262) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439179) (lf 945837291111481364) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 1098999263142838332) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 12080021528) (lf 5570207763) (lf 5570207763)) (node (lf 3825639449) (lf 9932890132) (lf 3825639449) (lf 3825639449)) (node (lf 106994141370981130044981282) (lf 118758664650788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260709)) (node (node (lf 33537050976269) (lf 8265123215508996046876) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151111) (lf 1769567) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484325) (lf 801731997163995174) (lf 16980484325) (lf 16980484325)) (lf 3359067))) (node (node (node (lf 4630585349) (lf 11678277678) (lf 4630585349) (lf 4630585349)) (node (lf 162730271342600) (lf 138552290541646) (lf 162730271342600) (lf 162730271342600)) (node (lf 102158438020455122562727954) (lf 134149546344456) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615707) (lf 8117459206319666413624) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094371930122) (lf 7600869285471334072336) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 33538661834789) (lf 1135030259721961556) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605909) (lf 828743699323617300) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050849) (lf 9002956971651933814852) (lf 17249050849) (lf 17249050849))) (node (node (lf 46730922074117) (lf 981894675969933336) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001260109979) (lf 12819185706) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315693637) (lf 990893079265738788) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 8117288054694580748428) (lf 8265123225404600696878) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 119310502109321) (lf 8117197971152999383048) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943791) (lf 7748515307749944885286) (lf 16040943791) (lf 16040943791)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 14362632278) (lf 4764803079) (lf 4764803079)) (node (lf 1400973) (lf 131956428636256) (lf 1400973) (lf 1400973)) (node (lf 51132995510293) (lf 7231871351402665394188) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329366109) (lf 14497022008) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1140973575) (lf 138548129792016) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740181) (lf 105012488036360) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101304989) (lf 107762072190996) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 13556645962) (lf 3293453) (lf 3293453))) (node (node (lf 5838675991) (lf 6641611578635998052380) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 12819300408) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 13153894436) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 1319055) (lf 8265042163909842763828) (lf 1319055) (lf 1319055)) (node (lf 14698504331) (lf 74772159692808) (lf 14698504331) (lf 14698504331)) (node (lf 1990771) (lf 828755793951522858) (lf 1990771) (lf 1990771)) (lf 3506545))) (node (node (node (lf 1677860873) (lf 1080973872671359048) (lf 1677860873) (lf 1677860873)) (node (lf 131403384971431) (lf 981894677983346760) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441649815) (lf 107761535320076) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609606910172) (lf 13288128572) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1187857) (lf 1134986279256752144) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 9127583752) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450695200) (lf 9003001981259928535060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3490073) (lf 990910679370924114) (lf 3490073) (lf 3490073))) (node (node (lf 1946378251) (lf 10469965852) (lf 1946378251) (lf 1946378251)) (node (lf 15369576645) (lf 13288333382) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 120960775323684) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539279)) (node (node (lf 6509830161) (lf 119858981978166) (lf 6509830161) (lf 6509830161)) (node (lf 129757137633420) (lf 8707691939896383438856) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727597867093) (lf 828760191998033970) (lf 68727597867093) (lf 68727597867093)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 927831143100301328) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 13422461000) (lf 127005875364007) (lf 127005875364007)) (node (lf 62127843434513) (lf 1062924286098538504) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986798647) (lf 118759604322360) (lf 7986798647) (lf 7986798647))) (node (node (lf 9597722763) (lf 6641530507245635469328) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 8855446074954330406990) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 1098959680723779604) (lf 138003542139035) (lf 138003542139035)) (node (lf 2023615) (lf 108864805060676) (lf 2023615) (lf 2023615))) (node (node (lf 12013707411) (lf 12214255640) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 105015708942372) (lf 12416630964) (lf 12416630964)) (node (lf 1876131) (lf 882803388063301668) (lf 1876131) (lf 1876131)) (lf 3522857)) (node (node (lf 85835946946058649289785356) (lf 8855446047466539712540) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8486466154191170060422) (lf 14764728412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1957999) (lf 8707664934791293583398) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 16107044948) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 666609716033650700) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255135803) (lf 111063023042616) (lf 8255135803) (lf 8255135803))) (node (node (lf 1155211) (lf 9297969740255699828752) (lf 1155211) (lf 1155211)) (node (lf 64324987412517) (lf 9298140915524447191126) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555767837) (lf 8117396136133673811988) (lf 53332555767837) (lf 53332555767837)) (node (lf 3187075) (lf 1098997069488488516) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 1008919572671741976) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998013082) (lf 860288695843356722) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6778560549) (lf 107756703416356) (lf 6778560549) (lf 6778560549)) (lf 3359035)) (node (node (lf 990879889489035404) (lf 9297978767246163886132) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118760746303624) (lf 7231790284410349322248) (lf 118760746303624) (lf 118760746303624)) (node (lf 8855513644349823500462) (lf 9002893904764476096550) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309923))) (node (node (node (lf 11208302727) (lf 15033720928) (lf 11208302727) (lf 11208302727)) (node (lf 15839084684) (lf 138554572243056) (lf 15839084684) (lf 15839084684)) (node (lf 12544200348022960848916) (lf 828739301277106188) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 114852675792889672658419804) (lf 8707854095871248138296) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5301723147) (lf 8855337954478412857360) (lf 5301723147) (lf 5301723147)) (node (lf 101167217918100) (lf 105015306608690) (lf 101167217918100) (lf 101167217918100)) (node (lf 1826911) (lf 118757188567060) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 118761349333072) (lf 3440913) (lf 3440913))) (node (node (lf 12282159239) (lf 7379508363183486566428) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 115455096930364) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 111056043720740) (lf 8255283307) (lf 8255283307)) (lf 3424585)) (node (node (lf 1564827) (lf 8265069185507607035956) (lf 1564827) (lf 1564827)) (node (lf 13624713357) (lf 91268592222216) (lf 13624713357) (lf 13624713357)) (node (lf 16577896691) (lf 101166478721066) (lf 16577896691) (lf 16577896691)) (lf 3309941))) (node (node (node (lf 79791760533807327459983364) (lf 1008926174237950042) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1974417) (lf 9298167929425630068808) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061472918) (lf 9395896332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056887) (lf 115454224498748) (lf 1056887) (lf 1056887))) (node (node (lf 10035389073414974177288) (lf 9298140877041540218896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7010591510958326464662) (lf 945860934504169484) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890961569) (lf 828753594659684388) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473693) (lf 9003002015344788996178) (lf 3473693) (lf 3473693))) (node (node (lf 10537361555) (lf 8043681221830785957916) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 1098989372571549770) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 14764703780) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3162451)) (node (node (lf 123156108116112) (lf 8265123229802647207990) (lf 123156108116112) (lf 123156108116112)) (node (lf 100949364644900102929432590) (lf 990866690986704904) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727329169461) (lf 9002839868166017318962) (lf 68727329169461) (lf 68727329169461)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 548888) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 13422755912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 62128917192721) (lf 9002956938666584981512) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 1098979471933276216) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624270987) (lf 702640712344371216) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 9298239990318203011150) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191345281055680184474) (lf 9002758786880050085908) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 9002920942854914785348) (lf 2105473) (lf 2105473))) (node (node (lf 12013756563) (lf 688152) (lf 12013756563) (lf 12013756563)) (node (lf 1515700) (lf 778276) (lf 1515700) (lf 1515700)) (node (lf 1892515) (lf 1098976173398310948) (lf 1892515) (lf 1892515)) (lf 3309867)) (node (node (lf 86322065875085) (lf 98967723868206) (lf 86322065875085) (lf 86322065875085)) (node (lf 40136939708425) (lf 16375513183) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584210991) (lf 101166210285606) (lf 7584210991) (lf 7584210991)) (lf 3293533))) (node (node (node (lf 10000343173) (lf 1008908582051905594) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 123159664394326) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970752647314) (lf 76969840771084) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 12348686392) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537279629) (lf 109960827043856) (lf 10537279629) (lf 10537279629)) (node (lf 64325524332597) (lf 8855446081551400173658) (lf 64325524332597) (lf 64325524332597)) (node (lf 12839492374438441861148) (lf 81369229656084) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3285391) (lf 134153572876356) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 131948912214040) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860061) (lf 11946156082) (lf 68723570860061) (lf 68723570860061)) (node (lf 134156258156740) (lf 14496006180) (lf 134156258156740) (lf 134156258156740)) (lf 3277117)) (node (node (lf 221207) (lf 113261777895476) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 8117233999950018412552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 11140726822) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 983075) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 8855365006862502707272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1761367) (lf 101164465455116) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 9003074058645175894072) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956871) (lf 8265069165716397735952) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751380) (lf 1564767) (lf 134152566751380) (lf 134152566751380)) (node (lf 778319) (lf 972892978165727252) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 120960775323728) (lf 3178773) (lf 3178773))) (node (node (lf 13745439023113) (lf 102265050841116) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 778300) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 14496170020) (lf 16040960235) (lf 16040960235)) (lf 3244363)) (node (node (lf 1564815) (lf 8265123228703135580212) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 7231925392399170682888) (lf 15906611397) (lf 15906611397)) (node (lf 16577880275) (lf 93463857561642) (lf 16577880275) (lf 16577880275)) (lf 3408249))) (node (node (node (lf 900799099506311300) (lf 123156242038880) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439150206995) (lf 963883575726997582) (lf 32439150206995) (lf 32439150206995)) (node (lf 15034163414) (lf 1098997065730392076) (lf 15034163414) (lf 15034163414)) (node (lf 1007711) (lf 134148203872316) (lf 1007711) (lf 1007711))) (node (node (lf 9731956877) (lf 1080943083460100112) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1098983321835044876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9445746397716005191840) (lf 91264834125860) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408159) (lf 1062970472834891868) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 8855364982673246896156) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 778320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868452) (lf 6567806593440074252326) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3342675)) (node (node (lf 352291) (lf 12482936890) (lf 352291) (lf 352291)) (node (lf 131405532717199) (lf 7748515291257270468616) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104664576181) (lf 1098976173398392882) (lf 139104664576181) (lf 139104664576181)) (lf 3408255))))) (node (node (node (node (node (lf 155659) (lf 1335363) (lf 155659) (lf 155659)) (node (lf 10773348927598900822020) (lf 8265042167208377647162) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1071978770998018190) (lf 909801896888844296) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 134706416615604) (lf 972892980178993202) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1138699) (lf 927820693310210064) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 8043744299713359953998) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133398278219) (lf 81367887282196) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 1769532) (lf 2105591) (lf 2105591))) (node (node (lf 720655664502898824) (lf 1008892084880637976) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825655833) (lf 882810540257738772) (lf 3825655833) (lf 3825655833)) (node (lf 942181) (lf 828755793682972708) (lf 942181) (lf 942181)) (node (lf 3178789) (lf 134156257230956) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 1134992876326518812) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 1062964968028889170) (lf 118210990497927) (lf 118210990497927)) (node (lf 16980517101) (lf 8117333095634495160358) (lf 16980517101) (lf 16980517101)) (lf 3359063))) (node (node (node (lf 872488965) (lf 89620667334684) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 123159127523406) (lf 2617548809) (lf 2617548809)) (node (lf 50033618231379) (lf 8707854069482969071624) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756623416) (lf 107764488110136) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1155085) (lf 95667175669776) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 119854821228628) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555817045) (lf 801722102901522452) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034785) (lf 972892981386952772) (lf 8658034785) (lf 8658034785))) (node (node (lf 46730922074131) (lf 983064) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550600218) (lf 945860936517435434) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8929278100447367282850) (lf 101160438923300) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522863)) (node (node (lf 121506840682637) (lf 11677630510) (lf 121506840682637) (lf 121506840682637)) (node (lf 119310502125765) (lf 630578718649188360) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194319) (lf 990883183661121574) (lf 16175194319) (lf 16175194319)) (lf 3440993))) (node (node (node (lf 882786900221427845) (lf 1335380) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15772115115) (lf 131956025983066) (lf 15772115115) (lf 15772115115)) (node (lf 46734814781461) (lf 9395535884) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846119099) (lf 115461069619256) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286285) (lf 123154966773776) (lf 1286285) (lf 1286285)) (node (lf 64325524299813) (lf 1135026961187274842) (lf 64325524299813) (lf 64325524299813)) (node (lf 14832853149) (lf 7748515297854340235284) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 120959567364166) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 1135026961187029016) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 945860937456959544) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 945863679390810148) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 86441664369572614215221262) (lf 138550545711156) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772278987) (lf 828737101985251336) (lf 15772278987) (lf 15772278987)) (node (lf 16175194349) (lf 129753513033766) (lf 16175194349) (lf 16175194349)) (lf 3441009))) (node (node (node (lf 13745036271623) (lf 16913031292) (lf 13745036271623) (lf 13745036271623)) (node (lf 11745419407) (lf 109959216529480) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415315) (lf 1098955282677465100) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664527069) (lf 118760409694268) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 13892706439) (lf 1008885487811330064) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 945860934235734024) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 14496727060) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1098999263142838352) (lf 3408153) (lf 3408153))) (node (node (lf 10330428900450345598984) (lf 119857237147676) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11953940559313576148996) (lf 1062957271447494724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943787) (lf 990907372917112868) (lf 16040943787) (lf 16040943787)) (lf 3440975)) (node (node (lf 6509830173) (lf 109963377180726) (lf 6509830173) (lf 6509830173)) (node (lf 129755929673868) (lf 8707664918298619166728) (lf 129755929673868) (lf 129755929673868)) (node (lf 9224480056519836713138) (lf 909820588586516522) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (node (lf 30239724199943) (lf 981886981401952314) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535523123217) (lf 945830694042075144) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 891813885987225656) (lf 8121147495) (lf 8121147495))) (node (node (lf 5033271307) (lf 1008885487810838544) (lf 5033271307) (lf 5033271307)) (node (lf 133602945179827) (lf 8265123242996786741326) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510733439131) (lf 118757188206612) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056431) (lf 15838576700) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 900818886352863256) (lf 5570453523) (lf 5570453523)) (node (lf 8120639541) (lf 1062954525352886292) (lf 8120639541) (lf 8120639541)) (node (lf 1892581) (lf 11408850980) (lf 1892581) (lf 1892581)) (lf 3309861)) (node (node (lf 51129237020685) (lf 8855419025868775440412) (lf 51129237020685) (lf 51129237020685)) (node (lf 8486466157489772093634) (lf 1827032) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484325) (lf 7231925408891845099558) (lf 16980484325) (lf 16980484325)) (lf 3391835))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 162731479318536) (lf 14362001492) (lf 162731479318536) (lf 162731479318536)) (node (lf 102158438020456222074355730) (lf 666609713080860684) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615675) (lf 108863999754296) (lf 8389615675) (lf 8389615675))) (node (node (lf 1206980094170578948) (lf 810727103401459728) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538661834773) (lf 131949449314388) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398294557) (lf 7231952420594004721684) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 990910678431400004) (lf 17248952545) (lf 17248952545))) (node (node (lf 46732801155093) (lf 1008916274136809496) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 11409285162) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693605) (lf 12348489764) (lf 7315693605) (lf 7315693605)) (lf 3309875)) (node (node (lf 990879889489084564) (lf 981880384332185646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303684) (lf 76974940848136) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911055) (lf 972885282792177702) (lf 16040911055) (lf 16040911055)) (lf 3162467))) (node (node (node (lf 4765048839) (lf 14362894422) (lf 4765048839) (lf 4765048839)) (node (lf 1941675) (lf 15033368672) (lf 1941675) (lf 1941675)) (node (lf 64327672045589) (lf 7453232280287582666764) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366077) (lf 1062968271664152632) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3154255887) (lf 7600959357463881646096) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 105012756471820) (lf 134702591025331) (lf 134702591025331)) (node (lf 139103322218653) (lf 9002893894868871446548) (lf 139103322218653) (lf 139103322218653)) (node (lf 3326221) (lf 115462277578826) (lf 3326221) (lf 3326221))) (node (node (lf 5838921751) (lf 6862972507520915324956) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 1062954527768805432) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 1098986069003108388) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162439)) (node (node (lf 1564833) (lf 8855337974269622157364) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 990866690986508296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 7453313361573549899818) (lf 7852679251) (lf 7852679251)) (lf 3539313))) (node (node (node (lf 40133852274697) (lf 119857706909780) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781505959233624260750) (lf 9298140907827865796680) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 108861046964236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1139548161054703836) (lf 111056043720764) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 44531361898509) (lf 8855401004873196158992) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669479) (lf 1098983321566609416) (lf 135802102669479) (lf 135802102669479)) (node (lf 106390194929471084095471648) (lf 134150351650836) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522841) (lf 14497235026) (lf 3522841) (lf 3522841))) (node (node (lf 3959660571) (lf 138548935098396) (lf 3959660571) (lf 3959660571)) (node (lf 13490495621) (lf 118760813355082) (lf 13490495621) (lf 13490495621)) (node (lf 1941613) (lf 1769508) (lf 1941613) (lf 1941613)) (lf 3178833)) (node (node (lf 10805813393) (lf 12214796342) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 9002839845076273135624) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 828760193340211250) (lf 68727597867061) (lf 68727597867061)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 1008895936393117712) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 119860189937736) (lf 127005338427527) (lf 127005338427527)) (node (lf 62128917192777) (lf 1098953083654373384) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880279) (lf 990893079265771576) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476770955) (lf 85771570872336) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 1008919574282502222) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 7231871355800711905300) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958111) (lf 909834882237677636) (lf 1958111) (lf 1958111))) (node (node (lf 14161191059) (lf 12482723864) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 12818284580) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 97861903990820) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 9298167905236374257692) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489704943750) (lf 1098999268176199772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584211051) (lf 828753594928267302) (lf 7584211051) (lf 7584211051)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 1008906383028650038) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702000933650442) (lf 983124) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1089990970954113218) (lf 81373255860236) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 8707773031077955321912) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731940485) (lf 100065222246416) (lf 9731940485) (lf 9731940485)) (node (lf 64324987412501) (lf 8855446079352376918102) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 101165002326036) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 120959433146436) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 1080977167783411736) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227823600260169882) (lf 882810542271004722) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 108856349261860) (lf 16443613413) (lf 16443613413)) (lf 3391803)) (node (node (lf 270359) (lf 102266661453876) (lf 270359) (lf 270359)) (node (lf 118760746287240) (lf 7453151213295266594824) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 108862791794726) (lf 1974385) (lf 1974385)) (lf 3342691))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 16912449656) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 828739302619283468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 114852675792889672658288700) (lf 9003002001051137835064) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3154239495) (lf 900799098364952592) (lf 3154239495) (lf 3154239495)) (node (lf 134152768102578) (lf 105015709261880) (lf 134152768102578) (lf 134152768102578)) (node (lf 794719) (lf 990873288056635412) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 990907372917112912) (lf 3457297) (lf 3457297))) (node (node (lf 14429642887) (lf 810733700471226396) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 14497079356) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 118760812396580) (lf 7315742795) (lf 7315742795)) (lf 3457353)) (node (node (lf 1826971) (lf 8855364995867386429492) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 7231889363602151653384) (lf 15906611403) (lf 15906611403)) (node (lf 16846332147) (lf 8707691958588081111082) (lf 16846332147) (lf 16846332147)) (lf 3342709))) (node (node (node (lf 110510650499207) (lf 119854821228579) (lf 110510650499207) (lf 110510650499207)) (node (lf 16107552912) (lf 1080973869785677896) (lf 16107552912) (lf 16107552912)) (node (lf 9076798001593970114710) (lf 115458116829196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056879) (lf 14496170044) (lf 1056879) (lf 1056879))) (node (node (lf 10035389081661512728588) (lf 8855446040869469945872) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 118760074739724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345441441) (lf 91263491948580) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490077) (lf 129756465823826) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 8265042150715703230492) (lf 10537361547) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 14497079376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639371844329750628) (lf 1098999263142838308) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3227987)) (node (node (lf 1335331) (lf 981884782378696758) (lf 1335331) (lf 1335331)) (node (lf 100949364644899552838074382) (lf 9127297032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 112434676557187077582389300) (lf 97861904072754) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 1597464) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 138551887888456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502259728) (lf 990910674404868104) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 882806687403638840) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476885643) (lf 8043483056850111528976) (lf 11476885643) (lf 11476885643)) (node (lf 8929061900174174208146) (lf 981902372551442516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9224371956933029675162) (lf 93468420816916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 118760409792580) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161240211) (lf 14362001432) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 12819152934) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 101159096746020) (lf 1990891) (lf 1990891)) (lf 3359023)) (node (node (lf 121506572230805) (lf 9297969756748374245422) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 1099008064269221996) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927727) (lf 8707691956389057855526) (lf 7449927727) (lf 7449927727)) (lf 3342685))) (node (node (node (lf 13221568645) (lf 13423108168) (lf 13221568645) (lf 13221568645)) (node (lf 12550791339) (lf 131955757547606) (lf 12550791339) (lf 12550791339)) (node (lf 51132995625029) (lf 882782497342259212) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 1062950674377605176) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187981) (lf 113259361976336) (lf 1187981) (lf 1187981)) (node (lf 31339638464533) (lf 1008926171352268890) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101305051) (lf 118757188403220) (lf 15101305051) (lf 15101305051)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163))) (node (node (lf 98966516703378) (lf 138546787287064) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570810909) (lf 105015708975160) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 120952453562404) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 516123) (lf 12080283700) (lf 516123) (lf 516123)) (node (lf 12175328513094792527882) (lf 81372987424776) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657386792662171728) (lf 9002956955159259398182) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3342701))) (node (node (node (lf 13355901063) (lf 1335416) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 927851482454802504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12617996332616565440534) (lf 76971183144972) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139105067180253) (lf 891820483057057852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 13892722831) (lf 8855364976076177129488) (lf 13892722831) (lf 13892722831)) (node (lf 134152768102548) (lf 860268901815189512) (lf 134152768102548) (lf 134152768102548)) (node (lf 1843423) (lf 8117513229723985657876) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 1769552) (lf 3277077) (lf 3277077))) (node (node (lf 18143619751945) (lf 109961632350236) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 891820484734795844) (lf 1728707) (lf 1728707)) (node (lf 16846266603) (lf 120952453726244) (lf 16846266603) (lf 16846266603)) (lf 3293515)) (node (node (lf 8191210140627507527822) (lf 9298140896832749518900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832672909) (lf 7453286321284087955464) (lf 14832672909) (lf 14832672909)) (node (lf 16577880243) (lf 11408998442) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 900799099506311300) (lf 1135030262339436640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 32439284424723) (lf 981897974504915022) (lf 32439284424723) (lf 32439284424723)) (node (lf 14564376776) (lf 120955675049996) (lf 14564376776) (lf 14564376776)) (node (lf 974959) (lf 118761349333052) (lf 974959) (lf 974959))) (node (node (lf 9731956873) (lf 9298239956233342550032) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 860280997248581652) (lf 1515577) (lf 1515577)) (node (lf 1153045214564941984) (lf 118758396182564) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440927) (lf 1098999269853921372) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 9298086840443081441308) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 118761350226002) (lf 118211393167559) (lf 118211393167559)) (node (lf 16175177963) (lf 765703200144965670) (lf 16175177963) (lf 16175177963)) (lf 3375445)) (node (node (lf 417827) (lf 123157785346106) (lf 417827) (lf 417827)) (node (lf 131405532684431) (lf 8117450172732132589576) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664461493) (lf 111062620389426) (lf 139104664461493) (lf 139104664461493)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p26552 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100a200c4e50801101e272840685ef0d3417b42fb869a0bea17ec34d05f910de1af8436866f0d2c19b433186960cc2197c34b065d08861008220843b080410e42238402088a14cc20505310a76102829c88730d7c21c421b8402086a1cac35b072911de271847688eb138c23a447389c611ca17ac34d05e90be61a682f885430814150429b840a0a6a14fc205053d092e101824a872f0d6c1cb439386b60e4a1c7c35b071d0e461ad8390887b0d7c21e446f89c611ba238c4e308e113f626f84fc89471384251449f89c2127a24ec4e10939128627084a089f7137c27d44f989be13e227fc4df09fd3f8e1ad8fe29f8b0d7c7e24f4589c63d120dac20503693d3e1a68f4e827700f47e4813a9fd7058c7f4c7a70dd31f84374421f8a9a087a37ec6fd038d3f9e28c86028e271f843894c9d82f206aa64bcc9719393f9637087d49fc701842a683969b5b0394070802486d30d441b4401b8a36006c7b94cdd99ba11242228cc899bb33742288ea69933246418389e688770d7c21d4c97992e32642288dac992f11242228c969fc305bc0cc4ea988923aa27efc45108923aaa7eec18301b6077a31ac6a709b618d4213878d0f1e1fec3f887a30f1213b40db84608df31d0437c463582e618d421384889fb718f41984c919922351c64484431a9513c626b84f086e700fc1b94fd98b4a168c2934fd78f4e1f7e3f087de9fab135c0f384b509d92456189830912292ece05d81b2975b2fdc5d7818d177d2e9e5d38bad0322064c5d04bad977a06345d64ba797662e9c0c78bf49fa7015477ac03d00f53ae66768eb9088e3bd221dc5e5087527be4f789269fa305dc05981aa9b7f1aac2c486689b6b138c30d838508e9327664e8dbf088e36d221dc12108753f3e1ae856b0a4d0cce1a5833293df0c1c4f74fcd822e10f2009c013003601ea7e5c03d027a3f2600b807a9f8f138c26f847c9f8b138427184369f87152c2a3869a850f07fc1434fc186be045c21d4fbf8c7a0cca648cfbf191a10fc6484fbf889a111c6b34fbd86be10ea7ddc03d01013ee617d815501010cd61a583349f6f0d2c31e83349f6b05e40d84fb39f523eb27d8c1fd011a08da7d7c5b10b5a149a1b2c35106c93eb60fe808d0479140635785009f573ac41ce8ec49f531c5c3624fa786063e9c4d9830b13893e9e181890c9f4b1a8432b4f2d86aa156c7968fa09f470d2c2eb85db06613e860fe809304793e7e296836a8e971e843a546e18f421b82614c3130bf11b8e3a6873f0dc52ffe60c8c29088a2ffa7cecf9d089e110c60e4f9d983211246144f9b8a2e1464324460b8a9a182a7ccc13103313e5e348868f0d1a085417e81d904dd085e348868f042e09ba202c4df01be10127cac59d0692033c12e47c58fde1fc43e24f9389ae1aa420e84ee9f230d4429683669f1f14ac0158f5e9f1b02347b24f8b8a56193c2bd4f898a5e15640fe808d040e08ec7c2c7170e0d1d7e2ad80930a6600c43af8f5f0f421c3a3afc3550d9a1d7c7c24f87812608ea7c2c3bf082a02aa394c7e90e513e0e06f81069f0300b41b34f7f86b6016c07483969b9707f40ff8dca843f08040308269043d3df6173860a8e3f1fec38f4f7b839e07740834f7989ae13bc0cb8f778f4a3dd63f886f28ef3170c31cc7790ec518de31c86370a4d3dce100821e8c1708043054f7182e2122a7b7c59d0b853db62ce820b04bd3cd627280e91e691eae3d687aa85cb0d1c105859d04be070c17241b58bca048414e41b3836607240da4f638a1a3d8c2bd4f6b8a82013c1bd4709813e147428d8517049605f401246c18e121fac3604f519a563d447284f698f7a1c2a7b3c7870ff61b927b2c02701e202aa7b1c7bb0fd21eba103c1f90062081a7b0c5570aed3d7e0fc8f5d858e081a7adc5590aed3d6632785789eaf1d1c3dec7d90f793d561638f538c9e17ea7a8c2c71c293d3e30f815905f13d360fc82068eb31d643f48742835306a409e4f4b8a6200dc228836a9e93112408681349e8f14cc16582069e8b187c0ac84729e87079c0e384ed0df61fec3d146df826a1c343e086de9e831d643f486c49e7f0534308814582ce189c09fc6ed0f5a1f92042c145001e04fa041c0850016020a2bec4df0a0115e62be85050af13cf679b813a9e77155c2bd4f398a4e16d42eb869a9e6f044c08881de9e6b16cc202467189ca16cc204466f8cde1a143384f1b840a0b4478d4f3389ca1012798c6830b861fe43bcc7fb0f851d3e3f487588d6b1ad43a747178fd21c5a3a8c6b70eb51af635e87788e5b1af439646b78d6e1d42797c35906e53cb61df8f2b8d7e1c72794c57b0eb21fa43dd46bf8d7e1d7a793c72b0e331f6438c4f258f521b5e3e586d69e47054c0ab80249e4305540a880249e3f18ec0bd849e8c17018411046058e6a1fec3f643058c16144c302430386060c441828914860727bc18189269e3b388c21f8e429e3704542ed829c9e33072c0e881b09e2f07340e981b09e2b395c1638d2c9e27112c21f8e489e1f0b9c18c4f0d8402146414b82229e173c347858f0f1a860a9c6fe4f0d9e1a0af415282b91a393c46345868502f20cca787c2ab0582344a785cf0b1e1b3c3415882c71a213c3669982ad1be93c2e68f8ded056a38720a1c04102853c267848f0b004e00ac6174f0b9e122ec40188ba09e1300a401780351745) (q (ReplayFast.packedGroup 6 0x46c0ef477f8d4e07ac815445788ae1dfc3c2878d0dde12240de816094bf0d2c0bc81de91fb039c2d3906091c305e419a48d791ae238453b841514bd2386207841b1535235e47e88e1081a235a786c17b07961282564cf0d209d23e647c8ac911fa104c54d48f991f2107420a8a9691f323e420888e0a14316cc0748406a13f01140a0502f898a40ba539d09f11f22a5c2078a72a13f427c470840b11ad427e20c841314bd42760bc8fbe9f3305c42578f989edf107435484b51edd3c9679280f68c0714dc301509b80de059a84cc62d0cb11ce639c8198a12f00f403e509587e6424e3b487a8a123045414c508f82b211d2846c35f06ba1272845c3cd030612827fac3c5211506567fa81948edb1bfc3b6508b8d0a1a24844c4a1210f074c79950858fee066a39cc6f70e71406e0b7862f2036066a37dc6e90df5420e3fb86568de712dc379508182e2122283fc1d3094141f6019836720f702ac367874ca0db1aac836507383663c5c0d89073020d41e60f89034a0ef031c7da507581763e0a839c03d00ee414a322c645048e0cd2838c03d1e5a0092837cf2d00f5417e355858720bd401631d9004a08f0e0c2014fd583ce04ac8238fd4a0db169c835c5870b9541a601e8f370281419e0bd84c3036141962668f16a0c7144428f8606a0c30e0c203505f8cda1a3c2e5505d8256065a82dc1f1099a40d282cc1e900da03e282bc0d101ed41568138368899f1ab4267432782de0c9a829c17502ee0092193c33d064d41462ec8fc0a09f0bc414e504d8f1e1d92825c07113dd412627890479fd205a2822c6870d1a19b2821c6cf0f7d410612582549edf3dbc7c9503f8c2e1a6a381c5a107e5177e2ef869a84bb168412e46bf8d7e1c0a81ec05700f91d8e31d84c10cd91d563b180f6874b1d541d2503b84260bec81cc69304dd13be25b86a309dd3dbe3d487c91edd40de265866c864f18bc19350358d5e13fa819c53b1e5d40c603780f8a05f18ec816c17b20093fc67f885c0a05713c47f48166a0531ab42658ff6a04f1c443a646d18e3e1b42812cf2105f5408e06c83f4a043191c251501f8b0a149a7fec59b1ff940767ba86fca03719643fbc6f90fed05ce0b9848aa03301547b95017878a127280ac5a90b95404e0a68166a0233fd40b0500f82f61282806c59b07e5402e2a68394a013074c08350078c5a122a802c3c50941400e29790019fda3da42bd4f5f83e23d7a7ffc3c5030a191c2504677825606622e2c1610dde1e5a2dfc5c50cee16fa7f7c4c309fd133e2678fee9ffb03441f94ffb8dae03e27fcc7c90b853fde0f984fe9feb3dd43734ff3899613fa7f8cf9f09e13fbe0f884fe9fbb05c43168fdb884e12227dcc59b0b853e7e3d587cc8ec71d8c3684f878b42097a4f7c0f913de170a7c0c6bd0e913de631684889ee33e4c79280f89ebf133427f4f5583e215f27a3c3ed07ce0f142694f43872e0eca796c05100a6077a4f7c6db0f9d24562d38406900b169c2e5480386fe11d2400c62d0f411ffe09085e5053d1ff626b8f428c6b184431a47fb869a3ee23f8c1e71ef113b635384ec8fdf14cc7aa47eb89c23f723f4c0931e591f8648a89ee8fb30d447cf47cb86a23e023d6c55b1f0d1e8626c8f708f2b00d47a347418a663d7a141c1ff050509761a4825c847307f411c423d83fa08f211dc1fd04750f0e1aa83c289df135c277437b86a60dea12fc34904bd096e1a4825a877f0d541df423783fa08da144c1ff05110a160ff828486cf0d441b3436386a20d8a1b5c35106d510ae1ab842a86ef0d4c1bb437986a60de21bec35306f910a61ab8428885f0d5c217448b89b2122a1f9c4dd07e51bfe3a086fe8e771d0439d47278e821c9a38ac7410e291bbe3a086ee8db71d0436d41c78f5a071a37bc7ad0ded1dae3d6876a8e7f1eb43ca46d98f5a1b62376c7ad0dd91c4639f87108d9f1cfc36746c38e7e1b0a398c73f0e611e763d0879c8d9b1e84366477b8f421dea3e4c7cb0f911da63e587688eaf1f2c3ab47238f961c8a3c1c7e10f051e2e3f0878a8eab1f843aa47d38fe21fba3c7c7f10f1d1e063f887808e6f1fc439b47b38ff61eca35dc7fb0d751e363fd878c8f0f1fec3c347638ff61d8a39ac7fb0e691cce3fd87328f831f043e9473d8f821cf23cdc7d90f351d763ec875c8d931f6436447718fd61dc23d7c7e90f5d1ace3f486b28eeb1fa43ba468390021a0a3fcc8050d051ee63fe86828f6f200c34147b58ffe1a0a3d9c7f90d05150e3dc85428a1b1ecc28647b18f6214323d7c7af0a191c163db850c8e071ed428641c78e06071a380c701038d1bfe38281c68df71bfc0e346bb8df6071a004c6bb00111ae635c80088d671acc00446f383ce135c27787a50fe21bcc0b781990fde18bc32b87a30ff61cd415b83249ebb07e42958f5c864b0d141924327868a0c9a244c4d90911118626d846088bf136c22f446389b6118a1fbc4dd07ed0fd626e83f4877b0d541de43c186aa0f021ddc355077510b61ab842c9f9f135c27644e989ae13a2275c4d709d514061a58fda86e70d641b944df89be14027e6c2031f9d3efe1a58fbe9f430d7c7e64f7d8a9a3df27c9c1ed1f25085e2ad8fa081cb039410b4f4b86a23d2a7f6c52f040d3dae1a98f6a9e3f132478f426f869e09ba204c4e50811126e270849a879f0d741e7440389ca) (ReplayFast.packedGroup 6 0x1c5c3948b230216140c190855915c20a0a04bc097167600e429a82a31e9a1c1c3948717159e08e41268afe84730c845668239046e142c003c00705112b361908253161e1564566823d000e0a0a567c0390a6a0a8c7a687070e521c5c281810b159e0c8414182890a162b861058238959f093459649b9854626c629a8319807242f204bc34b012e0c6458082ad13720c844d84319858a26fa04bc34d012e2da418c8b34933715642bd4097855a266c4d8844708a21134570853500722b9c04b8f4d0e161ef45674ae1963e2ccc5938b2b0a6e432a04bcb9f170a2cc42ec8ae1012d2b3e2ab8ace95cf2b9c87b809720c62dd2573cb2b07b22c92570c5110c0d2b3e2bd864b049a0c1459949b18a6a00e457f8b1f012e2c3c2a885110a3e3d3438587bd1f1615ec8678b1093370ab4281834b069a0d3c190899b041626c2382c2890e621c124adc20b12b52b3610585029367144428f86008bf30d2c1a689e483530d344d94133867a27f2048cb1b04f2140c04885350a662d02048c50303522d8409985f901222bf418b8b3e81232d840d481330bf22bc401c82cb21ae2bd4567850303f602422fccacd0bf10246112809095bf08945a64acda1ae140c566844708a22e2418b8225168d2b3686c80390a060d3c112825304ee2d3c12685b7164215641b58f570aed17e65b490d9160504ce879813286870424886413396c206a4281822702662bc40808ade8267140c01c90d703f604cc5678af515e60c5c57e82cb012302443ca431786960d341a141338a06089c18b82cb02650c5e08083168687176c167829a862f0d345708aef059e0c5a099c503044e00e486b8f4d02022b3457380918b9e112408683570a0607ec1a187070e1e1c343ba86e10f8210ac2168f49026617e42fd8611029a18b4258817103c61a7c3138f3f0fca012c39f81c70d6602442454b69844a140a5a0d0d316d20b3c5a04b23849a2c8a5a8c4490b9e3d4a0d4c50306960d3484882cd03522d061128b4083530d341a59091054600e485f834d06964244166850303522cfe1128af283530d341a59091059a441408a8f1b21ae09e40d48b51069a2dc43f08b3e96e317343f7825317312d46281822516a1025e1a5834f012d06a60208b710082111422581a917012dc65c4843f03522e5a5b5c03b020201f258fc34b069e158c04b4b15869e09da589c48707812bae7b485768d6f162c13b4503963e297458f8b1515d600ac28190ff0d6e2e641f08b128d6f2bac28190ff0d6e2d8488987470f7a44741a785770b6e1d6e05f82768d6f44742818b1f21da2dac575804d07aa2dec5b8839f07e21d6c59680930d6e0efa3adc24d0a051ade58f834d069e1d6c35b910906f143fe58a910b0a5e0f845cc450395d62be488c8b9921fe141428150ffa2322e6458a8aeb00562c7c87f824f165a156c5b883d316272c4c5b08f4d204e444a281cb1f21da2dac026850322160f4c5bd8b71073e0fc4047875106f143fe88c8b9915f22c54575802b163e447c87f8f4ca23f2c7c8768b6b0e0e1c3c3a7874b22262d841e98b7b16e20fc404783bea2272c54015911306cd44662b79118a23b15642ab8b2d21ee2dc2001c3210005446e8218f3a8ea31d441df51198d321a2c1a78f7b0b9609da88bc34f222b3dec13b5113963e43b41ce8b6aa22317647de510f8ca643aa5a8c34d16a23c6c59a510d821a0d2c1a690d70542176c5c4510b96c214d458d51098a7e0872883c10f0d6544161a5834d220704541505101829a1e1487dc13f02c52c5e29b86670c012c561a687e106362c52589d0ff054643ec5898b1714e22c5258bc2a5162d43fe15190ff055a0a9c5388b3ea1ff43ec59d50fd86960d341a7821b002e0a8428c821ca1f70d2c1a6834f04470a6c14c8519002e088a869c34b069a2da48698b36812f025c12550f9811a02aa87bc34b069e43d62b580a3049543ce1a687e0a1e3156c1df50ef89ba03640e3477b8ef61c3a876c34d069e15340308222a1d714bc7a68f691e7542f61b590bd0e9943a6383870f0e161d3c36687bd077e02ac20a8576a1cf1194872c0570729438e049855b078143860478f64a1bf023c05745f78e1a1f042fb50dd83560f7c0d750db8bb2180286cc34d0635435e1a5834d21ab04842f282a098531ef42ba40038002000c11e8f2705110c2638786cd01550c1e2e8810b060e0a1c39787290dc21f446148132860f0c1c18481331fca17e2869c5db0535434604680aea19f192c3044fad864215647d650cd8d921c2a865c5d90cce18221bdc04d06f5432629d8372a18f11947e050c5822e0502861c53b21830eb41b950bf8fae42f63888f4ca17717647d04a71869a0c5252ec34d069e296e02a821a91ab0d1431787b291a726ec19d89f8919f23544678a5b082a234a467c41d0822233a46ac8d514ba104c53850b9886a11da2efc5e30bbd42de3178658a16b1abc7fb470381b21c0a84ac1ed01a2425427850b3817a07bc0d850b1830a191c24f50af81b603740124ff38d5a3fca856c16f0c5e0c92855c5930cd942a630e82fca14f07cc2be505783da104c82b50a5896e066a851c14d0c221182830c2790bd20b7280dc33d203516ee3d387a90fbe1f24313867f0b75413e7908025051a0be2815c4b1095e2ab254dc15908ed29de25489088f0b1844311411b823e))) (q (q (ReplayFast.packedGroup 6 0x5648cc8a9aa33b13347fb519b8d321a5c79b813ca333179417e5197808204f28cac35f06b611ba8c9c20506be17942935191851e0be28c7c39700be0bf2314cf2308e9189631486750c4946362f68656a3171314250518980c20eca8b4c47522d211ba4e8ca7b14d217cc4e851878946074423b47f78fee06628c2c5f51389460e0ac87eaa30305ec26384a0899313248074b3f967e02ba8bfd0fb0c4545f635384f0a2f70a2c7a7517982b20bf28bbc69f02d13dde7bb8fcea2eb015c2015173873635328b8c6a309663f3a8b7c28b05b945b62138460a2d711e4847516982a610f28b3c28b1f7e45960e882fca2c7128424d817f1f79118e3088462a2c31aa4278515f8d5213a20cac1e3032a058a8aec4c109413eae7d58c20a2b7103451351598c260c2c3134ff18d523fc28abc37f0b69455608e81de827f04fc0b351538ca6193c72b5151830a05f421e514f82ce04fc311514d82b20bea8a5c7df0c4122ce459840f13ad30a6614870a95eb072c23a41b78d1e1a2457a41698c521f94376816582d206dc0b25149837a06628a3c2cb08a226c2379c6a30de545164eb88b3082627828a1c9250622294a8a0c313124944fe02e8220a27b014c23b513b830a0cda89cc0611ee544de514840b149944d6514841314990e5602f846d072944ce51a8a47095a2952898cccd21a633ba897c00d002a0202896c05500a60bf25e3c6a703d613c23b3cd21225a2f1a1d2c3a50ecd44b61ce8d22979300a45e4512b822a0a72058c7170f5902b60588001015944a60bc83328a83150431351278fbe1f1a892c26d0b69448e0f781aa9677042c144470586ae1c1211cc5d304712cb659d8b2c8a0f0abc283430785860c1a824c1eb2091148e30b8522a19702347b446df80621b7a580c52b16012c460138b10a12b104c84a4ac980ba2b22852c1e721491bce19d86f2980b432c6024f2583da3c921b5c03306d53cee2968f3aa1df0d24877502b895640aa7eec4af1fb913b626b84ec9edb0d247b650b98a6a448a577c03915dd42b630b90b8a0cf0cf48564fef83e23fba786c4c71e1940b60f8906689df079c2775005898a401278fc4c720591eb60fe87ac89c3138478f512380720d9a890c83910ca0cf441143198a6a113418c494b8892252a88fc08d0ab208ea291c5250a463c8c012838708e941ce0f79072a23b0f240718402a23300f429d83a91e5d444e02b83ab1f75423e30f908ea21b176c167860691bb08fc59848cf91ba233a885c17b093d3b0e0f884fa952b3b0c1cf8c1a91bf18fc46f48f780be0e4246fc17b0862131c24f48dd91be2374207841b1529237646f88dd081a23da2b2c565079d237e20c84170816237a884c4c70879441602d81dea1ff289c2078a18a1db03642d083f6a1d307bc06e81dea1a7112c2288cea9d2b3a546028c009d2b432c74a50cf9ac20e7c6a94e959d2a3a8a865c3a1073a3b0274ac39f1d293016609839b18092b7e56f850289cb139406f81de8f371e6c3bb4ab989ae136c55c50bfa17e432c4df81291239432e098812b121942fe4808953025e258a85ec5ab0a4d41d625f83c51fea13fc0e481cd09421a3c7994f25819e10747928f9287eb034420a859b07e9418e2ed860091df07bc83a48db91b61044477500b83ce0662804c1e70335252e01a82cb12952cce167829c96272ccc4c14a838f0e1f6a474c03b20111e565418aab082623a2216c487085a2c4a0fcc1f90f2a3e143d6500980aa3f1257fc2e7053a005c57f4feb807e2e227f2cc290e8d3f1e08a804102813f16080807a973f010c7974999973e2662382c10f0ba61c127b4c193015d3d4e25b8aa49e930b9c10d4ba98d9e43e25cfcac509562b2a5ccc0a704a9013e1f8804e959f0ce45674b97807a3f240a0476d8ba60b8c14343f38eda0fca37dc6fb02c12e3e01e8b8980aa02025c2c59b08222e0635484eb16f73e7c2e04b75814e0f925b8c5db022a0b4414f4b6985ce3c6a5b2c6210a831f7c3da43799f8e2e3a027c04f0a820de24a5c5cf12963d22004c6bd00111ae635c875d16052d6e0f586a71f9e3f5c3134b51829a07ac3518feb1f9d2d3e1898f3e8ffb1a9c3fe4b4d814615ac1e7494b9fca17ea482c9051296250c25b8946929712ac258894a968f176c304425d81b209725a0cf9f0b852cfe36486b8967717647e24b37822e10e259ac05707212cce4c384a913012cc63238185066929de19e8916920f01848054905920a29dc4834b2d82363ef2595c1c920112c4e0478b12885b142c2164afd807e2bf46164b27811e155c8744afd964e11241b7803f16562bf46104b2b807e2f42593c03f008a2efa592c6930b952c8e31d849a8dbf0b140c686df1e992c860fc8794963f172c357847c962303c40584b0f811e02aa583c17b09452c0e0478557077d2c061648b51031a1f543708f4895ff0b9c1104afd8b9e04340fc87950e0e1dd4215845d08fd2be6346868715eb17fc3344af38142028c19a4a9b8c3e2a6a578c08f0aae3ca41df4aef806200ac5d4471b848a06041974239821e0ab414482391e99141e01a8321021608f438d87170e5a1c1c14485071e9929c61698a7095cf17642468fa095c300e429a836a959f0cf42fd4acd8a6a00e47a642398e521c1a04bcb5b15f22c6c0488097160e00d459b82ad04a62d942978f4d0e0e) (ReplayFast.packedGroup 6 0x45820dbc69715e609c493381b70a3735bc1128dc0836f06dc34786890b262bcc33683d107be02dc32582a32462393a0dbc68f0d12164c33485fd036e2bcc76c827504aa09c410185670a360ebc912c5450a4d2bce34b8077020a392407f83ad0b2602dc03c868f0d121a4c13a82710cd2146c2fe9029241e486c23e926d229a2bcc16a43639eae0d8a05bc275016d44960078017010102de34786890b2619a416791250d2e1a4c897831b225a020472480b722ce09c48e68254a24b164c89285b30a361a5c91281012467080c12a51258d2e01dc2c9922b0c960a8c34786890d26497c7248669224a0c6c0ac91d5075e0f7c1e88f01246348cc63d8d6f24623b4a92fc69700ee164c34786890d2619a4724902924bd49c6008801901011b26364872aa4df3fdc241526d807a466a935c39b1cd949a629c8372a4cf015492352458142455624c818695e71a3c8fb8af322a93be67ef92451df2111c677526383020cd2922c44508a233827efcccd1fbe3af2646cc8d248a3252646c44508a2323276cc1010d2d2a5654a8ed88d2f09d48148696a2bf07cc7c14bada47e2eb492c818d1926089c64d4b7b8d522dec8af5227984a35d41138dc28d2f02fc347868924c6164c0db86690bfa120c913921d04e2146c34b92658fc23932913c68f0d12164c33485fd036e02fc12a82030ace09c4349921d0a36489c89252638b261a3c344866924c602fc349921d04e20ed42a29139224a2f52931c593036e1a3c34486690bfa02fc90e82710a36498c34b8bd51e73151c10e46978d321a5c344869323560bec85e85471e720952931c68f0d1219a42fe81b70d26497c12a82010ace42f488f525f859e497a930ca9b08f9497e18d917908f94496167923aa23f151c8924dcf8aae15646e74fa99f1a3ea488f525d9b8e35e41138c2aa4b7119409150f1812643c260ec44b087e307292ccc47044e314292bc31b17a9495664b822724794156566853500724152926d24d0635494e2988d7a996732bc65c84451965409e56690272171494616f922905ad493e16f924d85ce0b72360c02b00ea1b047a6524b87be19b25eac22917a22fac1128bd48453492c114822b1a05492e69782271b3949262968d789d7714bc29a8ebaa48f151c7b94e498a8e09a47b94be397c611442238e4897c738ac2248e209787042c0868be2976b491c5da8bbb088a2f0a923d24708a2111c60e5247980611245fe5245888e35aa2fdc5d10bf5490e17d87e0a483173c2fd523f97ee35041138da8877f1d641df523d9af63f7c649523b85fa0c6a91cc13d05b9362691b8c129a1f343c1138d88a46f35841138dbc9bcb2f6c6f28deaa46b2fdc73583a11cf548ce2978d6ea3ef08148fb52318aae40028fac5e523e948be01a8bb4a45b11144d852258d1e1a2433481b7244948ae34786890cd948962fe90bca39f1aa45a04703a1261c0a290d1cf0a41456e08d843899bf337c2228ccaa26f44dc50c9225143544de89b841722b53e7e7cf85bea453045409e52278a8e149a6f2c3a11bc948962088a12a447078c82e5127a24e16f2910c3c50805487e8ec85e6a3fb0044011820523f948760e581d9020d486e05f83e68fef18bc0b787f6a43318b40b884b109111fde3fb8658a2ab455415051578a8a455a90bd20d11994856456840b1155484e2098a12a423233419f88a88f0b1ffc54d413f829a04fc3c2520f8d1e1a2426890aa8cef12e433b520d912e0cf445c46058c0a0c9a905c03d022604f2904cdb50a4d481e2fe82dca40b0ce419d896e8987130c8075203870e11da900c2c519b540de2c99036a3ff078c44b4ded995a37b41598d1ea3fb04f416a51fb8b1e149a8fcc7d30ca947de8aa8024a32b1a3c8ca8589036e3f628fac121087947ce45488cb0622221257acaf50af940de3478689206d47c601d807ca3df232c442830b116d47b62078960a3d7072427f51e98d4a232279cc5671e71479e34786890cd143fe87f88c6a3cb0a3c2f351e3826e06aa8c3c68f0d26461a8f0c33913f1477e145871aa2ab1a6434b811922a9477612280a48a370d6c28d49ff92d227fc19e8a509c0b38141568d62a3b734ec6fb82b51cf9476608b813ca3af11941d951d58a8a0e5a28dc35d0a36474e06f84028d4f1a9c52651d19dbe30841cf8ec4a39f079c0f58900a39b159c12551cb895612d45315143a286270a8e4c1f309f937d61578df4940329544b5833d1401471e70e8cad056e37b28cac5fd1b7d18a68ca86288a43248c0f189688a37146c29051c590ce21144278849104a20ec34f85ed09ba18448d451c3803a04f28dac30b2369181630290b6a1f718440a690fb0c4d46d634f81e3025617b48da51c1875a0f8a8dfc293225146f634981590b5a2a6c1ad8faf0402081417e45ad8b5a16c4349835f23263ebc10082fca37700641c951b98862179a8dbc5190a3e16d28dac14b0c2645fa877c16f21dd46ce17c82f702aa3dca0b1c6a3025212dc0b145218a4216d2382c1ff0e093fa67f48fcea36304ac8bf51af82f246b61458332a357080410282f6a2933f5c312416383c63f3c3d387a50dd23dd48a48162a3532354317833d234f1fb432b51a589b63f74316878f0f71468e25c8739a0ce0cf40b78738a17b16bc85e51a185260cca8cfc69f0bda188a275c4b5025613ac7f48160a333)) (q (ReplayFast.packedGroup 6 0x2a042f6844b15162a62546c4d9146129fe03386bd14fe11e41b88b9d09b228245184a8b96c60f4c3374a8996da0e6c5b14a7f89b2135c53f8aa4828b01cc0a24a7f89b2135c55f8067173a17b493a8ac094fb037c2034a09972a112c22789dd96c62c343cdc0451e5d1af626d84d91475019e5ce84d909b6135c03386bd1562132c54f8ab50bda2aca35ec4dd09b6135c25f83c515110516189814489cb29f454585ed151911a61cc83a707562bb45b18b83005a14c43cd442996ce11145c3406780ce0f445b14067963a2e7426c806708f2132c4f9839b16da13645ce8b1d00ce11e42728469099627cc1d084cd08ca17cc35e84288be711442228b0924162ba2033cb1d09ca11a41ec8b9d0a62137426c84db09ae250c2f9806507421f2c5958a6b0e8623c425d86b500ce3e022f9c4d909ae2c744a184e508d207445ce81bb038a19e4504811f154a10f422881610dda1f9455f85f3028a45644ee82ff232227d2504cb1d1526139423480a1079e074c0e88a0889cb2c7426e84d909ae072c0e684f5151e1394504c981080e12ec24141458d0206ec0e286790289260634983f908ed139658e84dd09b2135c27a8a8f039a11942038b9d07ae1a3c34484d909ae13d45528abf0bda19a45604469963a2a4c5ce84dd09b2135426b898108d213941e78a8f14fe003404e84cd08a2476456881de89cb260423284e503ba1a6420344e5963a26042348b9d09aa077c27283fd01ce28245534b5585fe0c2c7a789f4954f136426b8a449413119426c84d508f213cc265929b087a003c03e89f307360e8457249f394c629bc2f68a6c930310a458e8b9d0d7a11145c1474988da0fec0ef46bd824a129434084d9038206ec0e2867909ae2a9423c84cd0996298c49c8085154e260455483a102c21b9c3768f750fca06648ac8627067a27cc17f917b141110a65ce8b83161a111421486bd0e923d2a58ecb9d16aa2c725aec3a115d92d5624684dd09ae0f5c25f84c5078a2a0454c8445170e193c5aa4b1d973a137426b83d107ae12fc26283c516ce4aec54c4afb801a470a549c3cb173a137426c84d7078e2a3c2658a7f12e32a442f68a928f3f0984825479d84e2412a294c3ab21cd12f601887408787137426c80930ab60f0a25dc4dd09b2136c26b8ab106fe2a3a1b8cb9d258614e425e8b9b171a2c74289852909ba136c1b8879f07aa0f4457d8b95006212ec3268b8312e21c1c387870b0d6a1b343ce87bd257215ec2bc844f0a12106c58680ab218e00141be8b6c92e32c847f68b0d054643123cfcb730aae2d741dd43a980ae0ea23ccc017027912f69618b9d1e522c7457d80310a722e6c29484dd09b2136c26b836d06e225c40c492c9172a193425e87990f3e1ad436780af162202b40028aed01da0ddc81e8b6ca593136426b84c7099a29aa4b8cafb00622e6c4b883d116e62c9c7f68b2105460214586497195f62e6c26e84d9172a0fa425d8b83259225c41e28974a593063c8ec8b0c9e534b0c29c8b9b0a522e741ef83d5172a2dcc3268f2896bb1d3c3dd8f8b16b94b1e1668084a58b003403d4af195e217d47f64f298776155c79452c38b2214f295ac4dd09b24ad21dec4dd09b212345b987cb0e861d3c1dd83bd1736023c0498b2f95f6094459752b989b2135c95c4f8186ee2db23cdc44506d23e04214c4d909b6173c21444bb89b2136c2e7844109761e6c21452c1a24a04f225dc4d909ae193422084baa57f015c5b552bd8132009295dc64f16a54ae632684baa56f025404c8f328777137426c855707750ea61d48080a56b023c1de52b3822e0092904c35906da4822958c6af09f14abe3578804a55b174c14352ab89a249d2954c43f13614a9e20e841513a9407e2bf901e969f07a40368b4ea547018495152a5921e01b445552a38a9a0e4a950cbd118162ebc5ed853300621eb47c28f4ca53f01cc038888294cf186c23a49d193a246144e585ef14cd4a760368902a30b17b48c2529b8bc2177434d52998c2e1a6c2f084769a8f11046a34d67888a359a94bc5d70baa1a6a94ac62d095a19527c3c137027236b25a5c0d91f0d2d265a58b4903bd47ee2c091faa527166c20a85c0a5231844313480386fe200c0ec8406a51f2c3c7a08b0288c70534231509b83d2426a944c6a925114a361bf90a0a5171a9420e92890f4e1ea43ef87c90c42170e33f85c2a51307b420e84f0a50f04e406181b2a50b15841e752838a921a6a469c8d3143d4a061f483e524ff14e4797527d840209ba459c8b324fa22ac20688aca4fb106c20a89c8916722cc4e75039a0720bf293dc4cd1d8549e62268ce893fb0cec4fe4eab9d6e110c75552778bb210da8ddc51d237549d62c9866ea4e707340e980bb2246478c09c90aea4c71a3c34285caa44b0d6c912525f92c227ec19e8a2c84db09b493352498d521a8c52a5231957a2b2c2588994a3ff114482a51cf9c7a389c1cd8e2e929714cc4a54b01805e2c02564c119159118d62538634848b0914931511f8ace447a8dfc535249146660f491fe8d4f1a94353515d8c7645728c8c6192321453630f9198a047168481151398c8246fa264c63b099142b630f914ca097153489c4f0d82a642b234bc6431e190fce26e83f2836f106c82540b78d2e02dc0db827124ce44f628d8e4c836f06dc81484829db3015c89e4af3a39e) (ReplayFast.packedGroup 6 0xf0e25c90830ced0b9683a800987f22e34033800905ca3ccc20185ab06b611941bf83c3085e14ec79780110a4d10be21784e589b2285a217cb6317060e84223843f15da2c345ca803d09ea3d7c8cd43c38b4e16ac03384d909ae21d45358abd244a106c29d8537243623c2172c009171a019c2f4868109b206ec0e2867909ae0d741e1847906fe0b9443a8abf1286101c8fa90bd0a760ecc0328b55229d0f0e00483f9171a019c26c84e5078611945448a168787019c00483f909ca13641e18a1687f316bc1c5840687871b9c5b18b8d080e083c26a83a115ba2e0c5768447087e2c345ca803d09ea1d2479b8303833e04f2107c483171900265c680670bd21a0426c867909ae17641dd82e509ae19e40e281bb09b21a0403383c30bb2176c2e684d509b617cc43b8879128a0fe494b834f069a0d2c28190f715b22b545698303135e27dc507820f021e10bc096823300110fe626c84d7157e019c2ec83f88be7135c33c81c50376136434080670786176426a85f309060c0c94b83f987f226040e584ff07a22a22181c5d90bb6173426c84db069a140c56c8ad515a2043c2178a710efa2b5c39883030ed917ce26b8679038a06ec26c868100ce0f0c2ed84830be6136449046e787f22a222f9c4d9025617cc17f830b1e9e27b22f9c0670bd21a0426c81bb038a19e431187e50dda059c84d80651ebe227c7fb83d922bd0b9623c837f12862afc8508915153626b455e89f50616188c3ed871f0e660b921e1c5db0bd229ac4968a6d078645fc0958f5f12e90f0e17f830b1e9e27c21ddc0670bb2176c2e684d909b62dcc59e8b83021e10bc3bb875d07760f0c95a8b2f173502e61ae80b889cb0d7429d8f2f002202e225dc6890d0e200a251c4bf09f111a60bf80248863074c1fd84a287471ab426584f886e30e042d7840680cf019c5c640b9878e149a033cb9d09ba136426d84d700ce0e8c27280b915622a3c1b8846508021a243478abf0bda2b042c9866886e3019c1d184dd09b2135c05c8a8f09b62ac42728371173a0ef425d8b83088a11244ee43bd8802100c349819983b211da05cc067173a21cc05c819908d21004201868f03a6128a0ccc87300ce0ef4200806710e60ef454584c503310ef605c839909ca2e741d383ab16c62bb4298844b077a2e520ccc87309ca0e8c1b88b9d09b6135c0cc8abb0bda2ae20ccc35f086242f443e85ed10fd02e643983a300ce0dc426d84d7033202e41af85f30e722aec43f86e68e7313941b88b9d098a28222f9c4db09ae3ccc20081d308ca401455d40b9833221cc1d1806706e2135c2f9864306b602e47998a9303a621fc31d84a2817321cc03383a3033227cc26b80b9098a29d205cc0670d1e128c5838873074606642f98643071a27cc2728371173a135c39c841b098a23ec43f80b88e73019c43985a7074606644f984d7098a2b2a2f9c9f309b6135c2628aba83330e8c23d8067153e10141b883a309ca21cc54b84d70c860d6c2f98a93002221ac41e8f2f10420664263882a8be7019c4398a9f0c8611ac1ad840509ca0e8c1b881bb09ae1a3c58385f310d625dc50390bd0bce24bc13c812b234517ce1b883a309ca21cc5ce8067152e129454f84050c860d6c235868f160e1ce4251838d09ae106c40b80b9002220f44158f2f0332208205cc17f030607241ad802501723e0c03283730be62d8a39cc5a70d1e06ec26b887b1422265485e87391291205e34781bb09ae205c45088bb217a223c39cc5e702561ce254fc37100ce0e8c43984d706be11ec23284310802474c2d390bd10d6205c20d887a952f27cc545846508f52a2e20084030d1e41fa4f9c49b093a1a3c8434991817a0f920ccc4b9025606624b8cb271fd910160c29020833307040dd81c5067a0664202901090e70e8c3abc4d709ba289a272c3a309ba135c54083a309b6135c550875709ca0e8c033837109ae21c44398aad152618ec85e8431128f131424d475787461bae26c84d7154913961d184d909ae2a941d184dd09ae2a041b880670746139426b86eb08020d6c4388a928dd7169c347869306e2019c1d184e50dd619f433c84d710e229944398aab217a106c21888e7230e126c58384a30bce037c1c684a5130607240c1818504f247dc505906701720cf439a8f830fda0dcc32c856f07cd1bae26e84d909ae2a044388aa510e60dfc54991870dcf10c485e44e5874610a626d84d7154110161d08b5287470e8c26c84db14760e8c0338b9d080a41d426e84db09c910163568a9687470dc45ce84791516282455a8b9d06e2019c23c8a8b153e136425f84cd13e625c4202840106ea11944a38b9d09b207040dd81c5158e25144c888f30256106c0378ac302c21b9c3758f750eae19dc1d1864f06c2162c2144ab5973a0dc423c8a8b153e13643448f5f141213d425f89f312e2169c4a38ac3128a264420d812b11e62c3406f919b24da01040834947973a13642f68145128d25c626e84d912e12a7e2658a08952f13048f5915c8e7309e439c4a9388023ccc232838b03a618fc2514643a30e100231fc63f0c86149a545ca8d09ba41d45104a7f8a66110432882c72481019e53f83c509b6019c26e8a2280cf2a2c53f83c500ce0dc45ce84dd09ae2a5c26e847914122a12545ca7f078a019c1b88b9d09ba2a2c23c8a0914412a2e5ca84dd09ae)))) (q (q (q (ReplayFast.packedGroup 6 0xa9c59c90d716e2176c58c8b7f16160a6c22389b8854f2c641a887170e0e14b401c82a71e990d4658c8351165214b401c82a71e9a1c2c3de876d014e0d8404b82111726266c5ab83210ca608e410b8b8b16fe2b9c5b742a78eda029c1b0809704222e4c0ed81dd039e07541538a7116911db61a88b2915ee2c645ab86e79f5a0ab438b87071fd90d461a8803916310d465ab834f069643d45b78211172614b41a8824d15ee2c642fcc08f0aae0ab47f690010e0e1c3c3a786cd078202bc242833d217608e45bf435196ae0d3c1a590f516de0d8458582af06a2029c04b43518a5a2bdc047818d015e1b343878f4d163108465ab8b1900721db42228b7f21ae2ce43bb85d10bd214b42b783510a0607ec348834b0d160d3c3278f5d0cd21c1c38587290f7a3cec5b790f71652156419086e70f5e08444d142e385c617e23bbc2b116ad1db658c834b069a26c415182cb056a2c2c8488b3889c7138c81f41b984ce3dca07dc03d256503d607a81b901f5170e2e186268ebb0d1c0a586fe8eaf35b42278d728e930744199445b9f9e116c3c087a48e73186417d82fd051e0c72399c64123411cc62878fe68dd710747cf8f928dcf174419082848d7b1aa4944841d168116ae29785aa8d032f8c659467d861a0c4c4e24679a3ea2a6a33ac2cd063919ce08792ac8c871a4c93382fa8c470f9494283ec8be714d471345b180663e42054c0311e9a433405445ab806225c2272c20324f913567a2860a89830a3417a4431a0a606aa1dfc50306960d344ad43bb805e06340574311a3f619a20fec1fd011a1aca185c0152589083e83d87ca838b0efc85c41bb895e42020a2c6750ce6109c23084890f1e1e22033c34f0b621a6a004c4dd00ce002426c8b8d0776136c543847914b22a440a2893280cf2e341dd800909ba136c03384791445019e1dd800900ce17a434084dd09aa06ec0e286790862246c5158a21098225848d8812b05fe0c4418589bd13d2187c7a7917b05a22c1492f86ad041d130626e8009077612fc5098b8d0862019c2678fef02f60ffc342849f0c02119429d8a8888d3106c4be420fa06e083a218c47f1719060e0c18468885f00ec95e44299e5e01140d943c38382172a1ddc757001300245c642e5932a106c45041c18d561802004c3bb05ca00243448685078a10040e0846508f90666241847d06fe06621ddd07505cb002455386ad085e0bfc21483bb0d121a1c03384d90c0214ec29b8b8d09e61af423c83c31e9e47d40cc838d142e0b945b583ec885f2a9c26d84d91476002435684290776019c2f4868109b206ec0e28679171a11e4300853b1242285c8a7806505c910a626c8a48877b07cc27d43bb89b20eec52480670bb60eec35e84d9077a0bfc7a783c392420c2c4f643bd8012019c2f483bb0d7a2a3434386890bb206641bf868109b206ec0e286790c461f943768921142e45fc8a7909b0256019446288ef12cd0eee00486850d12019c2ec83c5038310042188f3283330664203400983820eec1de800909b2135c1e28aa483830f0c1de800909ae10bc2728b8d10e2070485e83c51525070626b83bd0012019c214842f0a6e201455583c500ce14dc29d84a50bd219f40e081bb09ae131c26283e713062ab405384c1067a282c1268b3089cb0d7c1ae835b0c8510be1de80090dd510a61de800909b2135c55283c3078a27cc545846517190f0e1de800908510ef60049075151900261de907500121af21dec00900ce136426d84d7156210bc1de83c313160ffc300853b0a6e0f141f143ff8bae176488543c389b6135c55d84d509722b6c1e185a7252e0ffc30043c389b6135c26c8ab10cfa07040dd8ab7157617a41e28fff13e628342ec833d0c02130429d8b74877b002426d84d7085e2aec1de80670bd21a0433e8679094a0f0c2b7865522961fca1e1c00909b6135c2178abb09b22ac403385e90cfa07040dd83c30a76201455b84a5078a131c1f3898b014e130419e8a0d07f70614202843b07f513068428fa48787019c217800909b6135c55d84d9156217a433e81c1037619e430085d9078a131c202898b141a0cf41e18940885f136426b84db00122ac403384c509b2135c26d8ab10c760f148b185d913e50ff60c283fb8c8e0cca1dec0091572002426c84db20ea2aca107c63b09821a6c0e784fe8013019c26c84d5001207340ee80df041e0ef41fd857d08f213fc53688f308362b0c2d39297162e172a1fdc4d909ae2afa1dec4d709b2002410783bd07f629ac1bf80df11e2019c2f4868109b206ec0e2867909ae250c21789f506160ff2217c5e9153647d47a782ff07f90fee26c84d7041e002406f83bd11e2019c20d8abd0b4e0fec1ffc5370b950fee0ee84d500ce136426b80df11e2106c55e85a7252e41ac30043bd8012073403384ff07f60ffc29d83d10996436c1de43ff87f600240e6857d08f2083c06f84e507fe10bc1cd808315c910be0418ae287ff0e841cf8b5e87fb01b48a743fb801207342be84ff08f2083c07380df03ba019c26a83ff07f611ac94b869b162e1974300853b09ca0f9c8f882e596ba2d8a107c2e5078a10041bf9075041d0b96349800903b20ffc23b843300ce17641af83fd1516039c07181d3162e40142178601004a14ec06283e680130024172837f24410b965c682e5090510be28a85250c01) (ReplayFast.packedGroup 6 0x215c41d833d13021ecc3f6801b03ca204405f921b07ca15bc2528658803720ec431869f11e61684009882f069224cc46a885713021ee439b906704f21fe40b7896706ba0d7c37f814712e2213c0a788351306214c25f849b0d1a006c17e4983802620bc1a4886312661a7c47985a111aa215c4c087f9107605bc4b386ff130625c418f81890c9612c48e2498391aa215c4b8884f10760cf4431907510a612c443c88489303136426e885320ea211241dc83b03c6207a41dc8f306be0d7441d840510a605c4431869f1266004c41783490b4213643fc89670dfe25c442791a5109125c61ad835f153620d40a5881e91e70d741af862f11e523562d088630d3e24cc009882f06920d741af84d703ce12dc7e787a30f561edc46a88f28b43004c417835b06ba16542d084011089259e009882f06b60d7406780d912b620424aec35b06ba21ea4add1d31089004e1388012842315bc2c38b8510b5077610881dc92b31a9406884150b3627ba4a7c2ef0441253680e905c928f233c6c4494580da2ffa4a1c6a5169d25060368ba68f43403482687a092670d6c1af86130c2220d454d884e925f21f442948bb898e214c42485ed2529004e139801290830d641ae858b07c518e67418e8b087e39aa204c6392525004e204884510b6166c40880d106b20d6c00988bb10ce1a844a081b70766210245dc013102222ec42d8409108a1054068892f1266215a4a0c1e9103d24ce265835906be2fec6078c11087e2122497c92d10a607b407c86d70f523e4c2538848925b0d741af863b128d10262d9840891e720ec316840510a510261ad835d01d2102245dc81100da207a43fcef3088e33aa43ec17b211921ee2d384008da3415c368825c8ce303a433848798c5a3f7434f85ed0f1a469a43bc3131251199633282c703b919963328c950562320a332c2af0592347224bc69b092e0b8a32fc6650cbe1a6a439ccb71c4e111c723486b85160c721d2c40d074a408a0c0c18123b9208605083ce902f102c4f0455d8aba157c34d480385820ae474447f38b22160c29347d585a60c723e2cee119aa3b2c6ae81f91bd11d5e3ab8c8e8f0b123426946058d4612dc30243439e6a0d0a22fc42708bd1e062ec843c8efb026c04e856c8eef3aec8df8d4c8de7107437940e1869e038405081de88bf05340b38f6708bd1db619f8a048e9700cc1b346e199260abc68d4435a0c60b5211ec03706cd054e1ad838502a611cc21a8526800f0c84003823c8dbf104c49b46098b4e47522fcc4d107d913560f6917c877f19541c6c7c50b790dae30f917886a312348fa434389aa3f8a18bc33321e90b8e94d843c854f1764246843c84230ad416382cb194507760ee82b3058a37f20eeccc3055a32aa0d4c16f067a066a0a1c5a7071a101a04bc7851e9d02465ab809116c2073c0ea81431616437404b818d03222bdc1ef8b8a812f025c0ee81a90a060d3c105894c83bb050c58582c5163106be4a9920512b9050e58c834b012e0d348488b3901222d840a181af17160f741ef83d117222bdc5b7852f006217e20d7c09116c2050c29d834b012e0d348488b39055a1a4434581cf03aa129427e81dd0c1206bc2ec865316fe127c5c883e107a62bdc0d88b6f0326121c4ac41dd8d221a2c85541af894a18244ed89e30bb2129c24f89de82872e4c1a58097069a424459c82ad01222d8428186910d160d3c0a18b8b07ba2e44334864f138d050e25286510cd626d4105899e812f140c0ed81dd039e075404b8b3902862c2c16681af1631050e58c80971672435c5bf81431716110c5ab8191021a0a8c28181db03ba073c0ea8035026a1b843ea8a7f17260c5c0d7c2251691050e151809116c20f7c57b8b1907ba0f445c8814316dd025e58c8211012e02445b083dd07be095204bc2a71716073c5ab821116520c841a581d5069e2c2c0d78191012d0a9e5ab821116520c8428181db03ba073c0ea82a705a60b8c5a442a797161a2c5ab821116520c84348834b172619ac3288a0484230844018824d15ed08461a7834b21ea2dbc1278b910aae0842128c08f1ed108465ab82a30a5e443c7a68b8b0e1e1c2c36687bd04223e2c5c942118a5e02445b083df15ee023c1dd85f91615050e2d58b76812f0efc4a74091854e2c640488b39007214d41088b9116ae025c1a18351055a3d3438387290e2e0234190823d0472085c2858b7f16de0a242ec848d021210f204bc1431632024459c8b5704222e441538537007214d41b0850303b607740e781d515ee025c1288b29064208e41128b7f16921764169860882872c640488b3916ae0ab415380390a6a08445c883610a06076c0ee81cf03aa192c333834315ee025c1288f4d16521c34190873d047208941a08b7f1692062408b82d302850d0e5c58b1901222ce415682a7007214d434881d51e9a4aa418c870f16fe2c2c36690bb2196128487b8b28854f2c645c982a716ae08445c8834306a3093c59443438a6a00e43a0870f0e960d0c5c587070e2e024459c821117220c8410b83d716dd0d0e225836a854f2c6457b8b5704222e441288b2901222ce401c874106421c1c38b821707b62dba048c34b069a02445c982a705460b2c8488b0a854f435c5bf8091245a2e4a048d0d716fe0d840488535069617a45b88b0b0686111c36f8b5684230d2c1a682111726)) (q (ReplayFast.packedGroup 6 0x29c2c58254833709d442241978402369c69f90b5044e25345fa402382de06a4378878d200e12fc428400390ca0814101832f02f2208c19b82050406066c416883304160cc43158849063e080419f88510962000c0118255032e0f5c1ae8cf119f630e410b871d07ba1b3467c803306010d7619f8201077e0d7438b8707159a0f7462643bf866e00c42c5830110b21b342ce86a10e1e1d041df435d8402080c6248217189d0c0619b82570402080c2c5827701da43e4055808f1b05065e424885109620cdc4168833041608046e140d3820e09da011c253063e08041018d051b1637141ec8dbb042e1c5c38383df159a36ca001c84910a212c419f882d040620cc2b78255004621c4001402390920c7c2928205004608041018cf11afa361c29783df1b0200e411c843d1b09000e101856f04aa0c7c10080031a020f7c67c852d07b233ec10b87e90e2e486c3dd8cfd06ba2032001c559040615bc12a80a7063e0814100852f0006364c1ef8d8f159a1c1c38b821707b23642001c84910a213641028203065e05ac198862b063e0cdc00184890f2e1be40cb850701a61d7440d40038ba6000c11c419b866e0c04105819a860320b4419419b840220b40cd82a306020c546cb419b840a080c19781791046080467b82031afe0c7c0cd8dab10da369c1eb83dd1b46368410b8f85159921b6424886c833721240cd886d897212c4437419b909221441028203065e15bc12a886d014e05ac0cd8871817e2112436c203040a0cbc0e983310d1e0cdc378871f0f1a2d2c400884307723cca416c2050402080c198832f0d1a45921c6c38d213120ae2b78b9890530dac23e4337905a09cc19b48158d5641aa19bc85910da20a419b44e5896a211a19bc337105a24cc27288152242164c91980a7101a215442190570dae1ea49444815905a24cc438882b083a2052438c33710a921b64148337105a24cc10180c704aa15bc2c9885910aa203420e81ed108621942cd8b810966211a415c0190402004469d8da5044e01ec5f8481588222052414c2711059209e413887510da20aa413c8711052129c4134871895612d4437486d895e21c219bc82d04e20cda409c10121820f9a28ec36b08fd13769508c2c866f081428e868504060804416868904de074c19b895b0d5a1a744068865105a24cc436884310be20cc41c84dd0b3610541a386130c5e3cc2272c20504060cbc19881d30d1e139228ec82d129a081410082030a3a13fc0e581cd2072495a28ec82d1026253400c89330a3a25c423c839707660f7c1ee923292e324cc29280230032147427c857d076a12fc0e581cd072e10f4272869308e5259e036881a90db20b4139885890d312fc1e74813926646ec139851504020044797894d1d2a21a4409886d082a36224aed259175d256e102820104061a1c34482fd03b209ba4a6c019002201ea499c0e90b661392497c0c70b1648ca496c0c7205923ce2c980c7246523562c982549093061442448bb852a0cda43ec12520c114c601b8531060d118e9488a8308c5219e53a8977096229aa431c44d088e391242dc5a90c8501fe01f807e90af12bc25c84b51581214e19e89c6909f317c73c818f1979212610282030c8e0cda422c1e51019196625b865890832cac0d5483b9a4634941f88d26906b49545da482f873a38ba412c3f11ab1207e2b7921a90231a8c7e747f98766120a230c461037a3de23d9c63d1b7d1d6673484451d011d2e0e487378d0a13fa37fc28b05a9168619e8fe08b0f031c0d944e9a3f21e92087c5d3021d0d7e118825483af075c34d428985a60502087c10f06420a24793821686bb10547b0435b87360fc43a5875916050d660bc832e84f33b7c1cd8ec484230ae4566414f85160bdc17a868d0e9105166108dc1044e35ba010c4a916a1006e66e8eb519d2111c778401384f2215c26b814f0036219c009882f06920d641ae835b108a03642c384e9004220940f38211028a0f9c42780a712e221244a6881e804324b4010835909a202f4311414589d20d7c3d1814489d3006c4338021029e0d6c496885304f2215c1ac84a5095613a4311414584f2215c40f814d0b0e006c433892d10a63f3c0a2884886bf053c1ad8587002620bc42280d904f2215c26b834906be1aea2c3c01b10ce24b4429814f02d605c441284d121650d6e1ad835d23a50d7e0a6881e84f3053c00d902910cd053e00982770036219c1ac835d0b0e0f9c408801b10ce210426588570dfe134441281e5094a004c41780cf014e03dc36b87a909da218a00dc27906be053c42b801b104a1294254892e84f309e42b7814f10ae0d641ae86ff102216841f346ff883a104c42d895d10890d7e0a7835f10ad168600d84e98176209213cc14f10ae006c41284e910fa214c254827906bf168435184d711e6004c41783490dfe0d7c3db46ff9266218a274c14f10ae1a8c00d882509d222ec43144e9894a09e40a788570d461fd41afc7ab09d109e613c885b029e215c00d882506b20d744ae88450826204405e858b07cd09e60a788570dfe129413c835f002620bc2ce8b7a8dff053c42b801b104a21f442984a904f20d641ae899086bf0d6c1ae841112b509e6009882f0b3a20440f6841d1701053e00d882506b20d7426680c707c9006e4798013105e0d241ac835d10c624cc34f85a111aa) (ReplayFast.packedGroup 6 0x9521b2c10b06c910b63a78775085919ce3948672861b0c3448c46e3821a0d9601b81350dc60d92107c0f1041d17ee29982b50bf51d6e452889f095222823a0c41314411c9e47284b311e91c7620a8a808de318443528f308beb17d425c86568da72b7c58d46d194ee240235dc03b20dd1ade825908e8cef0454168814088570434223842a8cd32cc4150465989960fa232ac05f220918fe0c28647235918de0c28647216210ec199463586b606b230ac5070359035e8d7828b066e035a15bcd43056e344a302c0e70049174e06080b30645170605e91228b3f412c79a92a28af710740f68f708aeb09cc87a45458c7619a22a1c0452189149e2a292828027004c3f9451b802647ea07dc01301f510be009842e8623004c1884515802618fa0c1c013030510c600984308a0f004c8294501802649ca275c0131f0d1396009902489af004c80f44c180264652244c0132179117e0099072877f004c857438d8026413a1aec0131f5d0d6e00990708677004c7ec4339802618da19bc0131e410c8e0098f22804b004c01242898026149a140d0cf17a109fe6878bda802300441f3427b893e188a0ebc1d503ad096623e83b4846b14b41ad4233807a0a2210bc17d1175050e073814283ef18ec8c541e78a6a494a0e3c151098100260048b7c835300245a241758026095c19b8dac82e7078c275416383c619da0a3c33f02c5037e2ec8b2c81b305d48f140d78d1a0bf2008c3ed098e0f3a001c01111e6000a00fc0df1e65004619b8011003e008a008c0112052000a00fc0030022149428a8589003e132c337831b23fa181a067c6ad0ec5008e12b8276803f000c00886ad040a08042c484cb208a13fc0e582fc8023208c101800310aa004442c83370b26095405380bf101a139479240118406000c2c482550b6e007c00881a9040a1404325833704022154411883906420ce41058d9519e615e43dd87bf0e9e1c445668d8f07aa0f7c6c88d930956438a00fc2050406000c28083370692080442a80230d56162413a8833104605cc406836b019e213410b881b10be05343fe4011828e20cc10282030006140441c81a9066e08141008235003e363414080110b3a167c42c820119ee000c32581f70b12201c0cd8daa80230814100801f1b1a09ec0d48323066e08d400880d709ae0d2406c825f0e4a071c0a5881a81b3000c2c98201066e06a406c8cf70006192c10182551b5614bc2bd87bb0f7e1d3c38890f1159a368c1ea8da0833714bc7b140d783ce208a008c147106e06a419b82050406000c280883d0466066c12c82351012192c00c82010022094c1058d8d19ee36ac140827f04f6035c7e28bd281af14bc19b820b03ee00ac7a687070e161acc3d787bd01ae01342cf86150aea3db4393854284b30cdc100820b1895066e0018203014e23520a3c855040a080c0018501028e05ce41c816f1045051e19b8147019e05cc4064147840a080c00185011072135c102820106d6000c19b834904ae080c0cd82770d56162412a80a7042e096441181e70d76051c17e9045109a131442f88510c6a211a12cc6f12012208a10bc003094a19b431d88268337000c2c982010406066a0d4c8550046000c19b8275101a080c2c48255014e1b4483688428047008c0014173800609d4011c59306b9007e1058336800705cc0118003003e0624890886504ea0d742b7883910b21a840d4848509620cea0d4c0ed077221440d48855096e079c30287f72036438c0178ba90ec106a605f8515040207cc25f923f07ca430427d401f90ca05cc01183b90006085c89084d9003e09d41ae856f10aa214412c884703520cdc42c859d04022e042088417108620fc47791d300ca206c1ba83ab06fe213428d845e842f05cc411801f042d0cee19b885910a216741df421789b209d41ae856f066e216442a88510b3a1a8412c838c835321540f5881a832f0eb47434173866e095c13b892f10462194001880d12ce0cdc40680cf1072211412b820304ee162c12a80a701e61b4c7ba81970351008e19b8257004605cc411833b003f07c400c801f017640b48ce84cd20ca1a245d98ec3020e444c10b8fba867724bc13b4217875a29f431141738006085c8908337040a080c432883910aa18bc19d86a304b220c406382550ade122413a88590b3a136442881730f221e4c3c686e90f921fb42e08655082217a442182dd05ae23bc09282ff00ca059440d44d982f6131c8594489866e095c35b42178046000c43288231072215410b8259866e095c25284a910a205ec497820c842f2194351862f0406031c12a856f216e1fd439f817310a2131c745420da16609da011c003004605bc41c4023800606248908865004608343fa8855042e1a8c0f384b71eed083600181892242219401186f7041a1cd43f68217840620e442a862f0d4642944158658841b1cfc37b87ab00060624890886500460cdc12b81f70402201c41c885520ce0c9c25b84ef214a08cc8058801042e00bc085885104ee2164076841121f2210c36283c50d6608346d1402390ca000c0c491210046065c74540238046062489084a5066e080410184bf06ba15bc1eb8da31bb621644288259077f1a841c6435d866e095c10183018eb609520cdc255020248fa011c189224220e40cd82170046065e25c88468047008c0cb42178406))) (q (q (ReplayFast.packedGroup 6 0xc2184b6787361d422eec5e50bb9266e297899a8c83176c33442938c820a4a599c5db16652d8e20a8ffc865b178c1964b618a2610f23f4c2090fd122ae0f191b08b771a942dd48798d4a3ee222fc4af10f10e36001845e84f746ac1c641a787ae22ac13d41a1834e068435d44d78b0a000c26b833b0a9d2d7e14782d496bb0c4c4654b579e9e08548c94b55858a0b1c65c4b539d5e3ad42278cc8969f378c74c8daf1d261d4474f486990d20f9a544cd0d151235722b6c0030ad92d268968aba92d325a45284b4585f246ac19b4a4b9496080417a49ed888627b47564b4192460c4c527496993820cfc4b44b3d94720cfc4b144e5a356139259cc11d03bd2cbe7068e130736383a149c29306612cb658790431ec126de00183be90a7214c4db476da40a1db2594c8090ea52c9e11991228adb0cec2b64b25813e092a4f1ceb913c63aa44194b1d864611940314b1b945a288448d89610d463f5258cc1db08ed138e271869a962f345c6ad8d551a16043c69d4b0d8d5619b2585c5a91e712c262ec82dc83af05ec0eb4b07a0960512582d04b076528268258bd483af07540eb817914112bde0f780bd020d2bb685980bd16552ba670c8ae79a8208ac5fb4ae59a8238641128da895c70a2c0c343638a5a0d8c2bb4adf807a4b0256ecc291e992b6e69589b11c45282e858843b14152b66104821d0fd3140c3f44ad786d6412c54d4ad5808a4a022b2c5cb100a159235bc6b706d52b4e1138db895072a0c48c4ad190d60c6a563c1f3020d2b0e00181b1036600f42834ac183061272348c1d50d2104d665f8e851bf239fc6318e711a7a0acc2218134957f07440528336865b0cb408e82a0957b14dc3004abb869a0cdc01281df023a0bf20adc15b03bd24ee25b8972804328bc519891d147200845184939927224ec254893e93ef2cac7bd8f8313ed2ae63dd813c956f201c300427984f23ac255ac03918752ace01b8c2e921b19f4486830f124d243648689c4875300fc1d44ab18c36153a556c28913bf186c4ef4aab844a3722486c31312192a9e2d49266954b134c3114aa18d56172c347924a90cf219c42691cb12f11a2e34586990b95264e2538992953f2fac1d08e26952f1a1c592486b85f621ac17e4a9385da0c6a548c7bb232d2a3e19b831a951b143c28c8600951333fc6a887511aad2a1e6cf8e310ea238da541c31314391d462ad809307e21d440274a8180c6060a53fc7e114ef42b423f4a7180060092536c09f00490e461bc839103bd20f61a68159107a3d3a52fc1590c3e0a2c17e49098da2242252cc8070bbe0b72525c9a305f12846022927e941f0fb4506c4bf169926664d182fc8adb15b414441538a46054c78646278d4a189a4c7c999096e12a44c7439d9c522fb41ce8e309417191c89d4a098aba1922503cd6122e6354a502c54f0511056e00a815a93ef0de41cb49f590123ef21e4c3c91e6527ce02e821a93e3268c34d49ef83ea0c6c17681de93db113441949e39066114475c455f8abe190414444e389c6186c14449e19456246c09f8a2293bf0e142a749dd895a29124edc6490d35275e25384b314951c9e39384a7095223b24e7c1eb110926e628a91b8936b1e141f349af935e11342278e2a935f38942288e56935b112c65a49a38c3a1864144499f830612820adc01d02b526460e981d902ea496c7bf498b813603aa4c1ce6b24d639ea4c0cbf71cda0e7c73d446d876611b41db494f8a96253a179c2090a06177c179855d0511102e87f840b117d25d66b08d4d07422f424b8d24d0639259e70e82cb195921464288e7c92b71ce418d439188da0e424a6c2c31a8524ce08a8024912b01448ba488392662254441813111012256095812f112924ce44488af02522272497cc470a5e3202479cfb321f123566218d0b005e43e245dc1d303b2048a455c5150ad1223e05081de90eb060c24f47538a2a126a348c69109411cf63de87528d971cf436548719426105450d41fda1f207f4362486fa42a22c2194c32904a921461658cbc902f2144437840d102d21be42889d7082e27522b4c569079d194e329857890db3b547008de91cee043c76546dda42622f2216c515094104d6086818f005e10b436e813490cb023c184485f87e24a3a42cc183079a029242acc3b1a5a063c6424851939e272420889cc909b12dc2548974909305f401247038e0613ba423c151024521161df81068df72cc48fa42b797f203c473e41dd83ba0adc643414b868e052c37d45639f9a158c1f347af89721eba421c17504dd017602e805903bd20fe208888e8857173c215420f805a083a41ec32903bd20e6856843a906f00740a04833906620dc671844b198d20de21f8441199d20ce66f8cec9063027c0ef482d86261892415c2cb23fd19560ef850710010de61bc8654904f0de483746bb86f21aea293c3790a4d18d61bc863481c30de4070455d86f2157224bc379092d0b8e1bc82e28cbf0de432f406786f2019a411c37920d1206e1bc915a901b0de494c480986f24a6a403c379252d20061bc8f3c8ffb0de487445df86f2177a3fbc37914bd046e1bc811a86b70de41ad47f386f23cb23f4c3791f851eee1bc8f368d370de434d41df86f2077a3d7c69f23191eae01d8fc48eeb3efc30045dd8a32177480c82fc86133fb401883088ec709d4455475d84c2) (ReplayFast.packedGroup 6 0x9dc0018269042a312c3008ab705261a7427981b307ca0ee420483658bba0d944d88e6a8bbb32448138e691976110c73244099402497c90b840916c515fe18e82cf063615fc13088288aff0c7416787d50636095423e836b04d20854626409f813e0c7226bc2c7240106864288d3a813f027c63581a10636423c30f815918760eb426b857f24c614f45bb8b7d000609cc2ee843d067627b4474824d0a9e2a7614483cb0ad927b662283e68aff0c6c84783ad0a7a187c5bb8c3b22d62df4001827716de15fc3588c8d04aa493c1318a048aff056430f857f05fa09a410a89ec8aff187c173828f237a30a226bc09f18d6135c54e41a183420c6c04f830b000631ac2bf8b83007623a419b8739163e09341ea88e924c62a5c001836d0676153c2b64b1f80060ebc29e833b163d2e0e18d8bf9152e00fc03d8b77225a0eb421d8b82988b095416e828b0ae92fe629e831b152e2ddc0018bf90d5e172c19d828f05b915fe0d0809f18d6135e2e485c70636000c2bf858513462ddc26b82dc846b08d45cc4a8987ae2a220d0cc6b013e09dc18d8b7d0616000c62481a097073a1c7818eef1e0231ec5808ce696df23a45c14ae388760b720d0c09f153a14f45b78c6b075e311418d924f03422b8c5c1c27716fa0c2c001803b049a0cdc0ba873906ba09ba571cc6b013e09dc85083ed141a09520d0cb7d061647041f384f5034212fc35d8ae305b92a76635809f153a0c6a5b7c2770636000c7e98b6f1706090c4d14c45813e09dc18d8b7d0616000c6358c45189300fc1b6807b066e05d402a8739140b0d74137824313462812622cc6b17f311f41d74b8396fa0c2c001803d1fa60b3419b8b4f82ea40e254ec277000616442c189a316ee0b74927828f06ba153c0094235953a409c6ab8d711aa208d46224a9d9a923a6463485ab1d6513062c484c10b952a265a7902715112a664ff8a01083a4832536d02718911d06460874114651fae75090271abd19ce54e867311f6105454c4673882210744714665807a06940cf882683030604012409f813e0c72054c1d105fa09843849018813f29b4001866500f201dc08280ff020232ac012809f03be1fac21882cd06360b840ac80a3010e0a8c080807900ee0414218818901da13641f38b37075a31ec05680a90d8a35943398d1881530c2405485331e0d1fae08280ff14da01e403b87ea94db040412a8665849e01e403b8003020a03fc080866508621eec012838d0a0e0f5c0524665849e19923f5c00306360c745368cab24711996001807900ee041407f8c6b06360c7465580250cca056461d8bf90fd647d416e4b1b80ca327c500466580f201dc00180ff020a0c746558025063604f416e82e903be028421d828b249e0a8c635839905fe164c58d83ad17062d9c3328d3a970709d40328a01193e2e0c7ef4c9f946e258c48e86a5193d2d9e5b390271cbe39846d087511bb12c6e6358b1b077a0f741d74c9f83c63cfc5174b1b81fe31ac03c80770006041418e8cab004a0c6c09e82dd05d2077c050840305160bfc58d4b679a6e342469a8cf716ce34e23afcc9319de327c61b875f19a125462ce859b12a12c6e743827500ca28044ff8edf08222c6a304c6090b9508ce03c84310f7608ca659d0271d4532ae3dd811905b919968138e6a83bb19940ee4ca996f63502635c3a9075630f618e82a3073231cc6b74c33987a31ac0c88c32987b064c0c68cca86cb30f46898c871a6a0d9469f4c8f8ef63d32646c28f240d31ce8138eb098c7198432d89f0989f16cc8ea4c4d8402312c3588a590025312e903851a94db0ba408c8a6d03bd31267528e971bc207e466240b9870202e25b6c1d116d91b7e41f841d0dbd310e1628acc86870d0c8254acb8cf211f254ec8ff1596104c54e4b39864611cc1d584768233046459c4c3b9e8a0eac54d4c2993be27b617185150d35278e2d2854e9067278c419844f13d90d960c78364971b44c46148b8c939724ac4e5812912e530e68db880693b3499c53e49d3891229f2458c55911e522b68a292a7115a104445848af915e274c20a89d8985f07bc64e4bd385620b1c68b4ba982ca07ac7f44891861a26ea443cb3521ca16bc00f483f912220fc443494b9daa3b846ae8ba9129633523bdc03917a510ae6608d411d223a0c7358b210ef610aa614d13121a6113478249f1869a27c25fdce7918e6063466b4bf9a3b22a6a5f6c0b70cbd09b64a7826d0d3514c622885308ac7145c288851f0ac50d4623e8f4f06a22a6a5f1d14114a51236246927692f312d42598978956700cc5594bd3806200d46194bb382f22c925cdcb9b21e92ea666a8c71031a39da5cec9b507d92e6e1fe8b4c90d321a41f641d783de06cc0d581d50cbe075a4cad027089635ca3cace67204e34f238ec7951182107438e497d9d5e409c6b645238a4636d400948a392fa228c209899497333a7c8138d5c972b12242034b938d1a1a3c2a74b918516292a5c6cebd089e3ada5c5c28b06661a344354b87897e13cc5c2cf9b0fd12e0e8138c8c9703268c2724b7f9e8a47d435b4b7d801e3f223abc757204e2d4a5bdcb7b058a0ab46544b7b9bf60acc6604b779fa62dba26bc2e70bbe135a5bac7ad1e56438a5b9c2c7204d2dbe185803d00f6139433a912c96db072c0d5498f89ce263a107c3a1041d17d619f85f48863)) (q (ReplayFast.packedGroup 6 0x37f2476c96908322baa418c09b1061239644e88e5096223b2417ce27105e2faa5a7c4cb20bd2d261478588967b3ef43404b2787020e2c23d4811a2a639743288e548d4723342098a2c89d31a8c2748810963f42b423d4b1b8ab2264a163c2c71c552bae9088896950309b44dd49af83a2074c54049ad935e32bc4d68cb88dbb1b7450c45619eae0d9a260c0030d56130217bc2f705ea268c0ec8561157d2b6e0ec8abe9527104c92f4a8f8e4e239a544d0ad08f90ac615882c9194129be3ed8620941f348c6838d2719ea1d446924245848a0cc41488335004a07440e98062818309cc82540b3818202cc2724a0d9b9a38446cb8e130ea2383a4f6c2a315b5264e2978aeb1e9925f648e8313146d259e5ae888492130c4418986d091ef0b5c88182de86d314b47f28368910f3b7419f813290a303ac3dd46d18da224a22e4c0170b910a0e951828290071abc80a43a5874a3d423ccc53b21b51d561c380628e9334bc8138e268c7b34ac8138e22871f268c17d4283a15a0e3c47b854905f503a62d980e88217042c141461d9dbe30841d08eb08ad315a413745d99c9a123e2478d6e81d303a41374569a15a07647bf861d05f50bce10a82f2813302642b445c9802a061c02e45c780161e622c4c9a305ed15fe2968e5886870d0c1da449580da07a44ac44919e9e182a247c22b18410fd61fa80d10ea911c625888f088573d14305846f08e2152c89f43a5900634f415e8d7286cb259c68f429f82320a7a19fc8570966264a188c96d14060cf452b42b3967a26fa136ca1f067e257a086c10b021a381a11ac08f1bcd027e86c809e84670fb41f384910ad1075e850862281af24244b6846312c9027e06b809f21920c7406b82cf05460c6c04f808304e2040489781d70466095411a85170c3a2a34125912d0d5a459c31e826c846b020c080901906d611fc87283bd214e09e4344823514fa2832119c2a3010609c4938824f0a6e08cc29b80830c02146480c836b08fe43941de82791511075e18e80d7059e1f5418d809f010609c4080927103ae095415985ff016e0fb490d86630cba15ac4f842b387da486c87a8b9b078a30bc26941d781ae0c7418d809f24e2020c29b81d7046702dc42841d781ae14dc04f808324e209d418d831d05460b3c24181d704e21adc07f8101224a1804358851918721ce4872922123a6074413c83d7164e0d920ebc2710202412c933901904f229f428785170a32180463182b304a9035e18e831b013e020c08280ff225e49c417f81d7007a0b345c78a8f16920dac39c90a90d0e1a34188912f24e2449401e802500ae0494041827102022b7c23f80d71eaa08cc1d282788467020c13a8065046628520ebc31d03ae0b72204ceb1136235ba0ebc31d0636027c17582e905ce45bc0418271020244bc0eb803f074b0dcc93f85112081075e041916f04e204040eb825521ea486a0ebc08301fe04140ef828f22de449489783a503ae0ef493d8187091e124c7a2801b110e10aa0ebc593010609d407f8101224a44bc93886b10aba09d400981d7030e12541f283c50811125624a857f0a4e48820ebc59103ae06cc8849225003610ae13c8a14874b020c24183a50d5a2fb47fb43a588fe1174241808301fe04140ef827504e20404892912f24e201942c48ff703661a241d2413392c604cc51c43a5830e0f94009907522aa153c4198375085628044d38a15074a497a2c4c48309e612fc241808301fe04140ef9125225e3d7c0c3457f84ea102689b8ede86cb219c4be42339232286c50f8a190d4212cc5d441c1894e12cc53740a980222e7204fc0a904ea027c635831b063a0b3c119824f03820ebc01f83648383093c18e82cf063609cc13a830b152e498c89681c108fa1abc2e5826d239a1d2417e41c198760dac2ec90190fd2143c0e04233813e02a418e82cf063609d4119825500760d9603d8a97225908ce29b85890b8e172455b41a7941e0f9a054c09f034e0c6c18e8233049e03fc080810500ee0b3c151807918d609c4054840906ca31ac0d380ff020a01e418d809f063a0b3c119827100ee02a4204824f075a486a204c0031736028c53e869316910d966b78edf1e0231ec2d58ed285672e6c11a40a9820a03fc1778a930152077a119c1a70202095404f857f00060c74167831b034e01e407f810104e208cc85383bd05661a1c1eb8abf05f908ce0d3827118d6040407f810500ee01e418d831d013e000c204857f22d608cc16787d507320bfc1d680df0a6e0a8c2c9860118720a4c2798365163632448138eab199915fe0d3810104aa31ac0d380ff020a01dc03c831b013e000c20482710a6e164c3588c390c010ace29b80770565102653e86931c92447455d42b39c92406428b851918c61802131cdf7056632f20d3c09f18d6000c1858b7d04ee0c6c18e82cf0812069c2bf826304c20ebc01f853b140a2a3c39c457f80060c2c5be8277063a0b3c18d83af007e01ec547817500aa40e2204c31b007623a41268a8f169d069e1d6809f18d609dc18e82cf0faa0c6c850830b073215fc23c81a7049e090c43441a796fa4444151827721420c2c00182550a6e10244f685190bfa1ce414981d10396069c0d58b1f16ce2c5c8138e62963f280492f9217082a32cc58b49ed8a6e0d7430088518b02318a204c2550a6e15bc5be91110546) (ReplayFast.packedGroup 6 0x13ac0ef83d7157d13ae28084eb04ed177e91e8bb507663df41138c9683af164c04f831b069a075c16e924f051e0a3412980470006093c1d985df04ee210c2c8835c8bbf000c1298271077e2b1c23e86b10bbd075e18d80d3013e0b342e3874b04ee0ecc001824f03ae11e42798c4f0b22160c1eb89f11e6a3e5c1cb41d788fa075c269474b81a6027c138800304a61d2c23c84f5076627dc90e904b21511d2e23e84d303ae0eca2f1c5e311c119d619b82fc8cd7261420d889c8b1f079c2998ebc88d7236453c841514c1085648c895f143a46d44f341d78b2211ac1c289b90025034e10a81d701a63b0a27ecb851ee5118e3ac8b090e95034e12981d7036619d412981d7036608540f881b11e2e3c6404f800303e20c7418d81390a0e118c23f836b0426034a231c4ff0d0e462417e420d863a0c6c09c820d05f9075e18e81d708c6085404f824f04a613f4166804706361784173828d0d5a19ac8e4868f0ffd13f6127821503ae13f4231831b0b1e04cc74344fd86620cbc34281c909f9163e001824f0b1e1ab433591c9067207767cb827683af075c18e40e9a2be03a413b41d783ae118c04f81dd0bc11ffe42182768d471ffc74545e1859a2e7418d41dd83ae0b342318215013e093c12986ad0cd61a3c27f8ff7039a09dc1378f7d07663a544958973128223420ebc46303ae02140ee89be83af085412786710bc2118c09982dd0b8e2bec1518463042a027c18d834d03ae48d47fb8a151d1609dc23c83b3189e1a8c3ffce6b1d064aa46a046a390123f020ebc2530d0e1a1491a8a150766075c2f38003247e153400941d783ae11e41d98fc10a323fd41cb463b98322f945fa8bd9021e3022231c24f08c618ec3ff8b668c770b345c64463863a118c77d8f0308963ac2231c63b042a027c12782530d462654231474b9a8e353a231c2dd0b8e2bec17f831b03ae118c338c3310e960cba231c6710c72265c23c8462932b265418d49978da201cc3f54995849e2cc4351863b042a027c17f8995132e11fc231c6390622280436886a507660dd423180d70972290a4cbc47906d62a6c83a92a2932b0b742e3809f132a11fc7e0851920ea3d0a4cac09f08f2119474a87eb92be12e450f46a386361a8c16e85c715f6094c0eb89948eb335dc6b38d4a83af045c7d084390a3211941b581d71ee51a8e31d809f0fd62ffc3518758932b3c1475b84451de51a8e1278b310da201cc35147598eb23a324a2c6d100e601b445e47eb85ba171c1518215013e41d43f5847f1f8214647a147eb813e119474a86a31a7e409c73446a39e0a3adc5b98d748c770854356866b0c7617848fa92c7106519c660e8bfd0882300a2f0c2150d5a19ac2c780030672093c2f0831a8c3f19c413b45e19f2e3fdc13b44e993fa28e210ac215063910261378276842b08542748408895312a453144098546102210ac5e109d208541668b53089649e210ac2a30bc213a412782dd0b26085409b813904a6093c27485e1042a3c5c001831b0d62187c12784e90bc2085404f814506360d3435884e90bc2027c35189950732241c7d546a393ea10e413484d904ed187e1a68f450c3e423c1b58061043e009428384970149085610a8997096a12cc4b742159d12112c733420d8006086410a8507041918ae3438b768bc313a477d45bb966247d4198832f0bc24542274c59304a62a3c78b809f15ee000c2c885830636268c4a28253151e06cc5288aa50b7615bc13b8213042a09a4009831d08fa120c35882a3250e26e41cc928d13e2141c31581b103c2275c3f586a311f217b42744ac5883a2b124a2c253151e3c5c04f8af7000616442c1831b13462a3c12981b314a22a9410485030b76027c13b821504d2004c23e86b11372202449188c713ba25125aec17b09392a961668f0e94a3094c5478f171e3206cc2c18591013e000c127831b13460bf416687ff022a05040068aed04ee03a4137868f2216188a4eec9dd14a12a3e2dd809f049e094c5478271154a412c3fc4aa5863a2a94414c8290635265e4ff8b3110ae26364cb84ad13192a9600182cd16de0a3c146804710660ba4009843d1f7a0efc241838500c621640124a8f8b06164404f8003049e094c13b831d151e0c6c4d182e7249e085423e848315f6004c94689b915492a3e001831b08fa05641b58739059a0a341ae8047108516ee2c985ba927343f45ae45bb863611f4241831d013e15bc2dd859107320a8c04f800304a60bfc0d98f17024a0b3457b8a3306d609dc924928d042a1a5c38e87eb151e2e0c49c45bb86360bfc51a8a37173a0b341b585bb04e22c122ddc8c1146610742dd9288973b45bc9278133247d2e0e036904896ef1a3434984e296df0b3437d883296cf021441947ffa3ea2cc43ff45df8b060e148ab85df00252d7610e89f3065a1fa208fc11f24892c26225843f1ad52bae6b28d0d1aae043c68c49c1a1a202bc0478dda937b35cc8138eb492f72f4c70248a19146228420a897a8d2b1a34349869509c52676850860b01d119c6074860b0ce126564ca8eb508823a9a37dc6fb21a9186e8fa8b090879135e30d80128343068426b8d630592322a4b4d027180115de5158313123515862b0857691bf08ac6ba47038aae264a34bc69711be0a22161c9c1138e254c4de870313390aae4b482c30556328a4b4ccc30552))))) (q (q (q (ReplayFast.packedGroup 6 0x308c0788c7c843f0394166802106de160c49585930d62093c10f813d0d46192629c800305120f4c2e3813d23b23bd4089849d0c92024429383b4843f093c149821f1d0d0396010836f0b0624ac2c983d3049e094c001853901ca1a4c34786991dbe0eb41d382590b1e16d478c900f10b116d68ec813d0222239a2c7c68f0d260b3428c8f0d0bce208c78b86bf080600942da826916390396166802106de160c49585930d62093c12980030a7203941d683a704b2073e34a81cf0512153c02387e8839f3c3409e8f19101a07540e781b081cb0b34010836f0b0624ac2c983d3049e094c0018539110e163c1498331065e1c6c1448113004a039413b488785460dbc12782530a7204dc78c8f170d7e148c216886c8d7f05dc052458f8d220a2429f86bf090a3e842c746bf9b963b2c6f48d5d1dc238041aa855b21c614cc2e886be8d231ac43488e77110e27fa2c7cedd18e239dc2c7819316251a4628c8691165124ae1ee8020856f0adc63348f191e2113c2208cd291db23b4540484f92c628c42588a388cbf3cd4825865e81af035c2448f3288d3103c23447eb8fd6213a224c8f11dae112466b48f199b63b6c2218ee691b7339477f84491dd920fe3a9849d0432060a3b6c76d107d10b659b817b08591db63398727118e2d4446d47278e4e1db22c7cedd1dc2110476a41e78b1e079c6a648e78d6211f45bb847691b3035c20348238d1e1a4c166921e8793009406b83c8872b0e5446441ab904606aa217c0d7085e100a468c1cd0af922763568ff690b33e8423b48538b923dca41bceeb1d7a0e846164835a30a271a419c4bf135e127a404c1cd09fd034e30880d28fff36d48b4862903b2055c42c4395872a231a02dc05b01d51fae0c881931869098e13182c5055a329a083c06d020d1e5603689588edb239c47d84ad11e11d660f884cd20ed1d2e0168037176112a62548a688dc70bac2e3422385ce088a351c113065d197e201840101ce491a216cfc1166e14642164605856606bc2dd88328bef1c6c33a45dd8636000c127829305160cc402380128a93287c4fc833d12bd13de2cd925e89e730b41138dc887170abc64541af87161db40d743958822107445f438b90a606ba11bc4b70962291210fca0113fe107490b41dd882a289a0ebc83f126a10544a441238b3a1eda074c41d131d038e4a88ff081af038c302406789120e2a023c1dd06350086010809f049e094c02385930a6e18047d1830505a60a8c86d910d0c3a0edc09183d70eb1011e06b8021049e019c2c1809f04a617a429b910d060a436c54682d30c023e8c11b85d50bae0a8c0019117100e120c7af80471d2a0e5410f923a808f011c001812307ae13d4074827704d248fc4af895d03ae063464942378006011c35884f701d213cc0d9868905460bfc13b81231d2a48d44c8831104de189410487e70e2a2514117412383661a8c09987eb10fe30cc4af40e9a43a2cac091884481af000c010853700ce18042eb8583013e2a341d98253221a436c18282a305a6093c7d180d7043e20a423c80e906360e5c0aa873883af409c7848d89046e075a28dc4111135035e1d9837507320bfc34e86b108f213cc0d980d702661a8a06bc1b3192217748138c3301ad019e0108067063a198432d86670a6e443400185fd0a361fa424184ff039642a418d40678042198432d809f0006094c1d980670a3617f418e40678a92149c033911487170e2c55844738d2a11ca2efd0cd1e990c8e4bd91da85d706940cf81de85d3003441b402180420c7211bc2370642343c5eb423797ba363c1138d1483af041c92c8d0f01e2023447985050ab6083c74d410792d22f42069c6a5224e189a011c19f02720c8c0ef402181a6027c127825305d200841eb810700460a8c13b8257142a3a1c63d89751bca2bbc2c789b11e9a0234383870f0e1a1c5c36687c10f5a08ec11b90d11d3a142c567402384a6027c00185df020e164c17482a3049e008a083cc3d00430ba4069809f049e094c010859307ae0a8c0018023099a177c50a82771d2a3cd42cf8946804728544ba92351bca2bbc2c78f4d136204cc383870f063e1c5c366810718da008c7d8410781da43e4636402185d2034c12782530732041c0eb859307ae1334263818900060bfc13b8257069e3cd438e85f7024a0bac01045f785460b7453691f5191635143718d5a8bc32f2c0788c40820f027c0018253020e0c6c04f82e90b2617843a542eb833e04e4275832305d5177e2808af6820f07bc28081068647029419142ed8a6617dc7a642e985da0ba427ec09f02890bb606985df0412140c17482a3013e093c18d924f05ce0bbc17684fd0cbe0f5c25f859f211e3a5459b87598f2a31cc575465f80060bac151861d137a197c3ca42eb834a0baa32fc4d316620c442f68a1e89fb08242818bed0cbe09a413b42eb833e13ac0ef42e98bbe034c04f824f09fa1ffc174847f08ca20d2174c7ff05ba202417482eb090611fc23b84bf23e913f62c985df01a6093c27e8759249913f627e82dd249e202637d8ef889fb0c6c241847f0b8e13cc27e8a9b07ae167a27ec2090a0616ec08b84bf05c609a427e47ff859a147628e831a8bbf177c61e421f8c16087c4f845df81a6075c3ac82dd0bbe133423e45df813e0ecc23285de8eb3000c1278253034a067c09c831b069a) (q (ReplayFast.packedGroup 6 0xf5c13b8f350b22160c2c983dd00460e6426380d881cb0e6448682b7042a22b407240d98d62008413b8003074a2e6431e88ad0fc2036416b41cf8b6606a61c183c8829710b42898fc081df031c8cb4023839e000c011806705be0b5c0ba8fcb17aa0ecc2a684690c1503661a7828f05e6268c0a7835d13b5008e1278253004611e427381cf0732000c0c481f1099a3d7c06c8587250e41940d882c9205a1a240928b3702d605dc1c1827700ce09bc9428fd31fc6084c3f081a91c7a03bc729814b15d2317407880ad0d8e1b343b8870f083e20ec25e8e5a82972fbc2208be881df247462e88c103d201b4077814b13d50e0e1c188d888d30a3c009417586de4942011c5930d62019c2c8858300460eac0e782d7000609dc1278175051e0bcc912856888c7268c14e40238046073c03382df05ae045409e8fcb06de0eca17cc8a31142107417c44378522064c0c88c3085f3228c28d88a0846b37447198e131c72043c6f740af962e31d4057808d046902be01880af0d8a1c5c11d8dea8047073c23e80230b0e031c78c8f17250e019c16b81370b061644001847d0b261ac434a80c7049e09dc17c86bf08be009437d920285f311f413b834f049e160c2c880030b261ac434a82f908ee1bec2f285ad092d0be60019113070a004c147817480470f5c03380c705be0694001824f04ee13ac1a780228593141c0d842998fd62fea148ccad1c2e063c62a41cf8b260a441ee83e1074e0f4c14c81cf00ce0b244868587042a38f407488af106a387214cc00308fa0a64033890d04ee085417c8e3c8593427c042811303e206c214cd09f0a86044478684d708ed0a4616480210b260e64129829908f202145cb890d03e213348169077166e1d24148846315d10a6612782c9004216442c9800304ee11cc04286b104ee24341cc8003053210dc234899d115911ce2c986b1049e00842c88f0b010a0a6614c8a8905e709a41794299822a0a62235cf131c55118e27484631e260b1a234cd27204e387a21bcf4f08f90a6689585e305310b2601085930732093c12982150592243421b820d1a3e409c70642c9804208540108399121a09dc07282c9115910de26681b285f34284456429d95b60be214dd1f5086e10f41b582670235047614e829b023a3eda22fcadb0d7e40ec01243658a3218648d942c9a51a11f210ac2c9042a0d944a68c8686cb0af415d8c9485930d945aa8d330592321221cc6870d290e265828bd485830ebc1db80571de907e67e581f8856f04ec1db42b39a3e415470642ab847e16ea148cf151c2d087e2af8334842b0afc15c82c1198508360d782b30b761a020fcc5c704422f520f0cd1f195a373470e81f91c21076e15591c682eb182c5ea40e599623904693882b1c3d024601f8afd1835019e001802104a60244033902d03e20f4c1ee927b1ebe161c78c81b10d0e1a140228113063a4a0416684790872179c106801280cf0c7407280210a72094c127809107a60f740ba81db08fe027c92681e1247e164c001821f0526004c033916f042a0a445d38389056e23021c4c41b081e01bc49b42b7910a2324095875e852311a444d840d1191085623582151429087e2a48a010836485a0f0c175249a027c6c441db89f613e40e68689063a4934204417580420f741e980e504a62b52074c085056620d44e38953097242fc67640e5863a024412782530006008429c82a30b260f4c07483ad074e11e41ee858306de087c18d834d13462b6c13b85dd04ae03940ed81e105fa1ce414681751409078613b82ff04ce493409291d9027a1eec0f08e8b0522239415b88cb23d223342f684ad097244044c442b7911a24a4445889308be22020edc2b705fa10ec0ed42b7a49a476441f4291856e08dc220884e846f2fcc0788c60843f00841e983dd0546093c12982770bba095c11b848501ca39f46ee8e6f1a76087c0fc91d9197908de0728ddd16ea39ba10fce791cfa39bc73a8441090e28c20edc83317261d4a0e7c40108061a2440440e980420f4c048824f04a6000c29c83dd0b060dbc27d84f9039207343438689014a3ccc0748153043d03a604f827704de3f8c1da40e58da2485c03684dc81230084048824f0a723cbc1e9804504ee095c79a88cf09061f1206bc3810b5e1002048c31d01ca00842c185930d6214e404883a705ba000c23e924d01d2035c1ae827681d31a545568a590bca2c62048c0e50042160c29c809105ba000c04f83b5244a035e147831a81230394129892b0042160c2c9824f05ba06cc1b786b107a6000c29c809f039e0ed40ed843b01220a4c598829101ae19cc1c4872701d208dc450438991b61c720edc695070a087c8c98a5903b611ca048c43b01222964144852707122b047cd41cf85ba06cc1b786b107a614e40e78695043e0a4c348421f85120e143ff41cf8876252c76e8ee10ca239da072c31d00420dbc2c1892b0b261ac41e9824f04a6000c29c82cd01ca0eb41d3847d039e1a3c34c858f0b6a3c648078fa111cd073e00181ce81cb0b34010836f0b0624ac2c983d3049e094c001853901ca1a4c347821f026e3c6478b809f0d7e0ed42919225085a179a10fc6b10d1e0b3419888230c910396072812500420dbc495859307a6093c12980030a720bfc10f81371e323c5c79986bf11f2148c2168b5d013e19cc38e876d0bda) (ReplayFast.packedGroup 6 0x1dc03c81c7004a477c09b8431922e0c4c501413780f20bfc3f0890d038e000c09b90ad04ea2f8c1a284310d4a0c4c43b8009123e18bc30884d912fa17b45b244d98b2a166c0d48576886309c43f0890d00f20bfc0e38077000600948ef8137215a040408286510caa0c442188fc1020201dc082897d1586290426c84cd149211f42138eee8cab0bfc5724137800624343f082ff026e147c2898b48826f164c09b82498202095209bc07905fe1f8448681c700ee009405b8101014604dc127824907ce0ea432a854f051217fc928465595f2268a328c28f06c911ce16b82df24a20bc42398ac285df1a3434387e905dd18ae13880228b8b106c60944af829a078c257865102561712237c62b08dd17e629c90c08ba701545b5458f8046020a0d5c655100207440d544d18b1600821ffc0c70b260ffc2fc424184823932174c1db05630ac46fa8cb8812f42b4825809684870ba47e84241921a04de26881368273000c2e98b6c826f161c063859309a219bc1688255213a17fc2fe813702720ffc120827121ea0faa120c59304aa48ac822800320be09dc120826104860094144854f00ae2f522b5c1ef00f201dc21843ff8b26031c2c792ab0a76000c02280c709a2483c79790451e2e3c6433b909d07d209542b590f504c20bf434a9119074e0ffc5a681a9026e138618a8bd487ff14ec0228f2f09a213841ff920920a11a56203854f169a0ffc7e6469197722eac60b8b011829102612684088d032c54332467d8d56172a33cc47d1c99187e289850f15fd12ee30f84ba8ce7291c49088c514921254512465182e23f6a324c871117918f613a80828c771ea40e18ffa897711e41bf84bb11a2101a0dfc6110c5a109c85187890f161e3c3da81bf1ef1187e1bf85e78d121a4c23c8af487cb0f141f2908901ae0db428a45e38ef62aca2eec275226d175678e8e4a854f046c15345b58bda45248b845ad90721bea2c7c4d1036516260e484a08ad3015c84b42ef85de08722afc4831841148e7fb82588a3707bc0d88137027211ca283c3e107be19ba275c0bd072d13a64128d52872f07bc4204393872611e41cb44dd8a72008226dcec9073e30b2224c8f10891135e23e91d70905125e5a6832e88e726dc175438b95023efc1c589ba88d312cc208897e84df14bc13744639d9e35a463b85ab1ded117e8e78225140d110e33c8f4e886b14ec3cd421f8006087a216ce2510c632d21c0c3811ca50e5629d910c823b176c08e438ba3c2257a1aec2251b610ade5bd86e1195109ae1358e5284df35e42958d7a84d735d41128dc284c7098c68b838b1a7508de38d81ae846b08d40f488c68277199409d4235839e248a0fcc5a513bd07761ca9135083a07720e7c1ed139d025604a80ea831f110c710415b843209ea09fc69f027d043e7a2918e81c30cbc38d88488137092c592809b02b502be135898a8047093c12980e10b26162c2c8802107ba0f4c1b78023015e0c1416990db221a09dc08784f9013e1a241a1826e821f09dc79a830505a606cc3008fa321b6000c5468753021e1c7433982f91532073a087c1b30532036477140af8b16094c07080210b260eb488b83dd00460c1416981b3049e16443008fa321b6000c1e98a8d0ea60a8c88685e906de0bfc2b782771e6a043c23c831b15b61ce41348ab70d3a02bc0fc8235198208dc0c78c64846b0c443688a01242e4664036895913c107e6745863b03c31b440369216815f162c13b825704a63c2401083dd03660a8c1e98593049e0a6458b80af0a0a3d3438786cd03c2270462f41e18da2485c0368c12821f09dc88b86011f46436c0018a8d0ea61ac455b8269021e48fa0e7c4b91d15043e0998a0113fe485c0f086ea820f10d416f40e186ba094c12780230a6e164c2c580e107ba0f4c83182d506de000c30085d5053a436c546875305461f8430f8235020e07e43f0927b075a2ba46f98dd51c8e043c71a41078e3a394c39382b713b903862c1858b0b26008c29b835d04a6093c3008fa30a6e418c16a860105460e640018277085a03847e58ae90da2041c90b40e1899a04dc09c8f1903e20ffc1f281cf01c24a12216c277069e14dc30085d520c6436c1cc80030d622adc13485890fc218f423e8bd5061600f459c43a59c7a304c1158d608047162c011438191be30921aec58b0b260c14011426f84de22ec421433f875a2f52181c381172908de4b1896f088612b411b889e85e7164c18242c9926224f420a8888858f2a144758415155d0b0657d885102790ade25384b31589084e0229250841b0ae416341e189ce0cfa089c113060505d605d8c2e82a70814499414b8a26054a074c4db0de103965ab90ac81b32c4c19f898c8047019c072824f04a60364011800305be0b5c08a80e906de0f4c0ba927b1e2e3c6435f8523004a052c82381e1000609dc22f87e083c338ec7218e4b1ca2110438e40e981ca0b7c01182c081cb0c7407283d306de093c12985910b06008c00180e90a8602140a0927b022a3c2c231886d0c3e22b2074c21501b2161c07283d3049e164c13b890d04ae03a40f040e584a60364011839900420b042c382150eae24444ab867d10aa0a4482a8c3281b30f741eb80230b2609dc127802104ae036493d8213010a243410681e081b30f5c13b8f3507ba008401180d901ca084e16082de81b3))) (q (q (ReplayFast.packedGroup 6 0x16762818831049516560f490308b1f412c9238a7c82b7152c0ad458584ea163a2b5ce950ac3412c6c442958bfa17fc144400f801e0a545a240df8a06119406f455d81a2497a103c2ad040d15061f8804e86b70d6c01142a585720a9415d8c828a4b28542078a208693000490e41238692048a13ec355011e1ae20f1c1e3233224020fec8f304fa07f2281c5250a06082486c8bd48a4b027c36945058cba198c3f4436584020cec2d483651615044e0808c5d0da60004892912f24e203fc08280ed0a4a093c1f683e70a0a00f408945059a5e389c3698cb7228e396c28282a710e626c2292cd2f0be6389c0198dd5011a43e483e86cf239e39343a6911315c232dc22888731cb611948884505996e34bc1628ae489bb412c4ec44db82822b7a26cc055171e000477a4473868e184c2a04471a3ce19f2235c6d1025604ca21ec00100f510e694e889886b709d401043418d960d02002c0f1004e1b0c3678075000a3d92003c7170e52001a102c3a10f95001e2e880068053081464580291799044e089835a84bf167412f433985120ce42ae866c886f1f043f7443185ce2cca1abc52f1e99052e28f814a82fb0d5c0be435d8c32479200cc01906b906e602c81b8846b0d842f141cf839e08d2057c059015d0d362c284dc848b000c12240a990d202a214dc34d053510be01d842e873f000c2fb43838a5a15820a5c52502950d760058382869f237c729434b8a6e318a190c4cb170d0bde265927485eb27344e4881708261d8a174c3470d3e184c34142b38c761dfa14ec6a50d4229ea0f1c1e303ca2212148c4db1dd509ee717839f17d509962208bba8493056418d4241886e0a4462d818d196908de21c8480845b00042ee407d807e0eb403e420b87c20082102c02b006a2ee2101ca19083a286a0ffc35d1a9907566b085351d4506c690b89ff083215220d6c5af003e035c04141ab8d5e1822027d0f11e82013a0d2c0f110bd068e151831c833f21bc207841913a906760e981cd0359066e1698483010a133c1824183931e48c20c0c4b708e105f60ff910682ef38fc5438dd682ab055417a415182a211ac72b415182a239142228e2482a33c4c2208e2082830544080814082a30544041802304aa068c0ce81770d750546127824d02fa05441f6414182fa05441f6817d1e3200f40008b8903de3ed45b882f5036207540a887e1028105f6001819f034a05f43408001224a44bc369835a82fb09d4041830b0cca0d3c1a5802307fe09544d9824a82a300f421a800100f6014c028815105d60f740bbc68b1629054601e8435000201ec0298fd30cee0bd4028830b2232430c0a889150046000c1f49263152e18a482887e122162d340be4151807a10d4000807b00a23f4c29d911921862c5409b83e904ee090412a82650d2a1a1c55b41419e323c5c001803d028207c4761902d09fe1eec0ef91130d1205dc46c86228283054409b8f19007a449404080830ffa05ec85d81410baa27b20a8c483026f000401140ab9022387470b864d1c35028e12683348003027c0004079830610f203bc2ad204d013e01890f88003054409b8d9d026e040462e804f026e37cc000824f026e37540a88ae5011a04dc0768399064201dc713803320fa1414479407780f20404000804f02a2000c29c82f700ee000c13880e11342082c4f2400180020eb409b8e4c800304dc0808c5d026e041407f807700f203b41cc80ab0406028c0008087011e00940c0857f06ce1d3436780ad03361eec70c818d196d066e87b8b42830304dc71340a381da028a055c0ed0156028e0518e26815702346ea40a38afe41f2027c10501fe03b40808137009e0ea403c80770da6081408c80250756021c1cc8c5d1c4e0604695404f8336054409b807700f20e6471e80ff020a040407682050da6317408c8025010e028c697803101561b1435a8d9d1c5e013c71a419b82a204dc03b8079073209240cd83ad033638f46cc8dd51c5e1d441e98e348337389c07f8105020203b43698119040a009462e80871a5e0606019907b21710546116810100ee041472480ff04e240642a585190a2e143c52d8a5d040204dc03c839904f609540c080e11e9e292c5a28151033606ac2b58237053e2cf414e429f8a2e143c6318730846f37b41748c63046d0a761598593035d066e03c807701fe04140808a5d04e2296c80c851904f60604116854b0539060610081190336060414f429d84aa08041e9829c84f708b4080825500f2041413890190a9601dc52d827b003a29742c98472845b04141388a5b040201e407f8a5d00ee406438481df066e028c127850f026e204c726419b84020464178888f004905f670a8e4f1ba634ac62c86e71be104de17f8101020a03fc03b807921e61f844868137041205f40cd831309b215dc13889a92032412c5a5854b0e4a09ec00e843114820534116896d07fe11ce5468472845b078c877419b84ea2f8c49380090d4a207440c807900ee03fc082813702fa0d141048003121a1f8487982ff00ca09c4328890b2032412c2ce850f0a7e152c181827b0aee10c45a5891f0e421c7c39186110e261f0c341822d0b7a18bc31986310335136607f8077026e39243ce84068863460c221417d800624343f090f308620a2c26c80250f76046c0be884689b324348ef87e0826f000c48687e105fe) (ReplayFast.packedGroup 6 0x1984293829506390e3605b84e308f90a4e13a835b07ba14dc86d830505a6000427583d30006093c1c68abd074e0f84546829323a6487413887530c6a0c6c39c851b0ced0e3600083430a9d02ee05d838c8bab2434726422b988e08ac5d74369822a427a11ac55906d1076e11a81da89e713cc6bd457b8b920cea0b9c41d02e6070c2bd45a9874e0db44f182888b0b1f8418d8e4c8a9f00040a245039fae13b224bc1ed11950f26410849685eb169c1e442bb8396140a158c1570ea908d615d82b08297185c0a5402f846a00ba01cc03905e9003e00e800e8a3709d42d44019802e006226dcb2f141912260018a9c8583171c16041bf895a06fa1c8c68b1cb1094628d912280f7000401e807b04a241e47e5432d844a053c22881fe853f06343144237878a197a112c6eb1cb5053e65b8c93044a326a09bc5f9026e020c04f8237053e13640a7429f85be243472d8d2f1c4e451c65b4237813e04dc26d8237053e14dc34e429f8cce22740414237846e1bc42c286b0846f0a7c09b82370d1a1a3c00185d70026153c88986f1013e020c08280ff0659053e0a781fe865b175c23d8603164e42b416a832d072108de09b86f12186027c14f85370006160c1278253225e020c89282370baa2c7c38084db05aa176c32082a10912188c0ba84d28e03430c0418fa702250d2e0c088670836060a14fc53709b20a7c333809f0d390a7e02a80c9001a093c474826909b2080486181370106027c3ce827114fa406410d86231662145c1a581b3053e0a8c38091cf0e911c06541890913051bf637e8ceb199a10fc67046fd9d56113443f46f18cce198409b926f01051bae5558d7a8dcf4a7c95245e38bc60322341c0450d050ae615f82b9198100c61ee80308dc7286c20c8a4c8dc307a449246df805608e236ed10b0b8e21d2369ca7d04591b2e29d85db024500be3bd8c3f005e3222363c03916351afe92385ca8d77120472646b9a0963ce420346a385ba0c7234ec107060913de01f80c8832f065c27b466380aa03222a0c2f90256075a27bc03f171210f604f8ae485530944064425f8cc6436a070ccc11bda0afc1548d1281a7141454640c9887a0202018c02304a61344001800104ea0f4c1b78b2b243a093c2b782ff04e242cc04285c72452476416980e10d463fdc1de847922be2b1c18d869d0d0e0e9c06482fd041200c436881330622280427b85bd01a61f1c3e187df0e3e20b412f85ed135500c673d8d4118ca093c07680311ce615046ef46a39582000406c86a3074e498410d92268d47000434d83b4825f021465b812f139510b62418e4c857b021485f8cb685770af415d8cee83af1b7c0eb418f885a218c0c7469980721d2a01bc037006a2f2230cc115059a427a2e7c1010c3116262c4903489370f5424d44499dca112473c8ed71abe3b9c2e786988d37412c91346998fde1f5c3888f8f16422ef2339c035058a443a315c02300020ed43158b068cbb4764571420f811a14d41074131826e49a2097c12f0262240a209c4130aed19560a6916c897b197433185d48957426c0e19058826304ac098890e825f04ac097895488cf3f8c030802484a30144029866480633b24637803107ba3b1c73684bd0e1e1b3412883d31d7d0f2600183c885eb00ac91742e385c6195423382f483031d6c0c088f5095623ea17ac5150ba9067e0cf82f48be73dd42f946599eae266a19dc7e91ee5048e001833a8013002409142e980120ba2239c00908e506fe00481be8c0f00248d445f380121bf22e0c0090e01165600487b88b1b00243db415382a62d12295c52b14ea25dc25c8a648a5725e449d8a6886b3234c1ac8a80890f0e9c819445f96061d84388852b15e10e6e31d8fca860723dc0d740d780de07a43d387a90dd21b5c0b381c30b290096012843310e9011e2c984cb0d5a121c33690452052000c17b85fd07360ce40679037169e0c0c2e08043173e02d427c8479074e035c86192770b1a093422f910d008d117e151815b0fc2164c325867308be2fac72c8e35005643aa2e0c4870b820c0e26586ad0b26411400182f70bfa0e6c19c80cf07aa13e427f8255039a2d3418183f987f211fa2e0c5930cb11636822854f0671121e265859305ee1ab41cd8607245617ca22fcd251a52121c696432582de0c92132cf9d19de09945de439b8b1a132c29d866e829f0004897809f06c2044c00185910b06164c572839b193222441c78b81029e074401e85c10a910e6e04f836102261a541cd845f121a444c2c98591013e041a34ac6951c79117e22f8db68c5318a462e41ff83fe389a34acd61044a36f2345cd79044a371a314cc47044a3142281c1d10c510ce628183388d07140c55c446f8a0611ba28dc5030a350a9e28182a68d03140c548413b8a0604ea160c5030581026e281809a8cef140c42946658a061b8a175c50305d5195628189f48c77140c33245c98a06172208cc503023118d62818c3889c7140c27143918a060e42319c50313dd18c628189f280bb140c02e43798a060de2314c503104d186628186ba8a4f140c29346098a0618d2171c50305c517de281881a8be7140c403411b8a06046a2f1c5030fe51756281869a83bf140c0ef45af80460952134c26924cd09ee13d8e3c881716bc20586dc8b5f1b7420c90fe8b5307cc35840d981b240ac42b8f531551)) (q (ReplayFast.packedGroup 6 0x178a03bc28103aa3a8c03b8065017e31d46b09237074a1e7474a87cb204e1d3415187111cf60c541038262852700841d24077800e01dc1b0829301da0404897809f04e21a5480c81d509b21e7452d851719b20a5c11e874d0d9e0a84448830d0dfe409c12588d4854308f43a686cf01da315c17280ac80ef2f341b08bf1074a36243ce829700ee409c5f082a31e1d0a4e140800104e2158400083b285030d8400341ab8d7612044838fab112106861ac8a8111a62b243fb4175854630ac5d78c0b10ca2f42087c02105bd03a623c81aa8053043c1da400780523a8c0ba809f1cf605d430c81750faa304c77583231b1200846b08b791dd2380c0158f8f0c9e1744383870b05da1ad43de80071bd609843cf8ec1049a013463a90031eb214242a985550aae03a4766837d07de2e6a003c559000d05d614983a480533a8c014803f0cc61484014c3a51ac200a40ba8ea303423362131c2e71c0506866c4826104ae37ac0108ee90342097e1628e7a834314bc7a68f890e0e31d438b87ad07aa3b320bacea30a360a846c48175074a1e7c0d0853b076a0e5413182c304be43d418b85d70ee9097e126853b0f3e0084001865f07d20a042db8277223e0c6c06981b91ee62b1c00b926104be0b8a161c3a5034200843cf824d072a098c0e98b2b04ee16dc48a8b9b050300a47668d610e063ba20d0c971074905d61d280210006362473d879f0602143c28885130a7606e47b9821d049a0684927800b002a005c173824b02ea09dc931833300421b9c8a883be82eb03b40ba8b2b158e3ba41c583331f7e0a0463a868f10ca23641614301874a36241268f2f00160c047a486a28603002c7a480210602002c7b9851900420fa428286008603002c7b98519248e2e6c2c783c304ed0a8628d83a50a363a8c0108d8906020b9c7a4821d002e146421882a10cd20954071868511c20cd40e480bf07be141c13b90350df6036422440e385ce3ce401080e30b96040c13b430180420c040109263066209d473d802104aa0f7c550858707aa07846038c1517722f343398c108a373a8c28d8521813e1a5228dc03f0cc5140601e80c889f3015c06444d196c6424c7c9449f97c62d0420b8a82886b2d8479744298a72008c3cd422b84563172201c03d0b8e03221dfc691181d0d3600a800d01910d2e5d88ba1176e16ac5e042e598ae06347094299978a2f9c5d285ab17bd082e2978adc83b3074c0e68737093d063e0c78cb6835f1f2443c419381a2166c3bc900c806f00dc6444135873218f2073c4f503e9024618e8cb680ff0dfc1e28a8a80cf06bc0cb40218b26162c01180670a6e00841e990db00fe0e5423f851d0636167c54d407f80ce14dc2c5802121b60f4c01183dd086a082c048808300fe0c7418d81b3059e3d1427c84fb0d0e1a140e481cb05fa0ccc48391d10a9204d2033c58b0122019a071c2e7127101fe01184831dbe008c03f40dd818e021203fc34d012213442c9858b07c20f4c1ee88cf1e6a197c03f83a90d36257491f8193085214ac33582e509661064452407f919e197c2018a8b01ce3c5c1a5807f244d0246018809f04ea00841ee820b165642cc2c983d3069a0244127856f01ba038c3cd829881c7027c1388b2b1b12197c73d827501c60cbc0c1c2e70635038e29089ff01c6280206ec0310122027c13a802107ba082c59590b30b260f4c127809f04e22cac13a80dd09421a3c00f913681bb09d407680dd120a219c0c18073081a302c5d78bd1009e2f6a06ec2750d36474c89b40918a3600c404f8275041609c4010834d049e2b1c8148ff70b060f4c18e831b03a6076406e86850006140419a84a10a46266491f82cf051a47d42a486d1077e01cc0484523806209d40108f73151a28444b8451b84ea24aa281c085110632da275c21b00b21ae2271c023016a0fa2072d04b0c16241c0728f4488d30b3c182440187aa10021c6c59b0d5242521a4c09f1d290a5e1cc8e9504f2020a149c4d90d2909e674a809f1d2a04048e787e11d2a09e409b8293052e0e64897826914fa09c480c851710d10a5e13c839914ed0a4e1cc848304f1094e28f82970495056e28186248177433458840238062008a03cc1df023601e2052c0a5074a14e40188372814b14e4018837304a62f5490e8b2b0a7200c413885830b260f741e98aed23a6029452580bb02b60a4c4c08a82852709d42a4925f081a28020adc28b121902ee13d8e190a920a2c54040a5a3a609d431881f3226d00c6000803117aa000405f8b2b04e2164c018824f0f3a0ecc1ee83d30176029410d86310b8e07cc0ad832f05aa0a520adcb2b0df6127406c8380814b00043ce83b307ba02ec1b783d3017e2cac1a480030b22160c018824f149648a41498b5f051a004c1df80a502b50a4e3ce829300020ecc1ee80bb0062164c1adc1af121a386214ac1af15d10a4e00083b307ba00c405f8b2b049e2cc419a84430d0a148a10fc36f02964822018c00106b60a542c983d300620a4c1a680bf09d60f74234897100022cac8e9824f04ea087c1c6446986b60dbc00080bf0b2600c4001829303e60c7418d8845051a0b721c6c38d247d087e19a8b93043d0e3609989ff140236245d68469244d0a561ad83a70f3a153a149c2930b02000c333889d0cb6198429b8001052a0ed41c6831c852b0a4c2c080030cb6) (ReplayFast.packedGroup 6 0x162c74785b71a822fdc0158ddf163602c415b404f95ce38640c1923e803f162c00f404d99823d2c3a6871116423502016c02d017e3192016c04f1bbe350401681791d1e14bc0cb8bf701da2d64574923f044e1e7c1308e6d130201340468cc101260c247f686c10112022c387815d02be17043668723015a096c09589a681270a8c78782b6811b350401681970161013e6a0802d02f23a3c0cb8bf7004e39ec076808d0ab222c47d4830915d248fc18f82570546412c1118e6d1bf60d4c02681fc805b35040168da9009e089c5fb404f887a00b673d80ed017639cc01680bd01262fdc0808c6507ce3504127804f1bbd024e73d80bb1ce600b405e8e6b0742207c747824f1bbe156c04981c51a8102f61f783f1254639b205dc0bb005b00040168bf6817739ac73d80bd18ca02ec747824f07ae377c74580df17ee083c6a040df8042386426c8d4119820ae418c40bb817a39ac2b780bb07da2fdc26c80ff020a027c6608d411c32451c15c8e9113620a9c2238e82817b04041ed8bf701763a3a016ce6b005a39ec1d0806500620ecc7478f910e9a1b3c05f8e7b18ca3e343cf8dde817739ac2968e7b040a1d343678065017a02ec3cf8e8b1bbe0f647c68c64817b48d473d8e6b17ee00b47c887450ee21d0c35a80ed1cda013491f80bd07de107c1bb84e708ba11ec74340bd97ee39ac73d9235005a3e443a686cf0ade02fc63283e71f1a377c1308d4115d22e6c09e8f0e81774a8c2b784a507da03f408180bd07c648d473d8e6b17ee00b47c887450ee203b41f783c5083e3a1c273884d10ce19bc06f86391a8202ec1268dde82f300840cb8ae882ef136421e416d89b22b920a0c3990ad20a5a05dc6590fb102c65fb923f15d23a3c73d8141008a02ec058904b0f3e3a4412b8ddf20660b4c2438fa90a860d0c1ea8c6482832fdc0158e8f1cf648d47358f910e9a1b3c09e80850312031c5888c64827b0a8c81340b197ee00ac91f8ae91d1e39ec05d904b0f3e3df412b8ddf1bf63ea415a8c6506ae0f5438380b11ce502ee5fb802b1cf639b405d8e8f07be0f4463281a51ce502ee1b08007032e3a2c5fb8e6d009a00ac57480211d1e0bfc91f8045024a1f5430c866f1d2237ec32682b50176171c8ec813d129e3a0c088844108ee261c2fd893f15461f443eb814d02fa1c440b68fed032902ee01580211d1e06240638c6501760d5a059c141016617520a0c63d0166014c13a80030b160eb41d58a9707fe09cc5be830b0282169c47e840710f610bc46c81d3039a00f4304830503320d440da84eb03b60cb44df414184ea18f42c5830b075a031c00885ae827315fc11e40b3816609d42c584d904e623a418582d52032296c12a85170516092a059c139016600f413a830b0b0a01ec27240b3828201ec17d80b316d905062c281398c7a04e4029847c827342b413a80030b160eb41d581f924c62a5c1858139094a05e40bb803d02822ce486a82d682f3000c2c5913911c205e41268247066606cc1448f1b0a7904e6856845d0b1609d431e83990756498c54b87e116fa063c09c817708ee44e4470824d221206ca0c7c58b04ea16dc31d81411b36395471680ab0af21cf47b54177827211dc86a82d480f7162c54b40538c7a01ec357858b02ee00ec06480530fc2216c2e541778342020413a830b0d5e162c43485a30b9501ee13a858b06162df404081a10d5e172c13481e7040e01ec65b86af0b16172c2f385a30732416c4348b4f006a0f642b2818f141604cc5724035941e136c01a82c502ed063e4d69111031d05de2c585b7141e05dc6e78992840f1abc2c585cb0b4609d418580810342015c064803b10d1079e2c58081034209340d341a18d5e000c2c5863d06da0eb426f85cb0396168c134838f24c9020635780558b16201200dc2a90036020c02a8081001a174c07f81051c9209c43ce84071ee60a5c3698517205221a409b824f05be0684743401b8106006c23f90ad0fc2044a00dc2a903ce006c24f842c80370ef425f91f5003625f408941e783fe081c14b92bf005e076c0f3832d029e08944d88d2f060e346a103c1db204e053c1128d2f0a62346a09ac58b026a358412a8e7b040e0a8c16282ad19b23f1c7014207826a162c7748deb1ac216dc3638006826b35841268134833700ec1504135800e04d4139836103360e946c48cd920960d2412f9026833704d41d2821106c204d463a8207073218740cd8836840f14d42c58eeb1b123ba45b485b10e9a1c4473d82071c0508461b0813504e615ac5b98e7a826b027c09a8c750b16001c01991bf06ce1d343888d611c7a084473d42af9eba082c386850b086d0aa603b808285430e6481e8296852b00f415441318c5e1eba087c4bf07d1019e2d98642803f164c01185391422007c83180231422043c29c80231422007c5a380230a720dcc50883dd00420854033401f8b16007a070cf4f0901007e1ee81310046007c01082a105b603841b0800700cf0f8401080671152106c4e14067836625545408ae70481007e01183e107a6008415082db01c2093c03b8067102e007c1ee868f03660cc41ad406787ba008412783e105420b6c0d9867100ce0a52152c95f23da225a150c02105aa0bca070c021085203841528cb7058a0abc68840118ac60042140d0a109d5098e309858c8417193c10541d5807e)))) (q (q (q (ReplayFast.packedGroup 6 0x4a8c1c28392801f02fc0068271011207cc0008b2b0f3a457c04c807704f6003c27d863108fe04bc3ac809680ef01dc13a8a8317c610342bb4099801e02240008ac70372145c287921d03e609c459586311496036c8af879d006245ac21d81d9079e0fa2007c08900022b1c0dc81f304e22cac318879d01322c141da854b040207cc000836f0642003c4224099811200043ce800d121a09ec266812e81070004041406b80da01aa049c0930b162a82049c0990076162c049839920be09d41ec84c10cfa093413480a507360aec1d5809f10b6053c7d38034814b00ec27c83ae8133024c13984c1063a0e22049d05f09961aac13a8055081604d2047c4c1063902362c5847080d70acc5e3406787c602641f6404d86be0972025c1e9123100fe0268a6b14ca12b453a401b80422f52006c001165609c4033800d0042095400d879d007e012c2878511037208747b982e7002a092c199868f080e08ca025c0010f3a008400189d30766095413a8077034e44da01fc00d04e2006c3ce802104aa019c01f831b00022cac177802105fe487412882e7009625c42e38afb0f3601148ec8f730b1e0ed456b85170a7e2e6c930824b008e0c7c000921d1656094402291d9024a023403b82a300d63204047802708c635e47048f070a6608e2047c00101da05d2035c26f00d601dc00080ed0546118c62981750dbe311a035c26f00ee000407682a302ea01ac0138961015a177c274406b84de01dc00080ed0546118c0ba802700d62cb46ac82391bfd01ae0c580770b7201ac32785710e0a382a035ca57125243ec521404b80022cac3ba860121ea02dc25e83e8807f006c006800104e2487459582510a1e14ec7b985c712e1006e006801b004209540008271243a2cac18d8b8b21ea000491f800112ba008492e807701da0a8c0ba803f0b562b4a01fc02700ee0084000925d1ab2340c1aa808f0aae43840fd804b0d8a1b3c3a786b30f7e0f040848f8b090a13cc16982cf0f02324c414810c8037008412a800104e24874595825101da0a8c0f9925d12ba48fc18d8b8b21ea16742a890290da226cc279817500d609bc327801b20063562006c00117aa000490e8b2b04e200fc28785170126095405881f30a8e1e7453e825100ee09d407682a304562ba4052800d0436002c00a85c724a2092c16a831f06561fa435880d30fc2192c12083410159003628b850f14960a2c87a824b001a4944271850513fe2804208925e816316745c88630814b177403b4093807e0004138921d16560944018824f01121e742a380a5052e2ba42c98a7d00ee09d489b854903e60cbc1458630807f019c0018013000209c490e8b2b04a200fc044821d1ee6171c37f408b84260b7a01fc255000209c401f8511049600547b98bd4807f0004138825521ea00fc044879d03723dcc2ec800b00022b1c90e8b2b04a20fa4332925108fa1a740fb8442811300045ea403f800200fa033c00116561ccc28f851904e24874033802104aa092c00a8f7312b5019e000851904e2194401fc21d17a9006e88d8b0e800309d40008089013e00fc033827900ae006c06440678002027c01f8a83017609c40338a5b0225019e01f82710002027c044827500ce1a4c93387fb003700f400d4067807e000404f808904ea29f400d84d9215a11fc049404f80ee09d424f403f8002027c0828077075207540e8803f045a1b4c033848324c900fe04583d1020a075400083a9007e03241a683bd09fe013c3438a7d007e3cbc23f85111db212641e7408b820a0754000809f0752029401f80c91fd644941a68101011201dc44a83e9045a133425f8403030e0ca40aa82d91f4e0af2044c10101620004045809f01121e7453f4089811200040588297150502ee3ce8112816309c405884dd013e022408940b1869a022c09b808900ee08b443490291365022e044809f0116024e726800115061f841418278811709c426e809f2279022600090c8809f041401f80c900024494349868909fe15f423f84bf086a3b62026c1c1095100b602781971cd602246a0802d01620fb41f3804d204e0a8c09d804f032e39ac0448d4101620fb41f3804d204e0ae4045404d809e065c7358d41005a3a1c14b8093013e33040268e19057e3a444d884471d06119424640b1809e065c7358d41005a00840118e1901623a1c14b809319820ae418c89b11d16111c1eb8e830a5211940d68b3481630084813816d0571024e0cb8140811302240bb804e8113013c044808b813e3862044cd41009e065c735802d03360ae4813404f809e3a3c0108ae8809f48fc2b7804f0116022412a408b81623504574808b0a5e2fdc0158e7b049a377c05d8f4d0e0e1c5c3a7809321e20f5473940bb9982350415182b705960b9c30f8e91023a2d1a058c56f0161024e1ea8e730f5a0fc412b904b1cd9022e6a0852f17ee39ec73592350f961d34574923f0e222b3409e808b1bbe083c0498c64816302c46a040939e1e037415b408ba47e013c044c02d04c209da027cd4117ee39ec2db858b1d1e14bc0278e6b246a1f2c3a687450e8e2b9c36787110ee21ef456685791eb6377c1268c6501e2001405681470845013e6a0858b1d1e14bc9318bf7005639ec027808904e6162c74785b7005a093463280f1165a39cc2ba83d1173644a41fe8e8b161a4abc0c04089809e) (ReplayFast.packedGroup 6 0x2f54060804107662a0a020cbd501820a5a015c02b04e62f5403d80c70b8e054a015c273141200ac5f5809307be09ec0638e19196e162c0c8836d0d3a041c10a80ab01d900ae0158bd5018209341058bd5018220bc574802b04e6024c5468305043a1bfc1c480c70a9100ae5ea8273012601040158a8d060a08747b982d1002a01ec5a2402b97aa0304139824d00563dcc06385c6805720bc5748bd517d6024c2db85170a32151c2a58153002a016410c80c7060616ec5988407079e08340a8802b0369083604984d30d5e055a0a9c041043602d40a9420b9cb632dc10f84511c4d06d62c58e588057373c1b18e2b1a420834015820a832306d40c8834e843f00dc5f5858b0b6e085410f82211a661d9c6908d071a3e193c11a42218b6e088471582af1c19088682a83a10269087e7148d31073a4152109c15f08262d02090cb410832057a076c91300da03b203cc58b024217948c98a7102461df403c421185322cec1a5403380662ad2107ce27040f2fac72683ad0105081620d820084071a7c30886550f0e29ba100c6a504021f3c3f385c284031b6c37784aa8137159c04d41fb887a48fa075c58b01d507ce2c5856c82630cf4098410f8b16043a03bc3fd079101860308076838f04d408141bf8b162c320d3c58b100506662c5901482af162c2e5411d8b16498a089c0131e8d04262ae815c81d7047424440e5831211aa069c5250179029634f81be804709cc075401f868e098a00dc47924f5004e00980230905004e2c88583049e008c04180a5002605640ab8593003608842a681a7151a007a009c023014a034c53384750c2e004a069c1990042160c2c880e4803f164c37d801e814b008c23d80830042123c35d401f80420b5c01181c7026e007c149404b8836105c044401f860a012c2c580a5003e00840418a9e814b450c20d8112809728544dd89d10b16286c14e80a5004215bc50f80bf0406012c83a8a17095a4a543fa86f701a609b47cc895e81a713344488e56814b0bcc2c581fb004604240f985930042080410281131cb617bc06980a4840b162c20d840f145108062c5800081a7106c20680d283cf044c0f341fb8046008404183a483c31a942de41c78046020c01085d8833300840418bd4831702f420e8a328277080c05f411f8c160a0208bc3ab21410446399864501b903ee37180ba8173393419f8e4d0202162c9318a97000a04d41cc8bd50756100c07d80b903fd03ee5ea8403196e1eac2e7824d1db216b4198811f006902e63bb8cb7005e05541b38447089a1d3415e87110546323c13589b51a5102a62c5800501820ecc1a688e904e6406452d851701522a6a00cc29f15c900162d38019000a02e407d84f7076a03047268585121a071c1b782f481f702e42d3801903f602cc3d5858b255e169c33e8f468173001403ec09f076a03040a2401d8b162a5c2d392b7008629c4082828d01820bf2002c58b0b4e4abc9318a970cfa007400c83ef026a16dc1cc80b9074e01f448a887b214211f40cc81d3039a0f441e283c706de10048fa82f502760c5c78680d903c213ac7a7831d05463c2467580fb022231fc07880050ee61082088cc7f00da02f4210812b0ee61b3c58840fb8b1616dc6138bcf16362f6205cc58b255e2a5c2d3867d003211f40cc837f09ae21ec04f80b30f561e141f6401d8b4e0064280805501f61a1434385a70032062c022836d05ea00740888117022a0ed42c2815305fa0c743ea865f06ba02e20c5c3b701f7015435786870b4e006423e819906fe045c88e818b01f6011426b41fd81820bea0fdcbd504e62c120fcc5ed22ed00e64ff8a9302b900de34c8039006d00060008648803f000400f41f580020a920f9c001116507be000854080b7000402d40e78002039a0f3c0010a05078e00084968007000c10f4079800601e20f0c0030b51077600186dc83b7000453941d980020b2204ac0010129075e001846683ab00042d7419f8002067a012c0030049073e00082ba838b00040f141c18002102a0dcc003067106d60008438836300040d8407d800201f20d6c001081106a60018674834f000c23741a580060f920d0c001039d066e00081e0832f00041604195800207720c7c003133d062e00181a88307000416340af800202ba0c0c00311b105f600088ec82f300040eb4177800225120b6c0030d2d02e600180b882bf00044b3415d8002485a0aac0010e81051e00082f8828300045be413d80062aea09dc0030c2904be00086328027000c00940fb800603ea08ec0030a29044e00091f2821b00048f741098002235a082c003066d03ae00080ea8207000413b4101800207d207fc001101d03f6000880a81db000445a40df800222e206ec0030511036e00088a681a7000447140c9800222fa05fc001117902f600088c08177000446440b7800222da058c001112d029600088fe8133000444240978002230a044c001118d013e00088ca80630004466400f918a000605f8000801b0e9c93040018002003418e4001801e00041cc842d00020e64007804e800302fc00080a50111000604b890d0002026415e40018112025c4868031000202c415e4001800209c4595800f1c9a11f45ea8f4f0c6207bc15e40b1800207bc1cb824306d20042052c03104a9026600088ee812f02fc00640899506003c21640779fc6)) (q (ReplayFast.packedGroup 6 0xb44ae819b06960a645e183bb0d920a1a011c03d00f600141a18028803b0034080858b001600f400e83ed07ce134c2498037013e0ecc1bc83b7079a001423e846d0046077a01bc01d001a00f401b8679015202e201bc03d0057016409a401d807a0db4006801d09a60f4401590db080a00da015c00d003a134c0158b31006d00ae006803d003a134c1e8836f006e0fec2028185005600f400680050202476401c8261015e25c441e8630807301ec5ea824915a100de016803d001a04d40028038803b002c01e858b07d200741b69063000a011200ec03d06de04740068135000a007401b821323b2077406c8e52806f00740068101007a0dbc03d800d000a0c6c57d819724521a0c13381a8803b00f409a80050426007423e803d006e007400283b51fc6051201bc36100ca027c107401d803a00f401b83ad0752423a01bc01d02b200f403d803f076a07f400e803d007e0ed401e838702b236d47a2800b0b160fa41b6836f023a0034002810100f20dac35b803703ae052c14d403f803a002c01e858b07d20db41b7807b001a0e9c080803f063a013441489e314be4534565857501d5013601e836f003a0e9c006810112e200fe54d81590016162c1f4811d00f60bec221908b09320174012401d826a002c00e831b040e32dc11583811cb603c422780bc803b0d84032831b041d0036139801d0b0a416c01e847d08ba00fc1d38361001a04d40028213041e00740c48399006a03c405686c50d6a08a410e853f06f638ba00ec03d023a003482d8135000a0074006803d007e0db41b7905b074e11f48568a9b0886131c0b6908b08660864538400d807a01ec01f905b0016027c02a831d09820b3c1698b6d03660f443cc831b05fa00340264055863a00fc01e8055074e047482d858b0016001418d847d235e49840ac81d50aea0fa48c091f505ba20a405782ea80ab01f401e404d807a1e641a1403f807a162c00583e7000a0fb42638b4d04a900f601f803d009a10b201fca83009a048409a403d863600f4026800b0b1600fc1f3827300aa0b3c08e84c104aa011418b89b31766044a02ac58b001600fc1f383ed007a013412a85630aea0a2c31f87b300ee134c7888054807f0134241809f00ae01840a283d1009a120c01e84c1008a030411b91d1007e3bea030c04d026a018432f81c080c3013424184fc80af0134241809f05ce051201ec03d01060c745ea40458016162c02b403d807a011202bc27317360952022c061009a0c7407085d4807b047409a8061009a0b9c01e804503b6067c951830f060a06fc26284430d7501162d38815060900f60608045009a04d40cf865f078e169c046806105e2002c2c590a1080e073412a803d0b3a32740be802c808b01841738135009a085406081c1007b002c2c5825504e6045403082e7009a169c11b911d0302094c01e80451f4206ac241805680c3020c09a804d09c2047c0e0404d8d5e0154026405f85fe490a026c13520b607d40268135169e034c02f840f00c201bc516812b0aee07e45154061881e246a02fc099006204ac0af804f008607e2026c0bf20b6257c026805b80da2462026c1a7142a2a0c48c812b02ca1b9438f800b0b16284c02689a480af3d142159256808701cc04c404181ae135201bc09d014204ba01ac00b18b900ae08085e2802f033407c400b8016005c041401d8426393200bc00b002e02cc029800507321eac4748057049a04d4109801d080632da00ec00b00ca083c1b0858b0b6e04e401a874d0e8e0f6438887bd04d62b9462186531a61005e04f800b818e0474015801d049a028c173800b002e0edc30e833101261524743401d828a002e015807b002e0074357808102ae169401b80410726002c00a805f0b160c6c18e873903520b3c29e81228083005c14b83b3006e0074126905b023a024c06281fb0a9209145404037803a1abc01581a7049a416c040811d002e024c03080e307660a5c19885490059007600e801701821fe200ec02b049a068c00e8017076609fc139858b24ba00141cc80170b6e031c05a810100b601043408036808315641c18b1b1a9900760158135012600742d392b706360c74240814306d6297c91f828d0362030c538401d838204d200bc0c7008600ac03d811d014602d4139801d0d5e010400b833b03520a3418e4041816a010c538919707be007481a81c90082020413980a300560bfc04980a7063a018c167879915ae00b40e281090da2057403680f30daa1ba40b2901301ca2592031c02b063a0f7c00e9035039201040e6811d07aa16249588043014602d4082809312e20b7403191f5074e00b4099817704c9007605a80a30086093408e813507be0f540158093003a005c04a808b0942126c0e99197063a1e644b880ab05621972055c1b1247d022e00b8101020a047403d85c9030e06a41bc89e3063a256c16682cf03e60db430d808a812b010c05180b5020a093408e807b00560cc4173886a803b028c01580950b4e100400e831c812b04740518043049a02d45388217020209cc03d81350126025408c813d0236030456b8259036200b2051c31b0055022e91f92270a9204cc14884411529010608e80a280570104021802b00f6031c05a80ab0d5e055c3f0890d168a1b2c04540ab80820f5409a802b00b2070432f8bd480b3001410940418056) (ReplayFast.packedGroup 6 0xd843cc80bd23ea17b409885f508b2042c70540098b361654004834501b60aac06f407ba4f602c4032862d0d4248642128f45016e043423940538c5a1f343e4873f05d2486402980b680ef18ac93d841501a2001c43c819306c21f341dc83e70db2029c0e280f680cb00fc52b803f1252019425d807680f317b4101406980660054015805900ba17b40344077802a00c424a8a2c80eb02c4016879512c101a6019800b0046005400e806d027d019e4a18a2e80cb24a40188943148501860418c1280bf0dfc03b4049835e1f8a009c4c5007e004c7fa804880ab18448cf4053884a3d12028c127167d005e0348016808f109c0234049878a40142a284c5164605fc03f9110803300645f540478f0e1e342304045977e30042288c2c807f00fc2678085008a24340484045807e133c85f403f8b263fcc0e683a30996011c01f86ad05ee17f42ff866d208a06e4033837107f100be027802b0036293c20e81e30d5200bc52b804512da13bc25b87a30f4a1cd47ba87d30092280c18886f30c5e0c942d089c510fa195a024c8dd005626a4027801b149e01144b68f6f146d01160bd802f14ae013c015801b149e004c2638a3709663e4c3d38783008a13441dc849d018e10941f5836108aa04942c340458036293c027802b005e295c51b84b31f261e9c3c184c702f6004c51583c51e3e405c3478425018e0fac0d2848306c231e477e8d6d1da2117c229402f8036293c027802b005e25b481784c914560ee41c6402f8036293c027802b005e006c262892702d600ac52786a903c6013c20e80130cde17a451b84b502561fc422d80a706c20fac1dc83c5071a28aa017c1f7200a0ee451584d1096a28da00dc02f1406006c0b7892d12d9006e027892703d200bc501803f005641d4515859b01a210541a2804916c60fcc3b2814d1eea290451b805100360112028c05114ad0126024804f124e00fc52b9075145600bc01583b9098625b41888a37082a166c35081631ff21bd2028c96d0622058a024c685124e00fc52b9075145600bc50180491482011423c84a2808b013c49381e90056295c350859b01a20112024c685009e03440a6804f03d20d147af8a3712da12e4095816f0be61682022c1b7143900fe2c980ce805f061432384bf09420ee40178334807712fc31b402f809e00ac118823f13523e54392876b16c641d451540199c9a0046008803b026e1d740064011873204dc1d6877700760fb414a802f013e07fc1b3874d0e220d34008807907da132c0a7869510d226cc196822500aa012459083131a5d00461cc8137075a1ddc01d83ed052a00bc04f81ff06ce1d34367814f0c521a541a68079008a084c0288dd50022006401f4051a1a234bc0949026807701e404f88e915ca1a5409b83ad03fe1ddc12680c7007605041cc80ef029e08f43a687111886018402f805109ea494417b860480a3027c1d688e903fe2b9409b814101de053c1cc8777047a1d343888c430f56014434a824d018e019403a805f00a6072427a868f24560cd437e813280bf1eac028803b039e23a4126809f07560e6402986930d12017c27f83d9141d01e608b800c80ef42840e3407588f205048884073813e23a434a406f9e6a0032032c06502a90186030815480cb084c0308cb6800b001409d4001800a0002031c0051435018600281ee80bb001451a4059800a1b8202bc00501f5015600281d880a700140d6404d800a0652024c005030501160028178807f00140a3403d800a450201cc0050d4d00de0029132806b00145144033800a02ea016c00512d500ae0028a52805300145264027800a291a011c005124900760028a3e802b001452a400d800a040a005cbe3000b002c0478004801700f4002881500161aac0cc838906da0034365836517a9003604680048017162c006809f007a0014032820f0afe2054553864b0732002c2db803306ce1d1c3de85790721003601e8005169e00aa002c03d001a04d41cc85b7003a139c35781a702ae16942d1800500a60e241b0836d01ba00542f38029041e00d4011802701e207440e581e708460444328877301361b3c87c8dd480531f84328890c804700f400e86af02ae16942d18005034e014c1c4836d01ba0474006813501e2079c8c88ad904510056002803d003a069c029838900f60e9c82584df0396017c7264005807a007435781570b460014005858b013e008c1db8869076600540744023807a007418d831d0d5e055c2d185a5023a00341b7836d01ba0a3c011835d23b20b72011c03d003a0c7418d86af02ae16942d1836d01ba0a3c2e682e10546027c0d384e7023a003409a80050016162c86d87d5008a3c2408783e90046039c01486bf0af6012418f802d006e00e401f82110e5e1cb4366870d00aa063486f804d18190156005858b19020d5c5d1403f826a002c2c585b701e23204497803f02161cac39687bd0e1a3d84026c3570bc100fe0058c528073002c00e803d013e3c2418e831b051e173415184e7001a04d41cc858b0b6e02f4211876f0ee61ca4361821100ea04ac0584037807a04d41cc800b0b1616dc1a5803701e2108c3b787730e521b3c14290e1194900de0058c36805300f400e831d06361abc0ab85a50b460db406e828f06de01ec0d48087073e002c2c58005008a1f5486d85cd05c20a8c04f800d026a))) (q (q (ReplayFast.packedGroup 5 0x287c50a84ad142e41d45098919092a006a000c00300223094003800118020f440374011800e0044004841b009e02641898beb18023094010831d07be0f440ba401180120044003840d0836032483a800f095a02f200cc12d00a10046004803f0062106c00340098066000c0418009004e018c008807118250046019840f20ea00d2004c05d0066000c0318071007e00542568083004600ac005869f0bda30940b4812b099a00b2001c0030066008c0368059001200fc01b805d002a009c316802b00d217b423c858524f63d1401684250256115a004c00300ba12fc001800b0066008c0368019013e01640159075007e0054034847924f6307c25c807480070024001907509760fbc032801f009e019400183ef097641d4004801f124e0094032800307de12ec83a8009003e01b4524800900ca000c1f784bb20ea007c31684ad084e12bc4b681f1099a49ec0088c19018e2cdc0ce85f6804b019400183ef097641d40048a41003f1a842f6801f004a212c48f8a3b03d201b4189882d0c5a12b40b487e50fba04b409386ed0db21cfc3e98167252a070c0de814901e609f424540258bda1a8430889430c4224843ed84ad008d007e04b800f00f20262004c0bd146e247400184bb00cd000e00180bd144228dc24a891c8007000c008847900ca002400f8a231482125448f401f803e28ac00d8a49124e105431684ad00da304425784cd12d9007e35089430c2217b448d8621082a0122004c00308f2019435080c9012e013c04c815f0b3618442f6814d014a22ac007892d0161000e001800914460324515894312350026004800324f601942cd8415016202f402784b9012e1a8430885ed0c42181c3f280df0e7e3f7401d800e8013001c1b08003075e3f8c29083b6800718ac93d80650006006c524804f145625b431681e5082a034425880070f420d841dc83e7014e0fd41ba80730761000e03286a1001201dc2518685097e18ac00f908f02b20e1c02983cd0796009400180c507d901de00780771449014e31584bf09460f8c342836f031d007e93d80650d42007c03b80bd016e02c403286a1236a01dc04c401f80a62582004d27b00ca00244b0801f00a727a451091b51235007e004806524f6258425881711e8a10947bc878d0fda12145108b7f02620aac4fd40098b36019431684850c5649ec350803f00ee03fc05880fd00a607842b9857100f61e443c987970f1a1cfc3c787830ed21be439d87ed003e02dc8478f4506ea0024306860f0a1a1ec4396871900fa01fc1dc8b4d07ee43b406a823b064e16ec06f407f816205c425883e7014e02f4911809880fb1094258862d090a) (ReplayFast.packedGroup 4 0x2244918495144d001e000802b0052001401981ed007a01ac0114005800e00140168001005600e401480330012008c0368fd500b90026003800a800b0004003802b009a000c00580010052017401981ed07fe00548b887a70fbe0154002801c800f0024003841d009e00040268003034202640c585b50062004c00784a702b62d6c27685e90cf6184430987a32556025c05b878d01620dfc54d842503750026003841d02bd001e0008089149e01340018923128628f4002d28d0019000e0008003000a012c02b40038002000c019802900c600ac01e80410045000e00080830006013c50e80710abd000e000800301122d0450c82011245000e00080390342020c2788af30f4e19fc3ef86271506001c2af40018002000c003805b017d001e03880428003000c0008a1d0012013c20d80608003000c04180090d4a000c0038125000200fc50f8919150605a42f68a148003308400380010012004448e897d040a02f2008c00308fe004426680c7184a112c21f8c2d183640b485d4011810a004460d8465180900462228c2d0faa0b44602849117a9001e6108003000e0c4c5f58bd1063a0a8c00089b106c20c4c5f58bbf007e01142288469105a14743f382090e2a08ba003c003001224642e280988003000c04180090006004400080bf007e)) (q (ReplayFast.packedGroup 2 0x2402f8a3c8017001c00286a9001607ac8b087a70f521f7c3e4800d0626170a006c005000e002c0f591610f521b5c3d386e9005e2174430804f146e005c524806d20b2129c07a81c3019605cc00c81608017001c00289270132206440e891d25121ea435e928b0f92165c2cc85eb0bda17c47b185be8013) (ReplayFast.packedGroup 0 0x800b124600040058a4f0112001c00280031286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26552 : (runProg 6 (evenMask 217) (s26552,get4 s26552 0) p26552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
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
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h32 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s26552 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5660 u32 32) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2024 u104 104),(R (R Z6845 u52 52) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7613 u44 44) u104 104),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4733 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1248,(R Z5819 u106 106),Z1248,Z1248⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7034 u52 52) u116 116),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u63 Z3242 63),(R Z7719 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1396 20),Z6118,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2505 u104 104),(R Z7184 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3464,(R (R (R Z7846 u44 44) u52 52) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z658 79),(R Z5173 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,Z6658,Z1797,Z1797⟩,⟨(R u86 Z2788 86),Z7297,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4106 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5725 u32 32) u96 96) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2053 u38 38),(R (R (R Z6875 u44 44) u52 52) u116 116),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R Z3092 u44 44) u52 52),Z7646,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),Z4764,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5839 u106 106),Z1287,Z1287⟩,⟨Z2345,Z7095,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7750 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z6302,Z1452,Z1452⟩,⟨(R u113 Z2535 113),(R Z7228 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3539⟩,⟨⟨Z706,(R (R Z5443 u32 32) u96 96),Z706,Z706⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,⟨(R u63 Z2826 63),(R Z7343 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4516 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1052 86),(R (R (R Z5741 u32 32) u96 96) u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2142,(R Z6909 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z7672 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4852 u32 32) u96 96) u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1303,Z5865,Z1303,Z1303⟩,⟨Z2377,(R (R (R Z7125 u52 52) u94 94) u116 116),Z2377,Z2377⟩,⟨Z3352,(R (R (R Z7779 u52 52) u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5043 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),Z6454,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7245 u52 52) u82 82) u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3620⟩,⟨⟨(R u15 Z734 15),(R (R Z5538 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),Z6746,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2883 u24 24),(R (R (R Z7389 u44 44) u52 52) u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4547 u32 32) u96 96) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),Z5767,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2212 u44 44),(R Z6986 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3214,(R Z7689 u94 94),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z340 79),(R Z4881 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,Z5982,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7160 u52 52) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,(R (R Z7826 u44 44) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z5140 u32 32) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1712,(R (R Z6558 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u113 Z2732 113),(R (R (R (R Z7275 u52 52) u82 82) u104 104) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3670⟩,⟨⟨Z758,Z5581,Z758,Z758⟩,⟨(R u102 Z1969 102),(R Z6811 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2955 113),(R Z7446 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3959,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5688 u106 106),Z917,Z917⟩,⟨Z2029,Z6859,Z2029,Z2029⟩,⟨(R Z3016 u106 106),(R (R Z7630 u52 52) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4744 u76 76) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1260,Z5824,Z1260,Z1260⟩,⟨Z2318,(R Z7043 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3250 127),(R (R Z7726 u44 44) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z406,(R Z4920 u76 76),Z406,Z406⟩,⟨(R u20 Z1403 20),Z6147,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2514 49),(R (R Z7191 u82 82) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3489⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨Z1801,Z6670,Z1801,Z1801⟩,⟨(R u86 Z2794 86),(R (R Z7304 u52 52) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4170,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R (R Z5729 u32 32) u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2104,Z6880,Z2104,Z2104⟩,⟨(R (R Z3097 u44 44) u52 52),Z7650,(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4815 u32 32) u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1291,(R Z5846 u106 106),Z1291,Z1291⟩,⟨Z2351,(R (R Z7104 u52 52) u116 116),Z2351,Z2351⟩,⟨(R u63 Z3272 63),Z7755,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z471,(R (R (R Z5011 u32 32) u76 76) u96 96),Z471,Z471⟩,⟨Z1490,(R Z6330 u44 44),Z1490,Z1490⟩,⟨Z2541,(R Z7232 u82 82),Z2541,Z2541⟩,Z3553⟩,⟨⟨Z715,(R (R (R Z5462 u32 32) u96 96) u124 124),Z715,Z715⟩,⟨Z1848,Z6721,Z1848,Z1848⟩,⟨(R u127 Z2841 127),(R (R (R Z7350 u52 52) u94 94) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3761⟩⟩,⟨⟨⟨Z88,(R (R (R Z4528 u32 32) u96 96) u106 106),Z88,Z88⟩,⟨(R u86 Z1059 86),(R (R (R Z5745 u32 32) u96 96) u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2146,Z6917,Z2146,Z2146⟩,⟨Z3175,Z7677,Z3175,Z3175⟩⟩,⟨⟨Z300,(R (R Z4856 u32 32) u96 96),Z300,Z300⟩,⟨Z1307,(R Z5869 u124 124),Z1307,Z1307⟩,⟨Z2384,(R Z7132 u44 44),Z2384,Z2384⟩,⟨Z3375,(R (R Z7795 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z517 15),(R Z5051 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6474 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7252 u44 44) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u79 Z742 79),Z5543,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1901 102),(R Z6754 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u88 Z2900 88),(R (R Z7396 u52 52) u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4558,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u88 Z1162 88),(R Z5773 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2219,(R Z6996 u44 44),Z2219,Z2219⟩,⟨(R Z3225 u94 94),(R Z7693 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4886 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,Z6007,Z1370,Z1370⟩,⟨(R Z2475 u44 44),(R Z7166 u44 44),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3434,(R (R (R Z7830 u52 52) u104 104) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z5144 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1736,Z6566,Z1736,Z1736⟩,⟨(R u113 Z2743 113),(R (R (R Z7280 u52 52) u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3684⟩,⟨⟨(R u15 Z763 15),(R (R Z5600 u32 32) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6823,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2965,(R (R Z7469 u44 44) u104 104),Z2965,Z2965⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4008 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z5702,Z935,Z935⟩,⟨Z2038,(R Z6865 u104 104),Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R Z7635 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4748 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1267,(R Z5830 u124 124),Z1267,Z1267⟩,⟨Z2329,(R Z7049 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3256 127),(R (R (R Z7731 u52 52) u94 94) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4972 u76 76) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1410,Z6166,Z1410,Z1410⟩,⟨(R u113 Z2526 113),(R Z7215 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3496⟩,⟨⟨Z690,(R Z5185 u124 124),Z690,Z690⟩,⟨Z1813,(R Z6682 u44 44),Z1813,Z1813⟩,⟨(R u102 (R u86 Z2798 86) 102),Z7324,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4378 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R (R (R Z5733 u32 32) u96 96) u106 106),Z1023,Z1023⟩,⟨Z2121,Z6889,Z2121,Z2121⟩,⟨(R u63 Z3137 63),Z7658,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4822,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1295,Z5853,Z1295,Z1295⟩,⟨Z2358,(R Z7111 u104 104),Z2358,Z2358⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7760 u44 44) u52 52) u116 116),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨Z478,(R (R Z5029 u76 76) u106 106),Z478,Z478⟩,⟨(R Z1495 u94 94),Z6342,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2549 49),(R Z7236 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨(R Z721 u94 94),Z5509,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1866 u104 104),(R Z6731 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2850 127),(R (R Z7359 u52 52) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4534 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R (R Z5749 u32 32) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2156,(R (R Z6929 u52 52) u116 116),Z2156,Z2156⟩,⟨Z3196,(R Z7681 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z309 15),(R Z4861 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,Z5883,Z1324,Z1324⟩,⟨(R u102 Z2394 102),(R (R Z7149 u52 52) u116 116),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3392,(R Z7808 u44 44),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z550 79),Z5094,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6490,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,(R (R Z7260 u44 44) u82 82),Z2700,Z2700⟩,Z3644⟩,⟨⟨(R u79 Z747 79),Z5550,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1955 102),(R (R (R Z6761 u52 52) u82 82) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),(R Z7427 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4658 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5783,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2237,(R (R Z7017 u44 44) u104 104),Z2237,Z2237⟩,⟨(R Z3229 u94 94),(R (R Z7707 u44 44) u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z366,Z4894,Z366,Z366⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,⟨(R Z2479 u44 44),(R Z7173 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3451,(R Z7836 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z622 15),Z5149,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1757 102),(R (R Z6618 u52 52) u116 116),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2755,(R (R Z7285 u44 44) u82 82),Z2755,Z2755⟩,Z3690⟩,⟨⟨(R u79 Z788 79),Z5612,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1978,(R (R Z6832 u94 94) u104 104),Z1978,Z1978⟩,⟨Z2979,(R Z7573 u44 44),Z2979,Z2979⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4077 u32 32) u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z963,(R (R Z5713 u32 32) u96 96),Z963,Z963⟩,⟨Z2048,Z6870,Z2048,Z2048⟩,⟨(R u127 Z3057 127),(R (R (R Z7640 u52 52) u94 94) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1282,Z5834,Z1282,Z1282⟩,⟨Z2339,Z7062,Z2339,Z2339⟩,⟨(R u127 Z3261 127),(R Z7743 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z6214 u44 44) u82 82),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2531 113),(R (R Z7222 u44 44) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3521⟩,⟨⟨Z694,Z5191,Z694,Z694⟩,⟨Z1818,(R (R Z6702 u52 52) u116 116),Z1818,Z1818⟩,⟨(R u63 Z2811 63),(R Z7338 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4470 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5737 u32 32) u96 96) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2131 u106 106),(R Z6901 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R Z7667 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4838 u32 32) u96 96),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1299,(R Z5858 u124 124),Z1299,Z1299⟩,⟨Z2367,Z7117,Z2367,Z2367⟩,⟨Z3321,Z7765,Z3321,Z3321⟩⟩,⟨⟨Z502,(R (R Z5037 u76 76) u106 106),Z502,Z502⟩,⟨Z1506,(R Z6430 u44 44),Z1506,Z1506⟩,⟨(R u113 Z2573 113),(R (R Z7240 u82 82) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3595⟩,⟨⟨(R u15 Z728 15),(R Z5525 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,(R Z6741 u104 104),Z1871,Z1871⟩,⟨Z2873,(R (R Z7374 u52 52) u116 116),Z2873,Z2873⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4542 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,Z5763,Z1142,Z1142⟩,⟨Z2161,(R Z6977 u44 44),Z2161,Z2161⟩,⟨Z3201,(R (R Z7685 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z320 15),Z4867,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u94 94),Z5931,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7155 u52 52) u104 104) u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R (R (R Z7820 u52 52) u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z557 79),Z5110,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6521 u52 52) u94 94) u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2707 49),(R (R (R Z7269 u52 52) u82 82) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3661⟩,⟨⟨(R u79 Z751 79),(R Z5569 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),Z6789,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2946 113),(R Z7434 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨Z180,(R Z4703 u124 124),Z180,Z180⟩,⟨Z1235,Z5787,Z1235,Z1235⟩,⟨Z2273,(R Z7027 u44 44),Z2273,Z2273⟩,⟨(R u63 Z3235 63),(R (R Z7714 u94 94) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4899 u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R (R Z6090 u52 52) u116 116),Z1390,Z1390⟩,⟨(R Z2501 u104 104),(R Z7178 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3458,(R (R Z7841 u52 52) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),Z5156,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1788,(R (R (R Z6641 u52 52) u104 104) u116 116),Z1788,Z1788⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7290 u52 52) u82 82) u116 116),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5653 u32 32) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2015,(R Z6838 u94 94),Z2015,Z2015⟩,⟨Z2989,(R (R Z7583 u44 44) u94 94),Z2989,Z2989⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5661 u32 32) u96 96) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2025 u104 104),Z6847,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3013 u124 124),(R (R (R Z7615 u52 52) u104 104) u116 116),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4737 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1256,(R Z5820 u106 106),Z1256,Z1256⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7040 u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3247 63),(R (R (R Z7720 u52 52) u94 94) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4911 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,Z6122,Z1397,Z1397⟩,⟨(R u49 Z2509 49),(R (R (R Z7185 u52 52) u82 82) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3465,(R (R (R Z7847 u44 44) u52 52) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z659 79),(R Z5174 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1798,(R (R Z6663 u52 52) u116 116),Z1798,Z1798⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7299,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4146 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R (R Z5726 u32 32) u96 96),Z969,Z969⟩,⟨(R Z2056 u38 38),(R Z6877 u44 44),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3094 u44 44),(R Z7647 u44 44),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1288,(R Z5842 u106 106),Z1288,Z1288⟩,⟨Z2347,(R Z7096 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3267 63),(R (R (R Z7751 u52 52) u104 104) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z455,(R (R (R Z5008 u32 32) u76 76) u96 96),Z455,Z455⟩,⟨Z1464,Z6310,Z1464,Z1464⟩,⟨(R u113 Z2537 113),(R Z7229 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3540⟩,⟨⟨Z708,Z5453,Z708,Z708⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z6714 u82 82),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u127 Z2834 127),(R Z7345 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4522 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R (R Z5742 u32 32) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2143,(R (R Z6910 u82 82) u104 104),Z2143,Z2143⟩,⟨(R u127 Z3164 127),(R Z7673 u44 44),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4853 u32 32) u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1304,(R Z5866 u124 124),Z1304,Z1304⟩,⟨Z2378,(R Z7127 u94 94),Z2378,Z2378⟩,⟨Z3359,(R (R Z7784 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R Z510 u106 106),(R Z5047 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1553,Z6462,Z1553,Z1553⟩,⟨(R Z2619 u52 52),(R (R Z7247 u82 82) u94 94),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3632⟩,⟨⟨(R u15 Z735 15),(R (R Z5539 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,Z6747,Z1897,Z1897⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z7392 u52 52) u116 116),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,Z3826⟩⟩,⟨⟨⟨Z139,(R (R (R Z4548 u32 32) u96 96) u124 124),Z139,Z139⟩,⟨(R u88 Z1158 88),(R Z5769 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2214 u44 44),(R (R Z6987 u44 44) u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3215,(R (R Z7690 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z341 79),Z4882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1343,Z5991,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7162,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R (R (R Z7827 u52 52) u104 104) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z5141 u32 32) u96 96) u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1733 u38 38),(R (R Z6559 u52 52) u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2733 113),(R (R Z7277 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3680⟩,⟨⟨(R u15 Z759 15),Z5583,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6812,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2956 113),(R Z7448 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4005 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z922 20),(R Z5689 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2035,(R (R Z6860 u52 52) u116 116),Z2035,Z2035⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7631 u52 52) u116 116),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4745 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1262,(R Z5826 u124 124),Z1262,Z1262⟩,⟨Z2319,(R (R Z7046 u82 82) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R (R (R Z7727 u52 52) u94 94) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R Z6150 u44 44),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R (R Z7195 u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3491⟩,⟨⟨Z685,Z5179,Z685,Z685⟩,⟨Z1808,(R Z6674 u44 44),Z1808,Z1808⟩,⟨(R u102 (R u86 Z2795 86) 102),Z7305,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4174,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z984 20),(R (R (R Z5730 u32 32) u96 96) u124 124),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2107,(R (R Z6881 u52 52) u116 116),Z2107,Z2107⟩,⟨Z3124,Z7651,Z3124,Z3124⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4816,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1292,(R Z5847 u106 106),Z1292,Z1292⟩,⟨Z2352,Z7106,Z2352,Z2352⟩,⟨(R u127 Z3292 127),(R (R Z7756 u52 52) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z472,(R (R Z5014 u76 76) u106 106),Z472,Z472⟩,⟨Z1491,Z6334,Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R (R Z7233 u44 44) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3557⟩,⟨⟨(R Z718 u94 94),Z5498,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1853,(R Z6724 u104 104),Z1853,Z1853⟩,⟨(R u127 Z2846 127),(R Z7351 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4529 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1075,(R (R Z5746 u32 32) u96 96),Z1075,Z1075⟩,⟨Z2153,(R Z6921 u94 94),Z2153,Z2153⟩,⟨Z3177,(R Z7678 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z302 15),(R (R (R Z4857 u32 32) u96 96) u124 124),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1308,Z5870,Z1308,Z1308⟩,⟨(R u102 Z2388 102),Z7133,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3376,(R (R Z7798 u44 44) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z518 15),(R Z5053 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6476 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z7253 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u79 Z743 79),(R Z5544 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1905 102),(R Z6756 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7416 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4574,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1167,Z5779,Z1167,Z1167⟩,⟨Z2223,Z6997,Z2223,Z2223⟩,⟨(R Z3226 u94 94),(R (R (R Z7694 u52 52) u94 94) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z349,(R (R Z4887 u106 106) u124 124),Z349,Z349⟩,⟨Z1371,(R (R Z6018 u52 52) u116 116),Z1371,Z1371⟩,⟨(R Z2476 u44 44),(R (R Z7167 u52 52) u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3436,(R (R (R Z7831 u52 52) u104 104) u116 116),Z3436,Z3436⟩⟩,⟨⟨Z618,(R (R Z5145 u32 32) u96 96),Z618,Z618⟩,⟨(R Z1737 u38 38),(R (R Z6590 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),(R Z7282 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3686⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5601 u32 32) u96 96) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1975 102),(R (R Z6826 u52 52) u116 116),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2968,(R (R (R Z7471 u52 52) u104 104) u116 116),Z2968,Z2968⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4010,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R Z5709 u32 32) u96 96),Z960,Z960⟩,⟨Z2039,(R (R (R Z6866 u52 52) u104 104) u116 116),Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R (R Z7636 u94 94) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4749 u76 76) u124 124),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1268,Z5831,Z1268,Z1268⟩,⟨Z2330,(R (R (R Z7050 u52 52) u82 82) u116 116),Z2330,Z2330⟩,⟨(R u127 Z3257 127),(R Z7736 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4978 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1414 20),(R Z6182 u82 82),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2527 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3510⟩,⟨⟨Z691,Z5186,Z691,Z691⟩,⟨Z1814,(R Z6686 u44 44),Z1814,Z1814⟩,⟨(R u102 (R u86 Z2799 86) 102),Z7328,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4426 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R (R (R Z5734 u32 32) u96 96) u106 106),Z1037,Z1037⟩,⟨Z2122,Z6891,Z2122,Z2122⟩,⟨(R u63 Z3139 63),(R Z7660 u104 104),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4823,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1296,(R Z5855 u124 124),Z1296,Z1296⟩,⟨Z2360,Z7112,Z2360,Z2360⟩,⟨Z3317,(R Z7761 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z5031 u76 76),Z483,Z483⟩,⟨(R Z1496 u94 94),Z6346,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2550 49),(R Z7237 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3572⟩,⟨⟨(R Z722 u94 94),(R (R Z5510 u32 32) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6737 u94 94),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z7360,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4536 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5750 u32 32) u96 96) u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2157 u44 44),(R (R Z6968 u52 52) u116 116),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3197,(R (R Z7682 u52 52) u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z314 15),Z4864,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1330,Z5895,Z1330,Z1330⟩,⟨(R Z2397 u106 106),(R Z7152 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3393,(R (R (R Z7809 u44 44) u52 52) u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5104 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6495 u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2701 49),(R (R (R Z7262 u52 52) u82 82) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3645⟩,⟨⟨(R u79 Z748 79),(R Z5559 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1956 102),(R Z6768 u94 94),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2932 49),(R Z7429 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4660 u106 106),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5784 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2238,(R Z7018 u104 104),Z2238,Z2238⟩,⟨(R u63 Z3232 63),(R (R (R Z7709 u52 52) u94 94) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4896 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1382,Z6054,Z1382,Z1382⟩,⟨Z2492,(R Z7175 u82 82),Z2492,Z2492⟩,⟨Z3452,(R (R Z7837 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z634 15),(R Z5150 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1762 u106 106),(R (R Z6619 u52 52) u116 116),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2764,(R (R Z7286 u44 44) u82 82),Z2764,Z2764⟩,Z3696⟩,⟨⟨(R u79 Z793 79),(R Z5633 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2001,(R Z6833 u94 94),Z2001,Z2001⟩,⟨Z2981,(R (R Z7575 u52 52) u116 116),Z2981,Z2981⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4078 u32 32) u76 76) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R (R Z5714 u32 32) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2049,(R (R Z6871 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u127 Z3061 127),(R Z7641 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1283,(R Z5835 u124 124),Z1283,Z1283⟩,⟨Z2342,(R (R Z7065 u52 52) u116 116),Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R (R Z7745 u52 52) u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R Z6222 u52 52) u82 82) u116 116),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2532 113),(R (R (R Z7224 u52 52) u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3522⟩,⟨⟨Z695,Z5419,Z695,Z695⟩,⟨Z1819,(R (R Z6703 u52 52) u116 116),Z1819,Z1819⟩,⟨(R u63 Z2814 63),Z7339,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4472 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z5738 u32 32) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2133 u106 106),(R Z6905 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),(R (R Z7668 u44 44) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4845,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1300,Z5859,Z1300,Z1300⟩,⟨(R Z2369 u38 38),(R Z7118 u94 94),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3323,(R (R Z7766 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5038 u76 76) u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1507,(R (R Z6438 u52 52) u116 116),Z1507,Z1507⟩,⟨(R u113 Z2575 113),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3596⟩,⟨⟨(R u15 Z730 15),(R (R Z5532 u32 32) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),Z6742,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2880 u52 52),Z7375,(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4544 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z5764,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2162 u44 44),Z6978,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3208,(R (R Z7686 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z328 79),Z4877,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1338 u82 82),Z5939,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7157 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z7822 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R Z562 u76 76),Z5115,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6522 u52 52) u94 94) u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2719 49),(R (R Z7272 u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩,⟨⟨(R u79 Z752 79),(R Z5571 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1960 102),(R (R Z6790 u52 52) u116 116),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2947 113),(R Z7436 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4710,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1236,(R Z5788 u124 124),Z1236,Z1236⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z7028 u44 44) u52 52) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7715 u52 52) u94 94) u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z379 u24 24),Z4900,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1392,(R (R Z6091 u52 52) u116 116),Z1392,Z1392⟩,⟨(R Z2502 u104 104),(R Z7180 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3460,(R (R (R Z7843 u44 44) u52 52) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),Z5168,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1789,(R (R (R Z6642 u52 52) u104 104) u116 116),Z1789,Z1789⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7291 u52 52) u82 82) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3704⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5655 u32 32) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2016,(R Z6841 u104 104),Z2016,Z2016⟩,⟨Z2990,(R (R (R Z7585 u52 52) u94 94) u116 116),Z2990,Z2990⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3886,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5662 u32 32) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2027 u104 104),(R (R Z6853 u52 52) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7617 u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z4740 u32 32) u76 76) u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5821 u106 106) u124 124),Z1257,Z1257⟩,⟨Z2295,(R Z7041 u82 82),Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R (R Z7723 u44 44) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4916 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,(R Z6127 u94 94),Z1398,Z1398⟩,⟨(R u49 Z2510 49),(R Z7186 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3467,(R (R Z7850 u52 52) u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z660 79),(R Z5175 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1799,Z6666,Z1799,Z1799⟩,⟨(R u86 Z2792 86),Z7301,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4148 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z972 20),(R (R Z5727 u32 32) u96 96),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2083,(R (R Z6878 u52 52) u116 116),Z2083,Z2083⟩,⟨(R (R Z3095 u44 44) u52 52),Z7648,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨Z244,Z4767,Z244,Z244⟩,⟨Z1289,(R Z5843 u106 106),Z1289,Z1289⟩,⟨Z2348,Z7099,Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R Z7753 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z459,(R (R (R Z5009 u32 32) u76 76) u96 96),Z459,Z459⟩,⟨Z1470,Z6318,Z1470,Z1470⟩,⟨(R u113 Z2538 113),(R Z7230 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3542⟩,⟨⟨Z710,(R (R Z5454 u32 32) u96 96),Z710,Z710⟩,⟨(R (R Z1843 u44 44) u52 52),Z6718,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u127 Z2837 127),(R (R Z7346 u94 94) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4524 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1057 86),(R (R Z5743 u32 32) u96 96),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2144,(R (R Z6912 u44 44) u82 82),Z2144,Z2144⟩,⟨(R u127 Z3165 127),Z7674,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R (R Z4854 u32 32) u96 96),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1305,Z5867,Z1305,Z1305⟩,⟨(R u102 Z2382 102),(R Z7130 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3372,(R (R (R Z7788 u44 44) u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5049 u76 76) u124 124),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6467 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z7250 u82 82) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5540 u32 32) u96 96) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1899 102),(R Z6751 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2885 u24 24) u52 52),Z7393,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,Z3827⟩⟩,⟨⟨⟨Z141,(R (R Z4550 u32 32) u96 96),Z141,Z141⟩,⟨(R u88 Z1159 88),(R Z5770 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2217,(R (R (R Z6989 u52 52) u94 94) u116 116),Z2217,Z2217⟩,⟨Z3217,(R Z7691 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z343 79),(R Z4884 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,Z5995,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7163 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7828 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z5142 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1734 u38 38),Z6562,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3682⟩,⟨⟨(R u15 Z760 15),(R (R Z5587 u32 32) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6814,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7450 u52 52) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4006 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z923 20),Z5694,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z2036,Z6861,Z2036,Z2036⟩,⟨(R u63 Z3019 63),(R Z7633 u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4746 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1264,Z5827,Z1264,Z1264⟩,⟨Z2326,(R Z7047 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7729 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4968 u32 32) u76 76) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1408 20),(R (R Z6159 u52 52) u116 116),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2524 49),(R (R Z7197 u44 44) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3493⟩,⟨⟨Z688,Z5183,Z688,Z688⟩,⟨Z1809,(R (R (R Z6679 u44 44) u52 52) u116 116),Z1809,Z1809⟩,⟨(R u102 Z2796 102),(R Z7321 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4326 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R (R Z5731 u32 32) u96 96),(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨Z2108,(R (R Z6882 u52 52) u116 116),Z2108,Z2108⟩,⟨(R u63 Z3127 63),Z7656,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4818,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1293,(R Z5849 u106 106),Z1293,Z1293⟩,⟨Z2354,(R Z7107 u94 94),Z2354,Z2354⟩,⟨(R u127 Z3293 127),Z7758,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z474,(R Z5016 u76 76),Z474,Z474⟩,⟨Z1492,(R (R Z6338 u52 52) u116 116),Z1492,Z1492⟩,⟨(R u49 Z2547 49),(R Z7234 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨Z719,Z5499,Z719,Z719⟩,⟨Z1859,Z6727,Z1859,Z1859⟩,⟨(R u127 Z2847 127),Z7356,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4530 u32 32) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5747 u32 32) u96 96),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2154,Z6922,Z2154,Z2154⟩,⟨Z3194,(R (R (R Z7679 u44 44) u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4858 u32 32) u96 96),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1317,Z5875,Z1317,Z1317⟩,⟨(R u102 Z2389 102),(R (R Z7134 u52 52) u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3378,(R (R (R Z7800 u52 52) u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z519 15),Z5088,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6482 u52 52) u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R (R (R Z7254 u52 52) u82 82) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u79 Z744 79),Z5547,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1906 102),(R (R Z6757 u82 82) u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2912,(R Z7423 u94 94),Z2912,Z2912⟩,Z3831⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4578,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1168,(R Z5781 u124 124),Z1168,Z1168⟩,⟨Z2224,(R (R Z6998 u52 52) u116 116),Z2224,Z2224⟩,⟨(R Z3227 u94 94),(R (R (R Z7702 u52 52) u94 94) u116 116),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z353,(R Z4888 u106 106),Z353,Z353⟩,⟨Z1375,(R (R Z6019 u52 52) u116 116),Z1375,Z1375⟩,⟨(R Z2477 u44 44),Z7169,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3437,(R Z7833 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z5146 u32 32) u96 96) u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u102 Z1750 102),(R (R Z6591 u52 52) u116 116),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2750,(R (R Z7283 u44 44) u82 82),Z2750,Z2750⟩,Z3688⟩,⟨⟨(R u15 Z767 15),(R (R Z5603 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6827,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2977,(R Z7567 u94 94),Z2977,Z2977⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4018,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R (R Z5710 u32 32) u96 96) u106 106),Z961,Z961⟩,⟨Z2040,(R Z6867 u104 104),Z2040,Z2040⟩,⟨(R u63 Z3036 63),(R (R Z7638 u44 44) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4754,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1273,Z5832,Z1273,Z1273⟩,⟨Z2331,(R Z7052 u82 82),Z2331,Z2331⟩,⟨(R u127 Z3259 127),(R (R Z7738 u52 52) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z6186 u82 82),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z7217 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3515⟩,⟨⟨Z692,Z5187,Z692,Z692⟩,⟨Z1815,(R (R Z6691 u52 52) u116 116),Z1815,Z1815⟩,⟨Z2806,Z7330,Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4428 u32 32) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R (R (R Z5735 u32 32) u96 96) u106 106),Z1038,Z1038⟩,⟨Z2125,(R Z6894 u104 104),Z2125,Z2125⟩,⟨(R u63 Z3140 63),(R (R Z7664 u52 52) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4825,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1297,Z5856,Z1297,Z1297⟩,⟨Z2361,Z7114,Z2361,Z2361⟩,⟨Z3318,(R Z7762 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z5032 u76 76),Z484,Z484⟩,⟨(R Z1497 u94 94),Z6402,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2551 49),(R (R Z7238 u82 82) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3589⟩,⟨⟨(R Z723 u94 94),Z5520,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6738,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2855,Z7361,Z2855,Z2855⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4538 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5751 u32 32) u96 96),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2158 u44 44),(R Z6971 u94 94),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3198,Z7683,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z315 15),Z4865,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5903,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2401,(R (R Z7153 u44 44) u104 104),Z2401,Z2401⟩,⟨Z3394,(R (R Z7818 u44 44) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z555 79),Z5105,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6511 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R (R Z7265 u82 82) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3654⟩,⟨⟨(R u79 Z749 79),Z5562,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1957 102),(R (R Z6776 u52 52) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2940 113),(R (R Z7431 u52 52) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3848⟩⟩,⟨⟨⟨Z163,Z4694,Z163,Z163⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5785,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2240,(R (R (R Z7019 u52 52) u104 104) u116 116),Z2240,Z2240⟩,⟨(R u63 Z3233 63),(R (R Z7712 u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4897,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1388,Z6078,Z1388,Z1388⟩,⟨Z2493,(R Z7176 u82 82),Z2493,Z2493⟩,⟨Z3455,Z7839,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z645 79),Z5152,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z6626,Z1765,Z1765⟩,⟨(R Z2775 u22 22),(R (R (R Z7287 u52 52) u82 82) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3697⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5643,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2002,(R Z6835 u94 94),Z2002,Z2002⟩,⟨Z2984,Z7577,Z2984,Z2984⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4079 u32 32) u76 76) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R (R (R Z5715 u32 32) u96 96) u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2050,Z6873,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R Z7642 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4761 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1285,Z5836,Z1285,Z1285⟩,⟨Z2343,Z7067,Z2343,Z2343⟩,⟨Z3264,Z7747,Z3264,Z3264⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5005 u32 32) u76 76) u96 96) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R Z6223 u52 52) u82 82) u116 116),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2533 113),(R Z7226 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3524⟩,⟨⟨Z702,(R (R Z5420 u32 32) u96 96),Z702,Z702⟩,⟨Z1822,(R (R Z6707 u52 52) u116 116),Z1822,Z1822⟩,⟨(R u63 Z2815 63),(R (R Z7340 u52 52) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4498,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1048 u22 22),(R (R Z5739 u32 32) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2134 u106 106),(R (R Z6906 u82 82) u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R (R Z7670 u52 52) u104 104) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4849 u32 32) u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1301,Z5863,Z1301,Z1301⟩,⟨(R Z2372 u38 38),(R (R Z7121 u94 94) u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3324,(R (R Z7767 u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5039 u76 76) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1510,(R (R Z6439 u52 52) u116 116),Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R (R Z7243 u44 44) u82 82) u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3602⟩,⟨⟨(R u15 Z731 15),(R (R Z5534 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z6744,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R (R Z7380 u52 52) u104 104) u116 116),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4545 u32 32) u96 96) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),Z5765,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2189,(R (R Z6979 u52 52) u116 116),Z2189,Z2189⟩,⟨Z3209,Z7687,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z331 79),Z4879,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5943 u52 52) u116 116),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7158 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3412,(R (R Z7823 u44 44) u104 104),Z3412,Z3412⟩⟩,⟨⟨Z567,(R (R Z5127 u32 32) u96 96),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6523 u52 52) u94 94) u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2727 113),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3665⟩,⟨⟨(R u79 Z754 79),Z5577,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),Z6808,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2952 113),(R (R Z7437 u94 94) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3859⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4714 u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1241,(R Z5817 u106 106),Z1241,Z1241⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z7030 u44 44),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3239 63),(R (R Z7717 u94 94) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4901 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,Z6098,Z1393,Z1393⟩,⟨Z2503,(R (R Z7181 u82 82) u104 104),Z2503,Z2503⟩,⟨Z3462,(R Z7844 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z656 79),Z5169,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1791,(R (R (R Z6643 u52 52) u104 104) u116 116),Z1791,Z1791⟩,⟨(R (R Z2779 u22 22) u38 38),Z7294,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3706⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5656 u32 32) u96 96) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2019,Z6842,Z2019,Z2019⟩,⟨Z2998,(R Z7587 u94 94),Z2998,Z2998⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3931 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z889 u22 22),Z5668,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6856 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7618 u44 44),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z194,(R Z4743 u76 76),Z194,Z194⟩,⟨Z1259,Z5823,Z1259,Z1259⟩,⟨Z2300,(R (R Z7042 u82 82) u94 94),Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7724 u44 44) u52 52) u94 94) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4917 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1402 20),Z6130,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2511 49),(R Z7190 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3488,(R (R Z7852 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z669,(R Z5177 u106 106),Z669,Z669⟩,⟨Z1800,Z6667,Z1800,Z1800⟩,⟨(R u102 Z2793 102),Z7303,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4162 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R (R Z5728 u32 32) u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2084,Z6879,Z2084,Z2084⟩,⟨(R (R Z3096 u44 44) u52 52),(R (R Z7649 u52 52) u116 116),(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨Z247,(R (R Z4802 u32 32) u96 96),Z247,Z247⟩,⟨Z1290,(R (R Z5845 u106 106) u124 124),Z1290,Z1290⟩,⟨Z2349,(R Z7100 u104 104),Z2349,Z2349⟩,⟨(R u63 Z3270 63),(R Z7754 u44 44),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z463,(R (R (R (R Z5010 u32 32) u76 76) u96 96) u124 124),Z463,Z463⟩,⟨Z1471,Z6326,Z1471,Z1471⟩,⟨(R u113 Z2540 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3543⟩,⟨⟨Z712,(R (R (R Z5457 u32 32) u96 96) u106 106),Z712,Z712⟩,⟨Z1846,(R Z6720 u94 94),Z1846,Z1846⟩,⟨(R u127 Z2840 127),(R Z7349 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3760⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R (R Z4526 u32 32) u96 96) u106 106),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1058 86),(R (R Z5744 u32 32) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2145,(R (R (R Z6914 u52 52) u82 82) u116 116),Z2145,Z2145⟩,⟨(R u127 Z3166 127),(R (R Z7675 u52 52) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4855 u32 32) u96 96),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1306,(R Z5868 u124 124),Z1306,Z1306⟩,⟨(R u102 Z2383 102),Z7131,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3373,(R (R Z7791 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z512,(R Z5050 u76 76),Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6470,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),(R Z7251 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u15 Z741 15),(R (R Z5541 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1900 102),(R Z6752 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2889 88),(R (R Z7395 u52 52) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3828⟩⟩,⟨⟨⟨Z146,(R (R Z4552 u32 32) u96 96),Z146,Z146⟩,⟨(R u88 Z1161 88),(R (R Z5772 u106 106) u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2218,(R Z6991 u94 94),Z2218,Z2218⟩,⟨Z3220,(R (R Z7692 u44 44) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z344 79),(R Z4885 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,Z6006,Z1369,Z1369⟩,⟨Z2454,(R (R (R Z7164 u44 44) u52 52) u116 116),Z2454,Z2454⟩,⟨Z3433,(R Z7829 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z5143 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1735 u38 38),Z6563,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2739 113),(R Z7279 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3683⟩,⟨⟨(R u15 Z762 15),(R (R Z5598 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6816,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2961,(R Z7461 u104 104),Z2961,Z2961⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4007 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R Z5700 u124 124),Z934,Z934⟩,⟨Z2037,(R Z6863 u104 104),Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R Z7634 u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4747 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1265,Z5828,Z1265,Z1265⟩,⟨Z2328,(R (R Z7048 u44 44) u82 82),Z2328,Z2328⟩,⟨(R u127 Z3254 127),(R (R (R Z7730 u52 52) u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4969 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1409 20),Z6162,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2525 113),(R (R (R Z7199 u52 52) u82 82) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3495⟩,⟨⟨Z689,Z5184,Z689,Z689⟩,⟨Z1812,(R (R (R Z6680 u44 44) u52 52) u116 116),Z1812,Z1812⟩,⟨(R u86 Z2797 86),Z7322,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4328 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R Z5732 u32 32) u96 96) u106 106),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨Z2109,(R Z6884 u82 82),Z2109,Z2109⟩,⟨(R u63 Z3128 63),(R (R Z7657 u52 52) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4819 u106 106),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1294,(R (R Z5850 u106 106) u124 124),Z1294,Z1294⟩,⟨Z2355,Z7108,Z2355,Z2355⟩,⟨(R u127 Z3298 127),(R Z7759 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z475,(R Z5017 u76 76),Z475,Z475⟩,⟨(R Z1494 u94 94),(R (R Z6339 u52 52) u116 116),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2548 49),(R (R (R Z7235 u52 52) u82 82) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3560⟩,⟨⟨(R Z720 u94 94),(R Z5501 u124 124),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6728 u52 52) u116 116),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7357 u44 44),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4532 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5748 u32 32) u96 96) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2155,Z6924,Z2155,Z2155⟩,⟨Z3195,(R Z7680 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z308 15),Z4860,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,Z5879,Z1318,Z1318⟩,⟨Z2390,Z7136,Z2390,Z2390⟩,⟨Z3380,(R (R Z7805 u52 52) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z531 15),Z5090,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6486,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),(R Z7256 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3642⟩,⟨⟨(R u79 Z745 79),Z5548,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,(R Z6760 u82 82),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z7426,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩⟩,⟨⟨⟨Z159,(R Z4654 u106 106),Z159,Z159⟩,⟨Z1181,Z5782,Z1181,Z1181⟩,⟨Z2236,(R (R Z7006 u52 52) u116 116),Z2236,Z2236⟩,⟨(R Z3228 u94 94),(R (R Z7705 u94 94) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z357,Z4891,Z357,Z357⟩,⟨Z1376,Z6026,Z1376,Z1376⟩,⟨Z2478,(R (R Z7171 u52 52) u116 116),Z2478,Z2478⟩,⟨Z3439,(R (R (R Z7834 u44 44) u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5147 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u102 Z1751 102),(R Z6610 u44 44),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2753,(R (R (R (R Z7284 u44 44) u52 52) u82 82) u116 116),Z2753,Z2753⟩,Z3689⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5606 u32 32) u96 96) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,Z6828,Z1977,Z1977⟩,⟨Z2978,(R Z7571 u104 104),Z2978,Z2978⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,(R (R Z5712 u32 32) u96 96),Z962,Z962⟩,⟨Z2047,(R Z6868 u104 104),Z2047,Z2047⟩,⟨(R u127 Z3056 127),(R Z7639 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4757 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,(R Z5833 u124 124),Z1274,Z1274⟩,⟨Z2338,Z7058,Z2338,Z2338⟩,⟨(R u127 Z3260 127),(R Z7741 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z6190 u82 82) u94 94),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2530 113),(R (R Z7220 u82 82) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨Z693,Z5189,Z693,Z693⟩,⟨Z1817,Z6698,Z1817,Z1817⟩,⟨(R u63 Z2808 63),(R Z7332 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4454,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u22 22),(R (R (R (R Z5736 u32 32) u96 96) u106 106) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z6898 u52 52) u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),Z7665,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4827 u32 32) u96 96),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1298,Z5857,Z1298,Z1298⟩,⟨Z2364,(R (R Z7115 u52 52) u116 116),Z2364,Z2364⟩,⟨Z3320,(R (R Z7763 u52 52) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z491,(R Z5033 u76 76),Z491,Z491⟩,⟨Z1499,Z6410,Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R (R Z7239 u82 82) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3591⟩,⟨⟨(R u15 Z727 15),(R (R Z5521 u32 32) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6740,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2859,(R (R Z7367 u52 52) u116 116),Z2859,Z2859⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4540 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R (R (R Z5752 u32 32) u96 96) u124 124),Z1129,Z1129⟩,⟨(R Z2159 u44 44),(R Z6975 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3200,Z7684,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z317 15),(R Z4866 u124 124),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5907,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7154 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z7819 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z556 79),(R Z5108 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6514 u44 44) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R (R Z7267 u44 44) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3656⟩,⟨⟨(R u79 Z750 79),Z5563,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),Z6783,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2943 113),Z7432,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3849⟩⟩,⟨⟨⟨Z174,(R Z4701 u124 124),Z174,Z174⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5786 u124 124),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2241,(R (R Z7024 u52 52) u116 116),Z2241,Z2241⟩,⟨(R u63 Z3234 63),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4898,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R Z6082 u44 44),Z1389,Z1389⟩,⟨Z2499,(R (R Z7177 u82 82) u94 94),Z2499,Z2499⟩,⟨Z3456,(R (R Z7840 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),Z5153,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1787,(R (R Z6634 u44 44) u104 104),Z1787,Z1787⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7289 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3701⟩,⟨⟨Z811,(R Z5645 u124 124),Z811,Z811⟩,⟨Z2003,(R (R (R Z6836 u52 52) u94 94) u116 116),Z2003,Z2003⟩,⟨Z2987,(R (R Z7581 u94 94) u104 104),Z2987,Z2987⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4080 u32 32) u76 76) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R (R Z5716 u32 32) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2052 u38 38),(R Z6874 u44 44),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3063 127),(R Z7645 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4763,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1286,(R Z5838 u106 106),Z1286,Z1286⟩,⟨Z2344,(R (R Z7079 u52 52) u116 116),Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R (R Z7749 u44 44) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R (R Z6282 u52 52) u116 116),Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R (R Z7227 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3536⟩,⟨⟨Z704,Z5430,Z704,Z704⟩,⟨Z1825,Z6710,Z1825,Z1825⟩,⟨(R u63 Z2824 63),Z7341,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4514 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u86 Z1051 86),(R (R Z5740 u32 32) u96 96),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2141,(R Z6907 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z7671 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R (R Z4851 u32 32) u96 96),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1302,(R Z5864 u124 124),Z1302,Z1302⟩,⟨(R u102 Z2376 102),(R (R Z7123 u44 44) u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3326,(R (R Z7773 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5041 u76 76) u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1519,(R Z6450 u94 94),Z1519,Z1519⟩,⟨Z2594,(R (R Z7244 u82 82) u94 94),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u15 Z733 15),(R (R (R Z5535 u32 32) u96 96) u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R Z1894 u38 38),(R (R Z6745 u52 52) u116 116),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2882 u24 24) u52 52),Z7387,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4546 u32 32) u96 96) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5766 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2211 u44 44),(R (R Z6985 u94 94) u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3211,(R Z7688 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z335 79),Z4880,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5958,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7159,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,(R (R (R (R Z7824 u44 44) u52 52) u104 104) u116 116),Z3417,Z3417⟩⟩,⟨⟨Z576,(R (R Z5138 u32 32) u96 96),Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7274 u82 82) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3668⟩,⟨⟨(R u79 Z757 79),Z5580,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1968 102),Z6810,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2953 113),(R (R (R Z7441 u52 52) u94 94) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4718,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1247,(R Z5818 u106 106),Z1247,Z1247⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7031 u52 52) u116 116),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3241 63),(R (R Z7718 u44 44) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4902,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,Z6110,Z1394,Z1394⟩,⟨(R Z2504 u104 104),(R (R Z7183 u44 44) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3463,(R Z7845 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),Z5171,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R Z6654 u44 44),Z1796,Z1796⟩,⟨(R u86 Z2783 86),(R Z7296 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3707⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5659 u32 32) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2022,Z6844,Z2022,Z2022⟩,⟨Z3009,(R (R Z7609 u52 52) u116 116),Z3009,Z3009⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26552 ok26552)
