import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 115455700910116) (lf 57349)) (node (lf 11745419399) (lf 1117010363385823256) (lf 11745419399) (lf 11745419399)) (node (lf 7047028745) (lf 134148203995144) (lf 7047028745) (lf 7047028745)) (node (lf 13282196226605860028488) (lf 846770192460890120) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 891813888269008952) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 105558753935412) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028197556295) (lf 115461539922002) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028069) (lf 7231871351402665394188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10470203538) (lf 918834390481076278) (lf 10470203538) (lf 10470203538)) (node (lf 103916399648923) (lf 8855337980866691924032) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748119) (lf 1098971775352168490) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846119099) (lf 107762072191012) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 900799095143563280) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248559265) (lf 9298140911126400680014) (lf 17248559265) (lf 17248559265)) (node (lf 139103053766861) (lf 1098989367538212938) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293443) (lf 990907376675291218) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3293511) (lf 8117459196424061763622) (lf 1204363)) (node (lf 837765199679471754) (lf 7379535384781250838556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 860290892316508172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1024113) (lf 972880879511109640) (lf 1024113) (lf 1024113))) (node (node (lf 702640716170477700) (lf 3424633) (lf 1098981670956892220) (lf 702640716170477700)) (node (lf 64325524332597) (lf 688180) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583948817) (lf 105014769303588) (lf 7583948817) (lf 7583948817)) (node (lf 16712130775) (lf 7453286323483111211020) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 109962102210632) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738222026781) (lf 918844280784126024) (lf 35738222026781) (lf 35738222026781)) (node (lf 48934106505241) (lf 891817742196850748) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153060609606975676) (lf 1098969578476568614) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 221207) (lf 112159850332176) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 138552827412566) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 120953259155548) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 990883183660941348) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1006706695) (lf 3342673) (lf 9002857878166480322602) (lf 1006706695)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 5167996997) (lf 990896930777956364) (lf 5167996997) (lf 5167996997)) (node (lf 16040714415) (lf 1098999263142838280) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745239183) (lf 1335363) (lf 990902975675990090) (lf 11745239183)) (node (lf 100617327796375) (lf 109963377180726) (lf 100617327796375) (lf 100617327796375)) (node (lf 102158438020456222141603906) (lf 115461539381284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 113643749955258445950943288) (lf 7453331359479384997900) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644171) (lf 1597524) (lf 3959644171) (lf 3959644171)) (node (lf 68723570810909) (lf 119860189937736) (lf 68723570810909) (lf 68723570810909)) (node (lf 67626206978123) (lf 909834883244310596) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105583) (lf 972875385979732018) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 1116978477548142616) (lf 1564823) (lf 1564823)) (node (lf 98531217821732469624815622) (lf 122609640030271) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 909804095508938760) (lf 1990819) (lf 1990819)) (node (lf 3260709) (lf 972875381952888868) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205143286557491204) (lf 3440987) (lf 9002857882564526833714) (lf 9740205143286557491204)) (node (lf 1581231) (lf 117659421818926) (lf 1581231) (lf 1581231)) (node (lf 6241755205) (lf 122606956216362) (lf 6241755205) (lf 6241755205)) (node (lf 16577880243) (lf 747674506507878412) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170764) (lf 864780749122306076) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023605) (lf 900822185693216826) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327672045651) (lf 1004410480183771174) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315055288) (lf 8117477196528920117260) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10478020867438799962124) (lf 79168327057424) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1581247) (lf 8043744298613848326220) (lf 1581247) (lf 1581247)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 945859285773598780) (lf 8658067521) (lf 8658067521))) (node (node (lf 319523) (lf 1116998268757737496) (lf 319523) (lf 319523)) (node (lf 57729259987013) (lf 105015708942344) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 91262015537160) (lf 7449944167) (lf 7449944167)) (node (lf 3375413) (lf 1098981670956531748) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3522881) (lf 1098997064119549988) (lf 548869)) (node (lf 15503515783) (lf 16643981336) (lf 15503515783) (lf 15503515783)) (node (lf 118760746303684) (lf 122605479755788) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960523) (lf 1098971775351734280) (lf 7449960523) (lf 7449960523))) (node (node (lf 42333143965709) (lf 3342697) (lf 7453367414664683094076) (lf 42333143965709)) (node (lf 837769598262853778) (lf 918844280247222324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405532717199) (lf 122610043224152) (lf 131405532717199) (lf 131405532717199)) (node (lf 136355885498596) (lf 747674510937079820) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237015) (lf 1135007172595253302) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 9150503900445091135552) (lf 138001394393243) (lf 138001394393243)) (node (lf 118211661586583) (lf 97863514972210) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566557) (lf 118757188632612) (lf 8389566557) (lf 8389566557))) (node (node (lf 121508719730837) (lf 9150422809263519252496) (lf 121508719730837) (lf 121508719730837)) (node (lf 614467) (lf 14362001492) (lf 614467) (lf 614467)) (node (lf 138553297944780) (lf 990907379560972370) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178761) (lf 118757188763736) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3244363) (lf 8117369126630537445418) (lf 1089541)) (node (lf 8633913991695749628042) (lf 9298023790048298139676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314784459) (lf 882782499154460684) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594113032268) (lf 972885277557686280) (lf 13429788193594113032268) (lf 13429788193594113032268))) (node (node (lf 918820095354028164) (lf 3187075) (lf 8117477227315245695044) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 14630469684) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583899665) (lf 105015708942372) (lf 7583899665) (lf 7583899665)) (node (lf 16577781975) (lf 801717706465624076) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 13423370312) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723570860085) (lf 927851480038883400) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426865689) (lf 1004418178241675324) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609204125884) (lf 882798995385647146) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 778263) (lf 113259361976336) (lf 778263) (lf 778263)) (node (lf 125907840311429) (lf 9150666044325327929434) (lf 125907840311429) (lf 125907840311429)) (node (lf 106994141370981130044981282) (lf 134153237332072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 828755793682972708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 8117459198623085019178) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 11677368366) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132458688581) (lf 76972794044428) (lf 51132458688581) (lf 51132458688581)) (node (lf 8657969257) (lf 765693309909024780) (lf 8657969257) (lf 8657969257))) (node (node (lf 11745222791) (lf 981874338628845584) (lf 1098997064119681112) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 113261912113206) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 133605361377491) (lf 118753631862820) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955257345633878072) (lf 9002857861673805905932) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550643867) (lf 14631067738) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 138551887888456) (lf 139100906021021) (lf 139100906021021)) (node (lf 104576584825608357357961242) (lf 972885278027612228) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056431) (lf 846777894948012088) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 109955995041816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 134153237332063) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 1098955282677071880) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 846777889042399268) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2885787659) (lf 3195229) (lf 8117540267814424346674) (lf 2885787659)) (node (lf 1581201) (lf 9150666020136072118318) (lf 1581201) (lf 1581201)) (node (lf 121509793849541) (lf 101165002645560) (lf 121509793849541) (lf 121509793849541)) (node (lf 9224480056519836713138) (lf 846753699786424332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 900815587817930787) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 7896125300132025040954) (lf 12953526455) (lf 12953526455)) (node (lf 64327403610181) (lf 860285396771553322) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615675) (lf 945832894541742092) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164998020038606860) (lf 9663873040) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 8855419052257054507084) (lf 1581121) (lf 1581121)) (node (lf 51133398294557) (lf 108858631249990) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050873) (lf 1098981673104474172) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 13422362648) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 108864469516296) (lf 4899528713) (lf 4899528713)) (node (lf 16040911047) (lf 103358119837704) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 972885277557686308) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 1507494) (lf 7379481341585722294300) (lf 1507494) (lf 1507494)) (node (lf 14497161412) (lf 860278797688422412) (lf 14497161412) (lf 14497161412)) (node (lf 16040943787) (lf 1098976173398310920) (lf 16040943787) (lf 16040943787))) (node (node (lf 81000833945388945089052676) (lf 3260781) (lf 8117477222917199183932) (lf 81000833945388945089052676)) (node (lf 8929061901273685835922) (lf 1080973869248479284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998050958) (lf 12819005544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147507) (lf 7231889365801174908940) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838675991) (lf 1135009371618508858) (lf 5838675991) (lf 5838675991)) (node (lf 7010609527555859234970) (lf 12885590080) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002144061571222) (lf 891817741928415288) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245789) (lf 765703206050545702) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615939732) (lf 900799095949033488) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 16107044948) (lf 1663171) (lf 1663171)) (node (lf 138553297830044) (lf 122609640210514) (lf 138553297830044) (lf 138553297830044)) (node (lf 3326217) (lf 134150351650920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 828755796904312874) (lf 2483134469)) (node (lf 4093992973) (lf 9298059818845317169180) (lf 4093992973) (lf 4093992973)) (node (lf 129206509461643) (lf 909804096918732812) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194347) (lf 972886377069330440) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 3416479) (lf 972885278631592004) (lf 5301739535)) (node (lf 31339772796967) (lf 1135039055815114804) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513271052682756112) (lf 107764957872164) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 2039929) (lf 7305739392490930634764) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210760) (lf 1080976071694614604) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4362575925) (lf 981894675970031688) (lf 4362575925) (lf 4362575925)) (node (lf 136354006221000) (lf 103361073111100) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007735) (lf 972870987933220906) (lf 1007735) (lf 1007735))) (node (node (lf 1319055) (lf 119856431841296) (lf 1319055) (lf 1319055)) (node (lf 1026930679425286276) (lf 9298276037806919712880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876163) (lf 76968229961736) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 909820588183601188) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 990885383489945642) (lf 11208417415)) (node (lf 16040452267) (lf 7600959373956556062766) (lf 16040452267) (lf 16040452267)) (node (lf 51132458688525) (lf 1099000914021089292) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679251) (lf 882786900220870668) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 1116999919636250640) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (node (lf 981902380672499858) (lf 12818645028) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303956283609) (lf 8117450174931155845132) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550627467) (lf 16107462768) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730652) (lf 113263388508236) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138003542139083) (lf 122608700686404) (lf 138003542139083) (lf 138003542139083)) (node (lf 2023647) (lf 945857086750343224) (lf 2023647) (lf 2023647))) (node (node (lf 2214797329) (lf 864791188308672536) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 9932890120) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827461) (lf 101165002326024) (lf 827461) (lf 827461)) (node (lf 3359023) (lf 1098979471933243428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10403029131) (lf 3318163) (lf 7969840217733447778360) (lf 10403029131)) (node (lf 131954281660560) (lf 12214255668) (lf 131954281660560) (lf 131954281660560)) (node (lf 120960038027460) (lf 107762072412228) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727597867093) (lf 945832893064970252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 102265520603188) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 12482936890) (lf 136352328261814) (lf 136352328261814)) (node (lf 1761367) (lf 891817740988891178) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 990868890815528972) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230805) (lf 7379400270195359711248) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601568) (lf 9298276018015710412876) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 68725718556749) (lf 945866978798223434) (lf 68725718556749) (lf 68725718556749)) (node (lf 17249018049) (lf 990899680093896772) (lf 17249018049) (lf 17249018049))) (node (node (lf 10773348927598900822020) (lf 981896874993221656) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286981) (lf 115455096930312) (lf 5973286981) (lf 5973286981)) (node (lf 15503777959) (lf 115454224138248) (lf 15503777959) (lf 15503777959)) (node (lf 3326265) (lf 945864778902454308) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 7969822193439333613606) (lf 1335429)) (node (lf 102816082649227) (lf 85767544537116) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385855918146) (lf 801717705861644300) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1126030764498567338) (lf 972878680487821320) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720901) (lf 3277173) (lf 972880880585080892) (lf 86321394720901)) (node (lf 33538661834789) (lf 13690830900) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583948877) (lf 134150351650911) (lf 7583948877) (lf 7583948877)) (node (lf 7986798679) (lf 765688909446594572) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429642899) (lf 12885450816) (lf 14429642899) (lf 14429642899)) (node (lf 9224227823600260169882) (lf 119859653066816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 48934106603593) (lf 105015709335608) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719037) (lf 882796796362391590) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 270363) (lf 7600977371862391160848) (lf 270363) (lf 270363)) (node (lf 97926681115943860034904130) (lf 119861129461846) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 778319) (lf 118754235899992) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 891803990382395428) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 7453331375972059414570) (lf 13221601413)) (node (lf 499749) (lf 117658213859356) (lf 499749) (lf 499749)) (node (lf 8634004080183119200394) (lf 1004418175020449804) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 115455700910088) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3441023) (lf 972886378143219782) (lf 5301723143)) (node (lf 101717107957911) (lf 864791189650931766) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033618231379) (lf 122608834625572) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 828739304229896204) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946378251) (lf 1080977167783411747) (lf 1946378251) (lf 1946378251)) (node (lf 8389140541) (lf 1135017065582329928) (lf 8389140541) (lf 8389140541)) (node (lf 136354006221000) (lf 1099000917242314812) (lf 136354006221000) (lf 136354006221000)) (node (lf 974943) (lf 828760197903614002) (lf 974943) (lf 974943))) (node (node (lf 1269903) (lf 136349106503696) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 105015306608690) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892515) (lf 828739301008310280) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 93465468026916) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13745036271623) (lf 3211609) (lf 9002839868166017318962) (lf 13745036271623)) (node (lf 96218744414351) (lf 918829987132964910) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167947789) (lf 105014501736486) (lf 5167947789) (lf 5167947789)) (node (lf 16846332147) (lf 972858892768444428) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140957193) (lf 1335320) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558553) (lf 7379562422871689527354) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133264076883) (lf 134148203995172) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153058410315284696) (lf 8117459182130410602508) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1286173) (lf 1117024659922944112) (lf 1286173) (lf 1286173)) (node (lf 532543) (lf 13690896460) (lf 532543) (lf 532543)) (node (lf 9224371956933029675210) (lf 909835982755938374) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445859000902036996286) (lf 1098979474081218616) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329821) (lf 12482723864) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 14965571592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778560549) (lf 118757188632584) (lf 6778560549) (lf 6778560549)) (node (lf 3506479) (lf 945859281344233508) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13624270987) (lf 3228003) (lf 7305793459875714990136) (lf 13624270987)) (node (lf 63225610018867) (lf 102260219002932) (lf 63225610018867) (lf 63225610018867)) (node (lf 990904631520952460) (lf 122608835264582) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389332) (lf 1098955282677268492) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161436819) (lf 548916) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 105014769811498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315739) (lf 93468420816932) (lf 16846315739) (lf 16846315739))) (node (node (lf 88521223348365) (lf 85771570872336) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559201) (lf 117661569302606) (lf 12953559201) (lf 12953559201)) (node (lf 12839492372788973043788) (lf 1004423676739420234) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3187075) (lf 945866982354993226) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912193109418018) (lf 688152) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166948361) (lf 12818645000) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044900) (lf 134148203511816) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473723) (lf 1098987168514752548) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 1098993765584617508) (lf 90117)) (node (lf 15503581351) (lf 14630469656) (lf 15503581351) (lf 15503581351)) (node (lf 57730333745161) (lf 134155384815624) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925227) (lf 882798990016725000) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3228009) (lf 7969903268128231079992) (lf 1155085)) (node (lf 133603213631667) (lf 12885426228) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644899552838074382) (lf 115458653806674) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135043461982863588) (lf 7305658327697637818380) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10000416900) (lf 981884785264377910) (lf 10000416900) (lf 10000416900)) (node (lf 138001394393267) (lf 9298059838636526469184) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804250415303) (lf 860290894866645042) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 108861583835172) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 9664102416) (lf 121508719763613) (lf 121508719763613)) (node (lf 9445602264933595545760) (lf 131955220676686) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 121510733389981) (lf 1099000918181838922) (lf 121510733389981) (lf 121510733389981)) (node (lf 3318163) (lf 115458653880402) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 3342663) (lf 9002920926362240368678) (lf 1335435)) (node (lf 1053944579064422562) (lf 102265050841116) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410416455883) (lf 846753702135431180) (lf 120410416455883) (lf 120410416455883)) (node (lf 925773) (lf 103361072824328) (lf 925773) (lf 925773))) (node (node (lf 7526974222789667537028) (lf 3449251) (lf 7969885260326791331908) (lf 7526974222789667537028)) (node (lf 64325255864357) (lf 131948912214068) (lf 64325255864357) (lf 64325255864357)) (node (lf 7583932489) (lf 93464864047140) (lf 7583932489) (lf 7583932489)) (node (lf 16712130743) (lf 7748434228663000907788) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759301641) (lf 13422362659) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311931) (lf 112163608428616) (lf 68723839311931) (lf 68723839311931)) (node (lf 66526426882073) (lf 909830485197799484) (lf 66526426882073) (lf 66526426882073)) (node (lf 9445872513900345000124) (lf 801734202092830762) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 927820693713305616) (lf 221199) (lf 221199)) (node (lf 125907840344261) (lf 131956025983066) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 122610311299164) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 91266444738596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1543577607) (lf 3162451) (lf 7305793452179133595690) (lf 1543577607)) (node (lf 25841409253391) (lf 9150666010240467468316) (lf 25841409253391) (lf 25841409253391)) (node (lf 6241755211) (lf 990868890211549196) (lf 6241755211) (lf 6241755211)) (node (lf 8855513644349823500462) (lf 134148204068872) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 89619861766160) (lf 990907373722501202) (lf 13892722831)) (node (lf 135801968418983) (lf 7896125297933001785398) (lf 135801968418983) (lf 135801968418983)) (node (lf 102158438002440724053245970) (lf 115455096930340) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950812216) (lf 7969840193544191967244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 136350381572180) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 8855419050058031251528) (lf 8389107741) (lf 8389107741)) (node (lf 51133398212635) (lf 1004413780731969604) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105567) (lf 990889784489246770) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 11677319192) (lf 1826967) (lf 1826967)) (node (lf 118211393167559) (lf 118760074371160) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 972854491231649800) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309861) (lf 990889780730806308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143287027277830) (lf 3473755) (lf 7969876243231931924530) (lf 9740205143287027277830)) (node (lf 1433745) (lf 131953073193006) (lf 1433745) (lf 1433745)) (node (lf 51132458639373) (lf 105015307042866) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846315731) (lf 765688905285795852) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 10940022812) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 109963645616186) (lf 66524279119897) (lf 66524279119897)) (node (lf 64327135158341) (lf 1004413778718703654) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180837560) (lf 909804097522712588) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10478164982626875817996) (lf 864770297587499024) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564859) (lf 117661435084876) (lf 1564859) (lf 1564859)) (node (lf 1810525) (lf 972886377539240006) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 972880883537870908) (lf 8658034801) (lf 8658034801))) (node (node (lf 352291) (lf 918844280247222296) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 105015977410568) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 93461307228168) (lf 7047274567) (lf 7047274567)) (node (lf 3391797) (lf 891820483057057828) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 120953259130916) (lf 155655)) (node (lf 100617059360903) (lf 16912449560) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490503876) (lf 105012755988492) (lf 13490503876) (lf 13490503876)) (node (lf 8255266891) (lf 891810587452260360) (lf 8255266891) (lf 8255266891))) (node (node (lf 5167521805) (lf 3178861) (lf 7969876248729490063420) (lf 5167521805)) (node (lf 1089973376620322978) (lf 109956800512052) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405532684431) (lf 120959098060892) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908754148) (lf 9002758782482003574796) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1677910035) (lf 864793393975787578) (lf 1677910035) (lf 1677910035)) (node (lf 102816351084699) (lf 9298077853035035983936) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804116066455) (lf 122607492726834) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566525) (lf 120956211920932) (lf 8389566525) (lf 8389566525))) (node (node (lf 121508719730829) (lf 105562780467216) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 1117010363385823316) (lf 680003) (lf 680003)) (node (lf 121510666272924) (lf 990907373118521426) (lf 121510666272924) (lf 121510666272924)) (node (lf 3211529) (lf 1098997066267263064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3260747) (lf 801734199140040746) (lf 872488965)) (node (lf 4093992997) (lf 900805693018800156) (lf 4093992997) (lf 4093992997)) (node (lf 120410282221707) (lf 891817738975625228) (lf 120410282221707) (lf 120410282221707)) (node (lf 1957999) (lf 990899676335603720) (lf 1957999) (lf 1957999))) (node (node (lf 918820095555379332) (lf 3219847) (lf 9002920942854914785348) (lf 918820095555379332)) (node (lf 11363716799950966136882) (lf 16107044916) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1513271052682756168) (lf 105015977410596) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16577781943) (lf 9002812825677532119052) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573015638421454856) (lf 1080973872671359048) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4094124061) (lf 113263120072776) (lf 4094124061) (lf 4094124061)) (node (lf 66526426767385) (lf 990895278490615868) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056891) (lf 891806194640404522) (lf 1056891) (lf 1056891))) (node (node (lf 86441664369572614215221262) (lf 9664364560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1026932878649893058) (lf 136355548954736) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892581) (lf 134148204068959) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 846770192460890148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 891806191687614506) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 100067235512366) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167996997) (lf 122604942589964) (lf 5167996997) (lf 5167996997)) (node (lf 925801) (lf 801722106928054284) (lf 925801) (lf 925801))) (node (node (lf 13892706439) (lf 10939924496) (lf 1098999263142936668) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 963870381587464246) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410953375891) (lf 120959097602084) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905775554777) (lf 7453367388276404027404) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698127515) (lf 14631329882) (lf 14698127515) (lf 14698127515)) (node (lf 139101174472861) (lf 9150666034429723279432) (lf 139101174472861) (lf 139101174472861)) (node (lf 104576584825608357357895706) (lf 990899676537126980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056415) (lf 882806691967041592) (lf 2056415) (lf 2056415))) (node (node (lf 2214830105) (lf 426008) (lf 2214830105) (lf 2214830105)) (node (lf 118210990497927) (lf 105012755791880) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 9932406792) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 972878680487821348) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 972875383026942002) (lf 5033271307)) (node (lf 1974465) (lf 837769590141796404) (lf 1974465) (lf 1974465)) (node (lf 112713566560397) (lf 103364025901116) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 882782497342259212) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 900815587818102830) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 112162668904506) (lf 136902151184567) (lf 136902151184567)) (node (lf 64327672045637) (lf 846770194809847850) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332411) (lf 9002956940865608237068) (lf 8255332411) (lf 8255332411))) (node (node (lf 10478164998020239958028) (lf 1116971880478343184) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 11806208975238779568160) (lf 131955086458956) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 68725718605901) (lf 122608834904134) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050865) (lf 891820488291565636) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 1080973869248479256) (lf 1466531) (lf 1466531)) (node (lf 57730333745223) (lf 108858027065352) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911015) (lf 107756703219720) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 990899676335603748) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 6936777503711955402790) (lf 1106053)) (node (lf 1400875) (lf 95667980976156) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 860280996711710732) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 846777889042399240) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3342701) (lf 909830485801779260) (lf 86321394720907)) (node (lf 33538930286643) (lf 1135017065582231604) (lf 33538930286643) (lf 33538930286643)) (node (lf 1071978770998018190) (lf 9932963935) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147495) (lf 7305676342096147333132) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 927847087293972544) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150620029098) (lf 1116998268757901376) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002144061472918) (lf 891813887665029176) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245757) (lf 801732003069575206) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8117414157133615939724) (lf 8043681215233716191248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 16643981396) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 1098993765584724050) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 765703198936973348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 9002839863767970807850) (lf 4630618117)) (node (lf 499755) (lf 112160655638556) (lf 499755) (lf 499755)) (node (lf 129207314768011) (lf 1004413776973873164) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194343) (lf 990900775847247880) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3539325) (lf 990899677141106756) (lf 3154239499)) (node (lf 30239992635415) (lf 7084387493895012302902) (lf 30239992635415) (lf 30239992635415)) (node (lf 1513271052682723344) (lf 122608700391460) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 66528440393833) (lf 7453313345080875483148) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028833030774792) (lf 1135019264605519907) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 35738221977629) (lf 13422461000) (lf 35738221977629) (lf 35738221977629)) (node (lf 14564376776) (lf 122608163815484) (lf 14564376776) (lf 14564376776)) (node (lf 1007727) (lf 990885386442735658) (lf 1007727) (lf 1007727))) (node (node (lf 1564833) (lf 8855419019271705673744) (lf 1564833) (lf 1564833)) (node (lf 1026932878448541828) (lf 14966489151) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1876131) (lf 747674506507681800) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 945849385739436068) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355901063) (lf 3490135) (lf 9003001993354556440618) (lf 13355901063)) (node (lf 11745419407) (lf 109962840309806) (lf 11745419407) (lf 11745419407)) (node (lf 5167996941) (lf 12819005476) (lf 5167996941) (lf 5167996941)) (node (lf 7852679219) (lf 891794099475628044) (lf 7852679219) (lf 7852679219))) (node (node (lf 9346855575561) (lf 1134996725959720976) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 119858981978166) (lf 35737953558581) (lf 35737953558581)) (node (lf 1089988771729391762) (lf 6980100132) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283577) (lf 882782499758440460) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 16644333688) (lf 14698111115) (lf 14698111115)) (node (lf 1135012671898730652) (lf 8855365009061525962828) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 138003407855819) (lf 1098986069003329604) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023615) (lf 972878684514615352) (lf 2023615) (lf 2023615))) (node (node (lf 4362346521) (lf 918834384642424856) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 14966489096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 827429) (lf 103364025614344) (lf 827429) (lf 827429)) (node (lf 3408175) (lf 882808885621522468) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476770955) (lf 3514795) (lf 8117414170323392626744) (lf 11476770955)) (node (lf 1466419) (lf 1116992771199516724) (lf 1466419) (lf 1466419)) (node (lf 990904631520952460) (lf 122608701046852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 972854491231846412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 119857706909748) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 909832139498405930) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 9003001976861882023948) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914386186381) (lf 702640712344371216) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806492703664705568800) (lf 13825114190) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 51132995575837) (lf 1004418179181199434) (lf 51132995575837) (lf 51132995575837)) (node (lf 17248952513) (lf 107762072485956) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 13690830872) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 122609640030216) (lf 7047028805) (lf 7047028805)) (node (lf 1108016365720617126) (lf 118753161674760) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359035) (lf 972886377069330468) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 7231970444888118886438) (lf 1138823)) (node (lf 129205167055019) (lf 10469408796) (lf 129205167055019) (lf 129205167055019)) (node (lf 99739700883462732043010058) (lf 1004400582834143244) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 925803) (lf 990893079265738760) (lf 925803) (lf 925803))) (node (node (lf 112709673787525) (lf 3309941) (lf 9002983988851651575868) (lf 112709673787525)) (node (lf 64325524299827) (lf 1135019264605519924) (lf 64325524299827) (lf 64325524299827)) (node (lf 5302231057) (lf 134155385077876) (lf 5302231057) (lf 5302231057)) (node (lf 7986667575) (lf 9002776796880513089548) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159239) (lf 1080969474624847936) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (node (lf 66526426882133) (lf 101162049855544) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224522429) (lf 945847191145693222) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 918813494458548240) (lf 270359) (lf 270359)) (node (lf 97926090784102505085681668) (lf 8855419057754612645974) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1827035) (lf 122610042863704) (lf 1827035) (lf 1827035)) (node (lf 3490065) (lf 909818389160312868) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221666949) (lf 3244369) (lf 7969840210036866383914) (lf 13221666949)) (node (lf 303117) (lf 119857237147676) (lf 303117) (lf 303117)) (node (lf 8634058123378647646346) (lf 972882532268441612) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943791) (lf 118754235842568) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3473791) (lf 9002983994349209714758) (lf 5301985295)) (node (lf 135802102669491) (lf 105565330604086) (lf 135802102669491) (lf 135802102669491)) (node (lf 63228026216531) (lf 111063492804644) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528305946681) (lf 9002839847275296391180) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959660571) (lf 688163) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 8043744296414825070664) (lf 68723839311901) (lf 68723839311901)) (node (lf 16644776136) (lf 891820491177246788) (lf 16644776136) (lf 16644776136)) (node (lf 115457138689183988937637950) (lf 846774596413128754) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 138548129792016) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768226848834) (lf 105015709261880) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990891) (lf 846753699786227720) (lf 1990891) (lf 1990891)) (node (lf 3178789) (lf 1098971775351734308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13745036271621) (lf 3227993) (lf 7969840214434912895026) (lf 13745036271621)) (node (lf 131403384971431) (lf 112161863598126) (lf 131403384971431) (lf 131403384971431)) (node (lf 761933) (lf 122606687780902) (lf 761933) (lf 761933)) (node (lf 16443662547) (lf 990873291277959180) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 131952334995480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 7527136375461634375738) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972369477) (lf 860285396503117862) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284664) (lf 891789699013197836) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 51129237069837) (lf 1135039058432458864) (lf 51129237069837) (lf 51129237069837)) (node (lf 516155) (lf 1080976068271833164) (lf 516155) (lf 516155)) (node (lf 8191345281055680184474) (lf 1004413780866187334) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 882808890990297148) (lf 2105473) (lf 2105473))) (node (node (lf 105563922071696) (lf 900825483422728216) (lf 105563922071696) (lf 105563922071696)) (node (lf 1646665) (lf 105014500835336) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 120956211920904) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 972880879511109668) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11476885643) (lf 3260771) (lf 7453367412465659838520) (lf 11476885643)) (node (lf 32439284424723) (lf 12482723892) (lf 32439284424723) (lf 32439284424723)) (node (lf 120960037978252) (lf 111063493410890) (lf 120960037978252) (lf 120960037978252)) (node (lf 112434528969722038816768052) (lf 6272640659568023879692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 131952334995508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 7527172407557188288576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038939215052822) (lf 93465468461098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315707) (lf 97866467393572) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638229) (lf 8043564121643404345360) (lf 103914654638229) (lf 103914654638229)) (node (lf 17248559293) (lf 8855401038958056620110) (lf 17248559293) (lf 17248559293)) (node (lf 12839352759550854397980) (lf 111063493050442) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3195139) (lf 111060607369290) (lf 3195139) (lf 3195139))) (node (node (lf 10847144907794593103878) (lf 136347495596056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 6980100104) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040712) (lf 765703198936973320) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 990902974870536228) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 990910671452045348) (lf 155653)) (node (lf 12282290311) (lf 1135026961187029016) (lf 12282290311) (lf 12282290311)) (node (lf 119310502125765) (lf 105013293711372) (lf 119310502125765) (lf 119310502125765)) (node (lf 876619) (lf 891806189405683720) (lf 876619) (lf 876619))) (node (node (lf 1946263563) (lf 3260777) (lf 972878681561825336) (lf 1946263563)) (node (lf 133602945163411) (lf 1080969471201902644) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405532717255) (lf 122609640570962) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982863588) (lf 7453232280287582666764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85771907383428) (lf 12215148598) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399583387) (lf 918839882737614912) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441649815) (lf 909824987639660594) (lf 119311441649815) (lf 119311441649815)) (node (lf 8658067549) (lf 111060607123492) (lf 8658067549) (lf 8658067549))) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 565315) (lf 136353267253326) (lf 565315) (lf 565315)) (node (lf 139103053766813) (lf 972892974609006674) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326211) (lf 1098993767732379730) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3162443) (lf 9002956955159259398182) (lf 1335443)) (node (lf 1053937981793255562) (lf 7379562406379015110684) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129206509478091) (lf 1004406080392364044) (lf 129206509478091) (lf 129206509478091)) (node (lf 1024101) (lf 1098981670956531720) (lf 1024101) (lf 1024101))) (node (node (lf 918813498284261508) (lf 3506553) (lf 891820485338775620) (lf 918813498284261508)) (node (lf 64325524299813) (lf 138546787287092) (lf 64325524299813) (lf 64325524299813)) (node (lf 5167980561) (lf 122606955348004) (lf 5167980561) (lf 5167980561)) (node (lf 16577880279) (lf 7969795157547918180364) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945346057) (lf 13423108168) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094124085) (lf 8855355999663247949896) (lf 4094124085) (lf 4094124085)) (node (lf 66526426865737) (lf 1004413780195098684) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153060609606779068) (lf 828755799857102890) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778267) (lf 7896134284241535614992) (lf 778267) (lf 778267)) (node (lf 112713432342661) (lf 136354072559706) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 1098999263142862940) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 1098969576328445988) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 882798992432857130) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 900815587817979950) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 630859) (lf 1004423672578670604) (lf 630859) (lf 630859)) (node (lf 1974385) (lf 81373255991308) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 819744752043212816) (lf 1098993765584797778) (lf 11745222795)) (node (lf 135801968320663) (lf 112162400469046) (lf 135801968320663) (lf 135801968320663)) (node (lf 102158438020455122562727954) (lf 122609640030244) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643491687329514818043960) (lf 8117414146134136815628) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361555) (lf 14362632278) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 131954818023496) (lf 106115557187741) (lf 106115557187741)) (node (lf 50033349713947) (lf 945863680263340100) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105535) (lf 97866467835954) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 100059182432280) (lf 1564815) (lf 1564815)) (node (lf 127007486189767) (lf 14966128703) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 990868890009567240) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 97863514603556) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740205143287027277828) (lf 3490139) (lf 7969885250431186681906) (lf 9740205143287027277828)) (node (lf 1974447) (lf 136351119769646) (lf 1974447) (lf 1974447)) (node (lf 5167947789) (lf 122607493087282) (lf 5167947789) (lf 5167947789)) (node (lf 16846315699) (lf 801717702841630732) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 1080953531236483100) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 9298059835337991585850) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133264076869) (lf 1004418176765280294) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 9002920912068589207564) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 79170474541072) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564855) (lf 8855401037858544992332) (lf 1564855) (lf 1564855)) (node (lf 51133398294605) (lf 990900776048754758) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 990895282047385660) (lf 8658034753) (lf 8658034753))) (node (node (lf 417827) (lf 109956800512024) (lf 417827) (lf 417827)) (node (lf 5973286983) (lf 107764957872136) (lf 5973286983) (lf 5973286983)) (node (lf 7047274535) (lf 97859890610184) (lf 7047274535) (lf 7047274535)) (node (lf 3424565) (lf 909834881834975268) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 1098999263142838308) (lf 155659)) (node (lf 8486322024707295297670) (lf 1117024657037197336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 76972189581324) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 972875381952888840) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946263557) (lf 3195245) (lf 8117450201319434911804) (lf 1946263557)) (node (lf 1089971177395601554) (lf 981894675969933364) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1071978770998051014) (lf 120956211945564) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110105316) (lf 6789167508031340363788) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1677910023) (lf 12483584058) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109995) (lf 113262583201856) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002144061571270) (lf 1098983324385181746) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389369917) (lf 9932963876) (lf 8389369917) (lf 8389369917))) (node (node (lf 6936696433977169445004) (lf 9150449830861283524624) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 14630469716) (lf 1614019) (lf 1614019)) (node (lf 138553297944732) (lf 1004423677276291154) (lf 138553297944732) (lf 138553297944732)) (node (lf 3227913) (lf 120956212019292) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 6936804527508742930474) (lf 2483101701)) (node (lf 2885984269) (lf 109961632350236) (lf 2885984269) (lf 2885984269)) (node (lf 129207314800843) (lf 891789698409218060) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 107759119400968) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 3375485) (lf 945863680867319876) (lf 1171471)) (node (lf 11363716799950966136868) (lf 16643981364) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1513252360850833424) (lf 103360468844580) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16577650871) (lf 6936804511016068513804) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330573028833030774806) (lf 13691543628) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107771) (lf 8855365006862502707272) (lf 8389107771) (lf 8389107771)) (node (lf 12691900403601495457864) (lf 1004423675799896124) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1056887) (lf 909820593149919274) (lf 1056887) (lf 1056887))) (node (node (lf 1319067) (lf 8043744265628499492880) (lf 1319067) (lf 1319067)) (node (lf 918844288368394372) (lf 138554572243056) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925349) (lf 134155384815720) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 882798990016725028) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 9002956957358282653738) (lf 11208351879)) (node (lf 11745452199) (lf 102266258800686) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 1098983321835044876) (lf 42336231399437) (lf 42336231399437)) (node (lf 17181843694) (lf 828743704692326412) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 12214501430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133605092909203) (lf 120952655151140) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 7748515293456293724172) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 1080983768276009050) (lf 12550627475) (lf 12550627475)) (node (lf 105565801365660) (lf 9298276015816687157320) (lf 105565801365660) (lf 105565801365660)) (node (lf 121510733439179) (lf 107764958167108) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056383) (lf 891813891221798968) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 131948911951896) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 76972189384712) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047258149) (lf 93468420816904) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 990893079265738788) (lf 3309863) (lf 3309863)))) (node (node (node (lf 5033517067) (lf 3277149) (lf 9002983983354093436978) (lf 5033517067)) (node (lf 1974417) (lf 864791188308672564) (lf 1974417) (lf 1974417)) (node (lf 121509793849485) (lf 122608164175932) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528306159701) (lf 891789696731217932) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12013707411) (lf 11678277678) (lf 12013707411) (lf 12013707411)) (node (lf 16711622839) (lf 9298077849736501100602) (lf 16711622839) (lf 16711622839)) (node (lf 12544308438262711230546) (lf 882810541734133802) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8255266875) (lf 972854492306014220) (lf 8255266875) (lf 8255266875))) (node (node (lf 86322065875085) (lf 702640710196887568) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 136353133035596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 51133398229021) (lf 1098987168514957382) (lf 51133398229021) (lf 51133398229021)) (node (lf 17249050817) (lf 945863683820109892) (lf 17249050817) (lf 17249050817))) (node (node (lf 3557072901) (lf 1117002666804314136) (lf 3557072901) (lf 3557072901)) (node (lf 48933166964745) (lf 111063492804616) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781959) (lf 108856349065224) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 107759119400996) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 9002812839971183280166) (lf 1138821)) (node (lf 3959808043) (lf 864776894657495068) (lf 3959808043) (lf 3959808043)) (node (lf 58829979639883) (lf 1004396184787566604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 882806686598234120) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 3285391) (lf 945859282820808764) (lf 112709673787531)) (node (lf 31339638579237) (lf 112155823800372) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092016033906830) (lf 14966489192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 7969759128750899150860) (lf 8121147479) (lf 8121147479))) (node (node (lf 5838921751) (lf 981890282822516800) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029082) (lf 1135012667535818816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798001593970114710) (lf 972882535221231672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067049149) (lf 828753600833847334) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8117414155484147122316) (lf 109960827043856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 16912449620) (lf 1613893) (lf 1613893)) (node (lf 778331) (lf 1099000918718709842) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 846767993437601828) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 7231970447087142141994) (lf 4630814725)) (node (lf 352269) (lf 113260167282716) (lf 352269) (lf 352269)) (node (lf 8634058124478226456770) (lf 945860934504169484) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175194319) (lf 108858631045128) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3383707) (lf 1098986069003403332) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 9297996782744185028662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1513271052548505616) (lf 108864469516324) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 70926621122665) (lf 7969822179145682452492) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1269787) (lf 13825761358) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1080973869248577608) (lf 68723839311925) (lf 68723839311925)) (node (lf 16644776150) (lf 1098983325056270396) (lf 16644776150) (lf 16644776150)) (node (lf 1007711) (lf 93468421324842) (lf 1007711) (lf 1007711))) (node (node (lf 1826977) (lf 9150566924451595370512) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 12819005535) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 765688905285599240) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 972870983906312228) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 1098971775352242218) (lf 13356032135)) (node (lf 16040452263) (lf 9150485876150976970798) (lf 16040452263) (lf 16040452263)) (node (lf 6241755205) (lf 9932890148) (lf 6241755205) (lf 6241755205)) (node (lf 7718199347) (lf 909808497985142796) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973577) (lf 10939170840) (lf 1140973577) (lf 1140973577)) (node (lf 31339772813337) (lf 131953610063926) (lf 31339772813337) (lf 31339772813337)) (node (lf 1089990970752647314) (lf 14966128676) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905641107641) (lf 9002893890470824935436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14698373275) (lf 16644595832) (lf 14698373275) (lf 14698373275)) (node (lf 138551150198940) (lf 9298086866831360507980) (lf 138551150198940) (lf 138551150198940)) (node (lf 138003407855771) (lf 1099000917779185732) (lf 138003407855771) (lf 138003407855771)) (node (lf 1958111) (lf 990893083024130104) (lf 1958111) (lf 1958111))) (node (node (lf 4362346513) (lf 12214255640) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 12818087944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 107762072190984) (lf 7852564549) (lf 7852564549)) (node (lf 3440943) (lf 891816085010481188) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13624254603) (lf 3162467) (lf 846777891995222072) (lf 13624254603)) (node (lf 32439284441139) (lf 864793387331960884) (lf 32439284441139) (lf 32439284441139)) (node (lf 112713499443340) (lf 108864470155334) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528305913909) (lf 990868890009763852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013756563) (lf 426019) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 131953878499386) (lf 33539064487979) (lf 33539064487979)) (node (lf 65426915254355) (lf 972882534281707562) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599003) (lf 1098955282677825548) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572230797) (lf 7895909104260166680592) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953559225) (lf 1080977167783460942) (lf 12953559225) (lf 12953559225)) (node (lf 68725718556701) (lf 972888576562495562) (lf 68725718556701) (lf 68725718556701)) (node (lf 1157563659344281792) (lf 1098986071150985284) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 30239724199943) (lf 1117004865827602456) (lf 30239724199943) (lf 30239724199943)) (node (lf 4899512329) (lf 118753631862792) (lf 4899512329) (lf 4899512329)) (node (lf 66528037642313) (lf 120952453365768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 990900775847247908) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 7969840207837843128358) (lf 1204359)) (node (lf 129204361715851) (lf 1080949679992504348) (lf 129204361715851) (lf 129204361715851)) (node (lf 99740291179273090748661770) (lf 860288693293219852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1024107) (lf 101162049536008) (lf 1024107) (lf 1024107))) (node (node (lf 112710479126669) (lf 3252619) (lf 990895279094595644) (lf 112710479126669)) (node (lf 64324987412517) (lf 13825065012) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583948873) (lf 105014500835364) (lf 7583948873) (lf 7583948873)) (node (lf 16712130803) (lf 6789203536828359393292) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642887) (lf 1135012670153392192) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (node (lf 48934106603545) (lf 122607895380024) (lf 48934106603545) (lf 48934106603545)) (node (lf 139104664395965) (lf 972868788909965350) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 7896125277042280857616) (lf 270351) (lf 270351)) (node (lf 97926681079912863791333380) (lf 131955757547606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1098997064119607384) (lf 1827031) (lf 1827031)) (node (lf 3375385) (lf 945847186716147748) (lf 3375385) (lf 3375385)))) (node (node (node (lf 107762072780933) (lf 3260753) (lf 8117414162626811232298) (lf 107762072780933)) (node (lf 499725) (lf 131951865233436) (lf 499725) (lf 499725)) (node (lf 8634058124478159274122) (lf 972854491702034444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 1098997064119549960) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956875) (lf 3506559) (lf 1098987168515031110) (lf 9731956875)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033618214931) (lf 111057050353700) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 7231970430594467725324) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107144219) (lf 1335380) (lf 6107144219) (lf 6107144219)) (node (lf 4094074909) (lf 117661166649416) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 891820484734795844) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 882803393432158258) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 9150666003643397701648) (lf 1826971) (lf 1826971)) (node (lf 98530627489893313900199942) (lf 105015977697340) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925283) (lf 882782497342062600) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 828760191729549348) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3277145) (lf 8117414167024857743410) (lf 40133852274697)) (node (lf 131403384971407) (lf 113261375242286) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241755149) (lf 105014770171946) (lf 6241755149) (lf 6241755149)) (node (lf 16443662515) (lf 81373256548364) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956877) (lf 138549404860440) (lf 9731956877) (lf 9731956877)) (node (lf 66524279136281) (lf 864793388674187322) (lf 66524279136281) (lf 66524279136281)) (node (lf 64327403610195) (lf 860290894061338662) (lf 64327403610195) (lf 64327403610195)) (node (lf 9445854497302812229816) (lf 9002902897670079692812) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129505521677) (lf 1135043456478969976) (lf 51129505521677) (lf 51129505521677)) (node (lf 516151) (lf 1117004865827668044) (lf 516151) (lf 516151)) (node (lf 9224371956933029675162) (lf 945864786217418822) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067577) (lf 891816090245054524) (lf 8658067577) (lf 8658067577))) (node (node (lf 1335331) (lf 918839882200645656) (lf 1335331) (lf 1335331)) (node (lf 4899528773) (lf 105014769303560) (lf 4899528773) (lf 4899528773)) (node (lf 16376438980) (lf 9932963848) (lf 16376438980) (lf 16376438980)) (node (lf 3277107) (lf 990895278289027108) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13624369291) (lf 3309923) (lf 882806689014251576) (lf 13624369291)) (node (lf 92487031301390908245950482) (lf 900825483422728244) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 111060607295562) (lf 1695823) (lf 1695823)) (node (lf 112434676543674628493180980) (lf 6567788564747913576460) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771907383428) (lf 138549404860468) (lf 85771907383428) (lf 85771907383428)) (node (lf 94905178124557991190806554) (lf 900825484228100160) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748167) (lf 122606955855914) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 101165002326052) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682645) (lf 95667175669776) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953526433) (lf 119860592590926) (lf 12953526433) (lf 12953526433)) (node (lf 12839492372788972978204) (lf 111057654505546) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3219847) (lf 1098989369685868618) (lf 3219847) (lf 3219847))) (node (node (lf 10847144912192639614982) (lf 138546787287064) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047159881) (lf 14966128648) (lf 7047159881) (lf 7047159881)) (node (lf 13282196222757368004680) (lf 846767993437601800) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 111057654333476) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3506497) (lf 118754235842596) (lf 286725)) (node (lf 15503646887) (lf 16107044888) (lf 15503646887) (lf 15503646887)) (node (lf 118760746303684) (lf 81373256474636) (lf 118760746303684) (lf 118760746303684)) (node (lf 876587) (lf 93465468026888) (lf 876587) (lf 876587))) (node (node (lf 1946296333) (lf 3309929) (lf 9003002001051137835064) (lf 1946296333)) (node (lf 133603213598867) (lf 1116998268757737524) (lf 133603213598867) (lf 133603213598867)) (node (lf 113813078204559) (lf 118757188690008) (lf 113813078204559) (lf 113813078204559)) (node (lf 138555110105330) (lf 7969741114352389636108) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10470203524) (lf 1080963977066709046) (lf 10470203524) (lf 10470203524)) (node (lf 138001394393259) (lf 112163071557696) (lf 138001394393259) (lf 138001394393259)) (node (lf 135804116164807) (lf 972875382422962226) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889361469) (lf 115458653700132) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 121506572181645) (lf 102264245534736) (lf 121506572181645) (lf 121506572181645)) (node (lf 581699) (lf 138552290541646) (lf 581699) (lf 581699)) (node (lf 139103053652125) (lf 1004421478253002834) (lf 139103053652125) (lf 139103053652125)) (node (lf 3350935) (lf 990910675210174552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 6936777505910978658346) (lf 7158066364012550996100)) (node (lf 1053944578863022218) (lf 105563585773596) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813212455051) (lf 882810539720867852) (lf 113813212455051) (lf 113813212455051)) (node (lf 1024077) (lf 891820483057057800) (lf 1024077) (lf 1024077))) (node (node (lf 918820095555379338) (lf 3539321) (lf 7969903274725300846660) (lf 918820095555379338)) (node (lf 11363464596172608782372) (lf 14362001460) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 7583932433) (lf 105015306240036) (lf 7583932433) (lf 7583932433)) (node (lf 16577880247) (lf 8117369110137863028748) (lf 16577880247) (lf 16577880247))) (node (node (lf 48930482233353) (lf 13422362691) (lf 48930482233353) (lf 48930482233353)) (node (lf 33539064504349) (lf 9150503904843137646664) (lf 33539064504349) (lf 33539064504349)) (node (lf 48933972287513) (lf 945860937725395004) (lf 48933972287513) (lf 48933972287513)) (node (lf 1139548161054572732) (lf 846770198366617642) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 188431) (lf 8043708236831480463376) (lf 188431) (lf 188431)) (node (lf 125907571875973) (lf 138553095848026) (lf 125907571875973) (lf 125907571875973)) (node (lf 876579) (lf 1099000919389798492) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 801734195516096548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 7748524317148222898218) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 95663149187118) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5167996941) (lf 105012756545548) (lf 5167996941) (lf 5167996941)) (node (lf 925807) (lf 747678911399510028) (lf 925807) (lf 925807))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 9003002018643323879512) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 9150503894947532996662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102158438020456222074355730) (lf 118760074313764) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445145505848) (lf 846753702739410956) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 14362894422) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472891) (lf 136352864600136) (lf 139101174472891) (lf 139101174472891)) (node (lf 104575551798932480008470554) (lf 1004418178778546244) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056439) (lf 1098976175546335282) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 105557411659800) (lf 1826959) (lf 1826959)) (node (lf 113812943986823) (lf 12818645087) (lf 113812943986823) (lf 113812943986823)) (node (lf 860261) (lf 76972793364488) (lf 860261) (lf 860261)) (node (lf 3162407) (lf 1098976173398310948) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3178845) (lf 891810589734125618) (lf 1138699)) (node (lf 12953444497) (lf 138550143057966) (lf 12953444497) (lf 12953444497)) (node (lf 6241755149) (lf 105015709696056) (lf 6241755149) (lf 6241755149)) (node (lf 16309182643) (lf 828739301008506892) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 5570453523) (lf 5570453523)) (node (lf 11511308769138242404376) (lf 918836584202731578) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 64327672078421) (lf 105014501376038) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 7969939272735994298380) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280076) (lf 981863889643962384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 119860458373196) (lf 1564847) (lf 1564847)) (node (lf 68725718605909) (lf 108864469794886) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969217) (lf 103364025974844) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368227) (lf 963880277192015896) (lf 1368227) (lf 1368227)) (node (lf 7047028807) (lf 107758515421192) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 101158828146696) (lf 6912794663) (lf 6912794663)) (node (lf 3506485) (lf 945863679390810148) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 134148204068900) (lf 286739)) (node (lf 1515687) (lf 1135043453861691416) (lf 1515687) (lf 1515687)) (node (lf 14497161414) (lf 122604942032908) (lf 14497161414) (lf 14497161414)) (node (lf 16040943819) (lf 97863514603528) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 3244397) (lf 882808888037507132) (lf 5167620109)) (node (lf 1089973376418857106) (lf 13422362676) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 999912930287337614) (lf 122610311659612) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 6936741460621285212172) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 1080966176089964602) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109979) (lf 963875879145603136) (lf 138001260109979) (lf 138001260109979)) (node (lf 8191327264458147414166) (lf 882806688410271800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 134150351650852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117288054694580748428) (lf 7527172381168909221904) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 1117012562409111636) (lf 1630403) (lf 1630403)) (node (lf 1135028616763637916) (lf 115455701016658) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3293449) (lf 1098999265290518620) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 7969822195638356869162) (lf 4630585349)) (node (lf 352293) (lf 9150485866255372320796) (lf 352293) (lf 352293)) (node (lf 120410416439435) (lf 909832137485139980) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 945864778902454280) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 3391869) (lf 8117540277710028996676) (lf 3154255887)) (node (lf 1499191) (lf 16912449588) (lf 1499191) (lf 1499191)) (node (lf 12396716463577138528272) (lf 122608163455012) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9150697582724241866934) (lf 7231952416195958210572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330573028832560988168) (lf 13691805772) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 68723570860061) (lf 963880277192114248) (lf 68723570860061) (lf 68723570860061)) (node (lf 136903762043081) (lf 105015977771068) (lf 136903762043081) (lf 136903762043081)) (node (lf 1056863) (lf 945849390168948778) (lf 1056863) (lf 1056863))) (node (node (lf 1319063) (lf 117657408552976) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 138555109113976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 81373255794696) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 891806189405683748) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 8117540263416377835562) (lf 13355835527)) (node (lf 11745452175) (lf 105564793733166) (lf 11745452175) (lf 11745452175)) (node (lf 6241755211) (lf 1098955282677751820) (lf 6241755211) (lf 6241755211)) (node (lf 1990771) (lf 846758103201841164) (lf 1990771) (lf 1990771))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 1116992771199762486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1089990970954113218) (lf 122610311200804) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775325369) (lf 7969876222341210996748) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111123) (lf 1135026963804553306) (lf 14698111123) (lf 14698111123)) (node (lf 138551351550138) (lf 927853679062138956) (lf 138551351550138) (lf 138551351550138)) (node (lf 138003542139091) (lf 107759119622212) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023663) (lf 909828289731313720) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 136347495333912) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 12819005448) (lf 118211393151111) (lf 118211393151111)) (node (lf 958565) (lf 97866467393544) (lf 958565) (lf 958565)) (node (lf 3391789) (lf 101162049536036) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597722763) (lf 3293533) (lf 9003001997752602951730) (lf 9597722763)) (node (lf 16174817425) (lf 100061195714612) (lf 16174817425) (lf 16174817425)) (node (lf 121509793800333) (lf 107764958527556) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306159669) (lf 909804095509135372) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14161191059) (lf 100066497314868) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 113262180548666) (lf 16711688377) (lf 16711688377)) (node (lf 12544308436063486623812) (lf 882798991828877354) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8255135803) (lf 9002983962463372509196) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186389) (lf 7084252365015470014480) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 138552156323916) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718605853) (lf 1099000917913403462) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018097) (lf 972885281584382020) (lf 17249018097) (lf 17249018097))) (node (node (lf 6778429477) (lf 112155823800344) (lf 6778429477) (lf 6778429477)) (node (lf 57729259986953) (lf 111057050353672) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 111055640756232) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 1098986069003108388) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 6936804525309719674918) (lf 1204357)) (node (lf 32438747488267) (lf 900805692213329948) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033081278475) (lf 860285394758287372) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772246187) (lf 891813885987192840) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093899) (lf 3482023) (lf 8117540273311982485564) (lf 112710479093899)) (node (lf 64325255864371) (lf 963882476215304244) (lf 64325255864371) (lf 64325255864371)) (node (lf 5302231113) (lf 134153237594228) (lf 5302231113) (lf 5302231113)) (node (lf 8121147447) (lf 8117333081340843999244) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 12886237248) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150619963546) (lf 117660629778496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777753) (lf 1004421476508172344) (lf 1777753) (lf 1777753)) (node (lf 141304224719069) (lf 846767999343362086) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8117414157133615890572) (lf 9150485859658302554128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 46734412161093) (lf 1117024657037197396) (lf 46734412161093) (lf 46734412161093)) (node (lf 778327) (lf 990910671653404760) (lf 778327) (lf 778327)) (node (lf 3326221) (lf 882796790993436708) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3178833) (lf 7305757423382114566186) (lf 10000375941)) (node (lf 4093943821) (lf 10469670940) (lf 4093943821) (lf 4093943821)) (node (lf 8043708269824413548682) (lf 945832893937762316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194287) (lf 1098987168514752520) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239495) (lf 3408255) (lf 945864780378947654) (lf 3154239495)) (node (lf 101717107957927) (lf 7527136373262611120182) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 108858027065380) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 8117396131735627300876) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946378259) (lf 13826023502) (lf 1946378259) (lf 1946378259)) (node (lf 4362575901) (lf 1117002666804412488) (lf 4362575901) (lf 4362575901)) (node (lf 136354006221000) (lf 1098981670956818492) (lf 136354006221000) (lf 136354006221000)) (node (lf 974959) (lf 1098971777499824170) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 131951059927056) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 105014769737770) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990887) (lf 801717702841434120) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 990885382684229668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 891803995751956615) (lf 3178841) (lf 6936804531906789441586) (lf 891803995751956615)) (node (lf 16040452239) (lf 9298059828740921819182) (lf 16040452239) (lf 16040452239)) (node (lf 630853) (lf 14966489124) (lf 630853) (lf 630853)) (node (lf 16577896691) (lf 945837295004172300) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 10939432984) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 136351656640566) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929206034056095482002) (lf 134153237332004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956054201) (lf 7453376395475658784780) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 8043618171440365453450) (lf 16912769148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138551351550108) (lf 981896874993287244) (lf 138551351550108) (lf 138551351550108)) (node (lf 138003407790235) (lf 909835989198389318) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958079) (lf 101165002719288) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 1116992771199516696) (lf 10805813393) (lf 10805813393)) (node (lf 8486466154191170060422) (lf 6375637000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 115458653700104) (lf 7852564517) (lf 7852564517)) (node (lf 3457327) (lf 909830483788398628) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11476787339) (lf 3195235) (lf 9002857885863061717048) (lf 11476787339)) (node (lf 30240126951443) (lf 900822184887795764) (lf 30240126951443) (lf 30240126951443)) (node (lf 120960038027404) (lf 108861584040006) (lf 120960038027404) (lf 120960038027404)) (node (lf 68727329169461) (lf 76972793561100) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161240211) (lf 1335348) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 136351925076026) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151174) (lf 972870984376451114) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 91269397528612) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730843) (lf 8043483056850111528976) (lf 121508719730843) (lf 121508719730843)) (node (lf 141300197728441) (lf 8043744299713359953998) (lf 141300197728441) (lf 141300197728441)) (node (lf 68725718491165) (lf 990902975072010314) (lf 68725718491165) (lf 68725718491165)) (node (lf 3162371) (lf 1098987170662613062) (lf 3162371) (lf 3162371))) (node (node (lf 10846928735012479320070) (lf 13825064984) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745221) (lf 120952655151112) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751488355205487820872) (lf 6979616776) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440955) (lf 108858631045156) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 9002857875967457067046) (lf 1335431)) (node (lf 129205167022219) (lf 100066027552796) (lf 129205167022219) (lf 129205167022219)) (node (lf 99740291233316286277107722) (lf 1004403881369075724) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389533773) (lf 882808885621522440) (lf 8389533773) (lf 8389533773))) (node (node (lf 112710479093893) (lf 3375481) (lf 9003002003250161090620) (lf 112710479093893)) (node (lf 33538930286629) (lf 119852807913524) (lf 33538930286629) (lf 33538930286629)) (node (lf 5302198289) (lf 122606686879780) (lf 5302198289) (lf 5302198289)) (node (lf 16712130791) (lf 6936777489418304241676) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429905047) (lf 918844286085726280) (lf 14429905047) (lf 14429905047)) (node (lf 4362575931) (lf 138551351017536) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882121) (lf 882810542942093372) (lf 66526426882121) (lf 66526426882121)) (node (lf 1153060609606975708) (lf 990883187419480102) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778273) (lf 8043699229632225706000) (lf 778273) (lf 778273)) (node (lf 97926681115941660810297348) (lf 136353804124246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 1099000919121363032) (lf 1827023) (lf 1827023)) (node (lf 3424537) (lf 972868784883023908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3293521) (lf 846770195413827626) (lf 1105927)) (node (lf 1351112876378849292) (lf 136349911810076) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 1679437) (lf 1004421473555382284) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 120953259130888) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956871) (lf 3539327) (lf 8117540281008563880010) (lf 9731956871)) (node (lf 135802102669463) (lf 900819986669961270) (lf 135802102669463) (lf 135802102669463)) (node (lf 63228026183699) (lf 122609103093796) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950943320) (lf 7305757406889440149516) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107127827) (lf 688195) (lf 6107127827) (lf 6107127827)) (node (lf 8389107765) (lf 9150548940839411433544) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278219) (lf 1004411581708681284) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105591) (lf 891810592686915634) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 10469212184) (lf 1237135) (lf 1237135)) (node (lf 98531217785703672605851654) (lf 107764958093380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 891789696731021320) (lf 1990851) (lf 1990851)) (node (lf 3227941) (lf 846774590507466788) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740205138888510980100) (lf 3391835) (lf 846774593460338738) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 11677630510) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 630797) (lf 93468421251114) (lf 630797) (lf 630797)) (node (lf 16577880275) (lf 1098959682335047692) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 837759151358033948) (lf 10805715085) (lf 10805715085)) (node (lf 35737953542169) (lf 105565599039546) (lf 35737953542169) (lf 35737953542169)) (node (lf 51132995625029) (lf 882796792805621798) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521802424) (lf 7969903243938975268876) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 51131384569869) (lf 51131384569869)) (node (lf 516143) (lf 1135019264605585484) (lf 516143) (lf 516143)) (node (lf 9224371956933029609626) (lf 945864779774967878) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658067569) (lf 909830488754569276) (lf 8658067569) (lf 8658067569))) (node (node (lf 303139) (lf 12885426200) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 105015306240008) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892455) (lf 134150351650824) (lf 1892455) (lf 1892455)) (node (lf 3326259) (lf 103361072824356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624500363) (lf 3178857) (lf 7969885253729721565240) (lf 13624500363)) (node (lf 92487031319405306755432466) (lf 918839882200645684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5302214727) (lf 122609103700042) (lf 5302214727) (lf 5302214727)) (node (lf 139104933028083) (lf 6936723446222775697420) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85771907383428) (lf 864791194952532022) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648939) (lf 109964048269376) (lf 103916399648939) (lf 103916399648939)) (node (lf 135804250415315) (lf 1098983323848310826) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250171) (lf 103364025614372) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638221) (lf 864770297587728400) (lf 103914654638221) (lf 103914654638221)) (node (lf 17248559289) (lf 8855419053356566134862) (lf 17248559289) (lf 17248559289)) (node (lf 12839492372788570325020) (lf 122609103339594) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 3285391) (lf 972892978165776466) (lf 3285391) (lf 3285391))) (node (node (lf 12282355879) (lf 14362001432) (lf 12282355879) (lf 12282355879)) (node (lf 5973286921) (lf 134153237331976) (lf 5973286921) (lf 5973286921)) (node (lf 13282196226605860044872) (lf 828755793682972680) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3350935) (lf 972892974139195428) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p38931 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ac14644d78726135a268c39309a10f5e1c783d68a2b167428a45138b3a144a288c59d0a210b1e1b282c685970d94165429183d60a42145c1eb05150a3e0f5828e845307a411443d9871e0f621eac38f07a90f461c783d087a70e3c1e94439872210e221dc391087513561c984d48a1b1674286450f8b3a143a1c1c361070515862cd85608abb166c2ae455b8b36156a2afc59b0abd43ae1c890eaa3870e3c8e151a38726468a8c3c1e9230d44962ce9124a29307ac8a4512f86ca44ba8e6c03b21f5472e0c481008f3f228c3cf47b38f6606aa8e4c5b70d09214e43988528fdb228c3f651c7809a072244dc67b073e205444d4f1b9e363c828e2c24f00ee08922f7c5ef0db5470e02a85f107b1470606480c5004d0e7e1c2839ea37f46d432651bda37a13742748f6ca37b3dfc2718f6ea3771bd42c2872289a70e4c2694f1b9e36138c78c47af90161eba2a4c1430dde12e42a451b98dee0c4a8cdd19b1e0146de294851b13fd46d631986310b85228645188a0a367112c2328ee4a3631cfc3a3871e89a7199c26951af8b3a1aa41e4851289a703e426951ad827a12e42a351ab8722185c2e151a9806e4472894c03922510c561b18314876711a41d951a781de13528d2c59d0a69468e2cd859d099d46862f785eb0eb109f60f2827ca33f0e4c07784d2a33b1bdc18a519b9e0e137c785514d8ed645328ccc76d0705465e1c984d2a32b178c02385fd232701848c8c8870f1f21c43c74edd9dba11fc772518f815e092a8c6c1d70692161c8c4431786c60c5a8c5c3630dee0c5a8c4c1490325461e30b807f044d46163ae86730e1d42a62e585fc8c7718fc31d85c287370e141cd50a3a15242c41f790a2a1530fec1f190b89dc314ac59e4a738a4614845a349c19382021c4b549cf939e29cc2258ed0950f0fec2e5839e94e7113c4e7cee108c23b2a4e3c459088e42a24e2c9d1138a271c53682e514e5271e16c82dd150d27164e889cf138a0b6c4e351838e8e1cf4370475f8ebe1c3a8c0c3630cb2197418c517f86c6196432e8312902b21c440a517d8e3a1a1a8bdc76d0e4945e6316835f015e09228bbc76106dd45d61c284570ba20e728b9d15b0ed21d628b8c38f0b3e16741ec47db91521f6a8b7c6210c462dba8b6c0c301c145ae2e78feea2d303e426b42b586ba0ad28b3c78b101d4596017839ca2c70e3c02780cd07b10a1601389e1050a0b2a8b0c075086d457e2ce8abd004e05140e4515d90021f4645a87d0836706cc0e280e08f4f22c43d3515b8de61bc42e140ab8c1e190a053c0a7002a02aa8acc0750871455e37a85850e4912462cf80cd0921455603a843aa2a700dc8888026a2a31bbc0a182f8a29f0d8c37f914d8c621d628a5c59b06c61c043ac51498cce03e414641978cae170c34f8688832b06540d68196a28f17340f851458bce012c1e0514380be1ef43c5c8ab0f15450601b818501f91b8e37b87588dbf1b8c39f86dea27f062c054513d8ed61c7a89dd071030a3d4a89cc0d1014944de11d8eb4a22f445c31451358dea1c7a899c0d100bd44c60768026a25b02840b681790391444e18281c8911f22744474d178c9617ea68ad12d1f9616cc2d68d151a2e08ec11782391d6a40bc8388225049e3d4c01b8185222544b68968fcaa25f1ab408f82ca904b2094454880ca25b08bc11d902f00e63ad2895c5bf0b5e44a623783b2a24f1994380828ea24b1ab408f8510a24700e41d751218d8e447e3d088731149041e37a855c8203041c00b8100a23b01cc0504003888a000a88cc3912231446e88880fca233185c03f8438a22f168c2fd511580e60934112511381fa008488880df0141444607580e9039144262f29109220b17f43e3d1050f8d12463208490a1ff167c32084949f6308cc7db47299f6208cc7eb43ad871a0eb2393c7270e7a1ca2876c053004d00260f590ec8007002400190fea21f167c248510d8f9a20864388820a21722a44124819871a0eca3bcc7791031442600380010bca07ea883c819220b22a443f50fb871a43ea423c6070c0a3ec23f8c81b104d1e1e3c387f08eff1dfc423510380120004440c5e3077d1df63be8880a20317f42d286788fbb1dfc3ee481b8efa206a87fc60508390ec61c683b0a1fb2094454888a8f9322ac3e450fb8bb60eca416c0ed02091e0e3c1882ca1f322a43e350f78bca17f287ac0ef02091e6644b8798a1e7075c04c818e957b046408e802693c3046c08b802693af1bd40a5855c915b1fcc45a88ac86e30d641b8468d81da0a32343c68d0b5e1a1a4e8c9d713c20b8c16b89d093c3275c55e82d513c1275e17082d305be275a878c1e704b20882877c32515b943b6076865d051943ae0a3814b087543a62329088a1c706c40dc81929f9b421c1528fcc856f0adc178508ba1c6422c1fe908ea1c70fd41f98e22a0b3079c2db828304193ef67de90e320b1439e74f8e69053a3b22871d0e31fc20a548304fbd9f7a0a84149829f1f8d43963a2873d02920c52871c29705463efa82cd0e31f7b416414d82a51f7941667e8829920b1438e7e49057053a41da870c64b20e9437e24e8b50a1bb129424b89a8a1b7128c24c8b2aa1b31d143a190d7809a01440e450d5974a146c5cc50cd80724332869c0370209434626d84e51f01433e867802b005a3912867cdcb006236ba866c46b0765) (q (ReplayFast.packedGroup 6 0x4abe58e8af7174a0c7c0a19290a3c3031c8f051318362438c0c8809f226149ee08a927aa55b0c7c8fac21523e94aae0bd9110a55300ec08152a784ea409a952c2fb06e21fd4401525fa4be0e72950c26d25414a8e8ae8248a4630d24918520d8b024832950c26b04ca1dac4dc8b1d14ca07540579253170a126c5b685870c9a1d24392831b06922bdc5568215244e1f44400836b05be282294fc9b9170a127c5a3529ba53626e294ec14923394a6e5d584a716d94a6632e922ca4d7197434442fda2f249ac17e5297827a15a40b25295a4f205548fc8316a52706e48e28316a5232bdc532927d8dde49f2942d285029e0a22947c04503f94a168a4928505154a3630a8226a517072c0b25289a3fa05aa936d26d02c94a1e3a386a70d5a467c2ae52858cca1572941c27522a14a060768288a4ff047c289527d842a45e493582faa4f71a6c15a5279885649de0a9855ea4eb108c939c73d0e8249c62af926f8372443a3d7c7af02cd49b63d687faa4d71fd43e9526983e6225a3d8c79f0f61499e3d7870ea4cb00dc05052638372157a930c77d10e9497e2fe925d8efa203a92dc1d722d949663cf880506e5495e30b910ea4ab17b41eb51e38dea478a929c76b150d49461e3848ea49f1e9c0b3524d8b5a16ec34451f9844a088430b91f8a4970f1c24952498de6089a923c3c3080d491639292438e921932920c37102ce48fe3d68806a47b480c1cf523b8132457a90bc13b242d48e60a28147004d485e1979216a46f043c09852358cb6467a919c2c1051948c60a4918aa45f11e4916c5db0d1148ae39f87470e4948a635287588cc319843ac52278c5e0922912c1d92311488e2fe92218efa1ef290fc6150451487637f8316a3d70cec8f5521b842645e290cc13b242f1ba417d52158bb60ec2909c8991005484610a82faa41f214427d520d8dea482e0a591e2a413075c04e916ca40f1df4446520580720eb2901c7c5102d48064f082cca3ff1c042b042878df605341438318a3fb1ea48fdc79f025947e60aa855ea3ef1e9c3d947af8f5e22ca8fac1430dde0bea74ac23b1d2947ce1e285c2a3e308848c3809708ed47be31b864ca3db46b41b851eb8ec20dc28f4c14b0abd479e2f883d6a3cb06e4070454b827a15bc373854aa3c7108c2af51e1884e02028efc4230921477621191db82aa1c042af51d98786123a8ebc3c309261d3c28951d5839e474e3b38370a35b1e6c403519580ea02a28c7c7a1100d45de317824aa2cb1dfc409514d813a063a8a3c47b08ea108c2c6512d822204b288ac1ab10f5440631a8492950f18d432648bf8786144a45ec7f305f122ee07c8667051d22e6009801d020922d601b912c850b0d9414248b18b924402457c3ef232922ae8de8f74915316548d645498b2a1522451c02f150d2276379914c87670e441d9489786be463a440c35922ed21ce1c2916490e30e1c440486583be451a405c1e922290dce1ac837284930d7c1244421871210821ddc38707750f061c383c083fb07840fe41f983c207e20fdc1e103f507de0f081f684970d7c125424586be091220ec38908390bde1ad82f6848f0d7c12341f183be07c213fc1e504fd0dbe1ac836e86db0d641b6436b86b20daa1cec38507390e661c2839887430e141d044c38716130a1dec38707790efe1c383be89830e2c26044c78716131a2a3c5950a8d152e2ca854a9013202c40447fd90161ff23f7c80b0fdd1e8e40587a2835721cc0d547ad90e61eb2419c87310651ffe43988648f3721cc3cd47a190e61e82008c7ff00211f163ff87c48f2f1ffc3cb47918ffe1e423efc7ff0fbd1e06438878090df21c4437483f90e220fa3cac8710f2920c644b88308faf225c3eb484b9146212a3f2c8a30fc921464518850913322c4457485f9162217a424c8b110911fd645887f48fc722c43f147cf91621f3a3c2c8b50f09213645a884c8fe722d43f947e9916a1fa244ac895113121b644a886c90bb225442e486b913a21aa41dc89d107520a644e88288f2722743c948599156216241cc8ab10711ee645487b88eef22a43bb48439152210a39dc8bb0e7522de45f873a90fb22dc39d487b917a1cea43cc8b90e7516a643d85a890ef21e42d4487590ee16a23dcc8750b511ede43e85a883571ee40d547b58f6e06aa3d8c7b503551e163d881aa80231e1400847818f0200423bdc77b00211dde3bb8010a3a311ec21d51cf8076206217ec35b05f90be61ad82f885f70d6c17d44f78b2e13da27cc59709f113ee2cb84fa8907166424150df8946437a20dc3890835107e1c4841e88330e2420c44c5871613128e2c1e9238946e61b191b8820f166c083519986c24662894c38d225146ae0f491aaa33b0d8c8ce518d813a46328d3c393234d45861c89160a2d3199c8b4515587224552893c1eb224d45461ad9150a2b30e448ac5145870e4512895c0392255448e1c6912293af16144eb425f86ce097a24ac59f092908860f48220844b07a4112422383d2088a866c39121990ebe1c683ae8ab3166c2ac43ab871a0eaa21ec391087910de1c88436886b0e4421a468d83d61a32247c59f091d12362cf848c8927167c24942c986ca0b22166c36505990b3e1b282ce899f0e4c267431986c60c62189c36306250c461b18310841b079c106422783d2089a878c07721e10a260f58288851b) (ReplayFast.packedGroup 6 0x8bc97e4d6786c60d941b38d5785160a242db8d21803a083268cc3e107f62fa263acc751a9a33445fc92f51ace0f8c01a8d211af6112c43988170f8a083c0f882951a3134866ae822f19f131d663a8d2106c608bc69d918717b934ee3a683630eae0d941b38d3b0b6a1864106801b044134ee1b18367045e088c5ee4d2197aa31d697a836306c24c1469d8cb5006a0fec9868d5708960e7440b87c510ca0a6411d8c751a423164615530da5ea357497c5305a5ea1d5c3a283ef260a32c4326840b0c96115c59253058bc60fbc023802d260a4c343dd87c30f7a1de43c7877d261f21c402f84a10bf54c361b1836110ca0a646378d1f26170d3411d8185184d4c1691083ef08ae21ca910c02d0bc60fbc023836706c2205c40787910efa017c2fd80d10c8a09c26aec36306ce33ce30b807f045133a6429887a93372f6c97a836306ca0d9c4cd85ab0b8a16b42d785db041a00fc00d801d045235749108ce919ae08bc67f4ce986c60d941488367045233cc653822f19d133ce1b1836704521d5c0e2930519e6334467c802d053a181c24981f108721eec6bd910b08fe01b4983c445083933ce1c3865303ca0f6c1b183670452178c98587790f724c1c438847d0c0a10e4679530b87b621fc68b5309805a0a7443253078bc60e1c5f0530586c60d9c1148cb525f308bc678522197b6266c1b383650b56083400983ac9abb2f54688c22f17b931ee91085fa97c3181c3dc499d933a2d8a4cdc99b17b64be410787450ea62fe45f08c7b0db647345e74c7ba5ea2fa40e2875709260d8c1b2836706c2274440c8bd5002600540148039041a21945e585b50f7610e4114910b17da2f7423f806b18c7183420e4ae993ea2b0e6318ac6952f00b4629499f8eee1eec0f8499d96da148c4f9499b97b64bd43ab81c506ca0d9c249899b1032004c00a820d0b6a10e24cdcbdb25ea07143ab8493133a13c497c874d03760d941b388190026005c01d8039041a06cc2db9197180a158463d8ac31aba03644cd84b9133d267654b92f917b64bd43ab81c506ca0d9c1b088190756004c00a803b0072083424981b30b6a10e46028c7b133a14bc10789c515d1318e16c82dd16112ba60e2875709263444561c0d908fe26624cec0d913392a5e5ed836306ca0d9c54b88190026005c10685b705212a5e1b292f90ea62f6c97a81c10a262b0c1b18ae9103200ec6318275152d4be697c8bdaa44717349118864a607175c980c29d03e14bfe29189aea5fb088467452fb844633a26d4c5d71b514be697a8757038a0d941b384931032004c00a803b007208342da8439180a111c63d52f7a1ba2cac24d8994a5eb0d941b392f38be2015410652f18b6a006c10652ef8d6214ea976c7030b210eee2f183baa5d715348aa52e98e3a0d4a973c5db22514b9632d8682a5a30d8c1b28cdd81f2199c1484cdb8072206264ec36306ce4b8262cc1850699304632e828a97b732749688cdb17b60a6466e8c5906c60d841a6818518214b8e1b2836125b71b541784ce7830e434a5edcbdb25b6339c2e6821106ca0d8401688650f7a1df496f83db0c961802970c07304414b7e35882f0a5b74b6c5ed52dd87de178c02383c0a5b7339c3ab87450c9a10043258a90a5b3193496bc36706c209c296ac4fd233d4b4e0778102a5a30d8c1b2928118b1304611d8c10a59f194c33d52cd8cb6469a95bc523256d4b2e19a8880a5932d1459584a113294b1e2db83d5258b133428a46618cca1982961c1b70ac147ce8878493085a47ca960c09d03ae064a1cdc045005e01848b3839aa1db072407990eca57f0554380855ca57b02f405f8026a35b46b41b952bb82761ba417c52b98d560b3a90cc343042a486295bc1110d2a13e28a9c07303d2454a958c56f0ad22e528b7d16f175a189c5b54ee18a4614a45c44a7394e628244f4851f8a3e27fa539ca731dc22e7a957c11f0a294a9e34a86c2a54305140c649c7938e273a079c0f701e60722948c1d3066a1d8416f836ea49726e424d8b84a46f0d8c0a481c8a467032c31a924aa41b052418b518d83ae027405f80e0a263052c214855e95ef017491b49b5a0b248ca4aac215254d23460ff825e85fb0bf495b92a1231a4ad494d920d0b0e4ac44aa8ba511a21bdc1a48149233a1c948bd8741163a124c1e18b9f22d22ab45c983310972192c84a48d1a542463495b89b9256a4a6c9068ba505fa2bdc0a188d106360d2c9488b1d155a190424881d523a6461c400825f0fe607fc9418ad691a32bdc950918d256e0bf495a88d10c8212448c3826104be2c7410781ff063e2b5c870898985b22822468d2a1231a4ad494d920d174a2bdc0a192b713724ae494842fda56e4a848c692b5253648340d880c701960334532862d11a2254c4aa8ba513124abc57b834b23320854377814305d20bf456b8275155926260dc8587226123460dc80ad0b0e233c46889b525762624898c3492262467295dc2150dde050c12487d30fea0bec95cc32515594ade9508baaa41f045434d920f100946369508bab231a496c04e862316d9495e112863924ad46360eb895512a62e1424c849d16da2d1c2c3809d231a11ec1318af701c20e945328215015a06e405e80bf04d2009c913818f163a03bc3e981070fea4ab45d252b5975626e42508b84a56719040668492a56326e45d584a9168d))) (q (ReplayFast.packedGroup 6 0x4d0e07784d0a6831b5429a533f872645a299ec1890b194cee35891a4a6731c040aa8316a3cf01548f353378ede1b82371c76b0dc54cd692e85faa3cb06b48f252ffa5fe26e2999c04b03f52f96035845117c94cc66e7829d1b954cbe147932d8b76089a995c2ff230d4ca63b786d9264f1d3c326532586ea0d3a990c6b70a5914f630b843a898700e401d8017002a176c1d483a70a7a130a523ca4704fd14f629e8ca8a5d714ec97d87cb8ede1d6229ed2e90a7a1f2c3eec23b1e1d1f2e2d685c50716194411d8235047a4bac77c8eff1dee089c11281e10bca011417982ff04823bec0fd80e70f9643e43e487dd10fe21d413f861b0cea17e2987c58902961642983c5890b224bf60a58560a5f714ec3508532a5d708d477c8cc1849a089229ec5c51c8a397c26e92eb1cb21ef43be84010c964bbc30044c38b5a17142d58017002a004c1c58ca925d233047228e5f03be194497587bb0ef2442c421853d1caa18143dc85e31ca60f541eb847d09e2130c00693068a7b10ec21c853d08fa130492084f107ae394a97cc5e5008a07ea975c5af04724c247278e4b045e392417f828e997701ac3028cbaa5d3372c957c23b1b5d49062f183ef008e0efa5edc5e307de2f6a910c6f70e41440e2f2928e9a2f178c1f785fc9997100468b4cc188be10045904cbb88a61072654cf0d188308ec72e4c358d5a4aba609c031005a36f2536c037197604120fac74d0376305c0fa8299052a308460e8ca925c6310461d8c13186a4b342af841314d9304e27285d9006a304c2308ab9185745941d04c138a7e29b61178c1283eb08e46108ca91882176401a800314da304c6608c350cb607d42728c3b25c64b5460e8c2b0562179c02581f103fa29be3e487bc83eb0d8c1b28a6f14f209ec0fa4cc189be039c0fa4a6d98821d340dd84130abe4b3461a84df14d932a61b1836103124ba2653c54d234d32862ec803503e131763b2836f180b29ac3614a478fb61eea10bc89b042e30123c2c785100107d6001836306ca0d9c5378a7903ea291a56ec6d522f9267e0e79240842f32741178c5c83eb085c2ec8035070a07840fa899e9573039c32a84c495671b543434a6b9012229a44dcc5317da32c46058a6b156632ac6548ca706ca0d8444d829b19ae4b8c6638ca115ba09d418e8ab895bb32c4655829b19ae4b8c6638ca119560d8c1b0833115b9328601b84db09ca440a44dcc0b006e2fb46588a6b156632ac6548ca706c6327465082f51136194c32a8cd719824b8c0778cc714f2041427281871995226e1b18ab319562fb46538cb1181629ac6548c9d19420bd41b28cd117aa0fec53b92fd1a9a0d8420892e305e2335c358889b006e4882968c46d25d54a063b28c598d86229c4048372956b1d941b94ab398160d8c1b0834d030a314a536c53f153d29ae6058c5914da29ac629836306c206141a94a6d94d6329c00182b106c60d941b08cab193a328417a8ab306722ad2535cca7250232ac149800305620d8c1b2836114d60c7c5365281a5a24a0466052f583160d32940cc53006e4a02968c4e309be335c38e8ccaa47b16b491e5281830a43d2673c0ef19cd488627184eb22073304665818721e9316665380030562302c1b28c5314de0d8c1b0829318b232aa68cc4fd07ad2fb65f68d189a7710fc0544d1986c60d949408c52992343e40fd4bed99022fb46484d11802e00840524cf180360292676c017197700840544cb585ba0b9455c4c8186ca0d8c9404c2f808a01825f6c36306ca4a045f692d106c60d946408c2f09c6304464b4c6f8006319e0f98210985f00d41c280030bca0d941b08bcf008a0fec451880d102e203c87c87c50efa07f443290a905ae1ac41788c6697db0d8c1b2928118dd2f9629f841e97b7011c617499b87de4bea438c77d0fe3178c32583e70bf5000e43887f117ca266c5ed92f10006173497a87570e8a0d9c1b0864d04e203441178cf117d3178c1f780470c962f7602f91910bf5266e3f8899b17b62f745e5846b1a752f765ed92f10fe208b45ee4be580062f945ed92f10fe221c42e6899b087e4bd468c839d1a222f6c97887f110e2173497a922125f12f965ed92f10fe208bc67640038fe200b4018803510e2266c5ed92f517ca2f2c5f483e708d6000c5f64c2f88fe0efa438c7f117b608bc9788cf88fe321c4990400388fe000c3f8910290e330bc000899b17b64bd46688cb517aa4bf41f78cb110e232ea96cc7570e8a4b62617d321261e266c5ed92f525e2334465a8cb119422f541f3804710e1304e6098d5d185d4c8e2f185faa643302c990823519414c869788bda99774bc46504871887e11ac65d860508fe01b443887f108394c3e66885cb133610fc5ed92f51a320e74407877d102e1e444068779196a2f5402385e3261d4c7e54b8bcea63b196c8cb531b83e2480c1ce52fd806a4bf298cc185015108a62dd8228a62f0a8c0f85315805e0e7c8b3805ea62700bc40b880f0f221df403082dd21514bc61b1836506ce31d611192f10441266e4cd8c751a9b35342e685cb196135366a685d919a131d64cd8c7517b54c461fd90a8a61b062407f530581ce1dda88fd11f02594bf60178bd4a5f7011c030523d8b761a126bdc013003a040a6b3d23d03e131d663a836306ce359c6538d7b0b6a08bc97d4d7b86c60d941b3820d0036) (q (ReplayFast.packedGroup 6 0x367c6c384e109e5034e05c80b500864d1c99d80d282bb03644c940d38b36034c6cf8d9502b713642bf40d380d21adc6c384e109e9010e9a38d731b061384041874b0e86117438f84770e122d7a007c0b9016a020c034874b0e864d1c00783850b9600cc231804301a635cc6c184df0ca20e84406815b0f721c7c23c87091265056e2ce859f0bca178c67191c31ab5034e231803300d2172c1c293470b3a164c2cf806b08e62f046ca815d09d60fec45180d3101a205c407877921f2442c3c887970efa107c20e80d70a82056c6b091c319ca1794022910303f60e6c2fe85fb0d2e18b408786b50a85056e2f180470902056a239c4630066137c5f28825074105769a38bf2808702e405a800f00d24d1c2d1815d1ae6365403586090c162fcc9a380d90085056e1e085fd00c21acc35a8ce9256d010e23184eb01a600cc2e583a1102e1e5c06b83fb101e1df45e085930122056c98893150d661ad4021911481a70fec2e5804101a5057605c80b508e6003a069c0d32629035e231803302ba035c048447388c6137c041847316b11c1e3d188b6801f4d1c0348d431aaa351c2e4865109c21c1c302853f07122f9441587830efe1edc00784c48e0f16742cf85e50bc633848e18d3e876f0edc04845438a86150488a457f8a7e2e32279c53f171d02e66bc857f268e363403487550e8616742cd84530c9a192c5b48b6509722d6a05ac06909e61c1c05a823b199d02d605c934508a21e342e5803307e60e7405a88108f27166c2b48b668f1b08ec659473b810611ca05ac82901691c1e8e6857f810611da27ac53f26d113ce9a28083038e06d40de859b191e31fc0c78c850a7e13cc5e980e101b225da279cc7f191e4d14642853f0106021c0e381b50b3603844d844bd8a7e2ae220bc65d077303b414740b9847632fa05ac60517ca08ec66240698172366c03480b51aa2269c9a28d91036a06f42cd83b91b46136464a8b8d239a14fc6bf810108d6064a1dcc0691a66269c05a8d5125ce08f462543b78f1a017a0afc59d0b3e2de205cc9a7016a35442ed93451b22071c2ce81b50b3e14cc2028bfd1ad6325401d80b91b464b9c1d98c4b01c235fc06c847f134a268a05cc0b51aa2269c64a91cd087e167429984051ad601a469985db268a36443a587430ac602e486687251afe1c3423f8b548173158c4d38bfd00d234cc9a28d91038e16740da81bd0b36312c0c980e101b2057c4ba8977097225ca034c9a7016a35442ed93451b220e2c64a803b0762040c08083db01c603b40c28d0b189607945fe802b0172366c2028d6b01b2011c02f87890eee01ac03483b6817302e46d18bfd192a269c080818518964d146c881c7036a13649b840b9934e166c38e858d0312325205ac9a7268a36442cd80b509be32546d180b91a661c7499e40b98472335205ac5d1269602d44f7839f017220321dbccfd1afd070e02585e7077d02e64d3859d017214d436a8d1d268a36441c581c30ea2166c2cf8b8d17122dcc49d84bd09760edc6b591c3059a2b3416a8aa0876f166c2cf83b9076e1ddc3dc8067082e180c21e8d7e816b27bc1cf8c950ea21d0c2ce80b91b363b845c986e10b3e2dcc4d393451b220e2c49d880d0b362e345c484bd016a13d4279881310da04040ac87070e0615fc6d1858726ce2d622bfc53f0afe35fc21f87928e0f269c55080b90202167c2ce8d6b23862dcc2cd8b8d268a36445e28755038e164c5ca86e7140a368c29f8d7f26ca097c52f862f090620d441888090e764a443838b1106ea34ca502c189067e34ca4f7c59d07b627bc2998d9a934f36b421f89a7140a35424d3cdad134e117c6254b558b36167c5c08b550a7e11ac6bf4dada6d635449b989a7a6de368c4d38dad0e961d0c38f93778e122e529bac5af10314dce5fe8c4b26d635444d381c7036a4dc607080d9135527c62ce859b09a2468c00e85b722e1269e64a8dad038e16740da93471b22138426e8da31b3614cc9b78405189603846b58bfd01b2269423f89f11afd26962ce859b0b3e269425c89a6a6d736b49b8934b26d533f69b28cfca6d702e42ce936b0d6246947708d9aa6d732546d6936b0ca217541d08813112a19e43848da30e16472c699537189c64daa9b7c74b0e86166c23785890b16062c390536d81b211fc4d353698b362e329b2c59b0b3e4d4e03f861708794d3e32e828e93e311a49b249678e3a16324b2c01b014102e69a781c7036a166c9b48d910172312c0708bfd01b2259c25c89648173166c9a980b90e0616340c38c9493df0fe45fe40b981724d4c9a7859b26ce27c44f784b926d736449b4d34719294d9e2cd85890b161d2c3a18a051aa24d946bf84531896062c9738720a6cb166c2cf8437086a00549adc5ad103128163c9844b1afd02e65028c94816b02d405c8776940b4d3c2cd93471b224d6c50284b913f94d6e9a9858702014d4e9ad8da30b364d4c501536385fe0d3a9adca0b26b632529b0c01b08794d6e9ad8100a6bf0bfc1a6535d859e0bc29adccd526ae061411d8c4aa6b3118c1d053578e961d0c392535581da040a9a9c56713f14d4632e868aa44f02ec913534f8b3a27fa9a6c5ad239d4d2e01a8cd490b3216440752a3817618bc95147938b36167c8b0846518951e363c9878ca427484c38753498a462a9a9a3c59d0b364d0a9a2c65b2345) (ReplayFast.packedGroup 6 0x304e01a8c12993f1a949624c9b865e4aea64ac583226132260e791ea990b16048f14c7f8b06482a451c385114531ee061910093af166c4eb4c79806a0e72639c1eb03d231961a78c6186ae052418c40d38b96034a62dc03908d6465262bc54d0875312e2e085bf157a009c1e585129867109c063848e984f1ab493f4c158d2e0ad25fecbfd168130265d992c89807052c2ae4bfd9362127c5be4bf38e9e1d2433491b497cb2f9420083e71c5d2f9685b83e91c712f1637c8bc497c3014c1e94bd9a14638c41ee8e2897a706dc0d7818e978b052c26485830ab92f0600e8119258d2ece5d9849f09522e0a5d9c9a9093a26da5cfc60f08792e3e2c184d4970317a41ea4b7f8eae1d3c2ce811d0a262dee02781c896eb43744d0849f16a12da65b489b7094626825b4c4a9094a2daa5b2c205059918be586849f15fd120e05d862f09052d567a082991e112cb61b5915d112d2ae6081818e940b075c05f81c8934f13ac7c649a5934e28144d283e71c59281650289a787ea269a502c9a51c4d27c61f48ff693df3cfc14e8f7693673d1414e8f90934f10041f490a4934b0fcc1ee8e3483eb07d461349a38cc20a3a4c9c59f018607224c4c1d3025925de0f3838f0be2456a4afc1cf03aa074c4af486b90d621124bac597173d25ce504851d173d24ee13a82aa9273185c03f85870b0a10ea499c6390b85227e039822690f71d043a4871e90e31da436c484d83b20e0a41ac2db131120c62ed8cda904b19743424823830a46a240dc2ff082d1e8e0078c1e8f2f003c61c478da54e213444f478385fe0d523a8c40b0a65024606c80908e470d243914743880a14e2383cc7b03e11ad60c292648d670614080466d8eaa1d0c326460b9022182644786288bef061c08041fb83f6169e87c87888a8703b42a0c0370205114601a8d6684f301142fe87c703f507e6039822482bb1b548d240b58f22208a034d3491395012662b85a703f2326c2a0860b00d2315c2e681df02ba003c604838910ee223c13c804918e64dbc6478709089e02d213ccc5703be07e403485cd001e3024305815d193615041c48877111e21d43be84450c9617dc31485430e1231cc9b78c8e83f3003c604806903f2012430485db18e507e6305806918ae17340ef815d001e302422885ad0bb631cc1c280350cda31fc225839d101a205c87c87b90f8a08bc630823918da202c62d81f100e6089c112824105fe319413c81f88cdb166c2cf80750879182e302860718fe4d94630460987b60124639857f80720ec2228c45118ae003c60480690eaa1d0c2cd857f18e64b9c647860918fe14fc326864b174518262cd859f08d645822bfc57f0b4f31fc9b2822f18c115fe0ef85cd02ba0e2c01a844b073a20343dc864f101e1df485486b10d11150e43b87b7111e20543148671073115062ce859b0ca2194c642933f18c913d620e839889e730549b28c32897f078c2e38be08977369c3868d38890306141ab447385be118e096918f06dd11469a28c84801f08ec0079365089b08d4652441da4ba42a220ac7090cf10e6e25c8b72838f09c4107825e82bf008400a8104822711fc0e140d78b8e332a069c3fb10e5010e1fd9312801f08ec65f823d0476114c302800f008601a406980690c96171c2ce859b0b3e32bc65c81892386163464f8bd90e0617942008629240e17ea069c5c708fe32ec4388826817317942fd404380d231fc02180b918e6172c019844d07c20e74406877908fe49045e940b9871201a40ae87550e8616742cd859f088e11fc1f380b90c9a171c302864b19762cb449c8b7f16f6209c885878307461df444587b716ea17dc314864f097619b4358870323461a0c7c240b997a6020c0e381b50b3e03640708998808731fc0348c790086167c2ce91c318b62f4c022802b13e232140f0806b071205742e38605017221fc66540b98eee12fc3dc40b58c9618a2024c3fb17a5010e5e9808300d21d540e38743036a166c070864d01b2192c4d9400f80d216742c9859f016a003c6478c7f1766326c1c4806b08a217240218c73006613ac9ac880d102e203c87c910b0f221e5c3be80b90a2e0574024841f0b4e182430580d318f2470c62d8bd3008a0fec06b8777215201840fe81130d661ae435a87070259034e64d8c8f18e613ac2e4803326b22034885845100d6145c024847f083501260ae84eb0b9200cc9ac8813112a20343bc8389176616742c9859b0a7e1504642839322d231940f2865301a61acc35a87b90c12105443d885302be13dc27c83e100920efa0aec59d0b3e17942f18c5b238631e2069c6530cf60a7462b40b99936323c63984eb00d21d0c3a88c890db21adc5c94043993601a43a187510086322436c86b70839010e0218c850a7e020c0e381b50b3602e45e980e10802057205cc083038e06d42cd859f080a31e45e980e126d9010e1c6806b071216742cd916918ca468c26881e50b6e038c00e917117a631e4015847f008e1dec40d9240801f02d404181c7036a167c05c800f268e010c069839b0902101407084631ac22fcc23f80d91351118e05a80b9001e010c069839b0902118c27084728903167429944738106071c0da84051ade0384601847f01b22692231c0b5017213d4021439ba68e1d0c3a8859b0db20e6c231853f09b22e3a231cd95083b139c5c9439b8b36)))) (q (q (ReplayFast.packedGroup 6 0x471e0cd89b313de4da49a5518589362e0a717d1851c5d36360e981cb12dd04e609c87cc97171eb46c6498da81a009a4b5c7570eaa2e2c8e3820c92c703e426a496192c225ac4c682e312c525ae16f82e112d52586556897f05ca2582a0bc3cf00ad36460e58d90a82b06849f4462f8c5e262a9e8d3d10a5614a459954138032008c0515411878e015a9e1c76327854e0e3a4874f2705503e4f4849d13ed50363ab875501e2497268ac53b1a29502e5138adf065e2c7aa04cbab140e148c5ce540789fa102aa02c5e907b1500e1e18534a803197414653ff8186123a9fec765163542e624c8a349c6302fc02b4b8b80a24f5a500ca0108020f9c7184a019c760fa485c49ed938a34524f3c5290a462cba4f2c9e513ce146c4f6451f8a3e148429585271715147e28f89fb0a3228029fdc56916314fe62f483d0a7ef02fc08d8056a7df16ac9f753f5803e006c009820513c2015a9c2c9e905ca2d1a91fd38513e51cb69ca872c9697277c0e58a2688c70444231436f8ece2d2a0b5c33306de48fc0b545bf81da16fa9f9cb1b161a126458353f181da434a9f7c5ad0c8516fe2df92bca7db15dc2b78b66a7d717446b04d47866a351a9f4c1cf06660dbc91f81608b7f16fc14653d78eae1d243aa874127ad4f9e3078438a7cb01c403781c8a7c700e405051138eae1d549e4938722254f860098015019d4f7e07a830105114f7602783d4a7b7184411253d980f607229ebd1a104194f560b680a8a7a7004c00d80a8a7a32e4c2938b46a79f047c9c982cea79b0fec6e153cb8a522c429e3c5290eca0b949e353c98c22088a9e3c3370ae62c9a9e2c3370ad22c9a9e1c1110d2a4e6e29482e327354f06294939a953718843118a9a8fc71f8c49d5333821e4cca9dfc7490e821c828fdc10f23f54ef60f582cea7770ccc94b53b9803e0f521b7c1cf06660dba9dbc5b70b76190a9dac333164f072c593836e9103074c19d857511022c9e40288070f3e1eb459353b3821e1a5c88f53b185be2ab29d7c58710f5332e1898ccb06294eae9d582ce980b0b94948867318094eb609d832702c94eae0db8318a753079c0f582c8a74f18440fc4b27964e04b243ec85f10f94e962ba926d99360cbc09d926c926718f449953a38eba19c43615399823e4e6461a53a18eae1d5488d539f85be118a9cec15506a5118e0e98462a73719d488f53998cce0b3a231c33308c54e5e288850d023a0f529cac393071e14329c9c1eb0726199c2e1539182ea02a29c7cff707c63fb2396cabd0a251b2632d86888d8b1b2439686c4a71b033c0e4538b8b02157a8c2c73123094e261a48720a677144c99d850ca70f01dc1124b4d969a2ce433a8a9296e32dc433a8a9aa70b2c8c2958b6ca70715840db8514a70319dc556537f811e04ca9bec5870e494dee0a585830abd4de62c291e8a23f447c361537385fe088a9b8ca5b093629729b7c4b70a294db6010801d019d4dae08f82cea6d326cc4f783ef0335045608a84f8a6cf391472f829d1c954d6617586daa697011c96e80b5816a017a9a4c7410e9e0bbc36d5345868e0a3a707cdf7053a383a99ecb450a562eaa4c9c1d713254cee08c84d4957300840a38ab8a66b06dc167478b821e30523bdc05f0f161dea999c27318294cc62af8559029e465a989d18f13114c46087812c936726cc78649ef93de3c0a964d1c308153f8e1fd83ef1fc54b1e2f19222874300d41d052c5808e360c99152bba222048294ac49d16194a2618581c88d8f1a5c16e86c6a4ff0f0c32147b18f6204b292ec0f50391421e386870b210d482e200903ea40f05540a684d4a3fb21fc87c91a294df468c53781f0a3d7047c16651e38bb611e28e8c7490e8246961a48724a347179c99951719e260a747904f3f81ea3cfa8b4c85f10053fae07984d4948f194c523419ba662377a0b4cfeb0abd04ce0b4819902d504be099819b025d2c9e0d0816495f71f9413982aa827304e43c049e393c62bec1728b26a2cf062c1ab516188de0eb26d1c0711b4544c60c58470a243160438f5115a22a0ffc1f88deaa22b37cc1fa8fe8a1bb3fec5d550b782aa0c6257bc69722422bda66accd5041942a60228d60a14b179497c90a38f8e17ea7fdca070a522e427f5c15502960d527f2c0530a0a0f5a79fc301051d07ee0fd805e934f3dcc4d38f909c732c6408791fd252d38d633a82ac9c5f1d7433986c29b5b1a5c08791149b4f1b542ee4965802625926d1c173014135fe01b8d7e90431f3441091449b3701c40b980a89b2b011c98a4d91825a36360d081609b0f062c0534d83a322017a6bfc18501fa35e601080a09ae7072c9444d6f81e6135a6b5c6d50a75359e6b38feb089e3f926b3c44b08c23fea6b0c02f00be356e8b388729aab052418a4d5188da45626a3c67305c241da6a1c25b0c8534fe760844b1d7911962328fe508a639aa232c465089639ba69cc073014934ce0c38a6c9a3b03c41464d0b808a4be467ec5a700bd33a60eb818c99cb0fcc8ba4ce381ea0a32670d3350739335600d8224999701ec1124cb984b6088a659c60f23a10a162df828498971a946254b2d83aa2cb20facbed03e910562e78414936b01444da4af783a22bda657c701252925ce8db89728dc70d8c37147f18b8e1fc2454c569115131e62ec8c7896cb046c5b24ca5866e47523c9c5730f25) (q (ReplayFast.packedGroup 6 0x192c5d186350c9a1cfc3b58773174e2c642ba870d06e228ec69b880502de05ec42581c909de121c9b754db8076367426c8d9301de469c2d78c4b076134ee2228d8108be313c03a8d3b030e116c6d24d3b9afe354c01d8d3a9aff336460094d708ae530c06880d91afe313aa61c59918f2530c25648ad8b3222b2a6cc187232935fea6b94d91afe4c6aa6cc43f08aa53640534d7f8bb200bc2ca839d102621b46bf8d37067a08ac19f8d010afa46a4a6cc1871b49535e2008daaa9ab1af42018600883f181420f54d38056017a021c5e5008a203402190f9251d53462508a9ca5ef4bdc59154cfa79233cc88754cd8cfe1a0449954cb86ca1a8c3ac4af78a562bda29ec07f0a79531e02a94c6a9931a8436d538f8032008c05250d7a1ae08329c0cf01053a3cf2821d043208a0fbc7014ea79cea0a747534fe3a7023f8c9c754c78be20f529c0cdf71bd60f846f6528d8d52144a5a6c30725192cde330828a95172d3490b8a8b0ce62cda90bc6712701197e331865f0eb12d765af8a950ce62d72456cc79298612aa3aec75d0dd2485c456870ea98b12d4a61c83b1021530632c86570eb1059e0e68343010e059aa5fc6f7063152f60ea94bb86720dc28bbc0bb22ed52e63d3880306d552de34f869d0b8552d697d86daa9671a84a58c3c3117e06fc24954af82221d949898372a95b0f0c20754ab84e2526606686412931463e8c7942ca9531bd437887470a5e21c4340933b0792456aa53c7690e3d52961e192b2a947008c21d40658cfe21c2031c33b133d0006032800100c552862d585af272e4cec26a801d07a9527e2f68758a93b275c37a92350e3d431626f84eb2189526e0f3825ea93312448c3825e87a7013c1e9549783aa0dc2a4ad21306e13ca61178f288d8b075436251ed83aa47b406d50ef8cb6133a53cd0ef06620c7c53c50efa1de2a029dcc5b927712c0e5818a7d06722a4a581c331067e2c0aa49c6e9033952461198fdea90f00ec1d652a5841e0b3a0cec31f042a1d9c3169487049206740d192a4a90f1f4c3e887f510020bec0cc91d2a193027445a50bba1920fbc85d540b871e521a671cce32815523e5d18bad0ade28f2a46cb4915fe0cec5165079a0f241f41ee9080936b03c44da4d438c22350a6c6c1d11b194ff63b193fc8f170b743c553998d5a4e6265cc61119712f063528bc0a91700b443253798dea4de28f5c6ad23d5327e08c8c9e992b1bf464a529d86924a72876c38f21d9522622f84451d65521e2f485c29d97115c22f84451d95521622b845f1d5d520e11d8fa8a0f7111483d497392e62e4c77089f8a32b11b48ca5481893224d2748ce91047608d47d64e919d2208bc7355477a8ee08f411982391cc551de9e78e69045e3a3a9e7c23b28ed437e9e79124915722ac8de84db1f092ca624c8b28892f437c24b41318262463c1b5547f8ada2e3298dc5d9006a4c6aa3ec42f0b1551ee78784e31e0d51e6087811115a1350e2f58d4299fb00ac67e5477846a08f47d54db5a8ee36d274ace951f6a08d47395477846a08ec6f14edf88be111476f547589322e12a39c46927cd5126511944898c701b46315471845a3c42a37c5d728a93e0627384dd1f01400e26d9002a8db17548074f519e963d642718f50a8d711bc38f54698e424b9c39254678e921d04894871ea8cb14242b054639baa375c2718dde8cfb194c33e53eb88ae4faaa30cb3d0a3a27a2a22c3212889517e492945d925a128c4a8545b8c7245549ff54599ee60fd46ee5421a842380c1f98e06a8431004a105457a8ae388c1f98e1ea8af10041fa908e91af25cc46b4db59b6a08bc6d85455808a450a74ac22f1d29514e022945284b7096c9ed54538ba6450e016914303e1250e24280aa91af235c4a1498d83d62632a28c047008a3a0a4b1c66712c5513e2e981f0a89b1de443f87f0a89351245134dff9bfe08bc6f35447a88e28941958ad8a4c313f42994b4ba4c22d2aa25c2e513e55096a128b4516d6125e24b8b82a8930cac56f5447866e0c7c51054458276267a85cd0b91479510e11d8fcea0f30fcc1f39078a7670b749d95441a8822db29e5cb1d2796277aa20c9f30a522d62a1fc64b287b3b1ca1dc23b1fbd235e77088d68d8b1d943628372a8731d5c3aa943781e6134259fc019004602a24f3c1d701c127964f289e7166e147459f5435958220d45a34feb8eae1d547f554339f02138c7b854318bb242a2a17d3d113d227e42928a08a85b1d9c1b949d385b60b944e9542b96d60e5c5c8542983a604aaa13cad505b2281aa12d0df21b62c8aa11c1e7042150861fa9044a52b2c6c94a8afea4472c6c58384a315fd288e19b831f144531662f29222906b1d943588697106a31628dbcee1236e27e2a06c09501362782a01c4011b8549fe0d781bf01c14246205908da806104227bc69509ed110e846845508864222846d09108824232930c1d3039e26fa671cce306460cec5114ce395f20c845204c158e920534a068318939f2eac5c2849d168d271e2f4927e91d30c5c6718312916f23a493047fd8fca24ea3f7c35b0d2e0b5c13a88b70fde1ff417ccc1503420be2233c9cf08ce271aa0fc6730d8a4a4228fc51f17b11b1653586c4a83b22ec61a404b809607f20b2c57502c9118e2918462a35f46bc2e1541b8786145252ec0b1015e2972a0cc4b91efd) (ReplayFast.packedGroup 6 0x139c643481f90762072306cc311aee35b46b8406d8b321654036860d084116c62cc85950b2e2e641e18b7c875313bc2ee85b1103e0ea43e1cd9907fe2fea1d4c81f07b616bc1d487c31b1e130c1d647c387b60eb400b8bfb232e0fa427e8d688753207c66985af0b5a10fc1d487c308d236842bc8d8f25a6324a3e1c43f1afa1064415877f047234c43e18d8f107a11dc1178c9319f6469c8ed889e907b44e443447c38b2a165c32887c3098e3684071930d1925207e1ed85c507ce10041fe864b107a219c26187c3103e10fc5f786510b2a165c20c8c23105e20ac38587c50efe13042638677000a038ca278ccd195a4c3462a48678c9617145eb8867087e2fbc611870917ee08ec2378bcc9847181420c90fd0c51219e2d58c22907b0ff420083e707b616ac41e886718470eb40098beb17ea34645f848678b5616bc5f58c230846219a611c3d117ea13f45f8486797ea36045f8483d8802130c3e1881f08d22fda40fc3db07591f0e22d85788b6317742e284ef10ce308c32585b1107a1f0c40f818718a9207e69d8c5b19791f0e2e28c23107a192c69d881f0f864c2411c8c7d18b6061c0c58c6a98fb34146918c7d03164fc23e1c64b1a76308c01c85c50b321eec3e187bd0ef220fc3be83bb0966180406886b71b2635646d58d74907b192c69d883d199a35dc11c8d2b191a061462d48418c9616642558841107220fc3e2888d110e522c30085fb0ce6168c3144d3b8b32111420c84ab193320e4413483d8c96166422d8709095620e441f888d110e18a42d180d6903f192c2cc843f08de11ac2558837108220f441f910b0f8a21b44438419197a35dca458d7f193116c643384ef0bba192c61185990b62207c21f846f08d612ac41b883d2216217420c8c3709ce35da40fc4ef0bba219c2d8881f0d6e145ca6b92331a762d1aa6bc5990b2e2de44ba94ad8c6a4c863b7864c9a7713bc2ee88670b62145c61185ad1a7548ce3b786a10db134ee2cc840f078645645a8844517dd207e43385170c9616642cb8b45173a52b45c145b19a762fd43258c230b6616c42d68599103e10fc23584ab106e442c20c8bee903f192c01c881f07762fac6d5c4050759207e01c85990b2a165c40f881d0efe20ec255845b088a2fdc5f783ad00ea3544968923317e2009c32880e3098d34ee3258d3b289a0eea69dcbf517d610145a24cc3907e221c3004c378b2e4c82611c64b1986171461b8dab0b3212ac41e886d02b234ec611823b047a32b40c48c54984730346118c2c9b57117c22d8c0d185a310c611c2a5184606246034c379b562c8c2d6845f08b611146218c31075a00542618c57186d36ae66181590b3210fc1d184ab1aca20f44368d3b9b56165411d8d3b188536ae2ca8ccd1a771c242be4cc38b5e16646d58c0d0c96117c2558837107a1de4885885d10da0eec20d8cb7197a535ca6c8b2308d233342bc8c991986139c69d8c54a9b3165c2028cc90d6e14b426e8c5521ea330aa6bc3a707522c8a6d5c5c5047636ac01d8c069b57192c2cc8dab185a0eb421f84ab10821f14a458bcc985b2f34016944f0f761ef43bc877d0776180461686b7080a30f26d5cc07053a04140768c1890cf219c6d5536f807620b289cc239192606246984dab99a608ec6244d658b2a160c5a04869a1ea324a433c5dd19a613bc2cc85950072219c21f846f08d636846be8709083220ac413886d107215f4256815901a208bc88e8cfa90cf177401c84ef0b2a36ac0ac936f1aca368438488690afa019c03a88671afa442c20f4d6583163594698870b16dd21a62cc85950e1215f44348839227212b29b7c45b1b42061c6494dab8bba00e42cc85950152019c03a8d7d0c0a11142108827107236ac25651af98e200dc8ca51658c96353a6d2c86b1b4a028a653c5970d6e14b426e8c71194e35126d5c0d1014d369601b8c709b3b03645f34d9380ea02925e4c59908ae2f226c0c4fd099d21662cb84e90d6e0e6442c852c9aff19d43004d6d99ce31f26b2c5950b0a2d9a20dc5990b2a106a337c66f0f711c362a68d7d088221cc386880c9aa716545c64c998b2a326269bc4e31a6d34ee96a8cc89a6f0e7c8b284c18b2a165c32884c09a0334041fa83f317f534066a78cd988022f9a435c18718e115e62ca85970ca213842bc886b098115e62ca870909c215e264cc7090af1313e2758d6519ce31da42bc84310ad13be2778c98980301bc03a910e883316642ca84189793192c25543bb8b32165c1dd441b80d6106a277cdab0c9613ba386c5990b2a442c20cc605083113be2778d811a7616642ca8cd90c0a10644138839096208ec068822f0472313c68088231a6d13be6bf8d53007613bc66c823b29b2313a277cd3b1afe354c01d838d0b3216546d284ef290e20641ed85af0b6636ac32584ab106e1de45e48d9d0e1a2d5c8d384d91b252f262cb840518024b746b6470d9b4a16646ce8b5916a22dac26c9233085e364c077802689df36946bf8d5300760e342cc859709de10ac2148423126a2dcc5bc8abd0e1a367426c8d930992212c59583fd1b55212e1c683a3235d1c3669d8d7f1aa616642cb8dab0c961c341ed8405095630046b688370ef24b72386c5991656535c60044ef9b4a35fc6a9803b071a2f242cc85950b26067c397859717322df44a48b8d084e2af4a6d85171b56))) (q (ReplayFast.packedGroup 6 0x1234247874924c52fde2ac855b0e9249ba597d1b525d50eee2cc84ef12820eec5c38677153918360aa91fe88830eac22043bb8b3225040b180e3075213bc9bc86f5165e16045a88bf70ac20eec0a7860d1a8231c422380ff006e30a25fbc59909de0ea4071816312822cbc2c08b5117ee18346a08c71088e339c6144b9b977e1d62597c5970b322de45cd852f165e2e12616c269163125062ca8b8d0b322dcc1d4816318322504246838f127a2fba4a0c6350e921d3c1d48163183230b449e8b3312822e4449984a3095213245ac89ab2706158433480c3079e06b40a9898d1863026c8b64c2d8b3216545b9893d171a25041e18bef2706308e26489329833165c5c444419afa11046a74bf782c6038c1d48819007231242238d7c8c1b11542718459088218325f8c27324d92fbe246910f09fa0f340dc86f90ac12dde9c1848c8df31be437e85c290bb18d4887416390ba058c07184ef1b422ddc6a7845509d62d625bbc0e310ba0ea41dd485d8b32165c42e842316f22ddc42e842302c6038c1d484ef0b322e6c2978b8496ef21742118b7709dd2e6e2cc89ad16e52dde2cc8b73165f19d454e485d8b2a2cbc5d284ef10ba2e325b0cd6907ba353a59dc0c309252cbe0b184b101c60ea427785950a5e2e344d6cda109d61b1e6a78c930a5b00ec1d841638b2a165c0b1852d173216642cb8bee8a5b038c1d484ef0a5a1b1c2a688410776102a420c3db080a2fec6a78d8f005e175469b46c782c612c2296c1630b3216542cb852d0d8e2d845bb8b3b094612945cd8c7b135920f62cc859716c62de459e84a3094a2e7463d89ae8d8f1534296816307520eac36347cb88ae117c6148c71006e4e82363c0e309de165c6c78d691a9e138c1ee8b2e8a5b058c2cb8b6302c60e442cc85970a5a15443638b79167a121441e87cb09462e723e5c597128a0ea42c98531296e1f2a41ec0e3178d1b1e2da842d07a114b60b185950b2e2cec25184a5173609b44d6416381c60ea427781630d8e14b441e843b002a21041d78d4e908316542978840907b14b4071883c97d71d3c2428514908321a45c6452d8d8e14b427e84ef0b2a2e34420886b968214bc434cba510bb19d4554485985ba44bc569484187ba0fd45f5452d8d8e038c277852d1aa51b1e27780e30d8e153429684ef01c61b1c420845716b121062a68599084614b45b946c781c61b1c41ec4691a9d1b1e07183a90776353a2bcc019004a03fa259c037092f117c61443bba39e324a0b1c6130c1e0eec2a68429085a20f4259845f08ae158c1d485990b26058c2978b2b0756125c5df92ea82c7145c07184ef0b32164c0d2819f03521cbc5c28671170e275c51a89f702c61ea43cf88a1025a1b1c1728ac9161a0d94356876d0eb112ce2cc8b50877715e425983ba8af316642ca842516f914b62718d8e896716543118b668777183c2cc859517462df4326876b084a1622071c4ef10b212cc2bc80e3088a117c6a083bb185112c62ca859717310eee42c886b235d038e2bc84b3077614b427788590b2a165c2588c291082350442e8837108621a46a28651098e21ac07190d318e121a627e8c7c90bb2164325859919b212aa420c8590c96336469d44b18af213bc42c864b0b3221046a08419104e20e46ce84b0908315e427788590c96166442084ab107e221c5f3823519de185c03f80d70bca330466f48418af213bc42c8cd88af312cc1dd852d09de0ea4202912907560ec421f8469007615e4420885b88022f42420c64b1a7608ec65e45798b922f346068401108112ce1dd852d075212cc2028579087e116c22f9123188515e625983bb0a5a101427785c9075215e42008841076200ec62a4579877614b420283a9076200ec5e844b389de21646a58cd909de116c384864b0b9216642558839107e22344439116877713bc42c864b0b3212cc2bc885b1a9634f422d83bb103f207c255485b8c9615e425984ef0b920ea42cc8857095620dc3bc8c2317d6210465b4857887e116c22f88190072310a259c4b30af30f9c2008bea896713bc42c864b075234ec2598d3d1ab211a42bc823b196d12ce3258d3b09de21641d485990776207441d84ab096610fc22f80d10af2350461480751b4915e68e79129180d14b627788590c9616642cb8bf110ae2174434845b0af236141fe86b709ce12ac42d852c90af165c6a48d4507fa1adc26e88570a5921765f8885d08020ff45fa485d8c960ea469d885d1aea11a48e78c8690bb192c69d83a909de217426e8c831ae211a48e7485d89de1adc32585c910ba30da434cd971b160ff426e886897e313bc32585c90b322fc41fe86b717ee330c2554bf78c962fc41fe8d3b09de1adc42c85c908b6117c5fb8d411a9630a496885bb194e217642e88850c012fde22f845b087e192c5f883fd1a7613bc2e483a917ee310c618854d0756258c6068c19053a30b25fbc43f0752336a5f8c4ef10b20ea46a48bf108b6117c6cb912918792fc65fa84ef0b9210044208cc890b3192c2e483f308ae2f2469d8859106e20e43bc880f18460e648ba887309d6138c0198bcd0c1a2fd41cc84e310e6313c5f8839909d621cc27e8bf718fb16542cb846d0a9a2d82627c4e3189e357a611c3e707752fbe2118b7890b720ec42d48699b2e362c61b885790ae1302433c3c3171120f62cc8b729057) (q (ReplayFast.packedGroup 6 0x20f41cf80e3192620ac1c68597007603bc40c8525186e0f0c1e38945004e1be493c452580761492434c4ef01c621a40b180e31b3120ae2118819007620ac646854d190e1374641483d8f860e7c0b183c5081d1f0e2cc83a901c6058c204839f0f8620f45b983db09de36646be84e71b42324c8e78581170e188469d486989ba363a41ec599107a2dca420c14f004d20f63e18599126e24d42cb8b79073e10240b180e3075213bc6cc840f09ba0f2c1e48d8f099613242a685c30866009c01d882b19191f0e0b18411073d1b1e41e8d988a4b160c87a439f8b320e7c595816301c61f0a1cfc40902c60ea427785930e5e0e7c1c986c7099214944928b3312661f2c28383cd0df2170c2168491221e294c0dc81c50186157c3ac899510822d142538b231aca32145a48671168e1dc457f948d292e200430c87d1243521062c9889d0ede2d243388b468f9724cc2468493085a06fc94685c287bb1f2c6a483dd1ac51f2e1f283f11a7914960b183a90a4a0ec401c87cb07fe30f411d8cc88f972f3411d8bd68d8f058c0718d990b2e2cf41ff80e317f517562ea8d4907ea2fd22eac3ff07e22f9a1cfc597073e038c1d484ef0d8e2e221cfc40902c622f41cf874f09831d2424292c30a210e7e20487cb037e443c217811902c622f41e7838f01c60ea42778d8f0d8e13043bf88131082038c27785251a9e24942ea839f0052009a420c42307551f2e0b188bd079a0e3c20483a90a221d1c35285b1221e10b421185c300320ebc29289248b6306e424385608813058c07183a90b321654397859708122e645be912515a61f2c45e85b1168221ac43489410a22030c35089b1174a2104501486b8b2a058c2048597173216645be88bd0b62038c3a787410db221aa4a0c59502c610242cb8b990b322df445e85b116820f343e589491296038c1d4910f10d2144435285c3084a2d9c25184a5174609b44d848698b2a252c4a48597173216645be83cd0b622d042c981c10a1645cc5018869174922f6287850d037e1d3c24947cb8b2a10240b183a909de1f2c5d3486b8b2a2e945a08a0310d314ac6cc484185ba2bda3e5c5950b2e2e645c68671174a1a842868a030b622d042938d8509c635242968c868e1b528c2e140898112301a292c16301c636641f88d4e8813058c1d484ef0b3216542cb8b9916fa10245a0870d079e0f3428387cb1082071406180c7136212a45d18869002e13542ca85930a4a197c3b78ba490d316544a4859717320e4c2c98027099a170c5c6889d174e19c49198ba490831f2c2ca859717321c3428384091682058c1d484ef10822d9c2518ba310d22e341cb91a7075631c2434c59516ce2d042c986630a4a2e341d58ba5072e1dbc5cd48418b3216545be87cb221e10240b180e3075213bc4208b8c8a4b16545c685930ce214945d38bc30ed6197a420c9ad1b3211a441ec4e91a9d1f2e2ca859717321c3428384091682058c0718741171a165436c8d990a4a2e92386c59508122d040b18a03171a149c6b183e917e910262ca8b8d0b2a16645be85b102c6165c5cc83a909de10245b3870d1746129c4d880c309261d3ca2d927f0a251c362cc859516fa165c5cc8635296621a2204c5950b322df42d88597173225241c98c330e1a2af41d284088e1b4a3445f874f0d4a1234193c4250b85058e27785990b2a165c0b18941064e2e645be870d09fa12349ff863513622e8c254886a8e1b058c2cc8595064e2df42cb8b991282038c1d484ef096616c4363cd8f09c61b1a259c48d091e1d3c1ddc1bf0a290c9e0b180e309de0eec19384b310821234247874903721582259c3bb02c61c34246816307761c3461b93ff07260ea431a84b30b021f2c264893312a2232c253892c8f97165c3e58b9c8e1b0c9c1ed894101c613bc2028d4f17f61754275870d1b411f2e2cb93ff186e26bc2c084a716c512ce19383bb12820ea4277859709662e8433b8aa689670e4c264852f1266254c3388956864f0eec0b183a90b2e2bd4193839309661f2c5d0895718451f2e1dd816315ea0c9c259863507260ea43e58c370b0220f4a2f8c228f97498419344b38b2e443c24681b9018613f44d78ba1167a12946428b62864f2bd41dd8163075230c45bb838f064e443c5f781b912ae1bd42b043278776058c57a8c3116ee2fdc1d4874909164bf42b081ad064e2d242c083ab0f962c8a193c1630e92158497e83bb15ea30c45bb83cf0a060e3c5fb860d0966128c25483270b0226ec4ab8bf0864f18d43a4856307521cd40d2819f28be28cc57589330cd22a6413993ad064e22f43d244b382c61d242b0814f02a60eec31a8af518622ddc1e7838f17ee0ea44a88bad004e16041d58b6b285612cc6384c3197ee165c5d08b3d0dea16042b08b630372128c887863517392bd62998163189e13bc1d48941077619dc5bb838f15ea23dc5f74af582c60eec6278b770a060e3c30689410752067c3a492fd15ea24945168ae3126619a413993a495eb0ea44a083bb09de058c6218563189e18345bb838f0a061d2497e8af50e0616442b083cf0cee12a463d88f717e3053c0a981ad071e30c40134af58c6a1d240cf895115ea2fc451e4c7b8e92067c4658979130e2fc64998bf10cd1313e1d4816307760e4c29984fd099212349ff86351266249446584a912a1310e5fb9261186f) (ReplayFast.packedGroup 6 0x164c07184192982030c5a18bc7091a0e4404484ff104e216c27787ca904f01b420c88451686022427f8bc7091a153421686a90d4207142c980e32982236441385db080d236622e88d9179929ae1b98a6b0d812f361c880e317ae1f2a46cc9530a52236222ec0e31b2e115422e8d49187a176c8664089883201b44228b43178e123421683910d521a840e2859301c653040618bcd17e21a0c2e189d7125a232c4718579282602225f8c86b01c52f360718441098e19345e4cb23132a129c5a24bc78e8e141c2d84b43818607140df85930eb22d0c1c783cd090e0f0c42d86f90a4a19345b48b22968714542a9848c90b724b449284a511951b1e07185db0c961b1c6a748458832108c24683c300da06e4642843f038a164c07194c1108a50bc341853b0bb61b1c6a448458832108c24683cd07860e3c03681b9190a07142c980e3298206fc0d88735034a067c39786a122961d6437e8941108a14442a78470908b0f341c783c31282108c33584fd0daa2fdc2c18bf1108a0d54a2b484586360e0c671441980da030c0df81b901c619ac39a81a5033e1cbc3a787490c7a18e424584890a2614541c9865b108a14bc4a08419098e2c8c63f8c85145a2d240b28341151d21163a7806d037e122c28a80e30cb6144c0dc8845190a1a0c2ed840b0a7521163a7806d037e122c28a80e30cb60e4c24480c30c6a18e431e80e316d210640a7c14f1645106631a85251266254425388ca829f24b442d406d81c619ac0cf872f00da145c43484191686053c29783c3091e0e44211842d125a27cc5b688450cb6216e43585c2908b30d49d98ac4829f2d0c20c806d01c6211427e8503029e443c2118b230882216c6a7864d12af192c5b5485b8b260fcc6c78bc709be1d642a88da0829f01b429d84190e9201b45a1884509fa12142b0814f02a606b43068bf725fa190431a8639079e0e3c43480e30cd61cd40d2819f0e5e2f242c08bf112ae009c5e689410076216c1ee495792ae238c57a890c979b0e3c5e6802697e32d245168af515c52f3607186d5179a11d25f3d42716352f3604d8355070609c25e4c92d299a1642422c0e3091e124c2118b23088221125a1c06d179214bc5a14bc997921064036853b01c60f0c2478493179a16cc2e08688979b0e440718bcd17d6196c2a6893317af176c5b04bcd8a02275c0808bcd08ae31c25e6c0e30202176c866845f180d2f2603680e3168614bc3434b9b8b6617043414b6188b62e6a5a1c43f083201b4071844107522d0c3658b611787164c22d8af70eb215445cdc4571a952d86071843f088218d424284c710562d125a1c53b00d92bde22b8bbe82cb15d40b24af58aea0cbc0b2d26702c926b62c987590aa236846a58ccd0c960fcc2fac457115911062ed83aa88331064220910f091e0f0c2fa49418bb60ec400c85c28beb0e3c31a863901c616544a48b411746502c25184a90bb62d9c4d8847508e2027451d858d299a1c745548ba5067a17d469844418832038c2ca839108820f0c4a48493126621ae2ed840a88831064434806d01c61654204844109fa131c5a048698c7a0f342494845890a131e5b083f307ce34f2220c06d083214ec07185950daa280c5a0844109260f34204864d174612a44d88aa9098e0b7c61644c79a360fcc6874441968218f42428409186a41e456982d51551106603680e30e7216542c9819f03521cbc32e865b083211045a0853b0daa2aa48978a0315a60b545dd8d1b29820f9c2428d12888314bc1e18a03174a30d420dcad305ba4f0455444198b2a443c247863507862d042ca841917450f76071865b0cba16bc32783dd087e110220cc0e30cb6197432784a30c960f762ca85971afa34246c780e7098e2114414841880db038c2ca859707ba21ac31c86350c8221a4327865d0cb622f41e1848516822e8c50184a30a4e35d46c28d0701ce131c422882900da106c67b81f9187921a63a793950c72038c99d83c3090a21a42ed83b10032502a434c6350b2a21a449985250baa1b1c8b28b4290d70f7407185950b26443c249886707860f3420485d5168121a62ca894888130e442ed83b10756006419343dd81c6164c1ee910f09260e44211842d07860f3427783ab0812219c2e188691a9224941fe8d4e90d30e5c4924867a982196c433440989260f34887842d08460e440718593104e24b42e1840910cf195c0e08510904f0e4432d892d0b8513be07185db0c9a13bc6a48d4f07fa1f0e3258b4489df115c3e18b2287bb038c31a84ef0bb6209c211848507ba101c5a2883d964620ae22b916489df038c260865b0e9e4e5431c863d09de170a413c0e30bb614943638d411a92353c1fe864b1a751b1e3e186c7083235f465e864b11591f0e1f983f11b311b1e885880d104e20e45e48c7919a5149607185db075113063a784c1117913be00c84ef087e206421f8635248e517a277c74909de06dc496842328ca123a277c0190e9e22fc1d885d51249102637c8759221e1a9421685c28753111422b8d40873f1d0439f94b082c716dc2dc83cd0f95038e0b180e309de149436387c3073e165c43383a90f86058c2cb883c87531f0c20481630752165c1c9882b0f860e7c2cb886690572e24264893d0f9514960b187c3073e1494415483d917a2e22415c59710ce103a292c86909de0ea40b184090f86))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8c1d78b9d094e128c4d78b3d018647ca1d7c76f0ed61a0a031c59700da038c2ed872f033e069439a82db00c62d8c5b087170c4e2e82031c73d0cd649d42118c7f0ac61c5c23a8a391742020c20d8b9d0ee6018c58b414f85b601b43a0873d01c61b440a78423091a0f7427e8534829f038c03686d100ba1a2403687410b2e0ebc5b184b109fa0b6c246842d01c624bc02e85ab0bb6131c0a744b181c601b439f87410da20e421d7c0e300da1b4416d805d0e821cfc1d787170d0614942a683918a7614d41e18390875f2d8417ac85701c50b6e1d782d10b2a165c5cc82f505b62b4c22ed12f0777258c89242f580da0bd41d783bb25dd0b6e2ca806d05ea0ebc16d8b190eda11745d343bb8b2a165c5cc82d10e821cfc1e183911406258c42c43af85ea1ac402e806d01c619ac39c8595033e1cbc2cb8b99075e2d041e1839f0a2e1b0c43588a70d0620241b9876d16310ebe17a806d0b2a0ebc5d3876d0ed62c641938ba2875f0bd41dd88a7101216540cf845d075e2c6222ec06d0b2a1dcc3108ba28777038c33587390e5e1b0c1fe86c0875f4b2c554432781c619ac39c819f0e5e192c53542f580da12c402e874101c616544a58949174a1b443b794b317462d0442d84a309522d9c4d880c310d20c9c887405d875e038c32d85af00da1d0439f85950b2e2e641c883c316820bd428881bf1406443c02e8595171a149c5fa405d8b2a01742ea89b1219a49fa17ac3af0b2a01b439f874101c6196c2cb8b9905ea0e421d7c0e30cb601b43a0873d0e7e165c1ee8423075e157460181b709820eec288845d171228e42b98d8b09b632348e68d4a87771304036873d0e82038c32d83dd08460ebc2ae81b909260eec5b044c180da1cf43a080e30cb60f7421183af0aba06dc0dc84930e7e165c5b182f50a210eee2028440875f01b407187170e7a1d0432d83dd08460ebc1dd876f0d0d0f7624685b1221d0eee2cb8b9d104e2e821d7c06d01c6196c3a0873d0e7e0e441e185b1221e108c17a80e308821c5c343876f0baa0e4e5a28b490c3e2c8a17ac6d105e90e461dd849285eb0f0c29d406d81c601b43ae83910cb2196c17a84b30786354c2d8910f0c6a2e4432583dc85eb01b42ca8b8d0846038c1c8865b075e1d74036866b033e1cbc5ac82f50c6a12142608b91186a145c2518acd13f22ccc29793b317250bd632b865d0b265304433914b06ca000c6ae8bb717722bc456682f505622ef456e8bba87231d7403688bd07220e4c49e875f12662fbc21684230b861aa45a188688ebf01b407183af117a1d742ed8a8717221d7c2118b5909462ccc3e5c3c308151d7e07185db0ac619ac39a81a5033e14945ac85830b0211d451b8b9501060d0c3af43938eba01b407183930bb6216c9238b3287271d7445e839100da164c49e87ca87230e4c1c8838f16ed1f2e49981630f961be42e1842d221e07145e38758917b01b46a943af80da16541d78b8c90b7038c2ed85d4875f1d7403680e3075e2fdc61b83930cb6141c1e183cd09fa2ccc42d9271221e1bf45a1894108e1216e0718639128217521d7c75d00da038c2c98423075e06e40e28489090e53045a187470aba13fc49e8bcd16b10ebe211842d0eba01b4071886910b61d1c3a4865909260f0c45e80190b6624b41d78bc2917b0e4407185c30bb62f0c5ac485b8b26038c3ae885b10d2108c216839100da22f42e185db16c22d6245ec06d1279216e32d855d036e06ec5f594c08ebb01b460c473b85d621320b2c3c3117901b60b286b100da038c2ca85971732216c3ae873b147222cc34185db16c22d8c21184709167196432d8c028e77165c5d08575150e165c5d0859517321cd40d2819f173a209c5d0866b084647745fb8af30cb60cbc341875f0bb61cea3aec06d0b2e216c5d085951732038c3358735034a067c3ae85db150e2e7420d88278c3e2d8a20dc5630846160c23a8a3901061d7c18d832f15e6055430684d308351d7e3d7875e8ebb158c0b286b101c6216c0368597174216545cc866b0d06196c4138b630846477c2c1860d14c228e4579832f042a1d72413c0e310b6059435886830cb619642b185950b2e01b45cc843f0b224bf441390cd24b626bc2538a871739209e2ca859700da2e64071865b0cb24bf432b885b17422bdc4d68635104d216e2cb806d0b2a2e6442d88b30b022d8c2c28101117f038c22f8457180e4b9c63848b38b2a165c5cc86f50e49216e2ca859717321bd4071871d10b6108c5b18b6110af176c42b485ba662196c5fb484582aa106e380831482cb01b42cb816513fd1066459880906e1059603689750b2a165c5cc80e302ca28e455384191742275c91a8bb5083510660368418904f187c5ce44198b2e535c3108b9c82cb165c553859708322c5c1b081590cd61cd40d2819f0e5e040420d8ba10682059220dc597128a251c2ca8b990b261bd4a6694cb0eb22b4436682d518d110660ac8597128a251c2ca8b990e6a164c0d2819f0e5e10645d086f5299a2a9c08082df176a31a4366875882d70b7c0b544198cd602261a1816480db01b40df80c30112106c2ca89b1174a13bc20c8b4089df1a8429788be88371654071808909de2d041e1886b01c61ce42ca819f03521cbc501841b0d621b2461a44ef811201b42ca80c3136210662548a8717450226422806d038a) (q (ReplayFast.packedGroup 6 0x327411d8c3a90af08bc663484f8b761352420c59d245120f633082909057023c4cf4827823e1ab40ff82ce8ffb444408147f7a53a0c5437d868a8fc3075c0c847af940e27cc24c89f68ebf1d8409e856f133d1d7621493308e771bdc8bd473987864ffa39ac5cb07f64c52397c5ab0b6e1a2a0b1c32902c51b1e3b8873a8d87088403b93d88beb0bac35186e08bab2d7490b8b708b63258c61a4597a8964ec44fa459383a649620fac1f5181515f695d81c88a8708f4733452586720c7c57644c7a7023dd2262c5cb28d9125e26d84e91dd50ea60f4949a872f0d9408b925d064f1a8c16542f9a472063217ac2f905ea085a17cc23b19610bd61b182f51a3e32c41b0930a85eb08e465841f7a1f207da13ec1d303aa25a2005c5e5056217f443f90f90fb607f4005827c835306a4667426f8f22222406b41a9847234b411d8c450d66323a0d2c6510989067e23580a38072028a0b1c2d704ea1ba433981630fc224ea0b1c7e90fe60be2071c27519361ff43fb4089a53a05248c48543032101b642f884e80c70d9c31f875880bb018c2cb859900ba2de40d4852f0d42058c51a80e30cd61cd40d2819f0e5e2dcc036806501122e1a036c59900ba2dcc031859716f206a435083a90792058c51a806d126e24d4071866b0e6a164c0d2819f0e5e170c0808bb5192602245c3889d0c962e0a0d4c5970b3201745bc806300da038c39c819f03521cbc5c28b73064e09bc4fb859916e62e142cb8b790cd61ce40cf81a90e5e0e5c16882f5159249ac89743278cd619744fb8525072d054e0a9884080c70174031805d0752531c2cc8163146a01b42cb8b790b2a2df4071866b0e6a164c0d2819f0e5e2dcc1d8801300720f545c085b70d52125c0d98211064e452c3ac8aef0dea2bd45c3432785a201b402e80e30b320ebc369837f17062e141938b0c892f01741d4806d0762004c1ea85b71702038c1de8c08875301742cc83a9165601b426383b1007631dc1f48bd0875301742cc859716f2038c3358739033e06a439783a90cb6195c61a850d16e62b244fb852f170a0b741cb43a980ba01b4071826f081d0e5e294911e85eb0b4416e82d9170a2c3435082db8ee21b82137c5970b320bd45bc416380ba166413781630baa1044595416384de166402e859516fa058c2c18b5116e601b449b89350b260b6c86d8b2b17060e5c5df83a90b761bf459743a980ba125c6a883a885b709bc2cc805d0b2a2df40b1858316a21614036859716f2038c29786830b76196432d92fd22b20b6a292c2d105ba44bc56442db88be115c614426f80ba16642ca8b7d02c6160c07191cd117e2d420b1c0e300ba16642ca8b7d0b2e2de449a893700da058c13788b302960b6c1d8803b21e630248da83bd875e193216dc935126e0b6c4598c950b861aa41d283c9077a1cb42158476877b22cc17ac52f0d110b6e64a88b308d600e404b9379157a0ec4341852f109509be0b1859900ba0bd45a8416380ba16640b1847b01c60174036826f08e20b6c1178239077a461c675818518bd0ef62cb859916f224dc49a8097013e2af42ca8b7d192a22cc2c98701257e132c1de8c6b06921a2a16dc5970b322de449a859516fa24dc64a8097013e2af42c982db0e024afc2658c55077b0d8c04f8097219206148e0938724190b6e8c38ca3046632b40c28c5484df166402e816396c22d42036c16300ba16642ca8b7d01c6176c16d8b6116a210ac23d806d07b609bc3258da119a6353ca618c7901a2204c4368595077a499464943bd82b218842be426f82c601742cc859516fa038c2ed82db16c22d44215847b00da0f6c49b89350b2e2de45c184ab106e20e43bc880f04de027c2608c030996009c01f83cb077a34f44568cb689831cf4921426f8b322e0c2ed8b5108f60f6c2e284c1161a09bc050926500520e7463844c18b3228d45c185db16a211ec041859716f216545be836909822e1c3b586f50e4a0d34208840b09fa4afa260c599034a1cbc19d899f0aea2dca16dc16300da0f6c07185db0b5a01742cc859516fa19ac39a819f0e5e158c6a882db08be2d442c18581146a13045c38b0d06765252260c0e30bb601b41ed85ad02c601746a882db0b3216545be8a3509822e0c2928b870b0220ac5a8452580ba166407185db00da0f6c2d681631aa20b6c51a84c10c422e0a260c26f010e26a216dcc49181a30a432585f482c7038c2ed805d0b3216545be866b0e6a06940cf872f0a4a2d4423884750b06158c2c08083146a2e1c1a1814f8f5e1c3a036c0e30bb60174031c5991a022caa02ec0e3034a1cbc036873d05b6053c031839f00ba176c42d81630ed61dcc57f84c124e614942b18b2318fe11d4516948d0106267a260c0e300ba058c0a7885b00da018c1cf877315fe1dbc2ed82db0cd6067c2118b2316c21534892942f2869058e0a7805d10b6038c2ed806d00c60e7c16d8b4502c6108c41e4163829e017442d806d00c60e7c5a285250d8d01760a7806d0e7e018c9ca839f05b601743a08163098216c4a2f85c3085a443c06186c196d22f222d8c06d00ba0ebc07144c180da0b6c02e80e324ea1c5c34544b196662e4425489aa883728f4254897880c70b6c036873d01c619ac39a81a5033e1cbc2cb806324ea31fc38b8a39174202245c4406380c6165c4a2894705b60174036874101c6) (ReplayFast.packedGroup 6 0x1fec3fc87ad0fae059c31088c712361d7c18848e78566090c1d48c8910021fcc90c890c8ebf07a400c89f5232a51da188d22712250ace0f581e90622052467b82430566239c47142b383d607a4188814911ba020c47f82b319ee20bc136875e91ff07ac0f48311029223f6011801911a5239e2b78948856707ac0f48311026a05244878cf7105e090c0b183a906be008c0f38019122a23fc47085950ade239c46380a119ea021c6678e7f05663a7a473c163048609b4310891a91bb07a4a3b482f8486058c0f581e906720d0c6a4882f11c1090e0b181eb03d22474121831f066e244441788e684870ea42e081eb0b6607a447e8243122208548138fab04ea0a74484904112b21a12121c24305a2058c48e81eb03d20c440a4813511ce073c1b588070f5a4f3c0b042b184da256a121c3a902c624740f581e9056208544888cf70622243c0a4894f026a24244738595039e23f41698243100e0daa158c163123a07ac0f381e92022409c81682b1121225644ae82e511b9090e1d4835f03d6079c0f482d320ae405c81682b3048606aa480c2751201318ea4b88ca92b307ac0f382ed190d25364148c62921f07ac0f381e906260c443a3933491b740441178f948dcb0ea40f381e9042a0cb4808416384d21f54372816304d61884483416391ee058c2e081eb0b66008c0f480191f7a1a143b8884d11a70284a3b41638dca0bbc31088d304d6058c46648d384d623ea0b1c3a9015e07ac0f4826b11b625640e88163121e33dc6588311129a239409a85950ade0d0463b46e591a61f54484826b0dca256a3eac1eb03ce0ba416482c70e7e06bc1c146e591ba07446ac895d075202bc37287d512211b963b183a90c5a0d7c0f581e919ee0c4c188894f0dca04d42ca8dac8fab23746ac895d075208548bc87d50fda1e2c13a88fc9ab307ac01281e703d200641778771109a0e0c64388dd11fa03f40d6890906220b547a48d5911e20cb447e4d59867e0c9448848ed804a006408143a991da09944a882630751354ea5f834c9aa31d84a5e4d4f8ed619321d4c8cb11da0ea46a5c4a112691d7e6a588e512b61d7c4a64d4b8ece1884473894f027a267a6a4c91d065a242a1d4c0cd0c820ea26a2c1d10ec636b2036c06d0a91350613680a09a7b427c7ee829d20b933de0aa8cf69a770a0418c4d37871a479404c92389a6319049f34d2d869645ea695c3150622348e30a81f89a3f052465883170cca1cf414682e91099346e1c6876f237d346636586d10eb1344e2d1860a9a1f17942e685fc9a131d3c3a086d89a0f1a7c2f94d05a37a22ac7c54bd98ec2484c1b643e597b20fc41ff83e51c4d34062b48575174d33ee0e781cd131533de0f581e90e020c6267ac1cf039a231a677c5610ab61bd42c84ceb873e2a1a4afc95f06d5324e8f2818c9253074c8c789888d373f2c117902e871b324c1c68928822b1a6c08a4cdf8ede1b6a66cc3fb2095334e35182cc999f02bc8fb8166999b0d1442648498d461b6a276c4ed10921f4a63fc02f18fd20ae09e856d066e20aa664d1b32156114c76a487d8d2a21f42a44cc783a650b2661c76505ca2c9a1c7d04f045e401208ac4b902290e361c6838f081533068838d16997b0cf49bf4cb79df23c8c14e8f3699630d144174cada0520a748294ca786ea3da2651d3452331326e26c8f6c99270e341c789a48e1f1b9c3b0870e991f06f43ac4c8d84763f6a224c0350bb21122615cbb71d9d11262248c2b0979321e35182c8905f05241884421802220bc2104c83854a3e2a021c04301a531fe6ad80608097179c0254c7d8db631ee3a387209157145c45548ad8a664bec28a48a7915a229a63bc10f06ba47dc9454c7183b20d2c8cc4c6b9d4e3bca634c1b7035e064262fcc5f207a08bc7ee4c5f84723ec262ac6350919313e06690fe989309941124c45854a3f02621cf5f1eca14fc7b04c3da69e22ec07a81069877198c2674c318a5e48ca616d205290e063a614c5751465308e61182a5114d308e787829b1df5154e3ac8553125d14ae547852b139530664198482981b1da429986e0980f01f421e4bfba7ca4e325fbc3c90d5a437a5facf8b1e120a747a04bf185824a225f7c7690dc12fae4ba8bd781f244925e8c11916b92f363a787410dc110c606384309793174c2e885c71fd92f1e33f86810b852f0e80386b9201117d63b885f4977f3d8c7ad84e91ed12ef608c851097771db49104bb99eea139c7b84bb7892e3b9c2718eee976b08941108ba58c2a0c525c9c5ed0d420f625c1c45900660e725bbc45f1d012dc622f84571da52d861ec85b508792d76350851096871cfc1674b2f89362c3257bc0c3017a10e2579c38f079204645794af5a6e225f2579c511099a170a576c5cb0bca3382569cfcf0d6e3f42568c10b021a1dda218c431221d11462ec845094d722ec8974a618c6a5012261c3ad09860eaa4fac0c310b926b62c3847a8017194c14b800a92eb1ab49b5441d87f61074069494b8a9a258a4a3c3c316751bfe37f8318928b17c4107912f041925068c885fc927b184c2a8843a926f01fc30b8224925f197c26a48d98bb61a2a45fc779248122f62a684d4915b0a741528f3a914f3da414c8f4690db0c848ea486ba83a44ba433c76d06964df242fc221018e533a42dc5ad0b761a2a42cc65b0d15215e663885719ea))) (q (ReplayFast.packedGroup 6 0x1d2c960839b1a52167c25d8c731729167e2cd8ba7067e2aa225dc59f0ace2e1c4dd84a10cda2eb21cdc59d0b36167c25d8b7d07362de225dcb09037a158c3a592c118c606d40c980970b361d545c689ab0a7e2dec63b8709097531de6928c73867e2a823aacc630b36159c4d884a10cda2e8a25dc5630eaa166c2cf843d264248f425d4c638b3a166c5d08ba709722e52584c56326ad29fe2508b7289e70b64562444d89e629fc9b2823b089929fe11d8a7e89e7303c61c822f0a7e13ca53fccbf0a7e33122cbc597161227741718a7e984709b43fc479398462d9a3a5c79308b61d2c5838a9913e6074c2ce8b63066224745ac474b88b6166c5b3874b18472dbc2b38b588e97158c3a58d2c980b004c67847938b361e4c51b8a330aca28ea3c9c59b0f260acc5ac4bf3875a0eac00985ab07a92f1e171941e96f712845c84b758a522e1255ec17f2239278666092dc9293252408c850e92a311b46c348cb82aa1c0499c8315126e4524306473384921ccc9084025919600943b9873d0ed61f52012ca87004924d67338ebb053a3a72496c6f52241241611a8fa691c7044423948cba84602cc1d4824102091fd64ba82f08fa73e1c8688f70820b0dd41384025804a27844a8826b122d00964f08951126a009405988cb11ee04141a483a903aa0c6c4868215157a489c39587650fa60bf43fa895905ee09d4482410586d213043ea402591ee232c01180190142238c0f5836901660d5c1a680230b7a33dc21e8025003224b423b871d020a021c9b3492d925a126c49a4abd81660c6c1d4821525460dc24fac10f022218024f8c26b06ad27866a588ca92bb160c0a5895c931b014c5bd496b921e063a4aec1d72299256e21d86130e492556813822f1f7d253e06580269293143461386a50519251637a8720926701c49ea493190d6531c8f549218e9e1d0436d491d85be1474088891ba6260daa48ac09501c1208601d92d28c03208402545ff8c0216842ff49138bd2527a036c06d02290e361c68bc68e1b0e3438646f9871a1be20a9c38d02a50be61c682f892230e3491d490f871a48e2485c38d295124261c694b6920f0e349004903871a5332480c38d131923fe1c6940c91fb0e349fa48fb871a24ca479c38d17e523c61c692bc91df0e348a9463b871a18ea473c38d236923961c6917291c30e348af4197871a065a46fc38d22b523761c689e091ab0e3455e4027871a009a2e1c38d0b8501a60348aac91a707ac0f391711ded233e4f88df686a3041c1a848cd845e08ec73d48c99cc208d47c9413183a604c20b1c16308e9231e350852f266d23160dd8c8e91870f64460c535081d112626f844890eb0c6c611482f80aa25123fdc5cd262d1fe65ba92f688c71d9423146ed84a21bb23eacc7301650a162e082848f93053469d47b78dea4e2a262c5d90989067e03a819e80cb1a74032478180e62d32218c63908611d7e1c682410752470216bc2d723f51c16a2d8b3a88c70b94231416b83a605aa376c611222516fe0f585be8dd71d8460246e585be4ed2210c3ef26950bee1718e34850b1a9c14242b38ae651fa13dc5eb12d5090e065941083bb073c9dd41998b8200948cb8d051241058e23d8583087905062e8862881670ea40ee821502c606640f4826d119602cc496938f01163a3a059c14102c61dac12180b282c7058c059827b013a02cc15990e313ce058a13dc199056607a41d481dd042a40f47d581eb204e079c808827b02c603442e98e01008a517422d890122850ace05981dd03320ea40f487f884f702cc0cc81eb03ce25d44ac88dd04f6061c29a88d71ec509ee059814103ce07ac91582cf11da31a20b1c1dd03320ea40f581e902c609ec3ea890712aa23ea13dc27b016605040b1876d22ae07740cc83a903d607a43ea8215204e050c481827511e5050e0a1927c84f70504059816318e20ea4466862d05de09ec3b188ce84f7077405981410eda455c46486ef0b2a31c40cc82ef0faa233c46287ef1185090e2c3924483bb07ac0f48141237224320ccc1eb03d205048dc8199063e24320ccc91704d206620d1d48112590676061910e8333066418f819d122d06660cc826b03d607a40a091b912160cc4478419d84d606660f581e9028246e44868325016605040b1876d22ae31c41d4835f118623ec47980af0c5a16540a186ef05de0ba455688d51a8a23ba0b3c2991e2502ce05981eb03d205048dc83a9042a24320b1c3a9048209c2059c1eb03d205048dc890d02c609a4471832b02c60ea4136891711822544652862d033a200437686eb0fa2092405b80b303d23eac0f5902703ce40440ee903f1c0217942e6802d0f6e21d43c087c904f64a3a0b1c1e911f9050601181e900320504469826d048618844a8414182c6245c1d482b3042a07a4417875f28ee027412181670e0a187404181eb204e1ba43728c63100e20043cd87d10fe6489c95682fb03460664072814103d23eac0ee89491182232c49a80db084600b4022842120711d7e0f494770ebe4e3a159c2b31219059e159890d02ce20bc1d481e9042a40f40f4882f07521fe610a9477030e3c9a3afc1e90486189ca3b8621013a0c46136893082cf0acc12181630752008c0f4801902ce238446f86e9033a23946a0947682cf0acc417824302c60ea40f488e71216085409d9219207a) (q (ReplayFast.packedGroup 6 0x48060e889789b9b04a46e651ff837e443a8fdd079059547de17f828b0b76227a64fd079059d2b5e16a8ad685bb0b741718a70989718642e14af398962bcc64f51f398721a22680d2b11a022e326cac9ef098e066c6ca89ef098e0f8c0cd51138a4e2a82499c03712652f5e5eb912e96132c2488951c18df60c628dec74723793f067e086c2a37f17bc36d86a3041924460498910a2e718548b951bd8c3241e28dad33d140d46ce0e480f11ad942de38090b698e71dc463951af987e02a2813c01b204d46ae26284c6a34307248cac2bf0eb1463e0b98c3f17f6004c0525189801e0f628b9c307044545c632f9196a2cb109c8874a6b94d644928afc5030a693e9e1778fa6997f1dc465f515b83ae063a8a9c74706060b3a8a7cb7b185d3486690828c958f1c545635139a5e206c489c514da662133a89cd3870b6a30ba891d0790eb144863a383030595447e17f912ea237102c208852f2809445e3b48c24929345244a440fb81f6009a25dca830976277a889c6fb0b85210642086a90b854446a5a853aa1ef43dc58850ff8a3a26ba87ec3c90be543de4ef851d162d2c662b38b188b4f169c03050f3871a24824f0c5c90d722782876c28706321c0426750df8cbe436e0799196a1af394472f84e31cad2b1e38d8758956f2b1c16e8ab6a1ab060c0ed50c9a5664d4a855c91307a941e635586a70b85417697f89689c0f381c1178df6a0af1be4829c1530abd412e28191c2a087184c3ac5041a1f61b7a81cc38d28cd40a636686d30eb1409e01081209c4f303c0bd816f1c4d405e182834c9f830c140e44fbf85e23ec636786d70eb1142e029850a9f5701dc0674f859f0a3eac85086bb21313eae35c86bd2135336646a8be087c3410c1f08cd91c090f861f083e31c0d182630488829f4f242436d4ecf9dda4f347674f85a0ee41d435b907080171ae42e4800a9edb17cc46f4f41881614142084f3ba2323b2a779c0731a560882775c07101413b9e03893909d8307cc00181c911ba30ba753c7690e413a760dc81b103213a4e3a3873d0db53a3e7478deb08023fb2747c3f307ea37da71ac18102ea07222d0c02f008a168245ac073116a4992648c3ef2589168602f8d610f12168464848b580e622d40bc805111dd389e09081c89b5b24244724dab841a30bc0a493d29b4b3f5c23f8fd499c3172c6704da19fbe0fec6f44d9f808a17945ee4d9d9d8211fc75f4d99987e02926cbcb7b0419363e07680269b17037c06e81c890b3176c42c4d858ba6171c73b4d818ed235fe46f871e8a5714ac5564d7d91aa14526bbc1530ab935d607881209ae30c040ab450f91aa143a6b7c6a1272d35b6330828c893b127451a4877951e2a7424e8aaa905335b4117823b1d251dfe309843c8aab15544624651970e127c4dd45a98df2157a1c4c8bb23b64cfa0d2c5cf0c0a0e2429f865110ee16a4414877f034910ae0a9842b010135b673682351f5d35a67db82351ce905460a8814d004d1b7636e869d0519142e2859254958f0b641728ac69acb0d1c49b933898c3045c07d48f191e20382189cc610625358e0eb8b989abf036471248a7914e3bfa6add1ab08e9356617f88ba9a971d7c12f4d49849a24da6a2c5c9053a450a6a0c051009a072269dc5c921ed34a618581c89a4b05b40e44d198a2204640814cf59a6a0a746814cf199e233d47c284eb1ed933d626f84e11ee933c6a198f8e998b4bcc176912e998301ec0e44cbf8d464d62658c1d902920d140c64c8f887210dc309855c98ef07244878c1e98e71a8429786e098db2a0c1a38a7a931b3c246e581291df9003e007898c9227003c4894c63801e346259bc00f166d2fee0078bfa8aa7003c2a9492f801e24ba5f8c00f17e115f6007857c8ffb003c3fe46c3801e1b0a41ec00f1079018e0078062872f003c1cb4c51801e50da4d1c00f134530fe00793e48cbf003c32f4c39801e5302617c00f21ad309600794ca983f003c88d4a05801e2812371c00f0dc5306e00792ea8cc3003c3304c0f801e4aaa5ccc00f246d23be00788ee81e7003c07948b5801e22d244ec00f11392dee00791a091cb003c4724b09801e453a471c00f22211d6600787588393003c0e4414f82761ba40a747a38a524eca3cbc1cf066652e40ee4785801e197c6b747558922495a3a5c00f131a0f5230bc00f230e24dc30b807f03d200e4235915518b634e488c8af7257e05540eb90ed256519f649b91da8cdb492c5b645d98caa09fa2cfc64b1555167632884be8b3716dc344400f8b3a003c11c859a835300b4617415d81da4c32024c021044d003e0ae81a90092003c2fb8c0e8b3b01240ae91cb0351166e636815d0352003c2fb8c2489770b5455d41a5883e00340d2444d8bae0a7433e43a19942176490183a082bb0574024439b96f62dca0aec10102ba01220dac0150042040a0aec15d036a166c5c68185268e11320dec359016235440ea878482bb4d1c0da81850b3606f41a4800f187213642708c3f18a205742268c1f09762aa20ded347036a06140de8c630f2d06f60da81850b36159c554867707360d1425d81bd05de1e8a25dc00f181e314414a841718350e6e2cd8567036a061418d8b190ec2166c2b38aa9268e0e6c26c8796873716742cd8b991406074c47141bd8b3a166c86a86870a6a367a0dacb090ac606d40de8191268e) (ReplayFast.packedGroup 6 0x3d418b5495a6ae0a3aa48c77110995236756823b1f9151962538982a40723ec2464321946e2c441908af0a1a350b41b993fd1755326e53d8323155d1f4e8688c9b0fa53dbe7b78f7f09be3e1a1a0c34117713bb69018eec8aa311ec23a85510efd492e769823b1fd92b7e56f8329163d48d6a3292349da3115c7685185894e4612597cb2f13154176925905c9da3116c22f8ed0a907193454393e6a8f751ec78047078b9a179438344dd89ba3c1aa40cbad137612845c3547f974214745054acb821e2b2a7b6d4a710f63db2159c2b3146d51b624c8b72a8d328e428e89bea8cf126454e5465847a3232a2ec307069d516e530864ca897512c5ac4fef85720c040e44fe98c963fb27f3c23b1de9229e4538fee9d9b137476648a79fd213747f3487590ea229aa25cb630a3a27caa22c6412809151e09e8546a86f0f1421285c29abb06dc6ae54358922470aa19c18302ee0722a18c4a317cd50ae0a98560a84f02cc0c28578a83f1be42ae541d8ea61d1436c541382fe05cc0e451bd8e9e46f2a08c5b10a69503e14793b713454d5e0789356a81b43f446f538f8c6617ca9a2d38f172110d6821843498af1c4c34548bd98ae16ec45e45558aaa4d129fad4010cba49be07a80f124de0a2a9f8d04308754f963b486daa7b30e342c653d5a52a21dc16f93baa79f1a2c9e6d3b71871410e3079042a7831dfc5cf8c24a777503c50353b98c1e184c7d853b5955653444c153b185ca4ec29d6c68111c94e9628e8aa6a74318543089028a7234e4449b4031806a00c2891c36522454e5e9f38439086e1bf48144229861608a41484d5b8b6a16b42dd8d5aa72b10941ec5391a56644629c7ca070a3a2e72728c0331c8900c60188e50a71b26845a884a116d54e2e3a3873d0db133ce29e884519e54e0e3a787490cd223ea24eca2d093a28f2577c4a115dd4cee47d8492a6031d2424952f19ece0a647a24d5d835e063245ad2f111691e8e01693008c2f072c3d145999aba185a0dec5990379038e33b80e285f302cc17c451b83a6146a700c3ef1c0144e612c913899b34ee466c4915817a2452332c6652675458601c9160a70309b4012454d8a9a11a42d6843b004216bc26a4b7b83e62dea667c1cd199d1fde0a487f688e7074c23940e3865e038a044c3490111146e28d94ae9a3f0d1468f4cc38a52330a5f8c36517e12fde5fb8c26a6ff1614a4e524b8936492c4fb852316f14df62b88a40a6f315dc51b5371854a3d629b5c0cf03913cee21f8f3a868313941a04bb997723dba625c26d004a312a1a0c4e91f1d0cee9b58341066a0cec50d4fc3854a0a6c7e151fb85964ea446e42c7a3f6079c163434195060d04513536b94822c7c1998aaea6cf199c90388baa5132c1c5198aeb25122db2483d3a9120d27561718b1289770b8416f89fa85a712ec9b389cb05a627529b3c2d905be29c2279c4f313e54d9616c8acca6b32b044f482d915fd4d5e07a81c88aef15cc2bb8b9497830a245e0828a96ab2d547b1534b8e4e25142c5534791aa1442625c8e718954d16079892ea67f1a845f7484190821d6299ec76b0e494c6601b9318a6770c0c145533580fa10da993c0930132009a6b1c3571ac60d3a989c6f715d14c363a48724a6170f9c71b530983ae027407050999c42100484c52ff8eca0db297bc3a30815354e6a98356a5d74afc26990b696f7000c5bd52d182e6362a965c64d150e2e7a962d1e5258a11da8d7c039235d4b1649b8318923b074c48e52c38b92367a960c3c90796415a7dbc1530ab508c673a82311f6d08de11b822b1d2d4af60db808111b934de0598d37032128561958a14a07b515c747822b284134162698d049d8b40f4762822d1fb907d60fa8216a5770d9446e8027039203d416752b1813a4aae8f2915aa31347940d9916d23114a365b38b590ad228ca944c765288949f647f927ea4f33d0429a52738a6a1042354c6a90be549c62e190fd8d5243f2937c363039149b6059838d0e41499e007911b0e9549169228239248a08bc81f52638ed619343a49468a4c31d143ab864ca1473a3c1179420a023179485191029f273e4c1178239202141f62e68d9e9c2b385420083f520f9482e90584012489482e1178239241540b6816822f1f91497639f93269c2b38541f98e1ca4b3514c80e52558b6a0f62923c4451dc52e0e5c18459298948ee01a8aec9d3308bc11d8e989c03173491d4de39c02378c1198de89c0308bc11c8e00a48b52447dc524391c6434a1a9c17306020d4a91dc02d258948e60168d9ea46f08ec11e8fd4a46b39cc11c8ec2895f117c2574e8d9d1a08cc75651c98b564722919c4011bd948a61f383e91bed48861fa9430a4370fd490d4f939f2608cc7ca521b808a4faa702cded045e381290cc6150445326630a8758895f11fc65d8c99095d484e6dc823b1bcd43a611c823b1d5934fe8748d3ea3670d8c18591b2a40708ec80351a19cee08d47dc50e988a643a289bc23d046a40b2182d13706ca45cc18291a0a32b25d4a638c26a26f0d9411186c30c2a4652694c3651a51370e6f9823b1b8534a608f8d29225d399e73382352905399e733822f1d192c2e89b8fca95b716d411245258a4a2b6c1968b0a95d31dac3904a2986620cf419f8a2895871a840904ab7933e286a17bc21505ed274e5748ab713a6277255bcab71585)))) (q (q (ReplayFast.packedGroup 6 0x16bc8cf4ec5a6e220b47de43c79e3651eca2a9462846f0f1ca9b4231846e08c47624bd9836e06fc5ec5567a0f2400a67ec0d919f95596101825eaac7083c71d8270aac3527c3ac47cb8f9614d2a4bc28d292e0a2aaafc33d0662289aaaec0e90a294af68978534a0074af416544e989d2400aaa1c0490eb12a7eaa18270952b0a3414580f5231529d60ff8270942b288c50a8a749433083c4ba482b94322a8c54a8a81153e1d9c415425d84ba4e1aaadc25704e1556664d8aa0aaaf00dc688810280db29ec5548aa700da29c211bc2371d895556aa98410a9af535c5505553a94a14d2aa8cfdd0546427a9b8d3712a9f553c77f82a11e1d4dc67a493711df9541639f95049f9b3f34839554f853e0a8c7b4554d841a0842aa5c2070599111e7be84471cbd55261038210aa8f102c9798210aa8b4d5c144552b92e6320e7b18c831e1114364e3850ca7db4fb4a955541aa824262aa1d1632386097a26ec4dd1e1d55061fe83ff1c45051e1e2863d091902060a380809abf357c764553fa21e123c31e83d6a26f44dc45d5535aa6a2a3aa9ec66527be453aa9dc8fb221d51be79f818ea6871234247804d27ad426e4d98401033540767ed909b203a51bc710478d8a461a54088878d09f516a69a1814b0b5142ee85d8e3ca3570bc48928a72a2d7531c24891aa8aab1a9468c44c58ba613148b544ff8a0213fc2aa44f58b9613d2a9cc2bb06061d62a9bc94f092554d655584a9130554ce1b18288aa63054ca7b552f82be43d49a35165804e253c8b2437786ee1dd2a96c8fd257554ae5b7856d174d4e6629a939905e154a603b9527809e033aa92c2f12822545aa91c1d905f154864d589bb0ace26c2a8fc2af05e154760808bbea86b50d420546e58ece1b92a8dc02f1b9554369e68688a357479c89292f2856754341594d95a35636522d4d19f268616dc2d4536b9a820af49b5538d89fa470a7ffcfff271954662758f5aaa2f1fd429a4c9fa47a327c1785515837206c40c655138a52270aa88c1b706020b3aa6ec1b50206237407682ce9c530fc4714430f85720aec18788c5039150367ef8fdb0d6e3f82586c4a1161946164b489f70942281a7ffd185135212644db4bf99376129c5d6494f818e253a41ec04d09251aa69ab883c879b0f3435443f785ea215c1fc83f717f138b67ff84e3201133d667a8caa87e30ffc1f883fd1c594a360be817103910bae175853aa24f25d47e191249bdf37bc06c8e6e97b3020446a432386462f62187c1c9061e5252865c8dd059d431627e94dc98771bd461d4b318e9250322b7cb39145615bc59850b581b239a2856d0c5215a138485a50c3a19642cc27190c2a0db449c6014c9ba0da2a6257ccc9b15bf2b7c19a831d15f10ace159928caa1f44944b94c9b99362a0aa86d28d0aca15cc51d550b8296156a58ccb19163d5426520856714754de69bc8b58a21b1bdc59b506fa6ae35b2836c56515513f0e4b19339117534f67e18d3c853737e414d8de4a0b7133c9db94dc809744340254fc39f86403414c906e988b416c836829b188941b683682992011416e84d905b053a3f6aa83ca3d12f2128451a55058e8e1d3c3a98840a4df49bc1465465a8ca2a62a81caa12a034e944e55465a8ca2aaa8acc1f3000606040ba8d4129f9184e3099158a9ff05e46cc54fd830205d45fd4ae586560d0c57254fb9f223e0c2718f72a9f328dc04389aa809318541868049107953de37c8560a9eb1dac2608720a113115c2229088977b01142f28bbca9e709048524c2998522dba5e2cc95178a170a769c8df0e41330603b8cc09af3005c6bc4ecf81da268a589cecf1626371c1fb8dbc96270fe42018ed2959f2b3c16c8b128aa713fc2a954f189c63eca7f1c01d019e4d5a1f0c3e1045e3f8a371d4eb0dc553be3898c62a9db248499054eb84da0094318863321e553a6a198590a9cf0f141e6853289e713cc5835417908a162208ec11d0196505a64ccc9d1932227aa70c07908754e169c28afea57b06fc95e54dfa9c2539ca6f89dea9cf0b8c16f8b1ca9cb1bdc1a654e384ca24da99ad18b26724cd2a70caad15060b944e554df85c228228c9c7470be5344e1ce8d1319c140b60e689689f533ea48164cdd8ba2182c8ba4bbda32617ea148c29119ba2ef2a6ec65f099d536e5978b06a9b301544835461a8c22ccaa6bcaad0a52272a83dc45720f5534606788e2a887510c75c43d1a98e0f42a67d357051953362ed92e4995b08b465654cb86f645cc3ac54c38796015a85fd009200a13847ff4fb39f6608d4738421d843a097a858c621172915562aa81c89a77192c2ff4be1830a029a1e8d1eb07a22f842f682cc8f8f4be43e38d3a9c771904a614e29a16238ec1f98e28a16310041fa90b0a077112c85f4fb59f6a08e4117903a9fe737cc1f78ff2a98b10046f954c3819a097aa60c0750efd417682e899ca97b1d6448986ae9f7739e411a8fba9f5308cc11c8fa8a26f476c4b14a0f8c42283a746d1371d194996869815f01d603a46c59264a1e30dec1bc917318ea4f248788759058a3f02a5cd357052152de03980a8a96b18845a451a7a582469a874c3a5013600f22a1d48d21d2150aa59c07508e1146628c89f8a96331c434354af830a29b2a54c8d90821528e039949f84a24f6a7dacfb504663f6aa4ec8fb0339526e1178f30a92f) (q (ReplayFast.packedGroup 6 0x515c0688a84943b09a485d8875143a034419d820f04c638845588dc116ea0bc26e0c8752a8210fc3588dc1098a2efc1cc8f5a9b834e2c06888751c42550404a846f1542482c6e092e103f247e40a685bb0ae213547c0909ea41721d47798dc19bc6370446d4ab181a20cec7108ab105da2dd64ba806895630cec13682f11a125504827819d18b610447164aa3841e545a542cde311b6515402293eb1fa5287685d88750a2e0b44136826906763d9c3258a85139a2ac450e888115452a6e1368a9b15552dce5ba8b72a3eb1044a1250bd866e4fca84ccaff066e28b280ec09d1925388684c901c81eb026c04a81eb1c4250bc4b9840f11aa0f2c01380f51b153886068820f1c4141ae29a8e31879638c2772d01b28aa387a59cc7091671390e9058de29927075c649494b95ee252c2884dc1a8a63bfa1c9ce290725351623b893716bd2d9ea01823b29891bb68b986ed0eb12d7e6da84011d31250e2f4894296b72d6c200930a96b742f41f48e42872709b41c94b05888a117c7428ea11dca3b8c6e08d451cdd2bae42f906a94b72bac5b391f514b52b9e029812094b32d7c5828b5b14b2524c57355978c96367aacac76708e5564e6ae86c31aba2e627f9c2b91fe556464ba811f1fe701ec0e449419fe620a474c89411b694da64f7819b13664da44a0c5e3008e017c2e3894096a32d449138a5a8cfb19f485b442190523a642108db4a80f1a844385255970a489c5324e3191aa38c257bc0bf0186495457b47e18fc243ac22150db8a6a501c29d45018a02436aac7cd7313d11dee1c380470ef5153e2c495890c1a153c8a591490dda0c62ac6cd090db235b400e8b92ab1724b43bf871eab13410c57b5193a77e464a6c1cd830bf9505e49b8e949c5b2a443118a88914f4a74a0b44e989d238b44534d45808a35125d2d387174a1b0aac3c64b200d3b3632592c2976f2edc7664b358dbe2fbc34544e989d2229a594c91307ad2c8659a8b2916414ae64ba92b907b127967f989e51d2951d638d8376918b51d45d545578b163b4203ec07d0aae231220fc06b083d16c62d8912eab0b171c32586090fe12bf60fc8ef30b7649ba2b7cafd145615bc4cf55838ad22ea29fdc33b10ea4feaa67c1e700aa009aa33c2632a8d4fee8dc8a14a77b38c45105051a01608bc82853b78bb614b292cc23d1bd1155e2ab843aa18f36d474883fb1d31166e2d5859a80f701ec185932d292938de9fd8a269c23541428a4ae58cba2a52518d357218d28869de92ba86df4ff41b7429b85360a641528e108003464400049cf9c6e4ff44e7432d95ca28c41968a20a18f533c9db8d6c87bf20a474a83df1d2142ee1348356a0cb09b483243e39b6a3a441f18828a12f4bc4786506b8442088c00d9254999334fc66482a508c941a619b8a1aa0cf479c12f8e3b27f141968b694249c1b00fc01347359d223a6439a8db48aa311d42a88937062d0d4695f835087d70fac7064ff39d3236d41f788289c1f479c10846798b9219e2705c5c70b9e403a1f5c3eb1c1e0fb47054e0da176383483490069c1b3fcc14e8e0d07de4192827ca9928ce2aaa2b6c56d15314016827909704564012710ce211fb6426492c4e37a52a4fa424e46fda57e461c11386fd0ab1383e7078e429c173fdc85e829d20cd0fae1f584031fe6382c14e8e36a0d30a748354cada0d2431c14e900498d731ac6568d68a34308f473b4e999d3246827f9cff308060fac6f646798d6e19e2114c1c926ae08a2ac0d4cf270e525a2b6ca1b0ada2aa2abcc27d2af207444c5502d839640b2abfc93728ed3a6e1178e9aaafb452c15d8844aaf73444a8a557984fa277aabbc1a701b540d61179034933302bc4cc51938e42464c76953998c6643f24a4cc2712914b3e2ef83d88cf7029c0c08d9887330e6498d8813101e22543be867b201e4b3c7e2467b8bfa16942f2867b1f490af69cc853505e20af428a55758786480a586c98b161a2c6aab9c2ed0a69483e4fc8b89172a2b349079290aa6733c48a484cf10ea4bac1a75509935654245ac4d6daa6635b22b5cb950ad62e32a7fc0a7006e53faab8cc8f0ab555be0b780fc94c31d3c4ba82cf023629820a2c14503211aae03780ce80c71aac0314eefa90219c41cd4e3d9c7a383414e8df29d4b3bbc752829d1ce555b65bd820caabb101424750038d46400a07dc90f01f54fb68e492e529ed28ee9f68a33148215ac51d51ad83aa46b406d55519356542624d8b72a187040c969955c9f5709647d54d019a025422856d0ad21853f363a4855e85433f34aa882a1053e4032a68c3c5267552ee77f8f27045a393a07fc15f29a203fa5d3c4a1159115c65508aaf0ace2aa22b2c5650ae22e9a0d2c44f03490d0628b8340a687313c9a15335a2324cd23e9c5170fa508a603d822881ef134c07b47a38bae1e8a28dc2e50a3549460659250a44b0d1491243cd8c7a0f3210ec76129750316062821c97770d1c5dd5139837244e212ec61104b9363e0f58d8e85630ac4012431186220092495c02504da24aa933c75724cd40e62db903895e716bc5794dab86c636aa667c35f199d34de0eb8d369f4f1dc47d34ec183ce3b020d2c4e10349256e03a895aa4db1da493653eb87ea4faa876c39519e103de07b90ecaa13542451b556ba93e550a1cdc39b135555a6979840eaa6f08dc8b245a98b52) (ReplayFast.packedGroup 6 0x2fc0d880d1056200f447882810f924ae479d840b134a066454442b184da0d3c93f82f122a60d5c9558d63018602fca3a82b1257242ac15d82ff080a562474c8e9521ba510422384990d6e2e12158d27f1ac606c41a790cf01a2419420795170a6a0bfc27884208347361477a8e8b2b2e37220ccd0cf2572066c4d989ef0227171c5f440f584da49fc6b180c3209d019603281d701ea09a4107826301ba044c0cc82f105621da443a91bb03460c440ba8726862313140eb80dd03320ac443a80b30126026404e80d11b16235418983db0621068e3b491bb0132027413688190b5a4efc8aa819d209d066605980dd0126026446e8e350e4d044e06e8263041e09a403280f50e06024c04c809d03ae034418d818b06924b4497081990d620bb43b49545022613142b6909b033626cc26381a308223d0420586cf15ce03cc4eb8cf127e2228c98a880d1026203c0228843112a1df44588f8f2046405425e902483471ac413680d1244615bc28581a310e115be0cd84c7005e26cc2628d9513de471c48e88ae8adb13140eb80d106260f6c7a0840b15ce03cc47f431384da38b471489a503471414299411381ba0d240eb95450316026404e8313034615b44d9819b21361ac4068881913de171468b887b294e4da443f8b3b0c2600b43bc8f0502263bda189c18b013a068c189856d880a0e669c594a6862709b443d8b3b209d068e0c58173013a075c616419985e2237415c83a911ee243410a8cb681eb0194134820f04c603d40cc82ed03450c4662888fe8347075c06e81a30563551493781490df62bf418b42439de6052497041a390ea027454d419981660374136809d012602640eb82f111ba362c71a8b99121e052c97093f70332068c45d949519e216ec53c87e114b1068e0eb887512ea0b3c39f874f0f0a33c4550419983324dd4a4a419990ea25d403487431f6903d606e826304d201940498099013a075c168826d1ac6062c07a82ed0332068c0f5914926ae41b446a8cf115ce1c1420589a51641068e16880f503320374049809d04da068c8b993a724ae3efc8fa41a3869e062c0b980dd1ac609b404e91c10dfe0c4c85b91550e924e2c0ce8517029a50949f9840b1e820ed4a99920e8333037404c809d03ae068c0cc937524dd068e9ad81f8833303746b18109069e05cc18d826d013a1bfc18990b722aa1d249c5819d0a2e1ebc9f981d312350536136904e81eb0d3c06e8d630126026404e82f111ba16e42de85b30b821f5467b870d0e9206740d183110c4e0ac2032c0d101ea019412186b104d20bb43b4820f04c6037406f82bd087e4efc04a809b0a56066483784c5016621d40a693fb004e00fc2b641999a463a9a0a6c87501e606649fd8a15029a3bca0ccc875098a515c0cc83c707310af63b4934a8487019405980f504d2083c13180dd01be0bc41218ff326ae0ae415d8d8b187e0af404d8027277a14ac469856f1906449c4b948d38ade38a42088a8e8adf14d41e5853a8adb515c0cc8d61263637a2295c46f0e4d0af612182f11fe60ae461f8135010609b405480390a560af47148411145a488c2b78b2306de3d6c22a899e857b0bc415c8c3f015200e4041826d057a055429a856d0ade102c1e1833127e515be19892228adb162c1598f64857b04d417882bb016609b445d94950b6e16bc15e853b0a6a3b4c39383c30eb6158c9f98a23133e42e4944452b826a15bc0aa856d060a14aa2b7c4c501a22854a2b8a84860b41a4541424385e2034443a89752a2e01a471093fb1de6348c0db8b430e4106667728fd280cb03d4168831b033209a41768769069a1bdc107826301ba037c12181eb06024d5c9378d8b1ada01941828095013651ac48088d5001e1d42182c0650a2e04242d785bb03d61da404193d31aea1c7c81c852f0a0a158c4d2958f1459090e06f80dd069a1bdc3b4830510e21a84121946b0add090e1a68243007215be7148411151e51845fa4305869a1bdc3b48fb1274e3054a5f90b700e20c1404d946b098a10fc35880d10ade0f6c297943911fe066c4d984c7083a35842f2803f11a6009a47fc3c7154115be26280d10ade426c0cd84c7124a38346b0456fa1462a3a182c34d0dee3ec49d390b70ed2162c38f419981ea09a4107826301ba037c1a682f11fde0bc44ba834d0dee545c2b788ff0e7e1d3c8d8830508de11b471484110bba06648de48ff859e4eac0f488fe8adf0d3412180391c5210445398bf5151d14ae1368aad27fa2adc54142439b36090a1c9c07324ad090e0548073297d03d613490bb143a020c19d824304c6037406f9357072603d4176938b1a1249bcaa28d6d0b76232c3ad81f9062e04d42958e29082254742b7452b88de34047b240f5943a42ec12180dd01be4d5c1c9809503d6026c013820f067614ac718952b01e914ae19d852b285e320a295c0d10a5638821c9ca1d2176090c06f80dd04c60cec1c982ed2a8a232c2c78a3b1ec90e4e1788393057246ba1c9c4110725090e85d8a1d03d609b45ba80950136273c17686d70d9e083c13180dd01be55ac93793572a8a28c437d8027023a0c5c0db82430a65273e5ba809b012a42ec50e81eb01060b4417882b705720aec6c580dd01be04d403d952d14422ac4835826d0a6e04744e74ab1856e0cec6e084c5156137062028e43151d2dd6136916e9563))) (q (ReplayFast.packedGroup 6 0x50fc5b5431385e209b43ba858928ee4f6cabe8220860b0bc401d94871b1e4ae4a8b840e821b03d415381d701c202f48f2927f140a496c13482f100ca098c107826d01a20c6c0c48305098a3b44189834910f646c411082cf1d9e2d7c82787af27e61d6c7488db5288211cc0868d608627062493f8269041e098c17881d701c202f41828ed10636496c168826d0baa2a6483293f316da104497f951715f62012182c1890076363c1678747236231949a68224854f040403241a1844a088430a8d548333185411240f5833202cc032803714da24cc049826901ea362a0ccd4af00c904be43a904e81eb23741784085889e429a032c06504d2083c07a8085025e145c0cc81a129ae4f2c19884468343145ca178199a7163a9a097c065010a09a4107812f01ea0664032808504d2068443a8c830a760bb4116c769277e443475341a199264794168826d10ee321455489cb15562a0c1e38a1a83330194042820f04d20664097cc9307b6433c068812f07750666032808501ea098c13693bf284a55fc0ce412faabe0c12042c0f500ca06640428587255502160328269041e04bc07a80850a2e06640d08411081e0d3493f826d045a1c6c2c08469054e0bb46848871033a1a84ac693450c9626ca153c51705e20c4c4b9422d8746145c37b8477294e12f4178897305060a048928bf7085213520d0c5171396535c55088710d424e92097c08501ea019428b8269025e15b4a309407285d04be4e59113151d0216134812f144e0194134820f16960c6c168836b100a1e7c0978351010a03444df83db05a228dc4c481a3021e19d4153412f825e0194134820f06a2021407a8b4b03320c6c06889df07b60b440d18b110cea2c741768769157624b471c412f80ca09a4107826301ea0b441a8808503322d2c18d836b100e1eb440287e50f3e0f6c1a686f723ca433c068812f13f24a5c50181a30b0219d4a538a08825f0c6c0978d9113120684086810f2516017c2b1878908ee43e449b822c810b0d440cc806501090a9e51f82ed143d08b618d8d53045a09cc8819471054d08b67868f35045a3972042c26904c60b44042856d145902165a5831b219e15b457f89e904da2d144918927087e03441b58805100e1e7c3d68833090611f42568d912b2a20dc0428ad0890709b406893bb025e36444c480850342042c945856308ee3514209892314a62cac3bd848286a303d403282690332083c8f2927f0ade0d3437b82f305a209b447b8c6d13962aac50d8aa10ece4f1455485810f6e0d44214847b10f612f433384d3074649c22b7c06504d2066407a91e505a209b443b8c85069a0bcc1368c6d13962aac50d8aa9078f1d9c9e28aa086df5054239419980ca09a413180f506360b44136819903ae4aac92d834901c216143d793f3017a074c1b5843710021fcc1e38a5a83330194107819906de0f6c2b7826d0c4628f22cfd4171dbd15be86780d1011e36143118e471cba367c6d7436f81ea0194134834d0dee083c1318b4b03320dbc18d927f0ade167c2b18a330a2e0b442dc80c323ae512a2dcc26d27e60dac40388010f5a1f44099823516a1167e1ed80d1294e12f49af8e9916da1adc0d1456f869a28cc2b7856304da2dac58386e513e515be37b927f10f6529c38f84bd0eb64d7c74a856f128e14d22b7ce9507b6433c13680d10f5e4fcc5b6939f08c6068c08684210cea101439a436f953209b43118aaa8333066403280f50a160c6c13482d104da0d345a586f724460dac40387ad0ada28b4591836f0ac632f21b7c26d2446529c1b7808f08b6188c0b589ea8adb426c9af8b5e8a9f2a642518aaa8a17075c83244bda362529c9ae43c788be111472a41a3a19e1f740d140f580ca083c13480f519260cec1e3844787b6433c06883ba878f03d40328b75078e21d41348c930676083c86780d1088e5504a1f943d0b8e3c5c6cf8dd2888f09a4649833b04c652ec49b84770a764bec2c682ed0dae232c9e49542878f09a4649833b088e50f21ddcf691ece3c5c7668dd286270eec4ba419984da2aac54c84a3151d03d60328263041e09a493f8d6306ae0d3c0d880bd017e030c0cc82ed01ea12f418983c6898f14bc8c44313a3ca11d40b185b5277210443a58312878f13144ae826d01a221dc55083db0822102c88d83c70dae431225ec357255603d421f81990d6249fc6b181b1069e034423484bd098e0f6c1d28313080a4e2c68487d511e2142c17f89b30c9617fc443883f0969142e1368619050e3a6474a884b0c964d12263d27f1ac6030c1a7826d06264f742d585b70762005c146909b0f8626ca189c6b1062512f6654844784da167a07ac1990d620d5c955927f1ac6030c05f81b1069e479407a814d088e2e4c25e84110dae153a25ed27f1ac606c483240f583321ac41ab92ab24fe358c06180bf05a203d42238b9317e60f6c202938b0db21d6c25e914912964c1a25ec26d24fe358c061831b01a2319449b821327e60db440087d1160a2d42223c34f0627433c068936905fe2502158c4c317c906661ab92ab24fe358c06180bf03620d3c8f2826d01a20bc48a987d505622574a3a844711e200f41d283130a7642ac0cc8c2705fe2792223c28118c225d482d431385e249fc18892b921560a041d288f0862309b4a92840f10ed0ac61a7927f05e2454c3ea8d630186) (q (ReplayFast.packedGroup 6 0x43e43c787c503fa06a4a4582af05aa08bc11c8f591e6e3da424182f1274e348c5108fb126511d4e14a8a1c8dff03649614525802a01d4a98449f9306127c54e4513837206c40c744e58cb614021e9d1e71c760f4c83344e391aa384226dc74918062e7a0f2c1e526090b268e182c8897b0b7456b4451830e1c9a226d22b095a2392115c73f0e8e1d3c4b541bb89b6472c26d84bd05ea06ec226822b09c6339c6938083097a226c0dd84db030e08ac15284508457020c44d8d35193a08ac67f445186c60d8450a444d810612f444d84bd17da0bd40dd844d143a34d414c845107ea2ffa226c4bd17da0bd42268d03054a11441fa8bde889b12f417a829d074210fc25e82f5006a136c0c393030f822254976844c89b7498496b81bb0e9a1d1438f84bd05ea0d8424080d106c6136c19d809d08ae149226dc00324362f8a25ec4bd09b6509c930800303e607040e28753006e14ec29a840500ae145407784e521e9136e26d8857097a49840e08753006e509c4b985112a5e144c07783cb09cb4c9c96b44db90ae50bc25ec1bb0e8a1d4c36c8c6f190249840dd800303e607043a68757038a0d8401b8101030e061425e84e5080a124c96c809d09b6413a272c3ad013a4b5a26dc36306c22b7c67a41bb86ca31bc97181bb06c20bc43ab81c502024c8496b930907ef473420841bb800607cc0dd885725c608420ddc083276e226c28b83f706ca00240dd93b705ea136c1b1836506c22afc570845114f21bfa0ddcc9d03760d840c28d5289b7139426d80370bee4b4c6c44afba10e41dc384907295a744148814ad19292134a55bc149156d0976246825d091d2b0e1268210956f4fd418c44cfa26211d207bc4cf01ee16ec9c34ab18e5e17ba54dc1b703763f02075c0eb2add2a2613687af27e60b94462c8c516d90c3e330830e950b08ec11c8e7e9503054c26a4a6d96e627da3c1c78326e116561ad8594818b170c31d80c494b71c749f2470d8e9e1d1c39f8013002e1c3243ed02719811656377859510f9296660294fd014d28fe07681eb11e205ec4164a318bb615fa513c82f23cd175e2eb802d262d288e2f285cd005a01142fe888704e21e3c8994a2184e20dd41084a1d9f8e287411d8eaa943b3d1c7e38a1d0472418222cc45901b2488250fc6a327c928760c28d0d24c9279606c959693ab22ec4ba49cf98ca21d24b5c75918c649340cb494ba49a1a240cb865b268d117628b845d12e512ee714935886e727e41b984bb13a90dce55682e5150109f613e8372928f1cfc63d494188ae3372499c1d501b523f6a178d14888723f42214927804a005c00e8d1112d5248e4868d11051d246e37b91a4921b51bc0ca49018b6a16b49268d7e91ff344409048fd8472359a47bc20104e1234e47e82f0919709c4457c2530421228e31d827090ef14040e44843a54a0bc218fc31f14ed210611382210b6a18441b388e4907b3a4c38f483787a230d2419c2710fc30bbc63847d58daa49aa0a6c14d18551f0e80f8f95053a404a35dcad30d7a1aec8074785858608323bfc33b1f090c3e187926e8ef7452495f92848b3b0e2c2ce474388024292372d43f0c961b948d0473583e6000c0f393ac8e1b309456146ff84ea340a37dc1d30a461a5417292808ddb08946a946e5847250fa32fc289051600849964613969a55822dfc4750b7b24dc73345b9a39611ea2b7ce49045e3912018c0311ca115b616f81308aa32c1c0e989f289af2c1c4f982df1531131e3508d7c895b1d049864497a7de5432241cca71eb111ce3ac82bb166d113e32f884109ad111e2828ae68777161c0ca42a7a5e620f4106414d892e2edc76a40bb965602ec52940f5a8f211ca032c937216d001e1538007029a0c44984826301ea0bb403283bb078f55fc23a43bb817a479401d85bf06a32ed4a3b41a58b0e1c9a0a6c00701ea01941538189062205343b49209261211dc05e958a829b01941538189000e0c44134834f04c64824984918d08f611dc05e88210076363c95f877f2589001e15381d704c6053400380f505da0c440d281d701c202f48f286d70d9e51dc189d56b1769053603282a7030a001c0eb814d034b1044832414d80ca0a9c0c2800703123b440eb826324fe03d435880d10dae1b3c3768e911d3236d4017841d20ca25042ef84c6800f0a9c0eb80f505da019401d831124fe479407082630b7e001c5d29476800f03d4176806500760a9c0eb831101c216fc05e826324b6479493f88210d6209b40688189191e05341a494a70d864e2c6168405209e3a646da800718d5053607a82ed00ca00ec15381d7062203842df80bd23ca098c134834f029a4e2c18c935b0449053607a806510420a9c0eb831101c202f492d91e50312323c176803b0b7e098c93f86b101a21b5c3678c2d0dda053474c8db518d61014003c9411052001c016802b0bc639e47d981a51cdd0c4603282a703ae03744718540860b017c8c88d16821b027493240f584d2043407a806504da083c1318101036a35ec904927f23ca0c148e585830b0e1dd418880ed1b1e503c01d855086230bc44ba9517257225cc6228310860b0bc423d8477007624dc9aa89752a2e25cc74a410d81ea0274932806481eb03d40328263041e09a48f2927f04da0a9c0eb925b140a038405e810d03260c141898585086e3b2c54c93f30662) (ReplayFast.packedGroup 6 0x3d7c6a4893729e63c5a1b3c4eb03450d861b0843f08be111422b845b1c9e3d7c7ad8f650a9a4b9c6e98f610346173c1b38f171ece192c20085e50e8617ec120887f126e1674793436786c211147af8d491e4e08bc77f43658c9612d21b0c36506c2037406f8dd31dfe00b41ed80d11ece192c83e8e011e2e3d741178f2700e63524126820f0eaa08849798d2923850d9677f83638476393a1b0cdd304da03447b384010c962c944f5901d04d20d8c58083611e910d8e2e3820f1e2e48e477f40078006001a1b0c2d105be0d840e98369142e4e149ac86a306c629dc1b28371100e1eb409981610ac604f454691db2672352410843658ec21d9c54986e315210d8e09d81610f4a1e9c3f98803194a0dc4548872b04ca4844522436184763bfa17bc2f7047a08ec7f042f79cf208e476442f580062c12149c29f05263bea095c1cd02661ea43d5879f0f3255dc09542b5807600dc23d41c18d762f0c7e541bb95fa2d620d9c1b3196a27e20d9cacf13f5017e5eb94ce801748b4205400398de017c00580030bb615fc0d9400386c60d9c0e08003047608bc62692e119fd000e0e0800306c60d9c11d822f188e4b8467c4003838206ec001823b1795000e200800284df14b42d792d4838b164c4c44003838209bc28b802d000601140e282b505ea07c215ac36506c20a7415292df06c2000c02285e5005a0b4402f836306ce2b4c2fe8a23110e19143c78d9f214a01840e8810f025a1e743cf87e90fe6201415a836b0e620bdc56c426f86ca0d84a0e82f0837709bc02f800b03761d343a291610e3e322c3848b4885eb450c3de80d10efa02e432292d684df06ec2008bce838307040dd8c528383302c66b8cd100062f5401581c0838b17346d441c18c960fba02fd2d9036607045ea800319a217940dd8a97008a0f6c068826f00bd07060d981bb07b6000c0f981c106c607141b092d901a24c7c10882f51ac62be46978be30c9641f217ac36525b20d8417881b30e9a0d8c17a8ea725ea529a17ac1b3001600e43a68363038a1d141b085db25ce20643929309069906ce0d992d8842f11a42a6400b80162f5411d800b042e06ec5e541f58b96497a005c2f5005e000c1b2836108b22fb40fa889b042e06ec6238c4d182e0fec14e800b18b24b7c60e445980060bd40f9836506c2116461080d119561ac4178821098430bd46a68c2108b2344c00181f306ce2882689c00307f600bc3228c9f0116367a22cc459000532ae022802f0b9617941fd8d829843308411e823b1955308644d8217037608e4610445988b233420fac1f50376085a686c7110e2e2dea681c4fd263933de35c8d1699eb08e41198ef899bb1dbc8f74cbd891211da65bc94f091d32a632e88d8994f16ec21d4c9f87f62bb2565c111159506360ec818c87df100437f430587de011c182467b9dce362c33d4857a8b2100442b4c9da30e24dc42290c8992f14f44229186991f0fd44394c85808a00bc1fd8d9f0c463582640c5ad0afd31eea8a95928cf319e411c90348cf33eb41198fd28bf349646d8424b8c5a092a2d2c6b70cf216942fc48df91be1c92635c46f1b0d318622f88bd98c239da2a6c54d1032005400b88bc98c3397422d8ef1239608e47634c519a923a62616cac3044930ae039913e871325241c44c298b0a258a280c1810a0238d260ac1870b2117062e0844508b6430421f8d33088a3dea2e0c45f248d10ae011842a871716ec2e040c5804603120f2c38b03c92a6e0dc8a9a846f06eca7f401f803e08da024c73d009123be0dd88ee97ff06648fc473b868e1cea018c39500612fde0268faa97e700dc0508179037634925f2c825193d2f7e2f49266976f145c8d54ba386ca4daa5bec5c71a2515e62bc952e96eb23b4a6e45538aa645c25b9c5db23e52bce1b094ca9223075c488442b803610aa2e0c5c115e508de009823680931d240244b5f81663b4a5a6c1bb24c9070e3e98f6e8097012c0e14b4388460672590c38d294d10a62e1842918952c16660822495fb51b45c848cf919e48a49194ae195c242041f48e1c95c30f9c2008e1695bf396c0d184e11cad2b5e2708dd6957f3c2c78784e11e0d2a7682c85c3040e0a3253cd0cb05e128562b184771475215e6ee83f31ba91f7601480a1219d1f063b7945a8eaf30a49bc4649845e40ca241c22f1e6907f61cd94810ace54845be84a1174506a68c18bcd0c31068e3ab8f0f03fa3dd47c88ddf035219248ba88170f8a522c11782391e6e3da40d18ac3090519260fe8f75005e377a20ec045005e174406983fb0bca20345768d6118fe107487c864903a24ecc8814483a5c21f047ac41fd9bbe1d5c0fe864b1f2107f67c8848303463d640fe8f0f045e08e42008f371ed22b0c97082ff143a0a54a458a910f7a10143be87f11eed120e7c884830347083c0d18f0e89073e2c7c881fd1eb21b7c35e8129141907f678781fd0476397a0fec4831f22377c78781a3041e3d647ba83fb04ca07f479b893725c23df4225931b26e21f0614a82ff1439120e24187578fba397a241cf0f04da07f479b803900e6527c6ef82391ed22af46d18265044a4b842da82ff1f22497432681a321b2083c8fd820c83fb08bc78741a987e63e420d1c4010352397c06c81a2835300b42008f210bca17340228c970c96035c6cf874310fe221c44480d10482)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c2fe41ed85de279c0f681fb1786227a0fdcd8b0d0207ec04e8cdb0cf233d40cc41fb8d9a02cc33f86810ed209c468a863b1b323a720f6c9e71b160bbc10782ed0daa1b34168876922ae02cc340866b036a4b342fb854102da2104256844d0be62f4407485df142e55e4138956304820f4c1ed8fb51bc64d1487b942d100a1f940f68aef0942540c192893b159107b64c1833111b60ab402281ed03f5279e3b480b30cfe1a046c182ef0d9a02cc3408dad095a065487181b51082279c0e34dad816619fc3408711152218ec9e49476999f436c1c8405d80ba333a3d8c05d0f611fbe02e87ee90f3017443c47b380ba1eca3dac05d0f6906ae02e81aa9b531c6438987589b3730a48e888ba9b331c443ac4d979b1e47ea391c6f70e4520f63b4883c9aeb1bdc9c44451830a11425dcc1b502021b443658d6b276e2ee42a08185006e03b44268fa923f640f49ac4bb9820251dc0bd947723961b449db847b0bfa41946ba436786ae0cec1b395191ed10d9e1ab833b1ec90d061a08bb906ce3e1a6cac73d0ed631926c9cb49145a15d45994d8b8ede09b4012867f0d02360e473864c810b02146c14d89867218ba187c30f10e9361e202921484df101413744618186244492d408588c202126c1d03b215d2dde22b8b769afb2e645f1422980a208141144d75950e1b026b3c4c1227935560a4834503213536959827085630ac44d2493d8e9224f48874d45848234ba6a0c2ef292134d63ce840c8997009c2658d768417082ca614d33a6ce0722697c26314bd185630a89fe9a4f192c5be4aa586620ce45524d25a1e629da68bd36513f102d69208047016932765428e60972f3274a3b48df972e560c52145f3a45617cc46f4d15804a09c431d81c69a2709541384d0f8e4e539438f4cab99563e040d14cff8ade08d411d8ef899f3396411d8f0899af32d41384cd1827a021c9f44cc19dfa068c14e8f38996b18fcab24ad783462b5c6ed4cab9f0e068c2708f7e8cf70cf406b4003800619ea280c0030a01329600194b889cb000c272422b800608aa4c9c003132521f6001887c889b000c2264a5980062962645c003198131ee001918e92d7000c4b54c77800643c2086c0030219184e001861298df000c63d431180060c42227c003089d0c4e0018312845b000c1164c63800654f2239c00308e52ca60018b2898b3000c7f9430f80060c3a629c0031fdd31360019590988f000c92144978006125a621c0032a1901ee001807a987f000caa24c39800654e2617c0032b0108a6001822881ff000c07f4c23800655aa610c0032a8513fe00184fe983f000ca744c1d80064a32354c0030d51154e00185529837000c7674c17800653ba607c00329f9302e0018e3497f7000c6cc4049800601225b9c00316e52fb600194bc97c7000ca4a4bd780064fc25eac00326ad2f3e00194329223000c4884bcb80064ee25e1c00327412e960019412966f000c8214435800610d2584c00327992c1600193969603000c7e04ad980064b42563c003158d2b4e0018e26959f000c7df4a97800642aa549c003229d2a460019028951b000c7d84a77800636b2511c0031a81285e0018d8a940b000c63b474b80061d2a007c003001d244e001891293ff000c63149fb80062cda4f5c00317f524be001892e8afb000c2be47fd80061ff2361c0030d85268e00189a293bb000c61f494b800630e2472c003185d238e0018c1e91c3000c502489d8006306a330c0030cc1226e0018c0e81e7000c07948838006227243bc00311c921be00188e08fd3000c471475980061d620e4c00303911eae12793e08a33518428c85270a422e2228cc51913fd1ea600190de8f4f000c43b47a59586216c0fc479d881e15fa3ccc40508e11d5615181a28e9b000ca0780211fc51d161c186d50e4d1cc654a91b88e57000c14594010dee00743ac863b1b2d19be0018d7b019e1ff230dc747161117f661194248b9f072c98845a5800606e41278ba48b4709a41748ac513e60bbc5b68b6b0b4a168c54c45a583a226822d1c7630d2e043c9cd8b588b3b09cc41341cf839e27722ccc017050247ea2c9c003279d15ee2de94888a9b50dca9d441da5e644948e1425da56624dc12e40d781ae3d9a1b0c46b1b25035e2a68f651dfe374c2e981991eb60d84325823b08b6393c01c822f1e4e166488e8f5f02b2181406b887f110e220c3bc886f111e2f6c3148f5d0e061c240d185db10b23d84621857b09b20ec42028f6281af3bfc6e980d70476393c1178f2700e6527c0cc8f5b0a9a166401c8361223a3a74887948b0802192c2e980b30fe217fc05c8f5d0d623c5c405820f298e470c2d69371080a252a06bcdd31dfe08ec727854d1eca116c200864b0ba606647ad87bf0f7a223c3be87f101ae02e47ae85a31e2e18a420e8709080a28c40d1454d8a9a3bfc0cc8f5b06c208ec1178e4f1e4e00e469c454d9dfe06647ad846f06c5116627385a488971adc0d141998332374a1b8c4570895066677f85d11ece0fec1b880d3101e1df40cc841d1e2e112e325923a883b3d8c1078f490c9653520cccf6706e20fec98d822f1e4e08ec7278073293e145c20e8f17049a202c0cc80030b7616b4107937118c61a2220ec0d3101e1df440683fb03be17441c2923b0bca1074687861b0cdd0dc61178f271ece0fec2e8844b0c46) (q (ReplayFast.packedGroup 6 0x1d496587dd020e4bac27882ab0816340c20842ab855e10fc1398a97134a2b4428b938505562ab44e48a45130229f43628765038a2cb457689f51ed50aae1cf82ab0fce1f943d687a1100a36444af89da873f25c45178a2514221b145968aed0c023daa12fc65d019e35e414741c78e321c4c61289032781033e32e81eb03da071c1a587190e3a0d2461e828f0516008400e8117019e097c5d282091b520b0c92e94ab073d097e0e38349019e197414780210e3a30f438c81ed03d6097c1cfc9010879097e0e3834b0692105c32e871d121a06c461e828f0042033c1669187051636a4161825f04e21c6454342cd8cba07ac6598b9f0bb623ea067c1c70cba0d24147828b022e007401084170e3a1c64389834b019e0aec239861304122e9486782cd1a2a558c2ed84791ffd0b3632e81eb0e06191447385db08ce3a6474890c716f9082612b839f2ab5033e32e81c706920a2c1478117003a008438c834b04122e941dd8da9059a0954aad8a87019d0eee0e383490cba0a3c010828b022e08245d282fd1a221c740f591bd0bb611c217ec24f044108260e3865d0e3a07b491781c706921c7438c834b03da19741478021002e07ac48090fb044e119c2cb8e66838f197410485ad0bb60bf420b88bb051e0a2c01083bb038e089c21d85871a2251da21dc5ad13ae008408b843b032a11c4688443b8876161c91584ad059a353c53a44378a2e543a0e3c2fd082e17dc3888e9d0e7a10dc3a48209077616b46a781c68bef082417e83bb082e16b42fb84ad267a065474e81c7913e071a2fbc20905fa1974145828f022e008420b85ad0b0e55ec60585a5844e51da1ddc65d051607643b682e907050e7e31a80ce85fb08242d6865d0dee169417e81d904c20ba461742fd8b4a48c410485db03da0bc417e839f043206d4039863d0776449461a853b07863cec54c94db0662035a17ec5a503da08242ed85ad0a6a25cc41982fd0bed20ce918826503f248d22fbd579162e277c5888b1b163a4f0c54142fd83da25cc29a957905a219ac868880511420bf4714841127fa4a9c59e439f8bee07b410485a505e20a0432e84d51b360aec8a58c290dee4cf416885db04e619ac4198b0d24ea0e7a419d57921a220143f290db1c52104454786e386620aaa31ec6f718524cf4138439f8d82436c1cf45f78b4a07b410482f105720a0491886f70bb607ac8928c350a760f0c1e580270f5617dc2a08c1d08f64cf47ff45f7a46208242ed85ad007a07e404f82651ffd169691882090bb607b42d685a518e22b0c0fc893707763b2c2dcc5970a8516960da8c2c886f246c20b8194841307b493541fb81ba24420f6c67f0d0205c438e81ed03f609642d282090c1e15f441981d7086e063431e8b0509b62e7c4ae882102c515f6136802511cd08260b8834903f605f4389867f0d0208243198c4a841305c4340867f03f609640f682090e3a20cc0eb85b9082215f22dcc6810cfe07ec12c8171106607b438e92ab08ee47322d2c6810cfe07ec3a78209166915f623c9064886f496c05543d3a1f6005c98e41fb82e21c4c0fd817b02de35ec3b48da9184a0d2434083d30d4223b42be8909037e186412786c287a705c41a587130e3a08240f68da903f605ec0b787690d424dfc92e8c2507a616940da843708f6103c9db45a5801e2e4a1e9c16f02f61a841d48487001e2b4a1d4cb3b1a9907ee0f6820902e21c4c54887691b52497461286a1069607ec9a282d30c96510a0fdc34b1f12192c5f38f5283db05c43b487130d0219fc0f682591b1608245488263184a36a43508241075224240b9817f030a1c741088ac3115e288c30c8ba5024243342088927084a30220f6c17102e605fc389876903da2a446128a93042107b60b8834b0cfe1a040fd802503d907ee1048099013a1a0440c8e29082207ec48f8623125508260b88713069219fc34087690daa1b2c4ff94eb04b220cc10481d70132024c06e817317c60c1610891fb1525096612083a90c7508260b883490e2627fc0be86d529d61c7441981d7031a0824476890304b216e441084db08ed09666bd80d10d6247345e48e991d222ee42978db5280a00bc182882884131b540b8871313fe53ac419871d2555063600a8ab882fb09449e441718cfe1a043b480b302e21bdc918817d0daa1b2c4b586e30c76527c9d38833036a075c637417d8ed205c448d858724624a7437b817d00e60604a4f8a910eb23094108869f27ea09646d5417d82e24a7491886f702fa00240da949f222d05f60b8867f02921bdc0598681031a33a40be8a910c7607b6473827082fb05c40a48ce90ed248c4059868117de2f34484821b0c9a20ca0b8c1ed041205c45f782110d4651dc5618c7482e307b43b486810cfe31c41048171032a1c44059896b0c76239c649827082e305c410480b30d0206d4420947682e3105c10486a124561a8c0b8817d1af615f40df85a528ed08260f680b30d0208240c383d30899177e06e87fc87a705e401b8d8b0422080c3fe80dd106508261e981ed041231c405986811b16232c1388a751a2623dc101844d0e6a161c60586a111fd08260f6867f03ae03745f182630bbe098c049809903ae1b2c10491fb095a05d413d45df8ed22fbc8c1922b0d4605d4549420981661a043b486cb12d621dc38882091a6d0f4e0f6821083f7) (ReplayFast.packedGroup 6 0x23fc05c45cb851e1b147a5445984763bf2147c28f0c963d5a147c4591c9a0e541478f5688b33d5c6e883f30b9603645c1428f9e96115c1f98efd045e3c946e88685051d097e7aa864b087e0f6c2e38f4f08e211dc40e8f4d080a3d4c4808891111a22543be883b04be11640d1425f8b8e192c05c8f150bfe3fec8db826504be20ba480c6050c96171c314883b8e061c240d187a51e4a08bc77e481d8c960f6c23f883b103a2f6c6e8483b907612aa47fcf57080237421b8c3f306e123b69c982c68d8b37447ab864b1dfa08ec726803911da3d34108942300aa08bc79282391a722b0ca5b8f490d8a4bca476ce01045e034469c8f2491cf0bfc66046859dfa0fd42e88c8f101e1df401a8f570422192c4058b7d0bfe16b42dd87030d621a12147cefd1e964c6c117828f1e49236e130956c914707646aa4841887e116c4208f551dfa08e411d822f1e92393479280391855210622b8f4a851f4dc4660811785fe227c03991f70b760bf41478f3f17c6005c08b8a17157920de5ed847f129a2072419c677034520b608088748fcf2f3c872463b8d9a36a433f86810c7500ce019802f006a36c23eecdcb0eaa37423e9c0370fd2533a2f6c01b18910b2689783d90bda0b223d9c18b0312435a3d0c7a103da0b4450f8c7105a51e861688c7129bd1cce0ba80990126237450b472b8e221c5c3ac46c595b2045c993468982760854399463da2ba354230dd24f0f65180636a80068bef10b430c455d9b52517454841078aba041c39786f88b8b006ca6c4473813e025c239451f984a2a3424fd56d0421103620685db1a69125e02686aa88e7166401344678e8e1a84594443b9b6208e46dd43df84da00948b243dd8eb21be45eb43bd84ea2872148d12505210eee0168dd4873f18d421183dd09fa3152199c0d91d6d0b361368025069e186c63242bb89c2068a15bc33b241a2be2145c90f13d508a616281c883d7013411441c7893e2a3a062c33301ad021685c8a3280c709a40188063018a0bc415b82b9038e021493585c501a219e46f18f93190a49120e3c0c504c6071c49b82f105720aec031826d0062493411182f50dee0c2c0eb84751d96510491a8d6b21b614d42b0941b05662a645b693f3037628cc3d783311985071e0189476818b00c432e86cd0ed20bb406240638062197494c87690d9a018c062c28d152a0084611408581be037403d8a1680c70bb494c40318062018c20880630062197479f871d03d6176c0628689010a347414691490ef62d7400b8021003a43ec50b8477059a36a4484869f272a103a042c65d038e1a22031c65d006202143408063038f1a8c1768b3480c700c432e8f3f1a3a304417f81c70516018c74a428b942e3a520e3c0850d021c4c32e828d002e0ec46088719003a00c48a48d1d16ba2ca417f8f3f038e518450b83de838f1c7438980850062452432e8d1d16ba3044340828d002e0ec400487d30e32007459482ff03da018c1ef89911456021c2b74085806219740428c11068e50bc34482f113d902160428da905760b0c1084085810a031403181c70062197479f871d24d616b4269810705160a3c01082cd08f2119c113923f1d290a2e17f8a731d29021638c8085038e00c4131826914e609b432e8f3f0d12125c2ed851f270a23f415c8993142e4d7c74a4085838e00c438e8a730cba07ac9fc88fb090a176c7148471010a2c8a0e3c0310e3a1c64389865d03d61ab48928c271b5203e445d8913120213548ed8485038e09b41318642838f1ab46d48031184e449445d871d0cba03e426a91db090a1c4c38c8a9700364f9c34485db00c611ea018c1c70a76197401887190e3a071c1cf81eb05161c4c29986ad1b5218ec47d811f04da1b54669883712622dec07c83bb09a9071e018828b0cba3cfc0e38a1705820ae410841c780621c74136828b0cba3cfc0f583bd082e0a3c61e915b002e008400e81c7001610ec38e87190a6a240435689c71b5110ee133834c838f1c7438c8713184a240c0e3911b08ee43ea1dec34902020bfc67f43bb8156476a1cfc6810a7500c61458031073e1c74067834d018a018c768847b077609aca32929b05c627ca1ddc2610e321c4c32e81eb0d02309413588fb06f21d321cfc0cf00621974147802100c61c6438981eb073e089c2d6861112d50e7e1a683751ccd00c60628063019e00c401ec101007900c6062871d00c6033c76882ff0e0620b474880311d32431c693428b98220d1c96d828b05fe399c608834725b61c6432e81eb138a1a04365872b04210a2e32e8d1d1e7e285c03140c580c61c7432e81eb0bb60314147828b187a005c010868921f6071c23b425f8cba176c0f5825e818b176c32e81eb018a097e47385db0779031632e80c505020d1c17f85db00c6097c6d486890d9a0b4c733425f8cba0d1c2ed81eb1145031632e85db0e3207ac6c1865d068e176c0f588a30e3a197414685db0e321c4c0f58c251202448a031c7190e26033c32e825f068e35e414682ab14ea09c4031839f0bb603149f1439f819e097c6bc83470cba0a341558a7505fe09c471d80a70e3a11c403a8c09082219741468f3f0e3a1c64108840b1872340c0838b9e85571974067825f1af20a344b280a7068e0bfc0418f3f0e3a1c64389831b03d619ac3228d8b24ba36a4315863711ce18d42ed90d308e2))) (q (ReplayFast.packedGroup 6 0x176c87d83d3002a00645eb89030b22041a249c26d209e1ebc12f82df10290b36054927f007647348e793551af6275c2d583270182083441d40b5875a130c01282cd1ffe519405a803b239a473c9aa882112423a4c2d68fbd092612348e58a2b29c102d605a82cd85620eb4297925d0ede52b499084c119be18cc31894eb138e176c87d83d313220054a4185590f2609ac62482cd18bd02d615883ad098602a41ed8fff08fa097405a43ad8562103c8c1821100aa0eb426b87710bea236a1d6c6df239a097a1d5c26104190ac64e684411242130c1d583ad0b5e005c59182b10ede2a4c2fe42b1a992465c1584a9396761b024e6c4410dbd236e46d82108bf301cc9f1443b887608ec2fc47d58bb61f520ccc29f03311cd639a93e485c34ec44e682e1141929f634f8d0d27c915de2bb937d26f129e614b8e6494771d1c8908c1b059528be1d184069457300c45c8d76942b01544b84a118186122c012894b10ee1a2a4fac4e7167127b69ff8025196d279e0198c131bd600ac73549e5820207b442d49db8b5616dc34f8b3493af04040eb87fc9393343c1ab49c78bb619742be49a38bc607d217cc015003606d417c4991a1f6216400a93e7260d1a263e887f30d11263e4c8826d12a20d84714925d098201d413589a304ca24dc4c786d31b160bb4965877b18c9263e132893704da0d84714925d00ea09ac4d1820f004a1a1c38c8031131e4b2c85b834d013e29e24d1c26b266e50bc9c28514932309b41b080750d6a25441a08e291665263e03a9482904701cc411810d26312606359825e92e30f5429783d8920f1a8c483405fa3d6017c396495f822224a240ac26927e51fe63608c550ff118de31b863526d91f361fd802f0ba21f3487c881510fe0e7431180b88f131e2440694d301160e72387cbc30719119e3b491e708ce1cd4a6444198ec21064387495d891a32dc0769382929b4e44a3b493b816646a4039816d02f2363c0138ef3049e1fa2493cfb5246a11bc69c491f884a480a48dd43d122308e48d0490d8cba00c4345490185461ae496347b58f6a1f5c124489186ea3192446d563153d1ef62548b328e67541c19b8b0c8d3714ec331d42f0a2916ce080825e8adf1a1c90b81a28a2b3864842851518ce40647e5823b1d6a15bc841822f205e08e4039824d20e2088417f8a2720fe51345ed456f9a921a6a28ac51508223f2c585822f007240bc11c913b223914fe01585c70802279228ac40f04223f2c131805525e608ec75a80df01ba08bc8178073072608845f882c882df05bc0bd81c88a0300d4a8d447f8202035a1bbc0ed25510c461ed8311111a2da2188c3db0bf908c60ca8a3b046102d686788291b6a3a6405a80d90add067e2ac8c03033d0c3e04988dd17490aee36b8376815300e487d80a883031d6418189a2815300e40c080a902f215043fe80e901ba08da0bad1c50ff902a60c080a919b616bc001803902ea0aec26a8021003a34dc05242bb8152336c2d69155240a000c0c081751d3a55743938c690b6616bc01c84c305760c440c8890f00ae202c18743118e4e037c69c830f8ae2317a15dce9d18d24dc443a8d7d01be34e47ff925d09821454ab9949682eb06040548cdb0b5a45542d985af0006481401c84c302e605fc44881bf0f4e5574187817505760c442bf42bb91222afc3aa853f0afd05d60b9817f112206fc3d3915508b611fc55f82bb0eaa140429f81751ef114fe44f80730f02045ca4f88a311ba2b3c660450185763e0a0bac605045e05d4ac28677209911fe22d915506222d5c5a785010a7e11fc0ba45019e0a08bc796430f99b616b401c830f157e2b5c64d802d0072513c3de877d045e1404405883b1a71140682887f120910c3e18895590afd060600180a9007252dc08082b30afd000e05480030b1504be1879370800702a489485ad22aa16cc2d5912b007243ec26181870302062c2c49263277e000c24681bf1ffe024c46a853524da1bdc5f1812e862334e46a281f882eb3fc41179046815300e426180a921f644a489585ad0b66198c0c3818102ea062c48080dd01261ccc50b850111aa14d448680930872124c1888920921b09b49ff860d194a04ba480c0a9007224040df800292030d84054866322561404902955d12024bf2331c0a7007202a477380a9007244a467680df01ba16cc89587a70cc6288c013807519dd198e01c90fb107502a605484c319b616bc3318361186e47a4480c4c11ffd198e0a580dd01be024c3d38c03260255c2054c039167e029c05493d318b6037406f807120a63edc33187a691ff4cecab8489195b205fc5fd488d8c6a130444e4841854a068a37ec07f0dfa14f241dc0070421130e202920507560eb426194870b56004c1eb84fd107621047388df12002117c06c864b164a09b44c748418476395a41dc40509860eb400983ab0b560f5c27e94871f0610046eb475385461d4a40ec21104c61b123bfd3710efe2ab2362d1c30a0e1072342cb7505e1172e9a98a148aff3ccc1178f0a88b30e6c29492b486c300e41b0428f88ea3b2c519425f90823bf47ab85c70c961164726828f1e96097c2d685db0346172c235846f1e9e3d5430287090c5222343be857f101608bc792457f9eae171c32586851e29097e22c8e4d051e3d2c66d828f1e963d5c22c8e4d08d611bc12f857e8d0b) (q (ReplayFast.packedGroup 6 0x9f64fc8acd17220854588876715420b7c13e88050fda49ec1398b9116221d9c4d58a7f094e12445ac8423171a0b5451b929d21610b5616f8cd0842b26ac4fc8ac90bce1ef408089f90ee22e4455082ef04be0b54566826114be18b43ec889722f207cc66981af07060854578834721611f665508101146e27e4177825f05aa2b341308a5f015e0d7c3518b8902221dc43ec81ab027604f45788b8d0b32452c65f931d257e18346b2860f0e5e164421186428f7b26ac5c88a9d0f792b265c882ef157b31c48584ab98a66145254fc2b525a52a761778c72953705d429d46ff9f3e37cc80386ff20112a560448b4c95270f6c29b8a7314011f861be81da8e4715a404389b08d33512437b833a8adf1c0c2b745e7a05a4802233c76918f9111e55f823b15bd080622381c882eb1f840f6876902ea302436085870e4609c4a5586412566080c100820f08cd05d627d858702e913ee92985fc892b1a642f384fa85170f0c03fc28b081d01de03b807f09292a062b48aa8941f1dcc543454b8ee2152a506c46b0919135e26b90e68f63043c3d849d7811246a2334c69d0cd1046608c94910a750ef65e083bc92bb25a42548a0691db3eec11d8e9a90f3088488f92f2908b117c75d40f3839203cc540481d874a0e2c42547578a5e1b7a374d0bd01091b664b985148cf305bc45c463784da46d2191c6e9064515362a6933a8bbf0de413845599982068c15185588aef15dc3ab45a9941e28322a5c9090dc1017609e805c8a1f32248b4854a898f07b43b4858723621b6221bc40507464e3c2e1442b807217e47758318859301cc309428b8152102a141cb5f031635fa0fac8a110f1079e012828a82eb07b46b340bd83ce104420783a3074a01542f880bd012a11aca67826301ba037c079820d083a0a14a4e40bd881e17c402a8411074a0e8c0f3927f04c608340ba82c9103a470c20e805f14d6258c47680bd043e10aa0bad1e524fe01540f380c30a9a16ec14282c7004247841418cb922c9022604482ef011205e401b87fd03ea07b439780dd02324b4c0818bd102ea10dc0669163081a302221bc179006e1ff406e817504e107d60038119011200dc969818502f21ff40ba9355030e05b4228938b180607d40668ef32ac50226044803725a502260ba803726aa04640c280b3030e05b40bc80890ffa06d41788437098e16a4343850f188a156c94390cb03fe2e8c21194648b5302cc915820f2195131e0bc80370bbd02260c280371af606d40ba9355023202cc0c384c712e609a40448fb7108a461c7da4089823200dc9aa8175036a131c4b9818502f21ff40c3816d0a1e022417e89731f69143e3438c450ae207d40668ef32009131e0c28179006e1ff405981871a32143c915868701ba098433783c3285e3114a9a417584d605e401b87fd020618dc92e9321041e1a1208cc179006e04640ba826d0a6a1b5ca5691ef2aae025c3374175823205d429a4493a37a432a0bac17501ba05d401b89d682eb04640ba9557192a1b542288037030a061c2dd8bcb0b5a1b549aa80b30a661e6448f81f482eb0464aab86d508a200dc9aa81850166061c263817506c210141d185a9092625740fac1fd1a7a4ed20bac4c70daa177426283db2aae10fc3588037030a02cc0c381791f4e083c13892d30ffa05d412080cd073642b47c986790bca44240fa44c7823214ca104c82705e1046610481190a81082601b92d302da285c01b817913ba06140598209098e14ec9aa8aa304c219bc2058361096508260b68a17046e05e44ee81850166061c281820906fe2a4c29d84050f320f0c1e48b37087a2f148ab8ab30bb92a4e1778209806e05b450b9355030a05e4007893b13ba072455182090a5e2a4c54a932104e12a5671d826518112a4e1298cc494f3178c2f29020920b2e6461f47538e122d6a249c5a92a150a5e3a984931f760a5c4824a2b9ad208bc11d8e9692ff3234761496f87e6115c576496d8202035c4b78331066e25b24b7c97f067a25ba4f2c9e524991c3e0f4870e800711bc00146f385da287a1efc63507bd17260178c9e8a4b172467b402380461492362c24d18ed01f659b807c8d4b16ac379442b802a10aa1c5c6a507150eb61a483ac8b8b412c36242fd80ee0bf21ddc0130b89073e01a83ba8397072c0e7459980421662364c5db0d91278e0d68a9a80f706e403d401f803a007a31bc26d0c6d27360f38a9c933346c47b64429a70210a24c8c17f18f5155e059919289a310fc2ab40ff917203fa07bc0f709a124d60098e3092472e6c9f6450d8e9e1432473c36921a11ea68d986a887df00ac1f7452580361492379c5b729a113fe27f87a889cb06fc272407b835a01ea2dcc8e726e106066b682c30301156614b8efa8aa33e347b984df1f05135e1ba8493926a1d4c53c8e788417047c105422784a2089c3798758883319dc20c43b98eda2eec9248720875b4a7413680cf26250c4e1dc8922820f02d4a2083130a2a09ac08380b5081e28044f1431384d61544132810704da02d4054821103e60c4c18d83ad19fe084c12e859715ea536c1b588010fa245dc4cc8244875b02d4083853524ba00ec8614313816a02a413585b8859b184c18942b18076238a083c4c304d602d4a6f94410a2902d615883ad0152130c29780b523ca0b342498b3b27fe496c3a787411242) (ReplayFast.packedGroup 6 0x34400081131bd211bc2348e69216a3f5c29f84af1f2a45ac7ea40d18002044c7ed8de901a2035c01d94870a5a03bc9db85af232e01ec283840302b62e3c2bc415b9fc2056c7ee40d181ae3f5403d80d11fba044c7ed8de907da00049db8fe102b71c9c4fa40d182263f6c6f483ed042e3f5c068846f1cd242d432584ae81a30004a4380d68003034403d85c707b6044c7ed8de9216a192c0ad8fc902520004a6a415b80f603447348de90a7e09ba068c07b02263f6c32580d125ce11bc06b818716d253d415e90dc81a337a40898fdb00f6192c2e383db1fba116c06884b5107e221ca6a8fc902372a5406b40d180f6192c089840f00723f6c05980d109c23f7422d811b103e43340ad8b9109b2035c5608fd882b743347eb81131fb63f7420780390166130406b8ac11fb2067c0ad4ac18cb62d5a40fc1131fb63f747f0872709ce4dda08dc1131fb60e8c2ed811b1fc11386068811325ce11bca0680d7030e2da4a7a82bd253509be1078f948227035c0898e69015211bc7ee846b087e00e46f4807b0802207c13784051b0e3f647f0852b09c22ce240fc64b08023f5c7ea8da5103e2f6a089c0d700f637a429f8f950c96100404190b502262b042348fd7095e3f542028377144d2b06041811308ee01ec6f4853f1f2a3524a3b41138986020c6f490b500f63f5401581128f7f476c5ff921924ed046e2738b5880f750f45af803902361efc0e8924500f60d8469c85f9294622ac2378e9d221e4ed208dcb5f0f7e074448d8039248a01ec69c85f900e6093423782430442046c45182708f7f2d7c3df8265248a074448d82430bf11efe71182650f7e18143039093126e40fa3dfc1d111de3f7c2e98645005a491448d807b294601cc624926303e24c8456485ad0f7e11bc447909d0c521c2441290a091df31841b085c083a350ec76380df01ba035c92281d111de2b0445c4b5f9c46423c1fa84571fbe4c6c03d924483a33f7c711802d006e174c108824d25c20bcc03d81f102361eec82f82430fb6039c87a909482373f7c2e9891b00e600dc6c78e23007e046c068914328ae04340e8411b80e600dc6c791a902f205b451188aa80f7246c0398fdf01ae00dc54a9075052a0a8c82f90a11b1e01ec004811b142e46a45f980cf238a0134483923c927700dc49d4ac18112246a54fcfc514a308ec7544a25941a26924c7ca870bf925760808b0306ae035a185c30b0d85255613686b529662f82498c02520a647a44b248aba352022410841eb82f207aa3e6c7cd25f120ee2ed803b0daa08ac86185348f6b093463a47b386be1ed2337c1b50cdd159e2b38b328e4716dc103868c816302bc0588a508db33624191465184ca4bca2ecc95d13d1171620285d88a6720bc8e144dd8a6a1b621dec1b516bd0ca620785c504210c8e3288b4885d71c8ca83429381ae0a4c12f40e396660bcc2fe938124ba4c842608cdd0c6618c41759329266e0e341688b49151e0ca41918d6f10b2196c45d868b232a5284560827501c628b49bd8583126e11ec4c7895486470bac1799381264218c43199329071a3374135834f28c2179a175c53309ba09b4599876f0bfa0b4436a82eb02ea24b4a7a8a2d17fa0dd43178797151d0bae13686d509822d241688b3305e617f45478677064618bc17583bd15810c8e33b83230ac6364c2b38b4118062a7c0d144dd8a664c84318863319ba0bcc9c090f3151e24c45a4832904224f5c1358d7b069e035a262c6cd0da6176c395894b10b61cbc2e141d181525502096c4dd1e11043ea3d884101ae51ec3aa8f1b1ea20dd418d84c519e2158c455883b28c6073ca7d8a210c8a10045de901120fa074408782af01b20bc409690d70f6635cc3b793210f3e2594543880522360dac5124b9385da552a29cca730a7214525c6c33b02922be258dc2190c250b861368b1b04da0b825c4c43f19e634fa50cc00705e2018c50c487d90fa184a5c1d125232a047c6994b7589aa32aa595c26d13d22bfc5298b4516564a8c66348cda8fe2e52133c26d0d0e13a413380c11ac513a63698592829b053411d84e8919323344644b5781de469c8cb45d984222d5c2f891c30922083210ac2690429039e07385d896d311bc60a4b5f89c614d25adc25304192d5e02a840e969f0dd4076935f05fe05ec17e8c590511057601d815c967f176c4864b37a642271c9944b35a47a2f0c3d24a27a98e12445134b2988be116c75b48658a861af448d4005800a2192592d4c7042122fe9918c9110fe126c45f4b0b90f6352a0f5c93b03d60842582c25118412bc60d182a51b952b7e01d88211a312b663418ad18b76196432e8cca959b34c44a14ac98072029254ecdcd1e6129fe7da86b31d2923466da8e950252399a436c1b50c251f6648188768f7b02cc91686590cba195c34390cb22f60bc22f3cfb525c248d2258c2391bd50c862dd84252ae90c7667a80d6861b384429a42d5a56a4ed48c282e304bd07fe55081ff15e20c845c682d5061a07b45c88215162226ac0ea831d23a620043f992830de62b32190c30d0ed20b540f6858522690c365ca862117210b5651b8b91042a07fc578832129f22c4443688070f5a04ec4d581d502c109f64818da883ff0854138839b04fa1a8c066864111a207fc17682d5190e0c343ac42d597221da4858427d896209f45c494a50735)))) (q (q (ReplayFast.packedGroup 6 0x4b9487d8019002a004c05484c3239a4c1c21c92b3061a2b7495e954c861b3574186441988321196232868689f7396c11d8f0a88cb1b5405a4419a1f6006400a80a90bb6130c22091cd060a15dc2898bd3061a14bc1e9831f029622cc47f431f8aca15aa186c5db25ca48f4186430588be396a17dc76f29050aae4f48b472a6a0b8c29c41eb8c42046e0588b44821b37a421d8de3023604344eb80d6828309c445192e0823704346f18141158608ec6dd80390bf2090c0f580d6821b378c0a0843b01ba046c06f80730072098c10881f925c216d47608149296e043406b41419c3e00d4a2b8de300f6192c1b8845719ca37f440b880f102209343e2877d111e10ec0fc860302821c0c1078e131a761fec358923d1c490776045808f12f104c60ee81310ed609b4053896508de0aac54384c1152e269405842ab826209b40ee80a708de25943b58a871a9e446c0ee813104da029c2c082ab08de353c3b591ef150e104413689650d56259c053846f0bba35e4012853505f60dd43f090db1e8223cc0718d7103910bee13680a708de259413585dd0afa09b401290db042223cc82c834c855713045748d8b055607741368131014e11bc20842ab9a9e528c155826b29be3ea2155c1dd04da04c4053853509822ba42378f411a9e528c3b591ef12ca2a1c3558d790b020f6c3f0820f039227740ab8ad111d20abc0ee826d0262353ca5180a708de2f243228de31f26404492241dd82621dac1368587031609940ee82ab150e296417d80a924f10bee098818b0556498c20842ab8262161c27d41dd9b1653d2098c131095a353a098cd670e261dac098826d014e0774155826d180a0994489898f150e10444c8850507b10aae3b5807f131d077609888311acd04c609881dd1a9e1dac543826d10f612b415586330e9202c4136826b05f625941a68b810856269217dc09f02fe05cc90a874b134907763b5826504da49742608d4f1ace09ac39294a30556077404b809f02fe05cc18241dd9aa60d340db842b0596551a098c1dd0ed609b409884c11a9e359c135820f0e4a0aac178824792ea087653088c0826302c40ee876b150e50bc29d81311a9e4fe4500413184d6077429d942f04ca04c413681db02fe0eb42f3413183ba14ec3b58a8704ca09b409881b90d562dfc6a741dd9b161304a5341318ed62a1c29d8b8305e1038e04b81db13b9036e23894c108f502c613280e3043a0da49c2826d0c8a02c418d8465100a20043f287d1098207744f48a8f01b62d244ca93d10262091c17d4131834e035409842fb8dd62f1c39b86930d22189430e82490bf623ac45b42478ce60c6c1098c6504e608bc15440db8162036c4f48247151e077413680e3043a0da49c2831b08ca20143f283ad0b0e47c459993d10a760bec53f949a848f207c27d8b4883bb038c5a340db816209b4071821d06d24e1418d8465100e1eb440287e506ae0d343b58a87131e038c10e8369270a09b4516929f038e2ccc0ee867516821b8c2c082730cf902c610e836901622c0c84c83ad06620c7a058c0e3043a0da49c2864500f602c47d4820f1bc63e4c2e38566816301ec20c82470b8e02c406d452d815a217206dc26d132902c6109826d01c608741b4938508ca20043e888070f3601ec041864503aa02c405780db0ace0912058c1f9274e020c29680ad072602c2296c21d01c629543b28a4500f60da49c28645235a42946a7820f247a295c339901e848f10640fc93a7042609b4071821d06d24e1423288010fa201ec3228fc90422384c2e6802d03e602dc52a8a451a9e48f46a38a56816f091412380af016e17845ee4465a5fe0dac0ea8996883351dc10e8369126e106484c852d08ca08ec03d85cd043a0da40718645041e36ec2b38e7e8a5b08741b4909901c64e14a4644198a5a1062232c07b0c8a0004232820f13ce3f4c5768f948acf547c808452d8292130418a821d06d20eb4581893701c609b429689951516357c65484748a5b0eb449b80e30bfa21749c395150b5a48f42968b2319922a3a20cc26d126e088c110885f0b6a16b400a801b07aa1fe41d88474843b09ac57f40e38ede263c1368645125609ac4ae9579125a2c0c4fa876f150e09940718323098249749908ae3043a18ac40087d10ace10642c18c03195e19f46ac914914560bb45b284728acf25bc1368567042249a44ca4419838e0c8c599841917f92576496826b12b9159e136892d0ede2a1c5608bfd0ace0c8a560c2ed0ac61dbc543877b04ca038c33e8ae293eb1dbc543826b04da18ba496c76f150e09ac136862f04da05d4516826b04da05d4496876f150e2ff4599932129d6071c1688796925b09943b7892d0dea1604340933d121a19f41a6496f84ca294a40fc62716451ec628e912c8c1324dc6a94349a53a0d2406787268b7b108c7e68b4286bb0d743d845078c9617fc2e3860889c30dec88844af9a2e2c42230ce371621115609a8a1687a304ec0b043bb83ae027490491e50e950af61ed89a507a20af435183bb275208448f384610202215a1f6d0b3080238aa187c3f507e6115471f42bd87b614ec714426f8c9625ba0cfc5bd08ed056e02a85f112e1044e0fc94a3160248f415f8da881df08ec46740d181320c3a000c1131fb637a41ff800101a24edc06b40d180f600040898fdb01ae056c00094870c96) (q (ReplayFast.packedGroup 6 0x7ec07b91e7120e50c405e40f78032046c05a843f0bfa007492d8093013209b4a2f82690e0a052c4c988dd01ed07ee05a843f003217f400e925b04da517c13481fb0d422d941e780f7a8622b82047c26d016a006408d8a07087e17f400e925b01260264a2f85170c6e14845ce81fb0d420f3c396401d84da0064047811b003a281c2938b90811f188c05a401d816a10fc13682690032046c51e808f003a03dca189205057903de05a843f017b14540548e14803b006408d80b5087e00746dc851507ea0fa475784c31d61007613680b50032046c503843f04d2488c16f854e803302d421f801900fe007413480bd078614d44b994df0a2902f605a843f017a0074134826d27e61ebc04288c5278e2bf205ec019016a10fc05e807e81a312645bc40bd83ae098c00c80930132508c10880dd0be201544878ec0803b006405a843f00fe00740eb80990126098c10880dd25e60e5ca67401d816a10fc00c801d007202a4820401d803202d421f8ced21a601fc131821125e61a8c2f893d3284610444b8801d017a0e3450f40bd803202d421f8ced21a609a41ab833b01ad007610880b5087e09a413685ad0b7610c431c949d07ba1cd42c8842d0da20d5c2bb8367054220aa00cd423017a005401088f103ae034400e815f0031007613480bd2846005401088f103ae0074a6f80b5087e5224a3e8b2881a3098c05a80d10abe522449b8e8c81a3508c05e8015004223c40eb80b5087e03dc06890fb08c90346a1180bd002a008447881d701ee02d421f8ecb28fa3b4205ec0bd01a202d421f82690a72150a07bc0b5087e09a413680850dd2023c29c8eac81a302f413191e524fe508c05a843f0186496c92b86a501a213bc07b8ed108ca47342ed83d3283e113411840f7a846030c35280b5087e162c49e80f70c7217da07bd26d0b21034613180c324ae157c74640bd817a006400e82630186495c13494df1ccd007613180b5087e09a4544857a8033098c8f2927f284602d421f82690422006419392f3081e0344594915b003a03dc194827d0a710346108826324fe006419392f3081e034405a843f04da089438e855908ca413a112d27f016a10fc1368c1f05f6030c2b3401981a2006459f86de8033034429784d3003203dc018883c81ef47948ad80b5087e15dc182401da3ca456c13486cb23620d5a00cc21104c600643b48a7d14b61c74424820d0e9e00740c04019816a10fc2c880190b12496c74992fd223233fa068d27f016a10fca338ecb1da2104420586a314b614bc57b8c1e817b02d405e8a3f0076472c76840bd81ee49fca1180b5087e09a416583270d4e089405e82c715120344a4e842d239e1342112d27f01ee0c9c89782630b5a08944b985351d2903de13191e524fe02d421f82112a8e00ec40c85ab041a238445c40bd816a10fc8e79484816b09a405a94df01ed02d607b826905a602d44ac864901ee1e840eb84f30d462d9413483c90c4a0d3c05e85990c39192605a895924fa0c9c13483c906ae00c437944f3816a09a41e4920912b21a8c1ab827d143d02d61e484f304d2192435180b512b2198caa484110422102c50a80d106ae09f437940d18186034492d466389e6192405a82bd1645192607b82690b2d13ce13484f301ed0f261e4864904d202cc07b8663203a482431294df017b49f43518b93064e334c1bb840b142a02f2331c64903ae09a405980f70b2e14e435180c324b62d941cb93268c9319241e483b101ee09a4a6f826901661a8c3798b650d02552469288770fb2113488d86110a7211bca3b464987920ec413480b301ee1894a6f80c30d461da436d8c0d0d0221a43ec41d1821a10040e843b1876211fa312c26d27a9157e13494de879309a416980f6876309a419d419f879607ea07bc0f7033e098c1348691164a399c1098ae11655067e07b86250072067c47e83b0833f189407b866304d202d406e930922c200e490a832881ef189407b80dd033e02d498485b2865320f41ab419f81ee037c312803904c6192428a8973081e0f241e583c3284608441068329105e0b044ee805e81ef198c131862504d209b48f280f71cce24dc8b98211033e101412e85351a86157c89c80e103ae16ca2afc6ad0b621d642af871b0ee9067e1318e67126e084c07b8663063609a428a89730e7209b49e590dd0ece0db44008a6d0fa2495491395131a5d03de10894230c4a02d41d291e524fe198c1318269017a14bc0cf8e6708d2472c8b985b326f6075c47093090b0e245436180f726c603ea331c6250cc602d42a1809d0b651a4692d85b28cc71a4429d86630d23098c31282110a86037c06e86910a2a103c4b992f31f52047c349cd290d851a462a1864981ba037c054809d188e097a312c62513021a4406e80df04c638547d490e107264b84324811a8d23037413480df04c6385418d8fa904260e4c9708b2b0c93098c10895471a524b22312c26304da16fc4ab94428c3b245487480268bc3227c3088c988ad719247e845678ab2413a2b2c34521ca333229cc26d209e1ebc16f93f28a3300ec6c744658dbe24842028b3a8883146455c44198c462d62186c7071452035a17dc4190b220066220830d0a5e0f4c3688419261e162423290fb0032005405485db0d161cbc4a594f728e60bec92d862717f10c3620c85db0d0619648e48825247a) (ReplayFast.packedGroup 6 0x1c4a84367800e33ea194c00b1a350c3e00389ea860b002c42542e180161be20a9c00b02a50b1e005890e857f001c68842bd8016242a150c00b121109f6005890284e3001ca55426d800e3632134c00712c1099e00393e084c7002c3964231801623ea112c0071b4507ee00588f283d3001c5d941db800e30220ebc0072535074e00392b483a3001c8d441bb800e27020cfc00b10ed0676005886e832f002c0cb416b800e44720b0c00b11b9054600588d4814b001c05240a1800e0282053c007014d044e003827081ef001c0ed40e1800e260a013c00b004d037e003898681bb002c2e140d1800e25ea060c00712f902fe00389a8817b001c4dc40bb800e265205ac007135d02ce00389b6813b001c4d0409b800e261204ac0071355023e0038968810b001c4bc4063800e26f2012c0071315007600389ba8033001c4d8400b804a001e0038085087e0064902801d001602d4747818b0472074200cc085000e10fc285800a800f001c042800b03ae006493f91e524b6038467482f911c20304a3b8bb50a323cea00cc063010a10fc04a400780c6021421f80950016006493f925b000e1b540f680d104cd018e04780f70136023c07b8085087e002c0eb801904da496c07087af0376231406080070a52018c29a859e811f09a40598019011e001c042843f001620c403f80bd033e14d204dc085087e0064003883100c614d405e408f810a10fc005801923ca33a400380630a6a0fda042c019010a026c300808501360064005809d24124c2406080bd011e001c00c826d0da6176c2c9409d810a026c00581d7012a419204dc00b03ae14ec04d9065240a02f204dd42f0a76007400c800b14020eec04791c9000d02160428019000e027436a809b0bb6104204ec00b04d200640039309017e4824031859b1185026e00c800700164c24060920904da07b427440858016006413680850136001c13181ed0daa1b4c06885928137021400581d722da025600c800710621b5405e408584d2021400581d7003245b400388310127423403f4085803209b49f989f316b2231428d8b63000e018e00c8a190d0d002e00c826d0016001c3358063012602545198b6b10622d6405d80bd0daa35ac29a8b6d07861d8c30b8ac5001600640038a9504c6037406f826d00c609a49f9808501060b4417688c5209e4ff406293e906ae0d346298113026a52fa04ac0630032001c005826d106202ec05e86d51ad614d41e1881500c609b400c8007001620c405e8d6b01761b5429a83c3010a06ec04993c71189024e0318019000e002c13689f30f5e281c04e807f078620c49a080bc80c70064003819d001609a4049820f069a0254a8892db036e0bc406f83570cfe03746d480630e3a098c33e8feb16ba278c09a8b4b063605ac04182d10afe11841b588070f5a05844df8a1b146e247451c40958032001c1348b4b0cd60b4434786cd05e21ab404a88d7122e4a044a940958032002c0ce8269000e1b3417886ad012603741a6809b02a2234c04a90790a6a03462ed80bc812b0ed400c800b0e9e0674131809313c6001c13483570e26186462d80d1084a104c36682f10d5a1a3c5a5866b05a209b404a88e72502201c5328c191709025600c80070cd60b4413689df163a2c5c9fe878c8127098c00c8007033a002c13483570e32018c04a809b1aa6285c37681e90592024c46a85b50b762f0c357419d82d609a40e9800b01ba037c00c8007041e067405d86d50166025404d85351ad6140c49a92bb25b5067600c80070daa06720e9c00b0032001c05e846f03a61b4c06b833b0d321c920e9c019041e006400380bd033b002c237809501361ef2049c093003105ae5a6800a81ef0dd400c400b803203dc1ba800b06ad03de00583b0817b104405e40d18a2e0fc4208801c818734042c68a2a817b38a400e400ba3ca49fc00c800704c609a41078063017a030c8ce944905e207441678975003a195c0058aeb28ed030e05e82691696006400380630cd6083c13191e524fe0b44136831b0e3a18241788477059e25d4347874f033a4fcc3d78085209e231462e8463281203444ce40bd8032001c031826904c647943b486810d9a19fc05e871d1b5218246a986130c2211dc0f48015281643ec05d40bd8032001c031826923ca4674a24847e81772694205801d84da00745a240b5861e116c1f6409d8946007204cc64b18c1024e0398613057e285a00ec01904d200742fe94b5011e4264136849d05a24a549dd81d3285a201c3d688050f3e20044928b330f622cf40498083013602540b088d508a9024e8f2801904d217f4047909904da1274168800704c6018c05d8a5316561a2410994bf15c5023e00c809d0b0e26b495893b7000d007600c82d104d2007492d8aff0ece28b44f491e51666024c9e8808f21322c9a047c569011e2d02049c0c3003a496c4f48b33003209a45a582d115fe50b4402879f0f622cf44349099020211fc1ab8cff0e1e001a047c5630ae616f4591401d8c46020c00c826905a22c8c4f48aff2412074c6638767145a426440387ad003a2d0409e8160803b09a45919209213228b457f89e903a600742b191dd07a22b8a00ec16b151d006605a8623016a10fc00c85fd003a496c134811b011e024c17080bc8127023c00c811b016a10fc2fe801d24b6024c04c826d04d2))) (q (ReplayFast.packedGroup 6 0x1666357802501c20cc404782df06d620043e888050fca0074156c5990559167e49b87be8b33188411780b304ca2a1c0609227017d144e012866b05da130e04780bd041e1bec4ba80b487bf03840128331012a19ac41281ed019e02f404786af123a14a441a80b5013625d4107912e86a7033c94e43338cb2315a185c40b0666194408f912f04d60e4407b830b023e0994733878d0d250c2e13580f700aa0994187830b06a63ea2199c391042210442058f41271a0844260826507be06e4415849700f2158419943df842213041ef8d4925fa0ccc1e4825e866741ec23a87930b1202741998e1a87bf399c5d28fa8873f2e9426843918722104431a801f295a0e44675840f078a0e7c132821112e60a9c260925d0986144c08383a307be00842cc828510be14e46254513887e167c600882e89870e9401c859f020d0e7e1c88ceb295a25cc1078391141e1044a56925d0c6a353c261801f05e20e7c91a8635003e130c6a7925d0722283c208820f295a0bc41cf82650c9a144c9b18e948a2718d46ca82cf126e47fa1cfcc01007220bc1b08735004e1bb4237910f05024c9474e43918a260e7c92e94ad0c6a101462a82170721144ea5687ca873f52b41cf87cb098610148808c5506c2144a1cfc4c10c6a353ca5686ab1a0214d41cf85768d574974a5686350a6a0e441e190db18aa09741b08a2a898706d454387730e7e52b431a94df098600ec66784c300761042261c635003e2a1c3b9873f295a363c01392d301d2506c1c889730a2a0bc410786ec88b72f3c0e4939d0b1902668e680a908b639748e680a90986026422d90fb002a433c17d83110876361438186ab1cda192c45f95850c0a253473746ab8c963614a3b8239129a0974a4f8ebf1b3a353c45f8b5288b7026411d823d00010266355823b0152361417d871d239a433c18884c30dfa116c45e80991db222fc6e246fd81520bec38184c3239a394c72e95850c0a33fc9c88e548d5702a48e68e45239a1aac06c8dca8d57117c04e41999ee23c2c0cc825e8be712b42f941cf8a02073c780428b8c020a2c23142c9a5b638a4a23847e8557024c10780a703160aac1a4837504e2118a15dc1ed24990aae15580930576024c0828375014e062c0bf82c908c513fe5d28cb51e820f62164c6410dd2033424884ff0df90aae155841101260dd401c83970dd2118a155c601012704c428d837509824974049876f2642263c54382c90c66319403f911b12e22cda049c4c1014e062c0bf813106ea022404982ab015200e44178361072e01bc42e86ab156e0d3a355c03906c20e4e42582bf19b61a942d78b7485570aac053818b0262022420886870726115c5ac90db21d90e4e053818b01123dc409882ab08221a1c053818b0112116c5ac90db19e10aae0538089016217f431a8c01105e215a049d25d041e0aac0df806f059e20bc08b8093214602c2049c51b04ca0aac355806f105e024a155c37502620d3c26080a702fe09945d28c53023e31940398393105e49cc2fe4007800e0aaa0a0c0070281077600381dc81c7001c071442b800e10aa43bc00715350d26003834890df001c4774869800e24ea175c00705d520ee0038cd68017002c41d45d9800e176236cc0070db1212e00389308647001c19143bd80160ef2262c00b0989212600388aa8cdf001c33740fb801603ea16ac00705a91f6600587d88643002c19040a3800e028a417c007159120ae00395268a97002c2a541ff800e07fa3f0c0070fc105d600381748507002c14144938016124a412c00712d92076005881c81e7002c07945df800e177a082c0070209079e00381e6886f002c21b47f9800e1fe202fc00b00bd207e003929e902b002c48f45f9800e17e23fdc007124d0d8600383608e67001c3994311800e0c4222cc00708b11ef6003888c88e7002c239463b801618ea355c0070d55125e0038496819f001c06741c7800e071a3d7c0071a2517ce00585f28997002c26547ab800e1eaa3c6c0072a511d36003874c8a9b002c2a6462f800e18ba3bac00b16411d2e0038bf28e73001c635422b801608aa39bc00714e907f600381fc8e6b001c9f144e38016138a226c00b08991cb60038a208e1f001c4c84705801625aa37cc00711951bb600590ca8dd7001c47b4313800e0c4a227c00b089d1ba600395628db7002c4cc46c18016360235ac0071ddd1abe0039578846f001c11b46a7800e40b2352c0072a1103fe00380fe8d33001c586469180162f62347c00b20a51a2600595368cdb002cab346638016400a32bc00b285519260058d768c73001caa84637800e2fda312c00720b9188e00395348c3b001ca904611800e43fa20dc0070835180600386c08bef002c8b245f1801654c22e1c00722b116f6005894e8b27001ca32458b800e46122bdc00b17c915ce0058b308acf002ca82455f800e35e22a7c00b178914e600594368a43001c607451b800e301228cc00b29ed142e005920289e7001c57a44e9800e19b2268c00712c9128e0038b2e893b001ca40449980164cea232c00b27b1118e0038ffe88c3001c9da44558016448a218c0072a0d0e6e003839a87ef002c9a343f5800e536a1f8c00b23790fb600592c087d3001c86a43dd8016415a1e9c0070d690f3e0058a768793001c45a43bb800e3baa1d8c00b14090e5e0038d38871b) (q (ReplayFast.packedGroup 6 0x2c0ed8463020206d44f280f50816058c01b8179042219bc12987d281eb27940da84610a2e002c2c585db00764aa41bb8d87104208ac07483bd09c60b2c03b86d1093a1a2c58482610d320cd43b080f48017118c13e8101156602244d6803b1b0e002a13ec1db08c6104420792a9020206d46bd89e501d220741ec872f098e166a131c101045b05ec337407980f220aa113c56704c50856229841e83db484c6f381ed047204320f6c25f104637fa0e1c0a30a7506a621d8401123504ee03b87691a1d04ae03b86de818b1b6c10186c080db1da40368623150e071a036c52f0a2e028c0368369069609ac10a80e1018a286c353831b010e2a9c4e58c6d025604441ad813b01aa186a0cfc0771079031603b87690ac61c7c37a8a81143501b603680a3069a01dc379806d020214bc37b80c5151a0b4a062c0770de603dc05187690e9e248443e80ab0dd21182055c13119fd01b6297851700ee1da46ba86f300da21ec41e820f264209c4230406d8ac6161403640a380ee1da405182ed128a3a9c39389470dee158c438851701560af403680a300ee0bb4116887500ee031422881b50ed2251c75386f7044e51da062c07701463a9c05582bd05da251c43885170e4e158c37b822d0ed22514416806d80da2a82055c077277e353c051807702ea0bb4116882d0c45028e233807780ee028c2fa80ab018a0ab2055c07705de01dc05186a101561bd46c5867f0d021da499f86e10a964cc43ae842d08c502ae03b80a30bea1da40559215002603148c188da818b0bbc03b40ab80ee0bbc3b980a30d4212bc99f90ef0385028e03b86a10cfe1a0436580a3182e067c34981b10156539c24c40ab8ee61da46c586d50146305c34086cb033e01dc350873b0d2606bc23082930df627ea051cd8b0d0219fc11882590ed21d2403b86a1095a1dcc018872d16f602ac39d93c90e06076c36a86b104be11840518295045e3c8a051c3db1e1a141c782407780ee1dcc0518d8b03da0312051c0a300ee09f40d4933f238608420d4cd8b035109f605180771b16103c0ed41a98c76044a051cd8b0cfe1a0436580a31b52096408940a38daa1a8434087690e4a0a9c35087690e4a1bdc340844d095a362c03b86d50ee617cc10389fb0526118203bc6a10d021da413e80a30daa305c4ff86f703520a9c2f98077049a487a153c977042106a60518d8b0daa1b2c38786f91075028e13e86a10cfe1a040f6876905921c945488c25267e028c20884bb0881028e3ac82a11522276c612840901460a9c10840a38f0603dc3ac82a1152203342a680a321f61c340e49017035210b41598a2a8813485420480130c322b0c24f42c984fa362c3b487470dee460c1648783044e1ba23c1c015004243ec34492148593460c37b87130ee607b41768783059103162188461018a1a623c1c6a1095e0af461d81c28d431a8438e81ed08fd141e30284450a0d1a863c1867f0d021a842be823103da10c23c1c33d0cfe1a04350857d04621182350c71103da2a44080825f0e221da43ac86a1095e07b43c19501067a51a23c1c7890b0207b43c181010e2209ac4ff8593053e3c223c4c7110ed207b408087590d4227fc25790ef0f1254045549419154d1e2614f833d28d23c223c1c1ed0e221da45488c2505a70b4c2d9477383da0402257c7730ed21e0c3bf8a91184a07b425785b28f071a0433f82310afa0e6a3aec6a10eba0a823b9caa10e261dfc0f687728eff09ac10a4773962228dc08080c48ecb36842894745953a3c92387c6810fb119f60188ae4863f0c7c3c9420b8e7a19f2064c0c904151bf604490d285770aec42d46fb8d3e2e4a2ccc5ad0b3113960d784e48ddf0d2c3b691568ddb1b7c3bf46ab805e1e222aec6cd0ab90cbe3c18558829f0cbc0a746938ed21d12214c2e1085119f63a48a3a8b4709ac2d146518e1e029a02fc6ad00bd16662dd88148a932f3c23b452da2c228c439344c381c20cd400e43df8e7e2a1a1b3c4831e1902ee51680870175079e0ec8c6903cd0ab610882612ad109a63b28baa83bb2ebc3108baa83a309a42d9417186f205ec07b41338eaa3c2205fcac30225006600c80df017e00740708095106619dc54a81b505ee23b4a4f8375169e4c8401284c305e102fe0998e6701c2006400e808f04d6009494888010fa2084410981f3049a35240609177048a14b405f413381c2006400e80df13022bec9b88fa90a86061c0e840df80321a1c135866b004a006400e80e1011e4a4440087d1100a1f943b7833f05590066070826b004a00640998084803309ac01280e106621abc1b588010fe6201c3ff88050fda0eb406f817103ba158c2c28019012a4ab494191510a92030404d8273104e02d20b8c08f01c219ac06781ed02e202f437d80b5225e026c13a878a83bb0eb406f826b004a038419886af06d620043f9913d0dea006495683de826704cc00c8797012904ce135802501c20cc4042836706d6201c3d685990ac6160409981dd0139166637a826b0ed6343c392834d0062099433e451380023f4a1efc265018105c607083df0eda09ac1ba80b30b32144c0b8929d22ae02f406f80190ec60c94377826105d2030404d862d0fdd144e28980e0844f089c110459981c2033c289c085020219ea1efc3df0062144c33582f10d9a1b4c2cc867f0d0218ec6d4857d0225) (ReplayFast.packedGroup 6 0x1e841d6817d00d6399a073c2af005d02ae055876b150e49744418d4f0262130413280e706365124a7a9477266a332c4e38f3b051e0cdc58340e788fe039c0558d4f0c561dac5438265042207cc0e894df09e62cb41fa40e7801a171c1ed8d4f0262083c17882af005e4d7c123402f8c8a00ba055d25d1a9e18cc26088830ed6039c03b8c310de653ac3ba80a3275e472c3f0887d0155039e92e8d4f09821dac543888302620994073847708f644f499e83a504c6271c364810b17a6136c00d884304220b2cab6410b8c120d340aa8c0681cf537c92e8d4f07b6220c132858701ee039c8e282f50b66083c17882b9189a0872073c5870b6604c4006806b841e017e17882af0c8a171c017c8c9202236d2006c00d042201ac0858265072206ec319863103ca14cc8e1802f09fa4e4c1d18410805f0794085800d072208448e188c700be01ac13292f30a660b040dd863101ce37dc13583db0c8a10742028fed005e3ee4a71880b08e900be0178607046a250473b870303c107960dd806b0216039c0068fcf04d6130420583a30afa0794a7680770cba0854a4f8c6503e108560da8f0c83cb27144608c35099216c20ddc00d0422039c035810b1f9e09ac99089c5040e08140dd840b11820e941d18c35225e16c408f80f90cce153c013842901ee322a0ddc0e7001a01ac0858fcf04d60e4499089c51a9e084413285330582017c0dd840503c2314423a41e1892e170c07b833b08b601ea0ddc06b02164c8402f80e7001a3f3c1358391138a353c6fb8211098209942089007083a11bc10b812908ba533473b937b0d7606ea02fc10b0722003410891c300d6099429980e71f9e09ac4e2820703c21044803841d074a0e8c22e939300be10cc1f641e181ce042c805800d1f9e09ac1c88211080a4e347f6900109be0dca085c0e70c8a046c0858635264237dc1ff853b200d042e0068211298e191408d88cf01cf0034035823900f608bc073810b030a05cc0bf821104ca3cd409fca23013e025c40592e10b6a0834760847307be125a085c23900f60784073c23b1cba01ac21f86450216181409f800d047201ec74c823b1d7209ac0f28a9f04ca45cc2e98413042a1c0c3d08629069a222c44982f30fb61f140738ca11dd22084925421586ae06249bd85711de107969af82ff0f420d3a0f0c13113e104fe006813f05460a5411c807b047608bc0f0902b1d323cd482a826b006212020f0c1e118823bd440d8ea883c3208c08b8f44827f08e403d823b1d7208bc81888231ead042e0f0806b0216538c09f81e51d3211b44aa41e5a9c601ac2358e98827f538c241410b9ef609ac085823b1dc5042e0988480801b042c0e5810b041e003409f905110923e3209fc13f03c308e403d413f827e01ac085826b098211ac00680391096099454a8483152a130492e813103f24e9c1888335136615c2085c00d00d609940858476801b04fc035846f001a246c8e58f0c801b04fc035846f054e078409f806b04d6083c92e826508de00b474c823b06223a2454f8045001a085477a93030f76079472e88211dd1085609f806b08de078411d826b0e3a0d5c0c48e5c801b003403393db04424c8417982d322fa3bd20f0c13f00d611bc48d41bd801e009a09fc13f037a072e54a8f0c837b04fc11c822f00f62a5479a8265027e1e040398a95037a04c4035843f03f24f6c11082ff066a26cc1d089a704d6459a0dec13f152a3dca09fc06b027e11d20b4c23b222904fe132810b926e3a62058d23d03f101ae058806b0556042c01c83972489042e058806b055601ec08582391fd9042e0358bc9014e02c404482ab039e08ac132826b07220f6c03d8645248a44640fc85c10c062c1c1ce83390c1501ae11583911d32446416482b303960f6c322826b04ca2f244f3891b04fa492c1ce881710221f14447806b1cee3b8c30286290e064d8c54f93031dea39740c48ef102d211249668ee880d708ac1ed839d1022223c406910b070a09ac58380b1041e0e4474c91190c8a08ec6fb8fa31ffa0784854804500d6181410a8cbb18fe1ddc314813f021606f219aca9124790b4e3d1829d148d0b261648e9904ca09ac48d82b324ba0c4454f82d31ced0c469b9888326c50b4e72e91cd1dea0a7454c42c9856602c474c820f04560e4488c81cb02b20f6c11d82a71ffa3e8c035804501b20af601583b6856708ac1c88e99223217020e5cc6104d628cc0e58b0701620994115839105a23a64488821306d620043e88b50855b028c19d42a79bee08ec6e3422b8162191408d82a7055a27cc115852716b108ae8038eed047208aa156c2a70c8a046c4378e28854f1914188811a84570aac03d40b1845602c4322811b0bfa18d46a784a50c4e0072115c0b118c208ac05883610b8108ae0588b71054e08441c880b1082208ac9c682652386125c7a08639046e302c2a842a78162029c5b840b184d602c41ed81070bfa18d470a93210b2d09f648d91731d3102c613e80b1072208440838411081609ac0ad8597288509f605883910422041c098841104d601fc964815b0b2e0c2a115c64500fe046c11585c106c20f92115c64500fe046c05489a483e30adc03d41638c8a058c0f887071ff237b41f78e6c83e33e6411d8e8282c74c8c43f88890ef21f1496e914503e23782005c00b04f903d691e82228017))))) (q (q (q (ReplayFast.packedGroup 6 0xc27482f7219e19d40b140f5841e00bc86d8a951e3503be035868681cf171c006407989820e441a7830122ce024c1ab809f012e05fc07782f101ce230403c8c5281df0544178830f0796102ca0883611095017e0359363041e02ac1ed805f0019039e04991670f32230206fcaa301560e4403584c124ba0994990876f0a5e1b54176863101be00bc03283a303f6208443a835718ca24dc43e818308ed037e04881f9139d032e055839104ca14cc3fa821080cb02ac1c886a500d6130492e8265013a005401081b5103243ec2d793291862337c8cb840505da111c1468589260e01941a7894c813b4c841c886a50982527c9f3947718ca271c1bb8c3109a64c1c223402f81561044205802f0a6a1f04990801b1af6527c67f402f815610445e483db04ca0034297809d041e00bc23a893701ce0bc2017c09d041e0b4405584110a5e279c5e486af003200141c883db04ca003432284f309d22ad440087d105e20abc0179011042602da04ec0ab082214bc0358211009f537c185401981560e441ed8265001a19141fa84a300321044205804f13ce11d449b8e9115da2324107815b29be16fa027c0ab07222c4400c840b00d62c7c1328a83067e02442b780d7009e4c82048c037169a05e4337404f8d660d5c2b7817302fe2f7a00cc0ab07220fd403584c1074a2c4400c9321009e0d8423794a310962c6462f84810afd013e055801915060e4499083f507460ca4588806b163e0994027809128ee2b440be409181560e441fa806b00320e8c58f8b112642277c541804f26a20f6c322800d0d6217fc443879506520e94251800504ca0d3c1ab81590292098c8c090cf293e019c04e80911c890276322800d0d6217fc43f809d016308ec725409d83be2a0c14a825f01be0bb448c8abb00b209dc3bb404f8cee23b441981b5293d0066055839107ea2c441d1806b163e099458e86710032013c04e868711da24dc23b8357031215ba04ecad905ed013e03580ab07222c7c1fa8b11163a19c41d284c104ca0d84237884b1632013c62f81f9247a403411c909e809f01ac5888b1f090215ba00cc06b01560e441fa8b11074a1304132801906c211bc970884b16320d3c62f401980d62c7c5888b1d0ce2099400c947701ea0bda00cc06b069d0016065843b019602c402780ab072201ac132831b069e0bcc08583f51b6a0bfc002801905f6066c0bd803b0cdd00661c88db504260994207853304220b4400c8b6f013a18f45a840198032297424d808b23da1d845c340059b6a0f6c077800510b643ec00a8c48800b00342e380051b62117c54c410b819636d406580b104ca24dc23b818925d103be6f2823b1b6d032e058804f00d6099401c80cb274e07e49708397264219342d685bb192a11bc1d780ef10460bfc0cd8aaf15422ab42b886711c8103be1cb81f9192a0434121896326aa2b5c5528b108197378c0278361016213040c5806b09020c6c01c808301560e441328c65069e032c1d19351226e2b5c5508b110fba0b440778ba5015a1abc1b588070f3624cc04a40ef812e04240a882b901e22b9c20785170ada27e2065c651055626d410840b180d602c2002c00d0c8a08ec6e48653000a22242ff80b90d7236cc10781ec800b1f7c3e2800504fd02c61ab833b0219013e05880ab08160e4403584c12642446c00d8053009e527c6da84d1174a03ba058c0cb0156102c1c883db00d60994006864508ae042c0aa878d03222df41378de1041e14cc05881ed26e604c46ad859681630434385843b016237e20c8c0330a020f24424415581560e440358265001a19146da8de30263115c1ab840b07b605cc0c2817f039e003c1878ce11e824b3a085c457001a191401a822f24764c6c63c823b04722df4086880f069e0d5c3be8d3b0ce6042c3438e088217099449b82ff099e14cc10882ab1b65032e055840b072209946f5823b1b7a08bc70181f90b6a032c28d83d909623d04328810c8197099449b806b0962043426783568157032c0558635001a191408d840107fa130444e8dc281df0adc08640cb815618d4990800d0c8a046c200806b0982099460080ef021611ac23780390e6a21742de81b90362032c0988155190207e20aac34f0f92271417881ec826304340c88869056d042e0558645023618d4600800d08020fcc08584b128ad042e322811b07a6215a077c645023618d40778c01001a10041f98265105e12c47479457045e024ca10821110f2383a077cc01134a289441740ab801a191408d83e7080201ac077876f0bfa0c8c055810b134a11bc34387531c65042e055800d0c8a046c200806b0db204342fe826506ae025c04f817302fe20ac66c81c8815703bc03586d9064618bc2fe876f103e1d6c006864502360f9c20083fd04ca36d40558937298e11dc108856305a20db440288031142226471781c681df1934319800d0c8a046c1f3840101de528c6f18e0507aa4f74029839e81df18c4006864502360f9c200810b015703bc6df406ba4ba0994006864502621dac6a78883150e18cc035811b08020f9c055810b10524f2462483ad002a48549df81c702be4d7c4f7410b8c660f542f68db481570034322811b07e6269474885ed07a901ae6a786330ed649744418131098201ac03b8c310de61dd405191cb07d221f467f406b87b6353c098800d0156) (q (ReplayFast.packedGroup 6 0xbc92e80170a2206fc0d781b7082201ac2608265126e158402780190b96163c15884fa8033099449b8023005e497400b8511037e06bc0db80ab081e0f2c208806b098200640ce803b260e063a00cc159004600bc92e80170a2206bc02386af0032019c17c802f24ba14440db84c104ca24dc2b082130212083c16883590156103c208800507b60c6c188836b100e200440187d10f9e010401f91cd2652032a020c23f08be0102011c02f24ba005c28881af021202ac20783cb008e083c16886af00320d64208800507b601ac2608265087e0e941fb80670046084c49b807308ee195c2c6815905f20c6c188818906d6201c40088030fa21f3c01f823f0083036415e8041008a06ac1228f9b1f3a1514068403f847600342e690cf041e02ac017840f000a0f6c32280cb264218ac72387431b3e03541244023805e005c92e80ab08220e941fb83a30a2206bc023820f273200141c883db00d60994006803f01fe0cec1ab80010476017c23780231a02317a02fc02d0c8a0c3473f403f837e06bc04b80810766063200bc0ab005e103c1e58047041e4e64208839109824974132850900be005c1d183a5007e153c163806100f211a4625865b2652210a03cc4c1015600bc2088047041e4e6402f801704ca0e442078509007e0e8c2a783cb074a0b1c030809d00f2024204ec3a507460d8404b838b18950246055802f0822017c92e8adf032901e6023806b09822242030c9370f1a01845d2854880c32ed418a8021109e088a00bc05f015600bc20785090796104403580170b7616bc2648cdb1032162418f8015189228aa00bc0ab07220994279804705a21abc00c802f081e104400283db00d600343228079002a005c0148039074e099c04e84d50d0615f427485c70c9a2ad403088051002084c110859f0fda1f4405b87e720224ccc5de407989820994006881921f616b499484e900f2018449b878d1892008426a868f183e1fec35b82f680f343ec1b08521046e0e4a030c8ed0d6e3a5202fc0ab005e103c284839100d6099407b805f014e16442bb8a2b0f1a0bd436181c90b76481a02fc0f7015600bc20785090796011c107939908220e44035826507460e9402f882b071603ca02fc0f70042038c645805f0992030a02fc42909a9011e055802f081e10441c8806b24ba099499b8211083a14cc8e18509299a011c02f83a5007e15e41ab86ec80bf145492e9337001a041c27486b7108a15ac027c073105d00fe333803e808f4974017933729bd00fe4b18c95060900be01f80ab072201ac108802f08164b240ad804e805f00bc13280ab072200fc1088497008e01ac260925d080a0d8401c80030152212c02f809700f201847d78233000208945d2817f02a20584460827b264101e610887a525c207e466f81490b6a16ec29a813f0b6205fc6908ef280c308bc11c90370d663caa02fc4c1005e0d8401c8003109602ac202804700d617e46808ff5045e4122023c02f007e02ac1c883db04ca003432283b50422125c002840b00fe0d8402385cd005a4c8c43f888711121de43c787c517b6266ca45809100320b7c7a74047887e0d8400685e3008e017c43f877917b63c140c283c90e51017e00686450b8e17ea023c361001a17e45a68f05106e3be2017c005007e02ac1ed806b098209940068645005e102c02f85cd005a018403c85e3008e4c8c45f887f1112041c3bc87c507460e945ed83bf2916037c49b947719fe4d5463240df805a3acc48082951dba4d44750407980c2017c055802f081600fc108839104ca20a449b86371dae111411c81071d7e11dc729803b00f1018611d805f815600bc205803f04220e441ed826500be018422f8107074a08d47d789370c6e11dc91b8f0300f306241f488e280c3099405583db005e102c02f80d90056003432285c71921017e00686451b0a39b41c393230bc6011c43f8e450ef22f6c1e08e6f09e224dc73184bf0c9e467c738865506ee3992017c0ab080a00ba01fc07900c200fc02f8aa280f3018401f80e7000a083c05583db001a19142e382f1055e4044032cf95047639fa030c03f01ce02ac0358265152a035c03c8aa2807f039c0328a9501ae4c8403294a301562a54041801905a2039c357836b10061f3c40287e50f3e0f6c322800d0d6217fc442889511121f14443878f10fe1b542e3863105da14bc3b78005041e145c03584c124ba0d3c1ab809322ce319404b809f25d609cc8a492cb099e1e6421b864f050e009c01f80df154201841548847047e10540f18a79127e1ee2030c02d00c22b2c4c440df957e00b4a458061123a20cc5d0406580d6037c1ab80ab005e019406f840500320b4407386af06d620143cf83db0c8a003435885ff110e20fc3c782ed0a5e145c01780ab074a09941c8822d219e10fc00c8005041e0b441ed8645096a0364a28806128f2262206fc0ab005e0f6c322800d0d6217fc44487c501ce0014000948b01be0ddc06b40e7800a02ac1c883db00d6130492e8265001a191418d80e70d624c843b786d505da17fc3198019171a0adc44382cd126e4e9c41f801b005e25c4032843f098612ac06c8edd0e1608e42838dee81cf02ac077853509e201ac1c8801915f2039c18d8005041e0f6c2608265001a1914178833b171a0adc1578315126e404455280f5080a0ddca08859f26f6) (ReplayFast.packedGroup 6 0x1bbc1a58c7103b2002c69684ad0de2015c03e8361013e022406d81450d1101f6051922d1359015e1a5922b095a1bbc3b681d912b601f40c9401d803a002c062401d80fe015c0aa807f246206942c380a9030a0d8404f805700ea562c3b4817f02e60354205800f09fe007445d8cf10261031603f8057000a02a4067807706c2537c12f820f2a2e1042054c07f00ae02a40028cfe8153035403f8057015205541d18a2b11da054409884e70cea3a540718405018902a64d6815480ff24e41a4918680af078c02b87a11ccd015e02b807f06c2177202bc05700ff0d8406a94a5082201dc29a405781aa190411083c505061da41b09554803b01d405281a50696035423691b1037e094c06682cf05e211442ac81508007007400180a908d603cc01ec49101a900760018039242a00741ba84e0803b0074054846b000611bc0798039242a01fc01e910f02323a7201ec1d901e61d042f4848b109a3f9404482e9120a21d40e9401d815211ac00180f3007a00e42af84d10e6a17e45a683bb13da16f42fb953f0e9214144ee8379062e035c19681d10686007201ec039242a02a4237852d10f60d2c60087348007015c20280a908de01fc0a08003007a14ac915873b0eda00142f0831c82830504001c4050005050605483a3080a015c03f8a9504c2035410782ef06fe038c0f0855703b6068a03fc46b08de283461992b3091e1d0439a80d51d3a2a544264057880a02a41d1846b0072015c5068c332566142c928810503da0a149eb40578152015c20283a3000604c423783750eda067c359815101c619d413081e10345015e202803d06ea000a01ec0a907460d8401c8057019602a4098846f00fe01cc04b8b4d007a15fa03fc21104c21cd40ec80a908de01fc511816d02e6052c0a081f118bd01fe24b873503b202a4237803904e20b1c0ce81e71d8214d41bd8ab080af051c61992b30a164944142954c8007032c107827700fe102c54a83a300060354959805704fe1b0413e427f8196102c0018361041e0bc4a8b9137186a230213ec13102b220cc0a8427781aa18fc68390fd1181015e3ea86d5152a000c1b0803901aa09dc04b827d049e015c96d80fb82c22e9202bc20f18d2015c36480fa84fb083c24992da84ef00e42fc83bb1aa60c72139c90d1aa509c65a681790ff9032e0658b4d006e05e40f487fc81970354959821103fa097c0eb818f05b2026c5d380ca84d7271412f4269a3fa1fc20f5c1eb1691099e4fe86210469099620c823480f31d9c1b7401d803a12a403c423f85be14744af403d827e15d40ac401b895202f2005c00b00ee49342cd846d0b021c7401e823f04ca1cac00d83d70a0650bc91a401b8e2e1c44005858100ee493401e823f003611b438e8055023a14c45399234803710f400d8a9684cb12149b08b8084c7192c6fb423f801611a4208803d00ee08fc0e3915f0e5508fe38e800b0b0211a4236841100ee51dcaa99352807b002c234846d0e3a01dc205853b081648d45398949172d002e38b871d0016455c053800b00ee493438b871d22ae1c441318439047e1cac4a581970bb625340dc801f078651dc5f69187192e0a0401e8026847f08fc4a64263885e0552005c077249a14f438e915528ed0016002800a83bb00140ee40bf800a02fa124c00504d1091e002828a828300140a04007800a001a122c00505d5090e00285d8847f00145664237800a0b5211ac005172107fe00281fe846700142ef4105800a0412116c0050b5108ae00287328453001422c4223800a1ef2110c0050751087600287ae842f001446f4215800a1d320fec0050e6d07ee002948e83e300140fe41ed800a1cb20f4c0050df1079600286ea83c7001437441e1800a310a0edc0050d69075e002869883a7001431141d1800a106a0e3c005128506ee002850c837300143004191800a164a0c7c0050b15058e00288e682b3001424e4155800a118a0a8c00508c104fe0028430826300141cd4113800a09c2085c0051a85041e002934481ff00149fe40f5800a07a2079c00503b503be002916e81cf00140eb40e3800a074a06fc0050c850356002811281a3001451e40cb800a2b52061c005140d02ce00280b2816f001455540ab800a29a2031c00500c502760028a62812700145d44091800a2eaa040c005148501e60028bac80d700145d8406185322872029c31b0559013e14d810c808f275489240418aee47a418f403f9bc6100c7da402f80ee0e62011c2391cd5006605382ab174a1414707400584d6001200bc637144608a4ab6400d88de029a002c0ab005e103c00283db00d600343228047041e005c00c8023007e25cc17885c7055e4044743823b1f3d00fe99087c10036527a011c39104ca103c3c68937041e104426085f903f24e9c424804f0b6a16ec9908b3508de25cc1ec914d00a632ac5d28c8315410066023806b004600642af86fd06ae0c72011c017015600bc208806b1d2a51dc4b984c1166e319200cc04701120c7413280ab005e103c1c88047002e104401c8019012e20ac5d2805302c21f0417840198982146c04987c1058e0c5c31285e6802f011c017806b24ba005c8928511036e06bc0118019007e0104049808906390106035803f005e02ac20894770082017e0c48cfe8083063c8e6932905e100fe1ab80a728ed006605583910046))) (q (ReplayFast.packedGroup 6 0xafc1238120815b02940878ba50a3609841bd80ad0e8e0b14ab640ad814a0dec1078c7101261d6405691830d0d02b6049820f18e202b4343410f80be029410780931a9202ac51587a100b233fc4688687239a226c0bd86d10d9606342a98e91007a06045eb90b7069e1dfc26f8fb3052a08ec751405f814a35240c5805e814b3524a3b8075014a00dc18e40ad8daa029c03180438086097a049c20f015a01d4052803701c2043c0fe80930079043e0568075014a00dc1b080a71a9201b4208810e812701d40528037057e0e341558092815b35240888db501560b4406a88af03fa079410e88ed1d3202b4a3b803d052e03b49ef80b7022a20a44e286df02e2080208ac03d28ee27842788ad306ae1da44e841119a923a6405680ab05a223b4a3b837b04c236d401e829701da0604391860f018a071c23e88292482441c29240b781560b44a3b803d03020a5a056cd4919fd02ae1078e6681271564146877b194d01ce1bd806b807a06042ac405980b227ca021c06d00d631c40ec8063003e1a1c3bf80ef0d0e1cbc0b9803d000610fc03988bb0cb613943d383270102024c14a8f451e7a3c4c0218dce8127000c21f8f011e1a3bdc0218dca810301345ad40738576227c0c58003233615fc00182bb113e3ca426f822f1e5d01b6031803d00d6062c001801f0ab222ec6788abd046901ae638806329220462031ca95007a1acc5a6949118e2150407686871f79017642080d6803f007c1a283470abe134401e806d00ba1dc48698063230601ac03983190bea500436e40738f4a0cba035c771036e01aa031c01f068a01743b8806d09a2018c0db830900d70c041308327093d018e00f8345068e00f4036805d0abe434c031806b0ee232fc74993491ada0c62035c01f00060d142af90d300ba01b41a3806b0e921c041818771007a1dfc497858d1a02097c8cd82951e8501ae00f806d06f2098410881f30cd60d141a3803d00ba157c86980630006145c26880a7063227fc4da830f039202b424584890efe102c23889a5115a158c08d8a53096e13b412540638f0201cc197821104b627fa02ec01f00ba0d142af914080bb044400f803d068e0d14053811500c601b43ee813704c208dc02d805d016e07ea02ec03d068e0d1402e405b80b614d202ec0b70186048c02e406380da097a02ec0c305c601ac0408063015601740494137822201b400f834704be04ce01e8755131a07041164115822201b401e853b285e04cc34d410f8486037e4c6822f0e8901ae06182e300d502de06f82e303b901b61ba801f816e05246a0806d003e0ba4130820f06fe34ac8a48687021e0afc6b693a71a3d043e01e8089114611bc42b810f16664244098401f816e09840a48ccd0e7a0c5c0fc873f0aca3504036811500e62d94140803d247a21a4aa7801e822b02dc0a48ccd0e7a0c5c13081f90b6a07644728849016e09840a48ccd0e7a0c5c0fc8d4100da48f407040b7969a098405b855f01c204543b88383035a06bc695803d280217d46698207000604dc9d38d2313fd04de05180e1267248742328d010331046634380e0822b02dc070811180da1a1a070d371007902de2af90d3007a0bbc03680b681bf188450540b78cf6290431080d080db1db41a386f722f61c841a9834717761344130806d233206b4695918b274e07e439582110b6a1e12036c34715a20ba4398924d03f1016e21183c30966123426492f70461016606184a7011d012e35182da807b02dc0258aad007a01b408c403d80962ab401e81d305de1dc4370812b0dbe1a74a54403d81be201c02c87ff007a286c0258aad03fe2a0c0a881d30322104c2118aa90a1e15a4557854700da045202cc0e100962ab40ff803d1396037c40087d1100a21443cf880714362a0c0ea835911ea23e40a881d30922292431680af112e036c553950302221ec424a942903560b6402d8059251e04dc09c40df807a286c541804b155a32248ea8aaf0636028a01ec15101be00f208ac4b70972059455340df83a6002c08c40db89de06fc8ec404b81c21d8c358819103a605440258423028e494455080db074a0e8c0a985f10f6e20842b78aae81b706440a88aa1084611d423880830ac6160c2c08a1b155e073490b814f14f61834673856e809705440e9804b294a2924316835f155206443b186b11542036c54189cb29ae045406f8aaf0dce050416e8a710d2e07d49d1414183a6036c541804b02a20f0c0a041158d62012c06d8a8329ae272c0a881d3294a292405783c31552286c0e6813d022a050617485b0822b0b741ae8a7081b705440e9804b294a01a61b480d480972aa40a881d3094212a43588aa701b60da40348aa10972012c06a92b309220ed420984f71152215450d880900163544557404b89721a54430886310a21f5c27c811509ee069c1da92b30096092c52440db95062a9c55481d303221d8c3588aa101b619ac90b8aaf01be2eec50d8a7b0ad2191c2ca41198c422aba06fc34b10ce161c0d286f1001648b423840db95522a9c3588069154212e434a87630c961afc4528853256e272a066c9e707c620a474c89a31d21031612a80de81534be402285a680fb1d3c12893aa80af192c11a401f8ab216e4997401d955a12f4504400b803a0d2c3b686ef001606944a393bf086a2f5c00f801500ea06d4a91400b803a) (q (ReplayFast.packedGroup 6 0x5c00a8005006e035412981710ffa006601d8474802f0064003c24d01aa083c00380170f6a44e4020802300e201249378d2107022dea020c5b70b763352011c68d0aca22e40af8adb041900860118ebc802f0084126820f000e005c03880e10cba0054002922d078d0086126820f000e005c03880e10cba001400a80a311b20f1a00bc24d000e083c06a80172922040200bc005000e10ec1078543002e48d443281291411005e1268205041e035400a853b0a6a005c0ec8100802f1ab408f8c8b0d860bd46cb8d290b5a0c843d54007849a0354362803d05fe0d1c1a2823306f645cc5bd89e311ca083c00a8005006e11d423b8007144e0e8c202858d0bea248c080832e802b005400b824d01aa1b141a380ee802f00dc00a8155041e005c002849119fe03541bd92f303720f0c02a805911a200843a48535124201dc8e5804114550086248910f037e082c28f8534802b0014a3b800502aa005c12680d5041e015401b885f007a010c0d881d924ae443c00a8021043e057c3a4867b1d8a332c4e685db051d010e12680d5000a055448d820f0a8600dc8cc83830e821dc488780e7238a1ae491e82f6802f005c12e8154802f005c00cc00528ed005e0028037000e05543fc9343091e1234928820f018e1d3c67f840b0076365a003c24d04ba45cc4f180d50466042c1bd801715e5001603680070d6600641ba80050086029a002c06d00d6006400f8005006e133c238871d06a9006606a825300da001c002803700e6029c5d280191e8250d200cc019189e17f2039c00500da00dc03984cf069901ce0368005006e133c06a824d00da01ac12980cd216e001401b896708e1001e00380050821001e1078007049a02fc00f92e0800f01ac036820f000e460c095807303d203346324073800e083c13085f50141001e107800500e6007c13080a1040a29ac10383d707c2001a050c06d06f6001403592f307c207ac638871309a255b2039c06d041e07f4359826a80db083c035806d00c601c400f934f1822157c36394b080e30a4c01e406d81aa093445780a506390016002806d00e20354126831c80e301b4002801f04c201be970831c80db083c035883100720894002806b0bb6000c973803700da007c1bc86c5144601bc03882070bea0fc41ee9299225e47ec4b980970a2a0e3c01e8f890c96030c171821680e3176c00192f30f3901be130806d807201ac01b80d503ca07f4457824d242a00e411285db0006103413985c502fe025c0ce400580d600dc03180d509220012035c20f00d6038403180d503fa093403680031f521b7c03189c480db083c03580e100c6035412681e903fa079401b8b4d01c2018c0bc8451030e1fa40398fa90886317c4e98e93008101ae107803700da035410e81e503fa07a4101824d00de06140c58ba5014203c4035873d00e2000c03980a10c3217749c98cf104c901ce04f8097004d01c6039834100e101ce01c8027012e037c02c406f8d6601bc107806d03fa035401b849104be27140ad80ca80df01b4107806e80e31b7c0d9825e80df1b7c0fe89c50b6501b6107803704c2018c00f837b014201c4026849700de46fc0568073091601b439a89a5081621ac29b8d05166501b603180a1031601b41c489491956103c5498b3280e7083c03180a104c20dec03880ad058601348df801f0cc2034c0398c7101f201b4148813309b9034e1078063014209841bd837900e202b416187590cc2081c0378037014e157c39a8ca30bba0b842c68470815b007c6ab4071841e018c050837906f6007c130807103920b0413d86a880e3083c03180a106f22f5400f807102e6055c05380ad0b020d52056c173014e01c439a803708e102862ac803c80bf03841bf837d015900de02f80a108d600dc6a480d31e523c02069c0d300be02842358bc9006e073c21f8d4910ae0e74407877d06ce192c69d8b7d0d6215ba069c0371a92015c1b340cd806207f41ab80c582fe4fd2056c12f007902866a4803719fd01d67488e991b6a034c40b879113ce20a406682e3133500de6a4807500be109c01b9477015a028408040ad9a9201d402f8427006e3a64a3b80ad06f602ac23e843f090e12244148db524821de4406887f01a6149474888ed0bb64edc1998705081d02b66a4807500be109c01b80ab05a251dc06a88af014202b407b87e8815b017c03a84271a9200dca3b80ab05a2035445780a11d3236d420092b3043a1094211843f299e00a401d82b51d222f241ce88171026203c3e288950efa3a4474c947712ce163447685dd0e061c5438d86b90bae113ca7888b08143062444d82b5020500de03180370142035410781e5004e05e445787e880eb01d407940a5806e09c203ac0a5000a352405680d5041e104496488af081614143ab80c500ea1d2a062c1fd138a02aa056c005015a352405bc06328ee0dd41bd80ab007a02dc0768296815b183c2f580c4814b001402f8d49074a11ac049c0ab26aa0b4414b803c80bf352402f80a7020233fa02fc20f0126017c3a7821d0c1e17ac12a80c5038e076463890eb11ca12240e4811f0d0e0b6c17d875080bf02941078093015a07a4129804d18e20dec02f87472ada1a8c343405f80be02b40d88093014a083c0f4837b12960d141898253009a31c40df82cb0e5e0832056c0a5021e2e9405681fd0a36) (ReplayFast.packedGroup 6 0x90411d822f006a013403987cd1cf6094403f945d26c62a3473e829d0d0e3a2a03fc01d01aa09043e68395000a0f6c5bb931a80e700f402ac0d51d320944a2e9363151a2a7c14e868700a9013603d87cd009900d60198005003a012406a8241006a01ec3e68f931092035a01ac01d06ae0074002821101aa01e454a822f1e220dc479a4033800a0074108804901aa04340198035045e01cc1ab80791c0e09bc6fd40798556027c04b94a30f02093c07d8ace80e700d411d80051b8e09bc6d94033800a08446f08df700e600cc1374073800a37841ca8a95039e09ba024c01d0091016e5e48fed1fd21d0a02cc01d01aa090418d823d000a327421d891107b6361437290a4804f20cc0ac401d804e007429a4027800a0bbc108401d806e00740688085000a129c519813f078630cc2cc811d079a102c1d183a501ba138c2668026803b14bc00e8059011e030c13089c300e627dc1e1805b04ba280c3108a0b00f22764195814280f3007c1a3947680e7030c250808e803b007419e803c803b00dc00e85b306ea11fa00ec00505a247ac29782dd003900de1308037009651dc01e81d9001631bc49b8d41036a1a1c0d082f706ee33241e385d4806f098400a801f25c2018c1ba831c801721dc005807300fe03540aa8c710696168c01b800300c6007c844885f19e900de039887700fe035463885a30696076400580371d9651dc0da8099077101ce028800b092201fc0aa402581aa014403c802500160d24248858702a90096012806b0942537c06a80512aa6145c0398a3480f30094a6f8cc7100e1eb435780d500a201e40aa8aef00fe04fc03583d080ff002c2c38471000611da03cc0052931009605980d500a2009403f852f03fe01e405a407f804a145c05e82e5198e201404a8535007a1f9401280bd05ca1abc06a867505ae1b8c2ce809a80f308fc01e4075846a2c44168806d00d6145c039c079007901b6036808f00e603540288005018603dc50484a10a5e0bb436786d713ee040471d887d01ad01ce06a8051011e1ac40618535094252944fb406d811e030c25089f701aa00145618e3a80d701ac0368087011d01b64df806b80d6022c0438a3300da04fc038c0d500a200143208491294a4acc1e28425042214d42028da7079d01b6035808b010e28cc04180d500a204fc9598405228d01ae06a805100da1014959806b0a2e04fc0aa813107460e9406a92b303ae01c4440815880e3023407b826d01060354028800503ae0dac40280b30f3e1d9c49487b10b9e2c9c08480b50842026c2b18245191603242b984ca80db117c04189e700da0a9c0388005047609bc6f04071847637aa036c08301aa01444f383db04820014036924b1a1608ec7cb406d81aa090402883db179221cc2d0880f1072035402883db000a08ec1b28fa280d70014168821080cb192c852405180860144032806b16ce3bb2035c06500a201ac1ff82a680d70ff40284065808601447148361092203ca02fc0b11df501567f3900e80a309840f580510372001402a80bb0692044c07940558b0e02ea028c1b901e62bfc0028e3b0922477c08d81eb00fe001c3b18b41213228b409e899f0ad22cca026c00500c9010e977800680372c6c10d82a0800f00141088007009a0354021801b00aa09442ae400780a2145c02680430036001c36f803d00aa01ac02083eb0d66017c0b48b1280bf0354127803b239603ac0178357069e05ec44d821903790156026805f000d0146002805100aa0842035c04d0086006c9b1817526bd0156026800700aa017e0f180f480a30144021801b000a1acc6e18db504221b5c367886c80ab006c026804301aa09442ae803d00be4d8ca2e805480bf006c026804301aa09442ae803d0ed205d4687871526be01565468bf480a3013406a8043000e00140798401092238ec320811326560c1c02680430036001c002803d04221574546909b152a3bb2026c04300970dd400a40438036028c00380050086550410882ef009300f4198833f163d010e025801b000e00140248042809706a400340498006018c00f903d113e05f417e861500bd010e10880d50006006c00386d50dae1b3c176903d160a00f454a8874804308f40104041833626cc2018bf4807f08ec74f40298a2608ec75e402384c20dd41be8023006e4b840149244806f31bca3b4029a5c240f4001803e8037001c00d80908047007c6584007968e001c0ba81ea8033001474c8017119100560028210800f00545a3800504220bbc06a803d000e0d5c38e8019020226cc9af8e3b01e50066325811a802f035412085e504f100565a3800504220bbc003813b06ad001e05181ea800b0054003800519fd005600b8007002a10fc002803d00460da41ba801901563a5401b8029007636d44688e9104c20fe42e88e9900ea0e7435e92f3102e0abc3c382e6806f006400b802306ea001c00a8005006e010c025859b00920102025c005000e024a024d24d22fa4d548f1866c80870dec1ba918316f6012c020c3ab0102014433c4019802e008c1bc837b06ea001c00280370086006402093550cc60eac2d58b7b066617ba020c017002a001401b803b239611e200cc01700460054002803706ea010400c93552579010e009804d0ff9010600b802306f2010404083ab00261ff2020c023000e17ac2cd80b68047)))) (q (q (ReplayFast.packedGroup 6 0x7bc54280170d6248b42aa91b680a300f400480d70532017a00dc00902ce035a00cc00b0bb6002400c91cd00760ccc8e592a902022794074817b1136065c00d8a911085006e65e82570cdd00669578051009e002c2ed803d001233e406a81ef00d61ac403b86d30032006c1a7405180160f6c9db8051009e37641fe8ddc80a3002c1ed93b7009e10041ff8f88809f002c10780090daa545a025c009021a0a646e7400b807a0024025800b06ea21d454a823b09ad002e0058041806a0202005c03d041e002c00185d300122a540cd89b303462fd4020829d0d6e005c789400b807a012c2e9820f0012002c01a943d009e1f0c622840300ca0bda025c009054a0182005c0090016014401d91cb009605ec06a803500b64e2c632824f0ff9016e0058009239620841a792bf006a00f40238e3d1d4a32b406c861c80a300ec8e58035041e00bc8d88684809700d407e835701d200bc8d88842808f00745db400b807a00240d1829d00bd002602580470016018c004803d00d20172025c04b0017002c004806900a1002e00480510bb6197402380312532020c00586d30d9a035433282590eb101460288009008e00e49aa807080a3005402380d500121ce408b80030072083c54a81e300b6002c43d8d4b01f2014202dc009008e1ce408b81e3152a000c8a48051995604c2023c05b00a2011c130803d00120de41ba837b03da318c03a8205058200ec076815d01fa363c1d89225018e0852023c04700b7197402d800880d3176c014405b91b201dc9164047808e014601e800906ee21041b1404780a2002410780d5008e00ec076815d006a2d3c3af8d4b0e82342443d89c9069e05ec62982f0808f0144107807f0066016c17683db0ba601a467c82ff008e25ca02dc3db0ba601a417f865e80a300f4004837700e90026004805b00a100a693580a326a100260148035010e01e407686fd010a4524004814c80f3021c01a8029007a01e4045865d010a347406a837d05de493434382f50cf9022e4208bbe810f00a401e80790116021c152808500122a5417b40878116021c01a8029041e00f403c807b01aa0ba454a800912fe0084a3b82f7150a24dc35b85e5199213d2045c23900f2035a043c0351c51021601482e901a901c602e803c8053021403c80d5109a35040ec8c710e7a01c403180290422105c004923d05824a4c5cc4029810e00f2010c0210051021e17b82a30a850216080807900e300f4038825e80f300d420880790029020e108803106ae07a40fe80c481031044019407f800a00ca03cc375006501d63aa825e80e71b2403b885880e30a7c06b406d919a187c083406b81aa08244b940699b6a23b474a8e990d6e0062032c6b7002d016e0028410803b103c4b983c30452063a003c069013a293c00e8a5f00ca001c5338a6517761d8c4e1866b06a614a4509861714960ba402d401d93860274060801d0952294a00ec065000e2994526801d002a0b441748375149600f42f38275064a1e2c03d87eb0d6e1f8a003c6b105de299c03b8007003a1b7a032c6210139016e01e82e3006a145202cc52f01b6109c1e184070b3228bc1d2822680ab035c420812c809b009c09840498d222d72021c3db006500d600280428067014406a402b90823c32012c0d904c5002e15c82ab264a0d5c0828281013e1d7c5d24005800a0844015800b0066029c2688003003a00943b480a300ee1b3c0388d0f22362b1a012c01d005600cc041800b014e0094038822a804b0b44357800b0a2e01b403881d7027e058c0128249009100ce00e802b0d5e002c06a80050a2e00cc202821100b24acc168806b1b0a00d40eb818f027e038c0b180ff009307145c58806806700545e48033006b00ac005801d00b201ac07b83db0d6214bc3b480a305da1b3c080887d003236ba019c02b0016007400a805901aa554c0aa81d7031e04fc071847b00ea158c661402b800a007410880d5048200cc01a80490056000c6f5805b1f2d01265598e0a805700cc01a802b003a0354120804900b637aa024c033006a00ac00e80d504820f6c20280491bee39dc7fb804519fa468a024c06504d237b2015c0051f2e37847d18e61080a171c0158f9901b22fa201ac03500660014108823b0ba6012402680551d0236cc7448405156600b47418e8b0fe221fc44487790f8a2f6c9818e85265639f202ac01d01aa00cc11d85d3009209041ed80551b7a019492540558092174c11d8035000a007410880d504820f6c2028073054e015476d802d14dd01ce3258743017247f46df404d803a0354120800507b63a646da80651191012611785d3006a00cc002801d0422035412083db00060124039904500ca380a024ca950006001478c4035806601240028513047600d473f8003203500d6024810d00f6171c00e80d504820f6c03240338092007406a8241000a00cc01a804d00f61f347ca404d806a00cc2e88005003a084402480d504820f6c02680450f9a01fc128835728ba01e45678e77055e07dc355407f803a03541208033009200141088035009a1f340e58e98809b00140268a951ded01ce06a807906ad01360028e61119201ac06a8251049e00141a7945d04362b3c77b8a8d072a0b4400285170d0e472c0b785dd1f4a3e8408484550e1213ac3ad8267038a2c5201ac033000a0074108804901aa) (q (ReplayFast.packedGroup 5 0xc41083a502062f446bd82c7036a131c1d1938b0cd2002c8e58018801711dc601853916c1001e2078013001200f41078017098e0e8c1d2800710b601cc36993510d1619644a5800b08d2007400881bb04a2012200ec00326a200043fb8af8802305dc0c1800f288a0352005c477032a300c24293531121001e86783db000e002c0088107046a0164013401180060044131401980020c5457c401380060024107840f002600ec4109355239a35ec00b938b0032472c00080a3114e2be200cc003005e192418f900b1bea3e8429f8e7480270f6c00b801307860552009c01d003243ec03985db098a004c03b8589261e1cbc1ec84850a31006686780070016041c00c81ff0c22023a00ec02f00063c24036944a80370224012800d019e15ea006c01d19050026002803d00120dd417782e9001a2a5400f855f05120092006c00906ea0034208800300024dbc00d400d807a00241ba82ef0019006e11e8006801b0404012400982021044004800d007205ac00d8021007a01dc94c8025803a2d52010c0030002176c671917f0d15006e1ab8713006210ac1a6400d8006083c006800100a6005a006c009041e03541ab834d00ee1c4c38c803105e201f45b940098006083c1ed803d001a00046418af101aa0904004400d841e03541ab801b001a157c2fc80391615006e01e83570fc203541078007081e005c1768d090ed2501c438869f22c6088c3d480110335002e001800b1ce500260018f0d00123bdc3e381a28033000c0124017800600747cf90071be614fc739401180063c3429f8ef68017000cac386fe8013000c2258f0c800f3914001c015007a083c005800304c20dd41bf8007021a012c14c8a95007d001e01e80090082001c84b807b152a0062003cbc9005a001c01e800903be005c00d8035152a0084542923528ee0e140228213007e0a645c485c918fe358463c862d024e049405788170f6604d40728bb500ce004201fc239001200fa020c2ef003647345b986870202161c256401b80a2007c037401787b635ac00b40198532294200bc00921160fec201829920c5000e020820f0032010c54a8003007a00245aa92f10096006c2e68403005a035400b82410d6202a406b85290a4608241988b0e8087002c00c92e7000601cc54a80431bb237746eb864b046a13646ed4043801600649738073007208941b0855b01aa124454a8003041e00f4004802d00860ffc0f7805b009e3e340f88077008d016e023807703e23c7a027c2410152005c77086b10411010e06a82411f12174c021864b214a3c7200cc0190876002c107804f003201449db83db007601cc01e92351236) (ReplayFast.packedGroup 3 0x14044800106ea00f4177800c800b10440008375001200f41be82f9000a0aec2ed80290fee1692002c37506fa0be40028d7b0076363c163826106a1001665892a110ea0ba41444001800a002401e8007041e000420880d5013e025c044846f074611ac248800b098e013436986cd003a4d4419986131121002e0018d3505e2058400d817f02e62e94007875f25722fac07c926b12e642fc09840018012001c044841100060aac01e8039106200041cb887500563f0c02a8056800f10440048013074a0e8c1078017098e103c003882126aa35ec08180e917a2002c39786d30d9a1a2c1ec894b090a284460e84768017))) (q (ReplayFast.packedGroup 2 0x32007c00300120dd4000800d01460404a178f08801750bc005400d800207aa005c0032b0d001ea17800706ee3112004c0010065001e001876515e200ac2018c82800b040400180051b96100478640058006000408d864b1e19000601a803d001200041ba8005000e104404485db00520bbc01240078012) (q (ReplayFast.packedGroup 1 0x360d281b8800f0024177800b00120dd4000803d0d0e00d400180072229002e000811b00120dd4007800d014600dc005400f80120dd4000800f0386) (ReplayFast.packedGroup 0 0x2a000400483750016001400380370006003488a93b70045)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38931 : (runProg 6 (evenMask 217) (s38931,get4 s38931 0) p38931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h10 h22 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R (R Z7280 u82 82) u116 116),(R u1 Z3 1)⟩,⟨(R u84 Z949 84),(R Z5045 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z1837 40),(R Z6027 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2673 u20 20),(R Z6782 u68 68),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z244,Z3794,(R Z7657 u116 116),Z244⟩,⟨Z1273,(R (R Z5535 u90 90) u106 106),Z1273,Z1273⟩,⟨Z1989,(R Z6146 u10 10),Z1989,Z1989⟩,⟨Z3002,Z6922,Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4434,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1479,Z5714,Z1479,Z1479⟩,⟨Z2219,Z6347,Z2219,Z2219⟩,⟨(R u127 Z3166 127),(R (R Z7043 u10 10) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R Z4816 u90 90),Z712,Z712⟩,⟨(R u88 Z1652 88),Z5831,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2382,Z6627,Z2382,Z2382⟩,⟨Z3325,(R Z7159 u10 10),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3649,Z7366,(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),Z5128,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1897,Z6058,Z1897,Z1897⟩,⟨(R u54 (R u22 Z2768 22) 54),(R Z6834 u68 68),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩⟩,⟨⟨(R Z294 u86 86),Z3860,(R Z7731 u116 116),(R Z294 u86 86)⟩,⟨Z1301,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1301,Z1301⟩,⟨(R u40 Z2040 40),(R Z6174 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3050 127),Z6963,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4562 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1503,(R Z5754 u106 106),Z1503,Z1503⟩,⟨Z2251,Z6498,Z2251,Z2251⟩,⟨(R Z3225 u118 118),(R Z7067 u10 10),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4872 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,(R (R Z5859 u48 48) u112 112),Z1737,Z1737⟩,⟨(R u49 Z2509 49),(R Z6691 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R Z7184 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3696,Z7443,(R u1 Z89 1)⟩,⟨Z1129,(R (R Z5189 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u40 Z1925 40),Z6086,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2852 127),(R Z6880 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z3959 u48 48) u112 112),(R Z7812 u116 116),(R u79 Z334 79)⟩,⟨Z1381,(R (R Z5613 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2104,(R Z6210 u82 82),Z2104,Z2104⟩,⟨Z3093,Z6984,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1519,(R (R Z5779 u48 48) u112 112),Z1519,Z1519⟩,⟨Z2303,Z6539,Z2303,Z2303⟩,⟨(R u127 Z3250 127),(R Z7102 u10 10),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4919 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1789,Z5930,Z1789,Z1789⟩,⟨(R u113 Z2538 113),(R Z6723 u68 68),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3493,(R Z7222 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3737,Z7587,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5495 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u54 Z1941 54),(R Z6112 u10 10),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u113 Z2953 113),(R Z6901 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4146,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1407,(R Z5665 u106 106),Z1407,Z1407⟩,⟨Z2142,Z6256,Z2142,Z2142⟩,⟨(R Z3122 u116 116),Z7012,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R Z692 u10 10),(R (R Z4737 u76 76) u90 90),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5802,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u63 Z3268 63),(R Z7122 u10 10),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1821,(R Z5982 u68 68),Z1821,Z1821⟩,⟨(R u49 Z2595 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3563,(R Z7247 u82 82),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7286 u82 82),(R u1 Z7 1)⟩,⟨(R u84 Z953 84),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6032 u10 10),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2712 49),(R Z6792 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z262,Z3800,Z7689,Z262⟩,⟨(R Z1282 u90 90),(R Z5542 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2019,(R Z6152 u10 10),Z2019,Z2019⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6929 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z512,Z4466,Z512,Z512⟩,⟨Z1483,Z5723,Z1483,Z1483⟩,⟨Z2230,(R Z6439 u116 116),Z2230,Z2230⟩,⟨(R u54 Z3194 54),(R (R Z7048 u10 10) u82 82),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z716,Z4847,Z716,Z716⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6658,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3351,(R (R Z7164 u10 10) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7419,Z35⟩,⟨Z1075,Z5147,Z1075,Z1075⟩,⟨Z1905,Z6063,Z1905,Z1905⟩,⟨(R u54 Z2774 54),(R Z6843 u68 68),(R u54 Z2774 54),(R u54 Z2774 54)⟩⟩,⟨⟨(R Z298 u86 86),Z3866,Z7744,(R Z298 u86 86)⟩,⟨Z1310,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1310,Z1310⟩,⟨(R u40 Z2049 40),(R Z6186 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3061 127),(R Z6968 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R (R Z4576 u48 48) u112 112),Z585,Z585⟩,⟨Z1507,(R Z5761 u106 106),Z1507,Z1507⟩,⟨Z2258,Z6512,Z2258,Z2258⟩,⟨(R Z3229 u118 118),(R Z7072 u10 10),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4879 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1757,Z5866,Z1757,Z1757⟩,⟨(R u49 Z2524 49),(R Z6706 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3454,(R Z7190 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,Z7457,(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5427 u48 48) u90 90) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1929,(R Z6091 u116 116),Z1929,Z1929⟩,⟨(R u54 Z2870 54),(R Z6886 u10 10),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u79 Z343 79),Z4030,(R Z7847 u116 116),(R u79 Z343 79)⟩,⟨Z1389,(R (R Z5628 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2121,(R Z6215 u82 82),Z2121,Z2121⟩,⟨Z3097,Z6991,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4694 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R (R Z5785 u48 48) u112 112),Z1536,Z1536⟩,⟨Z2318,Z6551,Z2318,Z2318⟩,⟨(R u127 Z3254 127),(R Z7107 u10 10),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4969 u76 76) u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1799,Z5951,Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R Z6730 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,(R Z7227 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3743,Z7623,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5506,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1955,(R Z6123 u10 10),Z1955,Z1955⟩,⟨Z2961,(R Z6906 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),Z4329,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1425 84),Z5674,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2150,Z6298,Z2150,Z2150⟩,⟨(R u63 Z3128 63),(R Z7024 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1606,Z5808,Z1606,Z1606⟩,⟨Z2355,(R Z6591 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3291 127),(R Z7127 u10 10),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1825 40),(R Z5994 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2632 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,(R Z7252 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,Z7296,(R u1 Z18 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5092,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6038,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2739 113),(R Z6817 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z269,Z3814,Z7708,Z269⟩,⟨Z1287,(R Z5548 u90 90),Z1287,Z1287⟩,⟨(R Z2027 u104 104),(R (R Z6158 u10 10) u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3019 63),Z6936,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4510,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1494,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1494,Z1494⟩,⟨Z2238,Z6458,Z2238,Z2238⟩,⟨Z3209,(R Z7053 u10 10),Z3209,Z3209⟩⟩,⟨⟨Z720,(R Z4861 u106 106),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5847 u48 48) u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6664 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3359,(R (R Z7171 u10 10) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R Z7431 u116 116),(R u1 Z41 1)⟩,⟨(R u22 Z1084 22),Z5156,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1913,Z6071,Z1913,Z1913⟩,⟨(R u127 Z2834 127),(R Z6851 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R Z7760 u116 116),(R u15 Z309 15)⟩,⟨Z1343,(R Z5585 u90 90),Z1343,Z1343⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6194 u82 82),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3071,Z6973,Z3071,Z3071⟩⟩,⟨⟨Z590,Z4610,Z590,Z590⟩,⟨(R u22 Z1511 22),(R Z5769 u106 106),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6523 u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z7077 u10 10),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4894 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1762 u106 106),Z5872,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2528 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7194 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R Z7483 u116 116),(R u65 Z128 65)⟩,⟨(R u88 Z1159 88),Z5465,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1933,Z6100,Z1933,Z1933⟩,⟨(R u49 Z2920 49),(R Z6891 u10 10),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨Z1394,(R (R Z5639 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2131 u106 106),(R (R Z6222 u82 82) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3109,Z6997,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4710 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1549 u90 90),(R (R Z5792 u48 48) u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2329,(R Z6560 u116 116),Z2329,Z2329⟩,⟨(R u127 Z3258 127),(R Z7112 u10 10),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4980 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,(R (R Z5959 u10 10) u68 68),Z1812,Z1812⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z6736 u10 10) u68 68),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,⟨Z3536,(R Z7237 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3756,Z7638,(R u65 Z225 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6131 u10 10),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2977,(R Z6911 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),(R Z4374 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2189,Z6314,Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7031 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z704,Z4758,Z704,Z704⟩,⟨(R Z1630 u24 24),Z5816,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2365,Z6607,Z2365,Z2365⟩,⟨(R u127 Z3297 127),(R Z7133 u10 10),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z888 u20 20),(R Z5024 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1829 40),(R Z6007 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2636 113),(R (R Z6758 u68 68) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3587,(R Z7259 u82 82),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,Z7338,(R u65 Z22 65)⟩,⟨Z1063,(R (R Z5108 u90 90) u106 106),Z1063,Z1063⟩,⟨Z1892,Z6051,Z1892,Z1892⟩,⟨(R Z2750 u118 118),(R Z6824 u68 68),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z284,Z3847,(R Z7724 u116 116),Z284⟩,⟨Z1293,(R (R (R Z5555 u48 48) u90 90) u112 112),Z1293,Z1293⟩,⟨(R u40 Z2033 40),(R Z6167 u10 10),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3035 63),(R Z6943 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4539 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1499,(R (R Z5743 u48 48) u112 112),Z1499,Z1499⟩,⟨Z2244,(R Z6482 u116 116),Z2244,Z2244⟩,⟨Z3216,(R Z7058 u10 10),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z726 15),Z4868,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1733,(R (R Z5853 u48 48) u112 112),Z1733,Z1733⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6679 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z7179 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,Z7436,(R u65 Z68 65)⟩,⟨(R u54 (R u22 Z1094 22) 54),(R (R Z5179 u48 48) u112 112),(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z1920,Z6080,Z1920,Z1920⟩,⟨(R u127 Z2846 127),(R (R Z6871 u68 68) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R Z7788 u116 116),(R u15 Z318 15)⟩,⟨Z1370,(R Z5601 u106 106),Z1370,Z1370⟩,⟨Z2084,(R Z6200 u82 82),Z2084,Z2084⟩,⟨Z3086,(R Z6979 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z620 15),Z4637,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1515 22),(R Z5773 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6532,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3242 63),(R Z7095 u10 10),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4899 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,Z5903,Z1783,Z1783⟩,⟨(R u113 Z2533 113),(R Z6719 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R (R Z7199 u82 82) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z146,Z3726,Z7577,Z146⟩,⟨Z1167,(R Z5474 u106 106),Z1167,Z1167⟩,⟨(R u40 Z1937 40),(R Z6106 u10 10),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2943 113),(R Z6896 u10 10),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4106 u48 48) u76 76) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1400,Z5653,Z1400,Z1400⟩,⟨Z2137,(R Z6231 u82 82),Z2137,Z2137⟩,⟨(R Z3118 u116 116),Z7005,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z671,Z4722,Z671,Z671⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2342,Z6571,Z2342,Z2342⟩,⟨(R u127 Z3263 127),(R Z7117 u10 10),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R (R Z5964 u68 68) u82 82),Z1817,Z1817⟩,⟨(R u49 Z2551 49),(R (R Z6743 u10 10) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3542,(R Z7242 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3769,Z7643,(R u65 Z233 65)⟩,⟨Z1239,(R (R Z5525 u90 90) u106 106),Z1239,Z1239⟩,⟨(R Z1975 u118 118),(R Z6136 u10 10),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2986,(R Z6916 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,(R (R Z5704 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2212,(R Z6338 u116 116),Z2212,Z2212⟩,⟨(R u127 Z3162 127),(R (R Z7038 u10 10) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z708,(R (R Z4764 u48 48) u112 112),Z708,Z708⟩,⟨(R u88 Z1646 88),(R (R Z5824 u48 48) u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2369 u48 48),Z6616,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3318,(R Z7146 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R Z939 u20 20),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1833,(R (R Z6018 u68 68) u116 116),Z1833,Z1833⟩,⟨(R Z2669 u20 20),(R (R Z6763 u68 68) u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3594,(R Z7264 u82 82),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7282 u82 82),(R u1 Z4 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1838,(R Z6028 u68 68),Z1838,Z1838⟩,⟨Z2700,(R Z6783 u68 68),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3795,Z7662,Z247⟩,⟨Z1274,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1274,Z1274⟩,⟨Z2003,(R Z6147 u10 10),Z2003,Z2003⟩,⟨(R Z3012 u106 106),Z6923,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4450,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1480,Z5716,Z1480,Z1480⟩,⟨Z2223,Z6406,Z2223,Z2223⟩,⟨Z3177,(R (R Z7044 u10 10) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z713,(R (R (R Z4822 u48 48) u90 90) u112 112),Z713,Z713⟩,⟨Z1655,(R (R Z5832 u48 48) u112 112),Z1655,Z1655⟩,⟨Z2383,Z6628,Z2383,Z2383⟩,⟨Z3326,(R (R Z7160 u10 10) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,Z7376,(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R (R Z5134 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1899,Z6059,Z1899,Z1899⟩,⟨(R u54 (R u22 Z2769 22) 54),(R (R Z6836 u68 68) u116 116),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩⟩,⟨⟨Z295,Z3861,Z7736,Z295⟩,⟨Z1303,(R (R Z5569 u90 90) u106 106),Z1303,Z1303⟩,⟨(R u40 Z2042 40),(R Z6175 u82 82),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u127 Z3051 127),Z6965,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z573,(R (R Z4573 u48 48) u112 112),Z573,Z573⟩,⟨Z1504,(R (R Z5757 u48 48) u112 112),Z1504,Z1504⟩,⟨Z2252,Z6503,Z2252,Z2252⟩,⟨Z3226,(R Z7069 u10 10),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),(R Z4876 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1750,(R (R Z5863 u48 48) u112 112),Z1750,Z1750⟩,⟨(R u49 Z2514 49),(R Z6692 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3439,(R (R Z7185 u82 82) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3697,Z7444,(R u1 Z90 1)⟩,⟨Z1141,Z5190,Z1141,Z1141⟩,⟨(R u40 Z1926 40),Z6087,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2855,(R (R Z6882 u68 68) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),(R Z3994 u90 90),(R Z7837 u116 116),(R u79 Z335 79)⟩,⟨Z1382,Z5619,Z1382,Z1382⟩,⟨Z2107,(R Z6211 u82 82),Z2107,Z2107⟩,⟨Z3094,Z6987,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),(R Z4666 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1520 22),Z5780,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2304,Z6540,Z2304,Z2304⟩,⟨(R u127 Z3251 127),(R Z7103 u10 10),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1796,Z5935,Z1796,Z1796⟩,⟨(R u113 Z2540 113),(R Z6726 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3495,(R Z7223 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3738,Z7592,(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5503 u48 48) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1942,(R Z6118 u10 10),Z1942,Z1942⟩,⟨(R u113 Z2955 113),(R Z6902 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,(R (R Z4174 u48 48) u112 112),Z406,Z406⟩,⟨Z1410,(R (R Z5668 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2144,Z6264,Z2144,Z2144⟩,⟨(R Z3123 u116 116),(R Z7013 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z693 u10 10),(R Z4740 u76 76),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5803 u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2348,Z6583,Z2348,Z2348⟩,⟨(R u63 Z3269 63),(R Z7123 u10 10),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5012 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,(R Z5986 u68 68),Z1822,Z1822⟩,⟨(R u49 Z2597 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3564,(R Z7248 u82 82),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R (R Z7287 u82 82) u116 116),(R u1 Z9 1)⟩,⟨Z960,(R (R (R Z5053 u48 48) u76 76) u112 112),Z960,Z960⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6034 u82 82),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u49 Z2717 49),(R Z6809 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3810,Z7692,(R u22 Z263 22)⟩,⟨(R Z1283 u90 90),(R (R Z5544 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2022,(R Z6154 u10 10),Z2022,Z2022⟩,⟨(R (R Z3016 u90 90) u106 106),Z6931,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4470,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1490,Z5724,Z1490,Z1490⟩,⟨Z2235,(R Z6440 u116 116),Z2235,Z2235⟩,⟨(R u54 Z3195 54),(R (R Z7049 u10 10) u82 82),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨Z717,(R (R Z4855 u48 48) u112 112),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5841 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6659,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3352,(R Z7166 u10 10),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7420 u116 116),(R u1 Z36 1)⟩,⟨(R u22 Z1081 22),(R Z5150 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1906,Z6066,Z1906,Z1906⟩,⟨Z2806,(R Z6844 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z299 u86 86),Z3868,Z7747,(R Z299 u86 86)⟩,⟨(R Z1311 u10 10),(R (R (R Z5581 u48 48) u90 90) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6190 u82 82),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3062 127),Z6970,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z587 u10 10),Z4578,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u22 Z1508 22),(R (R Z5764 u48 48) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2262,Z6519,Z2262,Z2262⟩,⟨(R u63 Z3232 63),(R Z7073 u10 10),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1759 u106 106),(R (R Z5869 u48 48) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2525 113),(R Z6707 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3455,(R Z7191 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R Z7458 u116 116),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z5439 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u54 Z1930 54),(R Z6092 u116 116),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z6888 u10 10),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4034 u48 48) u112 112),(R Z7850 u116 116),(R u79 Z344 79)⟩,⟨Z1390,(R Z5632 u106 106),Z1390,Z1390⟩,⟨Z2122,(R Z6218 u82 82),Z2122,Z2122⟩,⟨Z3100,Z6993,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4696 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1542,Z5786,Z1542,Z1542⟩,⟨Z2319,Z6555,Z2319,Z2319⟩,⟨(R u127 Z3255 127),(R Z7108 u10 10),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1800,(R Z5954 u68 68),Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R (R (R Z6731 u10 10) u68 68) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3503,(R Z7233 u82 82),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,(R Z7624 u116 116),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5509 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1957,(R Z6127 u10 10),Z1957,Z1957⟩,⟨Z2965,(R Z6907 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),Z4331,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1427,(R (R Z5676 u48 48) u112 112),Z1427,Z1427⟩,⟨Z2153,Z6307,Z2153,Z2153⟩,⟨(R u63 Z3137 63),Z7026,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4749 u76 76),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R Z1627 u24 24),(R (R Z5811 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2356,(R Z6592 u116 116),Z2356,Z2356⟩,⟨(R u127 Z3292 127),(R Z7128 u10 10),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5018 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1826,(R Z5995 u68 68),Z1826,Z1826⟩,⟨(R u113 Z2633 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,(R Z7253 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,Z7321,(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5098 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6818 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3817,(R Z7709 u116 116),Z275⟩,⟨Z1289,(R Z5550 u90 90),Z1289,Z1289⟩,⟨(R Z2028 u104 104),(R (R Z6159 u10 10) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3023 63),Z6937,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4522,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1495,(R Z5736 u106 106),Z1495,Z1495⟩,⟨Z2240,Z6459,Z2240,Z2240⟩,⟨Z3210,(R Z7055 u10 10),Z3210,Z3210⟩⟩,⟨⟨Z721,Z4863,Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5848 u48 48) u106 106) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z6671,Z2401,Z2401⟩,⟨Z3375,(R Z7173 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,Z7433,(R u1 Z42 1)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R (R Z5161 u48 48) u112 112),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z1917,Z6072,Z1917,Z1917⟩,⟨(R u127 Z2837 127),(R Z6852 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3879,(R Z7763 u116 116),(R u15 Z314 15)⟩,⟨Z1355,Z5587,Z1355,Z1355⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6196 u82 82),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3073,Z6974,Z3073,Z3073⟩⟩,⟨⟨(R Z591 u10 10),Z4617,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1512,(R (R (R Z5770 u48 48) u106 106) u112 112),Z1512,Z1512⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6524 u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7078 u10 10),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4895,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1763 u106 106),(R Z5882 u10 10),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6715 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3462,(R Z7196 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,Z7485,(R u65 Z129 65)⟩,⟨(R u88 Z1161 88),(R (R Z5469 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u54 Z1934 54),(R (R Z6102 u10 10) u82 82),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u49 Z2921 49),(R Z6892 u10 10),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z354,Z4046,Z354,Z354⟩,⟨Z1395,(R (R Z5643 u48 48) u112 112),Z1395,Z1395⟩,⟨(R Z2133 u106 106),(R (R Z6223 u82 82) u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3110,(R Z6998 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4714 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1550 u86 86),Z5793,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2338,Z6567,Z2338,Z2338⟩,⟨(R u127 Z3259 127),(R Z7113 u10 10),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4982 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,(R (R Z5960 u10 10) u68 68),Z1813,Z1813⟩,⟨(R u54 (R u49 Z2548 49) 54),(R (R Z6737 u10 10) u68 68),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3538,(R Z7238 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3763,Z7639,(R u65 Z226 65)⟩,⟨Z1235,(R Z5519 u90 90),Z1235,Z1235⟩,⟨(R Z1972 u104 104),(R Z6132 u10 10),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2978,(R Z6912 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),(R Z4402 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z5694 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2191,Z6318,Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z7033,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z705,(R Z4761 u106 106),Z705,Z705⟩,⟨(R Z1631 u24 24),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2366,Z6608,Z2366,Z2366⟩,⟨(R u127 Z3299 127),(R (R Z7134 u10 10) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,(R (R (R Z5025 u48 48) u76 76) u112 112),Z917,Z917⟩,⟨(R u40 Z1830 40),(R Z6008 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2645 u116 116),(R (R Z6759 u68 68) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3589,(R Z7260 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z7343,(R u65 Z24 65)⟩,⟨Z1064,(R (R (R Z5111 u48 48) u90 90) u112 112),Z1064,Z1064⟩,⟨Z1893,Z6052,Z1893,Z1893⟩,⟨(R u54 (R u22 Z2757 22) 54),(R Z6825 u68 68),(R u54 (R u22 Z2757 22) 54),(R u54 (R u22 Z2757 22) 54)⟩⟩,⟨⟨Z286,Z3848,Z7726,Z286⟩,⟨Z1295,(R Z5558 u90 90),Z1295,Z1295⟩,⟨(R u40 Z2034 40),(R Z6168 u10 10),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3037 63),Z6945,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4542,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z5747 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2245,(R Z6483 u116 116),Z2245,Z2245⟩,⟨Z3219,(R Z7062 u10 10),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),(R Z4869 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1734,Z5854,Z1734,Z1734⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6680 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3397,(R Z7180 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3691,Z7439,(R u65 Z70 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),(R (R Z5183 u48 48) u112 112),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z1922,Z6082,Z1922,Z1922⟩,⟨(R u127 Z2847 127),(R (R Z6875 u68 68) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,Z7790,(R u15 Z320 15)⟩,⟨Z1371,(R (R Z5604 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2095,(R Z6202 u82 82),Z2095,Z2095⟩,⟨Z3087,Z6981,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z5774,Z1516,Z1516⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6534,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7096 u10 10),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4900 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1786,Z5907,Z1786,Z1786⟩,⟨(R u113 Z2534 113),(R Z6720 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3488,(R Z7201 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z152,Z3727,Z7583,Z152⟩,⟨Z1168,(R (R Z5477 u48 48) u112 112),Z1168,Z1168⟩,⟨(R u54 (R u40 Z1938 40) 54),(R Z6108 u10 10),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u113 Z2946 113),(R Z6897 u10 10),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4110 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1401,Z5654,Z1401,Z1401⟩,⟨Z2138,Z6242,Z2138,Z2138⟩,⟨(R Z3119 u116 116),(R Z7006 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z680,Z4726,Z680,Z680⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2343,Z6572,Z2343,Z2343⟩,⟨Z3264,(R Z7118 u10 10),Z3264,Z3264⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5002 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1818,(R Z5966 u68 68),Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R (R Z6744 u10 10) u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,(R Z7243 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3771,Z7644,(R u65 Z237 65)⟩,⟨Z1247,(R (R (R Z5528 u48 48) u90 90) u112 112),Z1247,Z1247⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6138 u10 10),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2989,Z6917,Z2989,Z2989⟩⟩,⟨⟨Z455,(R Z4410 u90 90),Z455,Z455⟩,⟨Z1471,Z5708,Z1471,Z1471⟩,⟨Z2214,(R Z6339 u116 116),Z2214,Z2214⟩,⟨(R u127 Z3163 127),(R (R Z7040 u10 10) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z709,Z4808,Z709,Z709⟩,⟨(R u88 Z1647 88),Z5825,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2370 u48 48),(R Z6618 u116 116),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3319,(R (R Z7149 u10 10) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z5040 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,(R (R Z6019 u68 68) u116 116),Z1834,Z1834⟩,⟨(R Z2670 u20 20),(R Z6764 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,(R Z7268 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7283 u82 82),(R u1 Z5 1)⟩,⟨(R u84 Z951 84),(R Z5050 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1846,(R Z6030 u10 10),Z1846,Z1846⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z6784 u68 68),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩⟩,⟨⟨(R u22 Z255 22),Z3797,(R Z7679 u116 116),(R u22 Z255 22)⟩,⟨Z1277,(R Z5539 u90 90),Z1277,Z1277⟩,⟨Z2015,(R Z6148 u10 10),Z2015,Z2015⟩,⟨(R Z3013 u90 90),Z6924,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4454 u48 48) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1481,(R Z5718 u106 106),Z1481,Z1481⟩,⟨Z2224,Z6419,Z2224,Z2224⟩,⟨(R u54 Z3191 54),(R (R Z7045 u10 10) u82 82),(R u54 Z3191 54),(R u54 Z3191 54)⟩⟩,⟨⟨Z714,(R (R Z4834 u48 48) u112 112),Z714,Z714⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5833 u48 48) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2384,Z6655,Z2384,Z2384⟩,⟨Z3327,(R Z7162 u10 10),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,Z7387,(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),Z5138,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1900,Z6060,Z1900,Z1900⟩,⟨(R u54 (R u22 Z2771 22) 54),(R Z6838 u68 68),(R u54 (R u22 Z2771 22) 54),(R u54 (R u22 Z2771 22) 54)⟩⟩,⟨⟨(R Z296 u86 86),Z3863,(R Z7738 u116 116),(R Z296 u86 86)⟩,⟨Z1306,(R (R Z5571 u90 90) u106 106),Z1306,Z1306⟩,⟨(R u40 Z2043 40),(R Z6176 u82 82),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z3056 127),Z6966,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z574,(R (R Z4574 u48 48) u112 112),Z574,Z574⟩,⟨(R u22 Z1505 22),Z5758,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2256,Z6504,Z2256,Z2256⟩,⟨(R Z3227 u118 118),(R Z7070 u10 10),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z734 15),Z4877,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1751,(R (R Z5864 u48 48) u112 112),Z1751,Z1751⟩,⟨(R u49 Z2515 49),Z6699,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7187 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R Z7450 u116 116),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R Z5421 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u54 (R u40 Z1927 40) 54),Z6088,(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨Z2859,(R (R Z6884 u10 10) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3998,(R Z7841 u116 116),(R u79 Z340 79)⟩,⟨Z1387,(R (R Z5621 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2108,(R Z6212 u82 82),Z2108,Z2108⟩,⟨Z3095,Z6988,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4678 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R (R Z5783 u48 48) u112 112),Z1529,Z1529⟩,⟨Z2313,Z6547,Z2313,Z2313⟩,⟨(R u127 Z3252 127),(R (R Z7104 u10 10) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4966 u76 76) u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1797,(R Z5942 u116 116),Z1797,Z1797⟩,⟨Z2541,(R Z6727 u68 68),Z2541,Z2541⟩,⟨Z3496,(R (R Z7224 u82 82) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3739,Z7600,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5504 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u54 Z1943 54),(R Z6120 u10 10),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u113 Z2956 113),(R Z6904 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4178,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,Z5671,Z1413,Z1413⟩,⟨Z2147,Z6272,Z2147,Z2147⟩,⟨Z3124,Z7015,Z3124,Z3124⟩⟩,⟨⟨(R Z694 u10 10),(R (R Z4744 u76 76) u106 106),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5804,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2353,Z6587,Z2353,Z2353⟩,⟨(R u63 Z3271 63),(R Z7124 u10 10),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5014 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1823 40),(R Z5990 u68 68),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2598 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3566,(R Z7249 u82 82),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R Z7289 u82 82),(R u1 Z12 1)⟩,⟨Z969,(R Z5054 u76 76),Z969,Z969⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6035 u82 82),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u49 Z2719 49),(R Z6813 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z264 22),Z3811,Z7693,(R u22 Z264 22)⟩,⟨(R Z1285 u90 90),(R Z5546 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2024 u104 104),(R Z6155 u10 10),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6934,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4498 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1491,(R (R Z5728 u48 48) u112 112),Z1491,Z1491⟩,⟨Z2236,Z6446,Z2236,Z2236⟩,⟨(R u54 Z3197 54),(R (R (R Z7050 u10 10) u82 82) u116 116),(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z718,Z4857,Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6660,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3353,(R (R Z7167 u10 10) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7423,(R u1 Z38 1)⟩,⟨(R u22 Z1082 22),(R (R Z5153 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1911,Z6067,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R Z6845 u68 68) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z3873,(R Z7756 u116 116),Z300⟩,⟨(R Z1314 u10 10),(R (R (R Z5582 u48 48) u90 90) u112 112),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6191 u82 82),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3063 127),Z6971,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4606 u48 48) u112 112),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u22 Z1509 22),Z5765,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R Z2263 u48 48),Z6520,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u63 Z3233 63),(R Z7074 u10 10),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4889,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1760 u106 106),(R (R Z5870 u48 48) u112 112),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2526 113),(R Z6708 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,(R Z7192 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,Z7478,(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R (R Z5450 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1931,Z6098,Z1931,Z1931⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6889 u10 10),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1392,Z1392⟩,⟨Z2125,(R Z6219 u82 82),Z2125,Z2125⟩,⟨Z3101,Z6995,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),Z4698,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5788,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2326,(R Z6558 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3256 127),(R Z7109 u10 10),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4976 u76 76) u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5955 u68 68),Z1808,Z1808⟩,⟨(R u49 Z2545 49),(R (R Z6733 u10 10) u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7234 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3746,Z7626,(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5510 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1959,(R Z6128 u10 10),Z1959,Z1959⟩,⟨Z2968,(R Z6908 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4354 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1429 84),Z5679,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2159 u10 10),Z6310,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 Z3139 63),(R Z7028 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z702,(R Z4754 u90 90),Z702,Z702⟩,⟨(R Z1628 u24 24),(R (R Z5812 u48 48) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2357,Z6599,Z2357,Z2357⟩,⟨(R u127 Z3294 127),(R Z7131 u10 10),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u22 Z881 22),(R Z5019 u76 76),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1827,(R Z5998 u68 68),Z1827,Z1827⟩,⟨(R u113 Z2634 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R (R Z7254 u82 82) u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7331,(R u65 Z20 65)⟩,⟨(R u22 Z1025 22),(R Z5104 u90 90),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1885,Z6044,Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6819 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z277,Z3823,(R Z7720 u116 116),Z277⟩,⟨Z1290,(R (R Z5552 u90 90) u106 106),Z1290,Z1290⟩,⟨Z2029,(R (R Z6160 u10 10) u116 116),Z2029,Z2029⟩,⟨(R u63 Z3024 63),Z6941,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4534,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1496,(R Z5737 u106 106),Z1496,Z1496⟩,⟨Z2241,Z6474,Z2241,Z2241⟩,⟨Z3213,(R Z7056 u10 10),Z3213,Z3213⟩⟩,⟨⟨Z722,(R (R Z4864 u48 48) u112 112),Z722,Z722⟩,⟨Z1712,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6672,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,(R Z7177 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,Z7434,(R u1 Z45 1)⟩,⟨(R u54 (R u22 Z1086 22) 54),(R (R Z5168 u48 48) u112 112),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z1918,Z6078,Z1918,Z1918⟩,⟨(R u127 Z2840 127),(R (R Z6853 u68 68) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7767 u116 116),(R u15 Z315 15)⟩,⟨Z1364,Z5597,Z1364,Z1364⟩,⟨(R (R u40 Z2056 40) u48 48),(R Z6198 u82 82),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3082,Z6977,Z3082,Z3082⟩⟩,⟨⟨Z618,(R (R Z4634 u48 48) u112 112),Z618,Z618⟩,⟨Z1513,(R Z5771 u106 106),Z1513,Z1513⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6530,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3239 63),(R (R Z7079 u10 10) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4896,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,(R Z5883 u10 10),Z1765,Z1765⟩,⟨(R u113 Z2530 113),(R Z6716 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3463,(R Z7197 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z7487 u116 116),(R u65 Z130 65)⟩,⟨(R u88 Z1162 88),Z5471,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z1935 40),(R (R Z6103 u10 10) u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u49 Z2932 49),(R Z6893 u10 10),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4066 u76 76) u90 90),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1397,(R (R Z5647 u48 48) u112 112),Z1397,Z1397⟩,⟨(R Z2134 u106 106),(R (R Z6224 u82 82) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3113,Z7000,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4716 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5795,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2340,Z6568,Z2340,Z2340⟩,⟨(R u127 Z3260 127),(R Z7114 u10 10),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R (R Z5962 u68 68) u82 82),Z1814,Z1814⟩,⟨(R u49 Z2549 49),(R (R Z6738 u10 10) u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3539,(R Z7239 u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R Z7640 u116 116),(R u65 Z227 65)⟩,⟨Z1236,(R Z5521 u90 90),Z1236,Z1236⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6134 u10 10),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2981,(R Z6913 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4405 u48 48) u90 90) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R Z5702 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2192,Z6330,Z2192,Z2192⟩,⟨(R u127 Z3153 127),(R Z7035 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z706,Z4762,Z706,Z706⟩,⟨(R u88 Z1643 88),(R Z5820 u106 106),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2367,Z6611,Z2367,Z2367⟩,⟨(R Z3316 u112 112),(R Z7136 u10 10),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z934,(R Z5027 u76 76),Z934,Z934⟩,⟨(R u40 Z1831 40),(R Z6011 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2664,(R (R Z6760 u68 68) u82 82),Z2664,Z2664⟩,⟨Z3591,(R Z7261 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,Z7348,(R u65 Z25 65)⟩,⟨Z1065,(R Z5112 u90 90),Z1065,Z1065⟩,⟨Z1894,Z6054,Z1894,Z1894⟩,⟨(R u54 (R u22 Z2762 22) 54),(R (R Z6826 u68 68) u116 116),(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩⟩,⟨⟨Z288,Z3854,(R Z7727 u116 116),Z288⟩,⟨Z1297,(R (R (R Z5562 u48 48) u90 90) u112 112),Z1297,Z1297⟩,⟨(R u40 Z2036 40),(R Z6170 u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u127 Z3045 127),Z6959,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4550,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5748 u48 48) u112 112),Z1501,Z1501⟩,⟨Z2246,(R Z6484 u116 116),Z2246,Z2246⟩,⟨Z3222,(R Z7063 u10 10),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4870,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1735,(R (R Z5857 u48 48) u112 112),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6687,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3432,(R Z7182 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3692,Z7440,(R (R Z87 u68 68) u82 82)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R (R Z5187 u48 48) u112 112),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z1923,Z6083,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6877 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3885,(R Z7795 u116 116),(R u79 Z328 79)⟩,⟨Z1375,Z5606,Z1375,Z1375⟩,⟨Z2096,(R Z6203 u82 82),Z2096,Z2096⟩,⟨Z3091,Z6982,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1517 22),(R (R Z5775 u48 48) u112 112),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2295,Z6535,Z2295,Z2295⟩,⟨(R u127 Z3248 127),(R Z7097 u10 10),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4901,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1787,Z5911,Z1787,Z1787⟩,⟨(R u113 Z2536 113),(R Z6721 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,(R Z7215 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3729,Z7584,Z159⟩,⟨Z1171,(R (R Z5484 u48 48) u112 112),Z1171,Z1171⟩,⟨(R u40 Z1939 40),(R Z6110 u10 10),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u113 Z2947 113),(R (R Z6898 u10 10) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4118 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1404,(R Z5656 u106 106),Z1404,Z1404⟩,⟨Z2139,Z6250,Z2139,Z2139⟩,⟨Z3120,Z7008,Z3120,Z3120⟩⟩,⟨⟨Z686,Z4730,Z686,Z686⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5800 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2344,Z6578,Z2344,Z2344⟩,⟨(R u63 Z3265 63),(R Z7119 u10 10),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z811,(R Z5003 u76 76),Z811,Z811⟩,⟨(R u40 Z1819 40),(R Z5970 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z6745 u10 10) u68 68) u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3559,(R Z7244 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3773,(R Z7649 u116 116),(R u65 Z238 65)⟩,⟨Z1259,(R Z5532 u90 90),Z1259,Z1259⟩,⟨Z1977,(R Z6139 u10 10),Z1977,Z1977⟩,⟨Z2990,Z6919,Z2990,Z2990⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4418 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1473,(R Z5710 u106 106),Z1473,Z1473⟩,⟨Z2217,(R Z6340 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R (R Z7041 u10 10) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z710,(R (R Z4809 u48 48) u112 112),Z710,Z710⟩,⟨(R u88 Z1649 88),(R (R Z5828 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2372 u48 48),(R Z6619 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3320,(R Z7151 u10 10),Z3320,Z3320⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z5041 u76 76) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1835 40),(R (R Z6020 u68 68) u116 116),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2671 u20 20),(R Z6768 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,(R (R Z7269 u82 82) u116 116),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3618,(R (R Z7284 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z952 84),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6031 u10 10),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R (R Z6790 u68 68) u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩⟩,⟨⟨(R u22 Z261 22),Z3799,Z7684,(R u22 Z261 22)⟩,⟨Z1280,(R Z5540 u90 90),Z1280,Z1280⟩,⟨Z2016,(R Z6151 u10 10),Z2016,Z2016⟩,⟨(R (R Z3014 u90 90) u106 106),Z6927,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4458,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1482,(R (R Z5721 u48 48) u112 112),Z1482,Z1482⟩,⟨Z2229,Z6431,Z2229,Z2229⟩,⟨Z3193,(R (R Z7047 u10 10) u82 82),Z3193,Z3193⟩⟩,⟨⟨Z715,(R (R Z4845 u48 48) u112 112),Z715,Z715⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5834 u48 48) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2394,Z6656,Z2394,Z2394⟩,⟨Z3328,(R Z7163 u10 10),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,Z7412,(R u65 Z34 65)⟩,⟨(R Z1074 u86 86),(R (R Z5144 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1901,Z6062,Z1901,Z1901⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z6839 u68 68),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩⟩,⟨⟨(R Z297 u86 86),Z3864,Z7743,(R Z297 u86 86)⟩,⟨(R Z1309 u10 10),(R (R (R Z5573 u48 48) u90 90) u112 112),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨(R u40 Z2046 40),(R Z6182 u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3057 127),Z6967,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z583,(R (R Z4575 u48 48) u112 112),Z583,Z583⟩,⟨Z1506,Z5759,Z1506,Z1506⟩,⟨Z2257,Z6510,Z2257,Z2257⟩,⟨(R Z3228 u118 118),(R Z7071 u10 10),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4878,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1754,(R (R Z5865 u48 48) u112 112),Z1754,Z1754⟩,⟨(R u49 Z2520 49),Z6700,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3452,(R Z7189 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,Z7455,(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R (R Z5424 u90 90) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1928 40),(R Z6090 u116 116),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z6885 u10 10),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,Z7845,(R u79 Z341 79)⟩,⟨Z1388,Z5623,Z1388,Z1388⟩,⟨Z2109,(R Z6214 u82 82),Z2109,Z2109⟩,⟨Z3096,(R Z6989 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4680 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1530,(R (R Z5784 u48 48) u112 112),Z1530,Z1530⟩,⟨Z2317,Z6548,Z2317,Z2317⟩,⟨(R u127 Z3253 127),(R Z7106 u10 10),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4968 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1798,(R Z5943 u116 116),Z1798,Z1798⟩,⟨(R u54 (R u49 Z2542 49) 54),(R (R Z6728 u68 68) u116 116),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3498,(R Z7226 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3742,(R Z7602 u116 116),Z194⟩,⟨(R u88 Z1216 88),(R (R Z5505 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u54 Z1944 54),(R Z6122 u10 10),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u113 Z2958 113),(R Z6905 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1419 u20 20),(R Z5673 u106 106),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2148,(R Z6282 u116 116),Z2148,Z2148⟩,⟨(R u63 Z3127 63),Z7022,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z695,(R Z4746 u76 76),Z695,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5807 u48 48) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2354,(R Z6590 u116 116),Z2354,Z2354⟩,⟨(R u63 Z3273 63),(R (R Z7125 u10 10) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5015 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1824 40),(R Z5991 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2610 49),(R (R Z6752 u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3569,(R Z7251 u82 82),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7291 u82 82) u116 116),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5056 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6036 u82 82),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3813,(R Z7694 u116 116),(R u22 Z267 22)⟩,⟨(R Z1286 u90 90),(R (R (R Z5547 u48 48) u90 90) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2025 u104 104),(R Z6156 u10 10),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,Z6935,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),Z4502,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1492,(R Z5732 u106 106),Z1492,Z1492⟩,⟨Z2237,Z6455,Z2237,Z2237⟩,⟨Z3200,(R (R Z7052 u10 10) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z719,Z4859,Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5845 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2398 u112 112),(R Z6663 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3357,(R Z7169 u10 10),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7429,(R u1 Z39 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z5155,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨Z1912,Z6070,Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R Z6850 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,Z7759,(R u15 Z308 15)⟩,⟨Z1341,(R (R (R Z5583 u48 48) u90 90) u112 112),Z1341,Z1341⟩,⟨(R u40 Z2053 40),(R Z6192 u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3068,Z6972,Z3068,Z3068⟩⟩,⟨⟨(R Z589 u10 10),(R (R Z4608 u48 48) u112 112),(R Z589 u10 10),(R Z589 u10 10)⟩,⟨Z1510,(R Z5768 u106 106),Z1510,Z1510⟩,⟨Z2276,(R Z6522 u116 116),Z2276,Z2276⟩,⟨(R u63 Z3235 63),(R Z7076 u10 10),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4890 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1761,(R (R Z5871 u48 48) u112 112),Z1761,Z1761⟩,⟨(R u113 Z2527 113),(R (R Z6713 u10 10) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,(R Z7193 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,Z7479,(R u65 Z127 65)⟩,⟨(R u88 Z1158 88),(R (R Z5460 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u54 Z1932 54),Z6099,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2912,(R Z6890 u10 10),Z2912,Z2912⟩⟩,⟨⟨Z349,Z4042,Z349,Z349⟩,⟨Z1393,(R Z5636 u106 106),Z1393,Z1393⟩,⟨(R Z2130 u106 106),(R Z6220 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3107,Z6996,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z657 79),Z4706,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5789 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2327,(R Z6559 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3257 127),(R Z7110 u10 10),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4977 u76 76) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R (R Z5958 u10 10) u68 68),Z1809,Z1809⟩,⟨(R u54 (R u49 Z2546 49) 54),(R (R Z6735 u10 10) u68 68),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3528,(R (R Z7235 u82 82) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3747,Z7629,(R u65 Z221 65)⟩,⟨(R u88 Z1228 88),(R (R Z5514 u90 90) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1968,(R Z6130 u10 10),Z1968,Z1968⟩,⟨Z2969,(R Z6909 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z441 65),(R Z4370 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1438 84),(R (R Z5683 u48 48) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2160 u10 10),Z6311,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u63 Z3140 63),Z7030,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z703,Z4757,Z703,Z703⟩,⟨Z1629,(R (R Z5813 u48 48) u112 112),Z1629,Z1629⟩,⟨Z2358,Z6600,Z2358,Z2358⟩,⟨(R u127 Z3295 127),(R Z7132 u10 10),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u22 Z882 22),(R (R Z5022 u76 76) u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1828,(R Z5999 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2635 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R Z7256 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,Z7332,(R u65 Z21 65)⟩,⟨Z1037,(R Z5105 u90 90),Z1037,Z1037⟩,⟨Z1886,Z6050,Z1886,Z1886⟩,⟨(R u113 Z2745 113),(R Z6820 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z282,Z3830,Z7723,Z282⟩,⟨Z1292,(R Z5553 u90 90),Z1292,Z1292⟩,⟨(R u40 Z2031 40),(R Z6166 u10 10),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z3025 63),Z6942,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4538 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1497,(R (R Z5739 u48 48) u112 112),Z1497,Z1497⟩,⟨Z2242,Z6476,Z2242,Z2242⟩,⟨Z3215,(R Z7057 u10 10),Z3215,Z3215⟩⟩,⟨⟨Z723,Z4866,Z723,Z723⟩,⟨Z1723,(R Z5850 u106 106),Z1723,Z1723⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6675,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3380,(R Z7178 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3689,Z7435,(R u65 Z66 65)⟩,⟨(R u22 Z1093 22),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1919,Z6079,Z1919,Z1919⟩,⟨(R u127 Z2841 127),(R Z6855 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R Z7784 u116 116),(R u15 Z317 15)⟩,⟨Z1369,Z5599,Z1369,Z1369⟩,⟨Z2083,(R Z6199 u82 82),Z2083,Z2083⟩,⟨Z3085,Z6978,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4636 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u22 Z1514 22),(R Z5772 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6531,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3241 63),(R Z7081 u10 10),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4898 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,Z5895,Z1782,Z1782⟩,⟨(R u113 Z2531 113),(R Z6718 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,(R Z7198 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3725,Z7567,(R Z139 u68 68)⟩,⟨(R u88 Z1165 88),Z5472,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R (R Z6104 u10 10) u82 82),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u113 Z2940 113),(R Z6895 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z364,(R (R Z4094 u76 76) u106 106),Z364,Z364⟩,⟨Z1398,(R (R Z5648 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2135,(R Z6230 u82 82),Z2135,Z2135⟩,⟨Z3116,Z7001,Z3116,Z3116⟩⟩,⟨⟨Z669,(R (R Z4718 u48 48) u112 112),Z669,Z669⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5797 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2341,Z6570,Z2341,Z2341⟩,⟨(R u127 Z3261 127),(R (R Z7115 u10 10) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4989 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1815,(R (R Z5963 u68 68) u82 82),Z1815,Z1815⟩,⟨(R u49 Z2550 49),(R (R Z6742 u10 10) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3540,(R Z7240 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3767,Z7642,(R u65 Z232 65)⟩,⟨Z1238,(R Z5522 u90 90),Z1238,Z1238⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6135 u10 10),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2984,(R (R Z6914 u82 82) u116 116),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4406 u48 48) u90 90) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1469,(R (R Z5703 u48 48) u112 112),Z1469,Z1469⟩,⟨Z2210,Z6331,Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R (R Z7037 u10 10) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z707,Z4763,Z707,Z707⟩,⟨Z1645,Z5823,Z1645,Z1645⟩,⟨Z2368,Z6615,Z2368,Z2368⟩,⟨Z3317,(R Z7144 u10 10),Z3317,Z3317⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5032 u48 48) u76 76) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1832,(R Z6015 u68 68),Z1832,Z1832⟩,⟨Z2668,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2668,Z2668⟩,⟨Z3593,(R (R Z7262 u82 82) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,Z7352,(R u65 Z26 65)⟩,⟨Z1069,(R (R Z5123 u48 48) u112 112),Z1069,Z1069⟩,⟨Z1896,Z6056,Z1896,Z1896⟩,⟨(R u54 Z2767 54),(R Z6829 u68 68),(R u54 Z2767 54),(R u54 Z2767 54)⟩⟩,⟨⟨Z291,Z3858,Z7729,Z291⟩,⟨Z1299,(R (R Z5567 u90 90) u106 106),Z1299,Z1299⟩,⟨(R u40 Z2037 40),(R Z6172 u82 82),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3049 127),Z6960,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4554,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1502 22),(R (R Z5749 u48 48) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2250,Z6494,Z2250,Z2250⟩,⟨(R Z3224 u118 118),(R Z7064 u10 10),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),Z4871,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1736,(R (R Z5858 u48 48) u112 112),Z1736,Z1736⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6688,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3434,(R Z7183 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3694,(R Z7441 u116 116),Z88⟩,⟨(R (R u22 Z1097 22) u24 24),(R (R Z5188 u48 48) u112 112),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z1924,Z6084,Z1924,Z1924⟩,⟨(R u127 Z2850 127),(R (R Z6878 u68 68) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3886,Z7808,(R u79 Z331 79)⟩,⟨Z1377,(R Z5610 u106 106),Z1377,Z1377⟩,⟨Z2102,(R Z6204 u82 82),Z2102,Z2102⟩,⟨Z3092,Z6983,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u22 Z1518 22),Z5777,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2300,Z6536,Z2300,Z2300⟩,⟨(R u127 Z3249 127),(R Z7098 u10 10),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1788,Z5915,Z1788,Z1788⟩,⟨(R u113 Z2537 113),(R Z6722 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3491,(R Z7216 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3735,(R Z7585 u116 116),(R Z164 u20 20)⟩,⟨Z1181,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1181,Z1181⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6111 u10 10),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u113 Z2952 113),(R Z6900 u10 10),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4142,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1406,(R (R Z5659 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2141,Z6255,Z2141,Z2141⟩,⟨(R Z3121 u116 116),Z7011,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z691,Z691⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5801 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2345,Z6579,Z2345,Z2345⟩,⟨(R u63 Z3266 63),(R Z7120 u10 10),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1820,(R Z5978 u68 68),Z1820,Z1820⟩,⟨Z2594,(R (R Z6747 u10 10) u68 68),Z2594,Z2594⟩,⟨Z3561,(R (R Z7245 u82 82) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3793,Z7655,(R u65 Z239 65)⟩,⟨Z1260,(R Z5533 u90 90),Z1260,Z1260⟩,⟨(R u40 Z1978 40),(R Z6140 u10 10),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2992,Z6921,Z2992,Z2992⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4426,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1478,(R (R Z5713 u48 48) u112 112),Z1478,Z1478⟩,⟨Z2218,Z6346,Z2218,Z2218⟩,⟨(R u127 Z3165 127),(R (R Z7042 u10 10) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z711,(R Z4815 u90 90),Z711,Z711⟩,⟨(R u88 Z1650 88),Z5829,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2374 u48 48),(R Z6620 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨Z3324,(R Z7158 u10 10),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1836 40),(R Z6026 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R Z2672 u20 20),(R Z6781 u68 68),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3613,(R Z7278 u82 82),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38931 ok38931)
