import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s30481 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135007172595253302) (lf 57349) (lf 57349)) (node (lf 1053937981793255562) (lf 136354072559706) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1513271052682756168) (lf 846770192460890120) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 113643749955258445950943288) (lf 972875383026942002) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 81000833945388945089052676) (lf 8855419019271705673744) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1499191) (lf 1004421473555382284) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 6272640659568023879692) (lf 48933972287513) (lf 48933972287513)) (lf 2056415)) (node (node (lf 3691192343) (lf 9150666010240467468316) (lf 3691192343) (lf 3691192343)) (node (lf 12685107357) (lf 1004421475300212774) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 7969759133148945661972) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 270351) (lf 1116998268757901376) (lf 270351) (lf 270351)) (node (lf 57729259986953) (lf 990907373118521426) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 103361072824356) (lf 16040943823) (lf 16040943823)) (lf 3293533))) (node (node (node (lf 1335443) (lf 981897979403911246) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852390) (lf 81370235961352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 1098979471933243400) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315055288) (lf 972878681561825336) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5301739535) (lf 918839882200645656) (lf 5301739535) (lf 5301739535)) (node (lf 9076653868811560468630) (lf 846758100181942292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 801717706465624076) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 17249050817)) (node (node (lf 84628054252200188107210760) (lf 864791189650931766) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1581121) (lf 972875382422962226) (lf 1581121) (lf 1581121)) (node (lf 827429) (lf 7969840197942238478356) (lf 827429) (lf 827429)) (lf 3359035)) (node (node (lf 1237135) (lf 119860189937736) (lf 1237135) (lf 1237135)) (node (lf 113813212455051) (lf 1098999263142862940) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443662547) (lf 118754235842596) (lf 16443662547) (lf 16443662547)) (lf 3195245))) (node (node (node (lf 4764803079) (lf 1135043456478969976) (lf 4764803079) (lf 4764803079)) (node (lf 1974465) (lf 118753631862792) (lf 1974465) (lf 1974465)) (node (lf 64327403610133) (lf 1098993765584617480) (lf 64327403610133) (lf 64327403610133)) (node (lf 8658067549) (lf 972886378143219782) (lf 8658067549) (lf 8658067549))) (node (node (lf 10035172900632860393480) (lf 136347495596056) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 2039993) (lf 105014769303588) (lf 2039993) (lf 2039993)) (node (lf 51133398229021) (lf 7969885229540465754124) (lf 51133398229021) (lf 51133398229021)) (lf 3227913)) (node (node (lf 8043618171440365453450) (lf 131953610063926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369609417) (lf 1004413780195098684) (lf 15369609417) (lf 15369609417)) (node (lf 108807751488355205487820872) (lf 891803990382395428) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3342663)) (node (node (lf 105563922071696) (lf 119860458373196) (lf 105563922071696) (lf 105563922071696)) (node (lf 5167996941) (lf 990868890009567240) (lf 5167996941) (lf 5167996941)) (node (lf 13724936101522781798484) (lf 9002902911963730853926) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3187075))) (node (node (node (lf 5033287691) (lf 8043681215233716191248) (lf 5033287691) (lf 5033287691)) (node (lf 8929061901273685835922) (lf 1004393985764278284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 7969660049559096819724) (lf 135804116164807) (lf 135804116164807)) (lf 1139548161054572732)) (node (node (lf 14161207443) (lf 7600923335263932383260) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 118753631862820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763637916) (lf 846758097832935444) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3440925)) (node (node (lf 103914654638229) (lf 117660227125306) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486189767) (lf 108858631249990) (lf 127007486189767) (lf 127007486189767)) (node (lf 1024107) (lf 891810587452260388) (lf 1024107) (lf 1024107)) (lf 3277139)) (node (node (lf 11745419399) (lf 136353267253326) (lf 11745419399) (lf 11745419399)) (node (lf 131405532684431) (lf 97859890610184) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 7453331375972059414570) (lf 16712130791) (lf 16712130791)) (lf 10939432984)))) (node (node (node (node (lf 155655) (lf 1135009371618508858) (lf 155655) (lf 155655)) (node (lf 2885984269) (lf 138555109113976) (lf 2885984269) (lf 2885984269)) (node (lf 1513271052682723344) (lf 990885382684229640) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 113643749955257345633878072) (lf 7969840217733447778360) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 86321394720901) (lf 85767544340504) (lf 86321394720901) (lf 86321394720901)) (node (lf 93696104730989123407855638) (lf 76972794044428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 7969741114352389636108) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2023615)) (node (node (lf 14429642899) (lf 112161863598126) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 891817740988891178) (lf 16980123837) (lf 16980123837)) (node (lf 1925351) (lf 7969795161945964691476) (lf 1925351) (lf 1925351)) (lf 3408175)) (node (node (lf 778267) (lf 136352327729216) (lf 778267) (lf 778267)) (node (lf 57730333745161) (lf 1098993765584724050) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040714415) (lf 990900775847247908) (lf 16040714415) (lf 16040714415)) (lf 3195235))) (node (node (node (lf 1409359877) (lf 119857706909780) (lf 1409359877) (lf 1409359877)) (node (lf 11745452175) (lf 14965571592) (lf 11745452175) (lf 11745452175)) (node (lf 119861130453138) (lf 972880879511109640) (lf 119861130453138) (lf 119861130453138)) (node (lf 8389615675) (lf 891816087292264508) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 918844280247222296) (lf 9731956871) (lf 9731956871)) (node (lf 66524279136281) (lf 945837291984273428) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855819) (lf 7453313345080875483148) (lf 138003407855819) (lf 138003407855819)) (lf 1157563659344281792)) (node (node (lf 6107144219) (lf 9150485880549023481910) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 122607492726834) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 909808495569223700) (lf 7449944167) (lf 7449944167)) (lf 3350935)) (node (node (lf 1826959) (lf 138551887888456) (lf 1826959) (lf 1826959)) (node (lf 129207314800843) (lf 134155384815720) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315731) (lf 134148204068900) (lf 16846315731) (lf 16846315731)) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1116971880478343184) (lf 11208417415) (lf 11208417415)) (node (lf 11289668611578869858322) (lf 12818645000) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12544308438262711230484) (lf 120953259130888) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 8389369917) (lf 8117540285406610391122) (lf 8389369917) (lf 8389369917))) (node (node (lf 1204243) (lf 1135026961187029016) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665754) (lf 122607894986788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 909804097522712588) (lf 68725718556701) (lf 68725718556701)) (lf 3457297)) (node (node (lf 51131384569869) (lf 7527136375461634375738) (lf 51131384569869) (lf 51131384569869)) (node (lf 15302492360) (lf 103361073111100) (lf 15302492360) (lf 15302492360)) (node (lf 13282196226605860044872) (lf 91266444738596) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3260747)) (node (node (lf 352291) (lf 138552156323916) (lf 352291) (lf 352291)) (node (lf 14832738507) (lf 747678904554258440) (lf 14832738507) (lf 14832738507)) (node (lf 16980549875) (lf 9002983976757023670310) (lf 16980549875) (lf 16980549875)) (lf 3416479))) (node (node (node (lf 11476770955) (lf 7896125277042280857616) (lf 11476770955) (lf 11476770955)) (node (lf 12685041813) (lf 1004403881369075724) (lf 12685041813) (lf 12685041813)) (node (lf 8191327264458147414166) (lf 747674506507878412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056863)) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738222026781) (lf 122610311200804) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 972858889278357524) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 121508719763613) (lf 138550948364346) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 1004418179181199434) (lf 127008023109831) (lf 127008023109831)) (node (lf 925773) (lf 846777889042399268) (lf 925773) (lf 925773)) (lf 3424597)) (node (node (lf 15503515783) (lf 14630469716) (lf 15503515783) (lf 15503515783)) (node (lf 1071978770998018190) (lf 111055640756232) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880247) (lf 8117459198623085019178) (lf 16577880247) (lf 16577880247)) (lf 837759151358033948)))) (node (node (node (node (lf 1138821) (lf 12886237248) (lf 1138821) (lf 1138821)) (node (lf 352269) (lf 105015709261880) (lf 352269) (lf 352269)) (node (lf 63227757764691) (lf 97863514603528) (lf 63227757764691) (lf 63227757764691)) (node (lf 141303956283609) (lf 7969885253729721565240) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 702640716170477700) (lf 918834384642424856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 100617327796375) (lf 1099000914021089292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564376776) (lf 6936741460621285212172) (lf 14564376776) (lf 14564376776)) (lf 2105473)) (node (node (lf 963870385950048390) (lf 131953073193006) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 972870984376451114) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 7305739396888977145876) (lf 1925283) (lf 1925283)) (lf 3195187)) (node (node (lf 1319063) (lf 8855355999663247949896) (lf 1319063) (lf 1319063)) (node (lf 50032947060747) (lf 118760074444888) (lf 50032947060747) (lf 50032947060747)) (node (lf 8657969257) (lf 990902974870536228) (lf 8657969257) (lf 8657969257)) (lf 3342691))) (node (node (node (lf 2483200005) (lf 14631067738) (lf 2483200005) (lf 2483200005)) (node (lf 96218744414351) (lf 108864469516296) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076883) (lf 945864778902454280) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599003) (lf 8117540273311982485564) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222791) (lf 1135017065582231576) (lf 11745222791) (lf 11745222791)) (node (lf 1405189058732695576) (lf 990873288258060308) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 9224371956933029675162) (lf 828739304229896204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3219847)) (node (node (lf 10537361547) (lf 113261912113206) (lf 10537361547) (lf 10537361547)) (node (lf 17248559293) (lf 1004418177973239864) (lf 17248559293) (lf 17248559293)) (node (lf 6912794663) (lf 9002956945263654748180) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 2214830097) (lf 963882476215369804) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398221003) (lf 765688905285599240) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007157) (lf 9002812839971183280166) (lf 2007157) (lf 2007157)) (lf 3309941))) (node (node (node (lf 13745036271623) (lf 85771570872336) (lf 13745036271623) (lf 13745036271623)) (node (lf 12550856883) (lf 134155384815624) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 6124985642184786214924) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067049149) (lf 990910672257384536) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5570207763) (lf 100066027552796) (lf 5570207763) (lf 5570207763)) (node (lf 103916399583387) (lf 108858027065380) (lf 103916399583387) (lf 103916399583387)) (node (lf 12839492372788570325020) (lf 972854492306014220) (lf 12839492372788570325020) (lf 12839492372788570325020)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15302492292) (lf 909835982755938374) (lf 15302492292) (lf 15302492292)) (node (lf 876587) (lf 891806189405683748) (lf 876587) (lf 876587)) (lf 3178833)) (node (node (lf 1466531) (lf 1080977167783460942) (lf 1466531) (lf 1466531)) (node (lf 120960038027404) (lf 846758097832804360) (lf 120960038027404) (lf 120960038027404)) (node (lf 16980549861) (lf 801734199140040746) (lf 16980549861) (lf 16980549861)) (lf 3506559))) (node (node (node (lf 11476885643) (lf 7896134284241535614992) (lf 11476885643) (lf 11476885643)) (node (lf 16443220153) (lf 1004411577950584844) (lf 16443220153) (lf 16443220153)) (node (lf 1777753) (lf 846753699786424332) (lf 1777753) (lf 1777753)) (lf 115457138689183988937637950)) (node (node (lf 46730922074117) (lf 112160655638556) (lf 46730922074117) (lf 46730922074117)) (node (lf 68723570860061) (lf 134148203995172) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 6789149498030877360148) (lf 1827031) (lf 1827031)) (lf 3490079)) (node (node (lf 121508719730829) (lf 109964048269376) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035941177416278150) (lf 1004423676739420234) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7584211023) (lf 990893079265738788) (lf 7584211023) (lf 7584211023)) (lf 3178841)) (node (node (lf 1400875) (lf 16643981396) (lf 1400875) (lf 1400875)) (node (lf 5302231057) (lf 6979616776) (lf 5302231057) (lf 5302231057)) (node (lf 9150697582724241866934) (lf 8117540263416377835562) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981874339434151964)))) (node (node (node (node (lf 1204359) (lf 1080973872671359048) (lf 1204359) (lf 1204359)) (node (lf 499725) (lf 105012755791880) (lf 499725) (lf 499725)) (node (lf 102157552558725185994768402) (lf 909828284765110280) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153058410315284696) (lf 8117477220718175928376) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 918820095354028164) (lf 864793387331960856) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 7010591510958326464662) (lf 1004393986301149204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776136) (lf 765688909446594572) (lf 16644776136) (lf 16644776136)) (lf 8658034753)) (node (node (lf 48929945329673) (lf 102266795671606) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 1098983323848310826) (lf 1581247) (lf 1581247)) (node (lf 860261) (lf 828743702276407316) (lf 860261) (lf 860261)) (lf 3424567)) (node (node (lf 1269911) (lf 13422461000) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 1098997064119607384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 990907372917112868) (lf 7852679219) (lf 7852679219)) (lf 3260777))) (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (node (lf 1581231) (lf 111057050353672) (lf 1581231) (lf 1581231)) (node (lf 51132995624981) (lf 1098987168514752520) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250203) (lf 9003002003250161090620) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187857) (lf 13690830872) (lf 1187857) (lf 1187857)) (node (lf 136902151184567) (lf 1098959680724262932) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398294605) (lf 7969840193544191967244) (lf 51133398294605) (lf 51133398294605)) (lf 3318163)) (node (node (lf 14698111123) (lf 1116992771199762486) (lf 14698111123) (lf 14698111123)) (node (lf 9445602264933595545760) (lf 105015709335608) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 9003001981259928535060) (lf 16577781927) (lf 16577781927)) (lf 3211591)) (node (node (lf 4362346513) (lf 1135019264605585484) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212746) (lf 891789696731021320) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 112434676557187077582389332) (lf 8117414160427787976742) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3424633))) (node (node (node (lf 9740205143287027277830) (lf 100065222246416) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 16308986035) (lf 105012755988492) (lf 16308986035) (lf 16308986035)) (node (lf 119311441748119) (lf 6936642381429482881036) (lf 119311441748119) (lf 119311441748119)) (lf 1153060609606975708)) (node (node (lf 10403094675) (lf 8855274910680699322396) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 122609103093796) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103053652125) (lf 747678904554389524) (lf 139103053652125) (lf 139103053652125)) (lf 3424537)) (node (node (lf 103914386186381) (lf 9298077849736501100602) (lf 103914386186381) (lf 103914386186381)) (node (lf 98530627489893313900199942) (lf 972886383981690950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 990885382684229668) (lf 16846250187) (lf 16846250187)) (lf 3293521)) (node (node (lf 56628540137479) (lf 119860592590926) (lf 56628540137479) (lf 56628540137479)) (node (lf 100949364644899552838074382) (lf 81370839941128) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147479) (lf 8117396148228301717546) (lf 8121147479) (lf 8121147479)) (lf 864780748316999696))) (node (node (node (lf 1946296333) (lf 9664364560) (lf 1946296333) (lf 1946296333)) (node (lf 134153036562610) (lf 945832893937762316) (lf 134153036562610) (lf 134153036562610)) (node (lf 66526426882121) (lf 972854491231846412) (lf 66526426882121) (lf 66526426882121)) (lf 2105567)) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 8389107741) (lf 1004403883113906214) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 9002758786880050085908) (lf 876647) (lf 876647)) (lf 3260709)) (node (node (lf 8117414157133615939724) (lf 9150503900445091135552) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047028807) (lf 1098989367538212938) (lf 7047028807) (lf 7047028807)) (node (lf 16175194347) (lf 909830483788398628) (lf 16175194347) (lf 16175194347)) (lf 3178845)) (node (node (lf 129204361715851) (lf 131955757547606) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583932489) (lf 972868784883023880) (lf 7583932489) (lf 7583932489)) (node (lf 66528306077785) (lf 1098971775352242218) (lf 66528306077785) (lf 66528306077785)) (lf 11678277678))))) (node (node (node (node (node (lf 90117) (lf 864793393975787578) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 138553095848026) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1513252360850833424) (lf 891806189405683720) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 113643749955258445950812216) (lf 1098976173398753330) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321394720907) (lf 131951059927056) (lf 86321394720907) (lf 86321394720907)) (node (lf 31339772796967) (lf 990868890211549196) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426865689) (lf 6936723446222775697420) (lf 66526426865689) (lf 66526426865689)) (lf 2056383)) (node (node (lf 5838675991) (lf 100067235512366) (lf 5838675991) (lf 5838675991)) (node (lf 16980091067) (lf 1004423674323501094) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 8117333085738890510356) (lf 1925349) (lf 1925349)) (lf 3260711)) (node (node (lf 778273) (lf 117660629778496) (lf 778273) (lf 778273)) (node (lf 7047159881) (lf 1004423677276291154) (lf 7047159881) (lf 7047159881)) (node (lf 16040943791) (lf 1098981670956531748) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 729663413244969092) (lf 13825761358) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11142328850567594852366) (lf 122605478772744) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 891816085010481160) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410180837560) (lf 990893080071340088) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3154239495) (lf 981890277923356696) (lf 3154239495) (lf 3154239495)) (node (lf 1515577) (lf 891794096455729172) (lf 1515577) (lf 1515577)) (node (lf 121510733439179) (lf 9002812825677532119052) (lf 121510733439179) (lf 121510733439179)) (lf 17249018097)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 1004421476105519154) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 8117414150532183326740) (lf 7852564517) (lf 7852564517)) (lf 3391803)) (node (node (lf 1564823) (lf 8855419050058031251528) (lf 1564823) (lf 1564823)) (node (lf 129207314784459) (lf 1099000919389798492) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662515) (lf 1098997064119549988) (lf 16443662515) (lf 16443662515)) (lf 3244397))) (node (node (node (lf 4765048839) (lf 900799095143333904) (lf 4765048839) (lf 4765048839)) (node (lf 1974417) (lf 122610042732552) (lf 1974417) (lf 1974417)) (node (lf 64327672045589) (lf 990910671452045320) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389566557) (lf 1098987168515031110) (lf 8389566557) (lf 8389566557))) (node (node (lf 9731956877) (lf 138546787287064) (lf 9731956877) (lf 9731956877)) (node (lf 16711688377) (lf 122606955348004) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 891789699013197836) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 1286173) (lf 136351656640566) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 1004418178241675324) (lf 13758963845) (lf 13758963845)) (node (lf 13282196226605860044900) (lf 909818389160312868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3162443)) (node (node (lf 1335331) (lf 8855419052257054507084) (lf 1335331) (lf 1335331)) (node (lf 761933) (lf 76972793364488) (lf 761933) (lf 761933)) (node (lf 13724936103172250566740) (lf 7969903258232626429990) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3219847))) (node (node (node (lf 5033517067) (lf 109960827043856) (lf 5033517067) (lf 5033517067)) (node (lf 12685090995) (lf 860280996711710732) (lf 12685090995) (lf 12685090995)) (node (lf 118211661586583) (lf 8117234002149041668108) (lf 118211661586583) (lf 118211661586583)) (lf 1153060609204125884)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 122610042732580) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135028616763637916) (lf 891794094777729044) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3473693)) (node (node (lf 121506840682645) (lf 119859250413626) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 122608834904134) (lf 113812943986823) (lf 113812943986823)) (node (lf 925797) (lf 972875381952888868) (lf 925797) (lf 925797)) (lf 3293523)) (node (node (lf 15503581351) (lf 138552290541646) (lf 15503581351) (lf 15503581351)) (node (lf 1071978770998051014) (lf 101158828146696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130775) (lf 7969840210036866383914) (lf 16712130775) (lf 16712130775)) (lf 119857706909720)))) (node (node (node (node (lf 155659) (lf 927847087293972544) (lf 155659) (lf 155659)) (node (lf 352293) (lf 105013293342740) (lf 352293) (lf 352293)) (node (lf 1513271052548505616) (lf 93465468026888) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 136905775554777) (lf 8117414170323392626744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 112709673787525) (lf 10469212184) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730989123407757334) (lf 122604942589964) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691900403601495359512) (lf 747674510937079820) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 1958111)) (node (node (lf 12282159239) (lf 113261375242286) (lf 12282159239) (lf 12282159239)) (node (lf 139101174472861) (lf 1004411579963850794) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 801722104512135188) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 778263) (lf 138551351017536) (lf 778263) (lf 778263)) (node (lf 14564270279) (lf 1099000918718709842) (lf 14564270279) (lf 14564270279)) (node (lf 8855513644349823500462) (lf 108858631045156) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003))) (node (node (node (lf 2483101701) (lf 1335380) (lf 2483101701) (lf 2483101701)) (node (lf 16040452267) (lf 122606686879752) (lf 16040452267) (lf 16040452267)) (node (lf 133055269986450) (lf 990895278289027080) (lf 133055269986450) (lf 133055269986450)) (node (lf 8255135803) (lf 909830485801779260) (lf 8255135803) (lf 8255135803))) (node (node (lf 13892722831) (lf 109956800512024) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023577) (lf 1004418175557320724) (lf 66524816023577) (lf 66524816023577)) (node (lf 120410684874907) (lf 7748461250260765179916) (lf 120410684874907) (lf 120410684874907)) (lf 3162371)) (node (node (lf 3959644171) (lf 112162400469046) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705568800) (lf 1098983324385181746) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 7969939277134040809492) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 8191210140627507527822) (lf 9298239987019668127816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410416439435) (lf 666609712007053320) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315699) (lf 6936741474914936373286) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 702640712344371216) (lf 13355901063) (lf 13355901063)) (node (lf 11289920815357227327522) (lf 6980100104) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1761367) (lf 1098999263142838280) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 9002984000946279481426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1543675923) (lf 16107044888) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550600218) (lf 103360468844580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 945832894541742092) (lf 68725718491165) (lf 68725718491165)) (lf 3490065)) (node (node (lf 85835946946058649289785356) (lf 8043645209526441345082) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13691846788) (lf 122608163815484) (lf 13691846788) (lf 13691846788)) (node (lf 13282196226605860028488) (lf 1098969576328445988) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3293515)) (node (node (lf 417827) (lf 9150666036628746534988) (lf 417827) (lf 417827)) (node (lf 13758980237) (lf 765693303332175880) (lf 13758980237) (lf 13758980237)) (node (lf 139104933028069) (lf 9003001991155533185062) (lf 139104933028069) (lf 139104933028069)) (lf 3539325))) (node (node (node (lf 13624254603) (lf 8043699229632225706000) (lf 13624254603) (lf 13624254603)) (node (lf 16443220147) (lf 891789696731439116) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061571222) (lf 765688905285795852) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007727)) (node (node (lf 1220629) (lf 8855337961075482624028) (lf 1220629) (lf 1220629)) (node (lf 68723839311931) (lf 12818645028) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 990873288056274964) (lf 778327) (lf 778327)) (lf 3408159)) (node (node (lf 103914386137229) (lf 9298276008120105762874) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 972888576562495562) (lf 118211393151111) (lf 118211393151111)) (node (lf 1024077) (lf 891813885987192868) (lf 1024077) (lf 1024077)) (lf 3359063)) (node (node (lf 8486322024707295297670) (lf 1080983764853276756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 115454224138248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577781975) (lf 891806191687614506) (lf 16577781975) (lf 16577781975)) (lf 864780749122306076)))) (node (node (node (node (lf 1204357) (lf 1080969474624847936) (lf 1204357) (lf 1204357)) (node (lf 4093943821) (lf 105015977697340) (lf 4093943821) (lf 4093943821)) (node (lf 63228026216531) (lf 1098976173398310920) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956283577) (lf 8117459206319666413624) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7526974222789667537028) (lf 927841584031383576) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418983) (lf 105013292859412) (lf 135801968418983) (lf 135801968418983)) (node (lf 16644776150) (lf 7305676342096147333132) (lf 16644776150) (lf 16644776150)) (lf 8658067577)) (node (node (lf 13745439023113) (lf 136351119769646) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 1004423674591936554) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 7453313349478921994260) (lf 1990819) (lf 1990819)) (lf 3277107)) (node (node (lf 1319055) (lf 9150503904843137646664) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385855918146) (lf 118754235899992) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 17181843694) (lf 111057654333476) (lf 17181843694) (lf 17181843694)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 1080983768276009050) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 108858027065352) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 972886377069330440) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980598971) (lf 972880880585080892) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706439) (lf 112155823800344) (lf 13892706439) (lf 13892706439)) (node (lf 12953526455) (lf 1004423673115541524) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 9002839847275296391180) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227907)) (node (node (lf 12550643867) (lf 8855364996966898057270) (lf 12550643867) (lf 12550643867)) (node (lf 12953526433) (lf 972882535221231672) (lf 12953526433) (lf 12953526433)) (node (lf 16040911047) (lf 8117540251321749930004) (lf 16040911047) (lf 16040911047)) (lf 3522881)) (node (node (lf 4362346525) (lf 981896874993287244) (lf 4362346525) (lf 4362346525)) (node (lf 981897982156300426) (lf 801717702841434120) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 68727597867123) (lf 7969822193439333613606) (lf 68727597867123) (lf 68727597867123)) (lf 3342709))) (node (node (node (lf 40133852274697) (lf 8043564121643404345360) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282388627) (lf 860268902083624972) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 6272559594774731063308) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224719069) (lf 9003002018643323879512) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3422773267) (lf 7379535384781250838556) (lf 3422773267) (lf 3422773267)) (node (lf 138001394393259) (lf 122608834625572) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766861) (lf 9002983962463372509196) (lf 139103053766861) (lf 139103053766861)) (lf 3293461)) (node (node (lf 86322065875085) (lf 9150485882748046737466) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1004413780866187334) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 909820588183601188) (lf 7181262891) (lf 7181262891)) (lf 3211601)) (node (node (lf 1315106069256880132) (lf 1135020364117213262) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1695823) (lf 945837291111350280) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 6936804527508742930474) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1335363))) (node (node (node (lf 13624500363) (lf 8043708236831480463376) (lf 13624500363) (lf 13624500363)) (node (lf 16443187349) (lf 909832137485139980) (lf 16443187349) (lf 16443187349)) (node (lf 48934106603593) (lf 891789696731217932) (lf 48934106603593) (lf 48934106603593)) (lf 2105595)) (node (node (lf 10182728842672787832836) (lf 113260167282716) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 134155384815652) (lf 4362575901) (lf 4362575901)) (node (lf 1827023) (lf 6936723450620822208532) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 6936696433977169445004) (lf 8855337980866691924032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1035945575462789254) (lf 111063493050442) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7584210991) (lf 101162049536036) (lf 7584210991) (lf 7584210991)) (lf 3277145)) (node (node (lf 3959808043) (lf 16912449620) (lf 3959808043) (lf 3959808043)) (node (lf 7583948873) (lf 134148203511816) (lf 7583948873) (lf 7583948873)) (node (lf 2039929) (lf 972870984980430890) (lf 2039929) (lf 2039929)) (lf 10940022812)))) (node (node (node (node (lf 1335431) (lf 112155823800355) (lf 1335431) (lf 1335431)) (node (lf 1351112876378849292) (lf 76972189384712) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 102158438002440724053245970) (lf 972878680487821320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284664) (lf 909828286778523704) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 918820095555379332) (lf 981886979388424216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 9076653869361651925158) (lf 1004396185324437524) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9002776796880513089548) (lf 1794139) (lf 1794139)) (lf 8657969217)) (node (node (lf 48932092846101) (lf 8855274924974350483510) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1098971775352168490) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 7305757411287486660628) (lf 7852597349) (lf 7852597349)) (lf 3178809)) (node (node (lf 1269903) (lf 1117002666804412488) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 1099000919121363032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 115455700910116) (lf 7718199347) (lf 7718199347)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 16644333688) (lf 1006706695) (lf 1006706695)) (node (lf 1433745) (lf 122609103093768) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 111057654333448) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 1098981670956892220) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973577) (lf 1117004865827602456) (lf 1140973577) (lf 1140973577)) (node (lf 16711622839) (lf 1099000914557960212) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605909) (lf 846753702739410956) (lf 68725718605909) (lf 68725718605909)) (lf 3326211)) (node (node (lf 12550627467) (lf 117659958689846) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 122607895380024) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 1098959680724336660) (lf 15503777959) (lf 15503777959)) (lf 3227975)) (node (node (lf 10805813393) (lf 117661435084876) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 909804095508938760) (lf 1679437) (lf 1679437)) (node (lf 13724936103172250681444) (lf 846767996390572070) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251))) (node (node (node (lf 9740205143287027277828) (lf 102264245534736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619585683) (lf 76972189581324) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804250415303) (lf 7305577262904345001996) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606975676)) (node (node (lf 12013707411) (lf 9150422815860589019164) (lf 12013707411) (lf 12013707411)) (node (lf 7010609527555859234970) (lf 115455096930340) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553297944780) (lf 765693303332306964) (lf 138553297944780) (lf 138553297944780)) (lf 3490073)) (node (node (lf 121506572230797) (lf 927843783457488954) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 972886377539240006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 93465468026916) (lf 16846250155) (lf 16846250155)) (lf 3342673)) (node (node (lf 10847144907794593103878) (lf 8855419053356566134862) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 131405532717255) (lf 1098959680723648520) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 828755796904312874) (lf 8121147447) (lf 8121147447)) (lf 10939924496))) (node (node (node (lf 42333143965709) (lf 1134986279256752144) (lf 42333143965709) (lf 42333143965709)) (node (lf 134152768077972) (lf 1004418175020449804) (lf 134152768077972) (lf 134152768077972)) (node (lf 48934106505241) (lf 990868890009763852) (lf 48934106505241) (lf 48934106505241)) (lf 2105535)) (node (node (lf 10537312389) (lf 131951865233436) (lf 10537312389) (lf 10537312389)) (node (lf 12953559227) (lf 1004411579695415334) (lf 12953559227) (lf 12953559227)) (node (lf 942183) (lf 6789167512429386874900) (lf 942183) (lf 942183)) (lf 3309861)) (node (node (lf 8117414155484147122316) (lf 9298077853035035983936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528713) (lf 1099000918181838922) (lf 4899528713) (lf 4899528713)) (node (lf 16175194343) (lf 945859281344233508) (lf 16175194343) (lf 16175194343)) (lf 3195229)) (node (node (lf 129205167022219) (lf 136353804124246) (lf 129205167022219) (lf 129205167022219)) (node (lf 5167980561) (lf 1098969576328445960) (lf 5167980561) (lf 5167980561)) (node (lf 66528306077753) (lf 846774593460338738) (lf 66528306077753) (lf 66528306077753)) (lf 864791194952532022))))) (node (node (node (node (node (lf 155653) (lf 900822184887869498) (lf 155653) (lf 155653)) (node (lf 8633913991695749628042) (lf 136355548954736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716463577138528272) (lf 909820588183601160) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 113643491687329514818043960) (lf 7305757431078695960632) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 112709673787531) (lf 136349106503696) (lf 112709673787531) (lf 112709673787531)) (node (lf 30239992635415) (lf 1004423672578670604) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426767385) (lf 7305658327697637818380) (lf 66526426767385) (lf 66526426767385)) (lf 2023663)) (node (node (lf 5838921751) (lf 105564793733166) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 1099000915765919782) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 765693307493105684) (lf 1990885) (lf 1990885)) (lf 3391789)) (node (node (lf 221207) (lf 119859653066816) (lf 221207) (lf 221207)) (node (lf 5973286921) (lf 115455701016658) (lf 5973286921) (lf 5973286921)) (node (lf 16040911055) (lf 909835981346619428) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 1089541) (lf 1080977167783411747) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594819598) (lf 12818087944) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 909830483788398600) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 9003002001051137835064) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 12885426200) (lf 5301985295) (lf 5301985295)) (node (lf 35737953558553) (lf 1004411578487455764) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 6936804511016068513804) (lf 121510733439131) (lf 121510733439131)) (lf 17249018049)) (node (node (lf 1946378251) (lf 900819986669961270) (lf 1946378251) (lf 1946378251)) (node (lf 11806492703664705601592) (lf 1004423675128807474) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2007269) (lf 846758100785922068) (lf 2007269) (lf 2007269)) (lf 3473723)) (node (node (lf 1826967) (lf 131954818023496) (lf 1826967) (lf 1826967)) (node (lf 120410282221707) (lf 134153237332072) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 120953259130916) (lf 16577880275) (lf 16577880275)) (lf 3260781))) (node (node (node (lf 11208351879) (lf 927820693310210064) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 120952655151112) (lf 131954281660560) (lf 131954281660560)) (node (lf 12544308438262711230546) (lf 118754235842568) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8389566525) (lf 990902975675990090) (lf 8389566525) (lf 8389566525))) (node (node (lf 10805715085) (lf 14362001432) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 105015306240036) (lf 1531963) (lf 1531963)) (node (lf 68725718556749) (lf 7969903243938975268876) (lf 68725718556749) (lf 68725718556749)) (lf 3326217)) (node (node (lf 51129237020685) (lf 138550679928886) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369576581) (lf 1004421476776607804) (lf 15369576581) (lf 15369576581)) (node (lf 13282160193960349040712) (lf 945847186716147748) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195211)) (node (node (lf 303139) (lf 131955086458956) (lf 303139) (lf 303139)) (node (lf 6241755149) (lf 1098955282677071880) (lf 6241755149) (lf 6241755149)) (node (lf 139104933028083) (lf 909818391173873702) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 9597722763) (lf 7600977371862391160848) (lf 9597722763) (lf 9597722763)) (node (lf 12416606357) (lf 1004396184787566604) (lf 12416606357) (lf 12416606357)) (node (lf 135804116066455) (lf 666609717644263436) (lf 135804116066455) (lf 135804116066455)) (lf 1056891)) (node (node (lf 14161240211) (lf 9150449837458353291292) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 120959097602084) (lf 1548349) (lf 1548349)) (node (lf 138553297830044) (lf 909808493555646484) (lf 138553297830044) (lf 138553297830044)) (lf 3490077)) (node (node (lf 103914654638221) (lf 131953878499386) (lf 103914654638221) (lf 103914654638221)) (node (lf 127008023060679) (lf 1098987168514957382) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533773) (lf 97863514603556) (lf 8389533773) (lf 8389533773)) (lf 3342675)) (node (node (lf 12282290311) (lf 14362001492) (lf 12282290311) (lf 12282290311)) (node (lf 999912930287337614) (lf 103358119837704) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16712130743) (lf 8117414162626811232298) (lf 16712130743) (lf 16712130743)) (lf 1335320)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055699520) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4093992973) (lf 105014769737770) (lf 4093992973) (lf 4093992973)) (node (lf 1728595) (lf 828760191729549320) (lf 1728595) (lf 1728595)) (node (lf 136905775554745) (lf 846777891995222072) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 112710479126669) (lf 1116978477548142616) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107957911) (lf 1098983321835044876) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900403601361141784) (lf 9002758782482003574796) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 1958079)) (node (node (lf 14429642887) (lf 11677630510) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 909832139498405930) (lf 16980091037) (lf 16980091037)) (node (lf 1892515) (lf 9002812830075578630164) (lf 1892515) (lf 1892515)) (lf 3506479)) (node (node (lf 86441664369572614215221262) (lf 918844280784126024) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497161414) (lf 990910671653404760) (lf 14497161414) (lf 14497161414)) (node (lf 1974385) (lf 1098987168514752548) (lf 1974385) (lf 1974385)) (lf 3260771))) (node (node (node (lf 1409392645) (lf 138549404860500) (lf 1409392645) (lf 1409392645)) (node (lf 11745419407) (lf 105014769303560) (lf 11745419407) (lf 11745419407)) (node (lf 133055538421906) (lf 103361072824328) (lf 133055538421906) (lf 133055538421906)) (node (lf 16980599027) (lf 8117513251714218213436) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222795) (lf 13422362648) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058732695606) (lf 972858889748545556) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675210) (lf 7969822179145682452492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3187075)) (node (node (lf 6107389979) (lf 9150503894947532996662) (lf 6107389979) (lf 6107389979)) (node (lf 12953559225) (lf 1099000916571226162) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 8117513229723985657876) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 1318945) (lf 113263388508236) (lf 1318945) (lf 1318945)) (node (lf 129206509461643) (lf 76968229961736) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 7969759143044550311974) (lf 16309182643) (lf 16309182643)) (lf 3178869))) (node (node (node (lf 13356032135) (lf 7895909104260166680592) (lf 13356032135) (lf 13356032135)) (node (lf 11289920813158002606098) (lf 14966128648) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 48934106587207) (lf 134148204068872) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067245789) (lf 9003002015344788996178) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1812111379) (lf 16643981336) (lf 1812111379) (lf 1812111379)) (node (lf 103916399648939) (lf 122608163455012) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043788) (lf 9002956940865608237068) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3178773)) (node (node (lf 85837127537679366701088780) (lf 105565599039546) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125358017413252) (lf 1098981670956818492) (lf 125358017413252) (lf 125358017413252)) (node (lf 1925227) (lf 828755793682972708) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 1368227) (lf 963883575726997582) (lf 1368227) (lf 1368227)) (node (lf 121509793849485) (lf 801722100888010760) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980582645) (lf 1098969576328986662) (lf 16980582645) (lf 16980582645)) (lf 3359103))) (node (node (node (lf 11476787339) (lf 112159850332176) (lf 11476787339) (lf 11476787339)) (node (lf 16443138197) (lf 891817738975625228) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061472918) (lf 801717702841630732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007711)) (node (node (lf 46730922074131) (lf 9150485866255372320796) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094124061) (lf 6980100132) (lf 4094124061) (lf 4094124061)) (node (lf 778319) (lf 81370840072212) (lf 778319) (lf 778319)) (lf 3440927)) (node (node (lf 121506572181645) (lf 7527172407557188288576) (lf 121506572181645) (lf 121506572181645)) (node (lf 1035945575865450695) (lf 1004421477716131914) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13429788193594113032268) (lf 909828284765110308) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3408215)) (node (node (lf 1515687) (lf 1117012562409111636) (lf 1515687) (lf 1515687)) (node (lf 5302231113) (lf 118753161674760) (lf 5302231113) (lf 5302231113)) (node (lf 16577781943) (lf 909820590197129258) (lf 16577781943) (lf 16577781943)) (lf 927831143905607708)))) (node (node (node (node (lf 1335429) (lf 1135012670153392192) (lf 1335429) (lf 1335429)) (node (lf 499749) (lf 118760074371160) (lf 499749) (lf 499749)) (node (lf 63228026183699) (lf 846777889042399240) (lf 63228026183699) (lf 63228026183699)) (node (lf 136905641107641) (lf 891813888269008952) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 918813498284261508) (lf 12214255640) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 81370236092436) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 7969759128750899150860) (lf 136354006221000) (lf 136354006221000)) (lf 8658067521)) (node (node (lf 18143619751945) (lf 138550143057966) (lf 18143619751945) (lf 18143619751945)) (node (lf 516151) (lf 105014769811498) (lf 516151) (lf 516151)) (node (lf 1089999768121016482) (lf 7969822183543728963604) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3326259)) (node (node (lf 1564833) (lf 113263120072776) (lf 1564833) (lf 1564833)) (node (lf 99739700883462732043010058) (lf 122610042863704) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1990771) (lf 1098989367538040868) (lf 1990771) (lf 1990771)) (lf 3211625))) (node (node (node (lf 1155205) (lf 1117012565295038554) (lf 1155205) (lf 1155205)) (node (lf 131403384971407) (lf 122608834625544) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 990900775847247880) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315739) (lf 9002983988851651575868) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892968591) (lf 963882476215304216) (lf 13892968591) (lf 13892968591)) (node (lf 1515703) (lf 81370840555540) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 7305757406889440149516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3285391)) (node (node (lf 14698127515) (lf 981884780365381686) (lf 14698127515) (lf 14698127515)) (node (lf 17248559289) (lf 1004421476508172344) (lf 17248559289) (lf 17248559289)) (node (lf 16040911015) (lf 972858890352525332) (lf 16040911015) (lf 16040911015)) (lf 3547567)) (node (node (lf 2214797329) (lf 13690896460) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576194228362) (lf 828739301008310280) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 66528306159701) (lf 7305757421183091310630) (lf 66528306159701) (lf 66528306159701)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 95667175669776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16308953267) (lf 666609717040283660) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 6567707499954620760076) (lf 119311441748167) (lf 119311441748167)) (node (lf 141304224522429) (lf 1098997064119681112) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5570453523) (lf 7527109337371195686940) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 111063492804644) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733389981) (lf 990868890815528972) (lf 121510733389981) (lf 121510733389981)) (lf 3326229)) (node (node (lf 103914386186389) (lf 9298059835337991585850) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655336967) (lf 945864786217418822) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 945849385739436068) (lf 16040943819) (lf 16040943819)) (lf 3244369)) (node (node (lf 1368103) (lf 117661569302606) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 972858889278226440) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 7305739408983605051434) (lf 2023543) (lf 2023543)) (lf 138549404860483))) (node (node (node (lf 7453250302387237781643) (lf 113259361976336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220117) (lf 909804096918732812) (lf 16443220117) (lf 16443220117)) (node (lf 66526426882133) (lf 909804095509135372) (lf 66526426882133) (lf 66526426882133)) (lf 2105591)) (node (node (lf 10182981044251920580612) (lf 10469670940) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8389140541) (lf 860280998456541222) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 7305658332095684329492) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 8117288054694580748428) (lf 9150485886046581620800) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035945575865442438) (lf 111057654505546) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449960495) (lf 1098979471933243428) (lf 7449960495) (lf 7449960495)) (lf 3293529)) (node (node (lf 3154468875) (lf 1135043453861691476) (lf 3154468875) (lf 3154468875)) (node (lf 5302198289) (lf 765703198936973320) (lf 5302198289) (lf 5302198289)) (node (lf 66528440393833) (lf 990885383489945642) (lf 66528440393833) (lf 66528440393833)) (lf 1080953531236483100)))) (node (node (node (node (lf 1204363) (lf 13691543628) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 122604941836296) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 990893079265738760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9445854497302812229816) (lf 8117513249515194957880) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1171471) (lf 12482723864) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 1004400583371014164) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 6936777489418304241676) (lf 51133398278219) (lf 51133398278219)) (lf 17249050873)) (node (node (lf 48932092846089) (lf 7379562420672666271798) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 1004411580500721714) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 7453331363877431509012) (lf 7047258149) (lf 7047258149)) (lf 3277113)) (node (node (lf 1564827) (lf 1135017065582329928) (lf 1564827) (lf 1564827)) (node (lf 120410416455883) (lf 120953259155548) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 1098993765584617508) (lf 16577896691) (lf 16577896691)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (node (lf 1974447) (lf 115455096930312) (lf 1974447) (lf 1974447)) (node (lf 64327672078421) (lf 990907372917112840) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846119099) (lf 909835983359918150) (lf 16846119099) (lf 16846119099))) (node (node (lf 1140957193) (lf 13825064984) (lf 1140957193) (lf 1140957193)) (node (lf 1581241) (lf 105014500835364) (lf 1581241) (lf 1581241)) (node (lf 51133398294557) (lf 9002857861673805905932) (lf 51133398294557) (lf 51133398294557)) (lf 3178761)) (node (node (lf 14698111115) (lf 119858981978166) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1098983324787834936) (lf 614467) (lf 614467)) (node (lf 1108016365720617126) (lf 765703198936973348) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3260743)) (node (node (lf 12953329821) (lf 8855401037858544992332) (lf 12953329821) (lf 12953329821)) (node (lf 630859) (lf 945832893064773640) (lf 630859) (lf 630859)) (node (lf 13724936103172250681428) (lf 9002857875967457067046) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3506553))) (node (node (node (lf 1138699) (lf 105562780467216) (lf 1138699) (lf 1138699)) (node (lf 133602945163411) (lf 122604942032908) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 7453151215494289850380) (lf 119311441649815) (lf 119311441649815)) (lf 9445872513900345000124)) (node (node (lf 14161191059) (lf 7379562406379015110684) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029098) (lf 122609640030244) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510666272924) (lf 801722100888141844) (lf 121510666272924) (lf 121510666272924)) (lf 3375389)) (node (node (lf 121508719730843) (lf 113262180548666) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 1004421477447696454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1098971775351734308) (lf 15772246187) (lf 15772246187)) (lf 3162451)) (node (node (lf 10847144912192639614982) (lf 9298140911126400680014) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813078204559) (lf 91262015537160) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 9002839863767970807850) (lf 7986667575) (lf 7986667575)) (lf 100066497314840))) (node (node (node (lf 5167521805) (lf 117657408552976) (lf 5167521805) (lf 5167521805)) (node (lf 134153036513428) (lf 972882532268441612) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526426882073) (lf 76972793561100) (lf 66526426882073) (lf 66526426882073)) (lf 2056439)) (node (node (lf 85771907383428) (lf 136349911810076) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557187741) (lf 1004413778718703654) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 6936741465019331723284) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 8117414157133615890572) (lf 113262583201856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57730333745223) (lf 972892974609006674) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194319) (lf 972880879511109668) (lf 16175194319) (lf 16175194319)) (lf 3244381)) (node (node (lf 837765199679471754) (lf 138552827412566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7583932433) (lf 801734195516096520) (lf 7583932433) (lf 7583932433)) (node (lf 66528305946681) (lf 9002857882564526833714) (lf 66528305946681) (lf 66528305946681)) (lf 963870386754863158))))) (node (node (node (node (node (lf 548869) (lf 12483584058) (lf 548869) (lf 548869)) (node (lf 4093992997) (lf 138554572243056) (lf 4093992997) (lf 4093992997)) (node (lf 1513271052682756112) (lf 972870983906312200) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 113643749955258445145505848) (lf 7453331383668640809016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 112710479093899) (lf 138548129792016) (lf 112710479093899) (lf 112710479093899)) (node (lf 93696104730989123407855654) (lf 105012756545548) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900403601495457864) (lf 7748380185467472363532) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2023647)) (node (node (lf 12282159251) (lf 109962840309806) (lf 12282159251) (lf 12282159251)) (node (lf 12953559197) (lf 860285396771553322) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 9002776801278559600660) (lf 1876131) (lf 1876131)) (lf 3359023)) (node (node (lf 221199) (lf 131954281152576) (lf 221199) (lf 221199)) (node (lf 7047028745) (lf 122609640210514) (lf 7047028745) (lf 7047028745)) (node (lf 16040911023) (lf 972886377069330468) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 872488965) (lf 1135020366734786638) (lf 872488965) (lf 872488965)) (node (lf 11745452199) (lf 6375637000) (lf 11745452199) (lf 11745452199)) (node (lf 133055538446547) (lf 945859281344233480) (lf 133055538446547) (lf 133055538446547)) (node (lf 8389615707) (lf 7453376421863937851452) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 1135012667535654936) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 1004413777510744084) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139083) (lf 7305739392490930634764) (lf 138003542139083) (lf 138003542139083)) (lf 17248952513)) (node (node (lf 3959660571) (lf 109963377180726) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 97863514972210) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 891794097059708948) (lf 1892455) (lf 1892455)) (lf 3506491)) (node (node (lf 1564815) (lf 136352864600136) (lf 1564815) (lf 1564815)) (node (lf 129206375243915) (lf 134148204068959) (lf 129206375243915) (lf 129206375243915)) (node (lf 16577880243) (lf 1098999263142838308) (lf 16577880243) (lf 16577880243)) (lf 3342701))) (node (node (node (lf 13355835527) (lf 9663873040) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 122610311200776) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 1098997064119549960) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 68727329235005) (lf 1098989367538286666) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 87970662170764) (lf 14630469656) (lf 87970662170764) (lf 87970662170764)) (node (lf 33539064487979) (lf 122607492284452) (lf 33539064487979) (lf 33539064487979)) (node (lf 51132995575837) (lf 8117477196528920117260) (lf 51132995575837) (lf 51132995575837)) (lf 3244301)) (node (node (lf 51131384569877) (lf 7379562422871689527354) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369609349) (lf 1004423675799896124) (lf 15369609349) (lf 15369609349)) (node (lf 13282196222757368004680) (lf 972868784883023908) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244363)) (node (node (lf 319523) (lf 136353133035596) (lf 319523) (lf 319523)) (node (lf 630797) (lf 81366276538376) (lf 630797) (lf 630797)) (node (lf 16712114419) (lf 8117540261217354580006) (lf 16712114419) (lf 16712114419)) (lf 3391869))) (node (node (node (lf 10403029131) (lf 918813494458548240) (lf 10403029131) (lf 10403029131)) (node (lf 16443187379) (lf 860285394758287372) (lf 16443187379) (lf 16443187379)) (node (lf 9076798002144061571270) (lf 9002677717688710758412) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056887)) (node (node (lf 14161436819) (lf 900805693018800156) (lf 14161436819) (lf 14161436819)) (node (lf 4362575931) (lf 120952655151140) (lf 4362575931) (lf 4362575931)) (node (lf 1826911) (lf 945837291111481364) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 121506840682637) (lf 136351925076026) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497927) (lf 1099000917913403462) (lf 118210990497927) (lf 118210990497927)) (node (lf 1024113) (lf 1098976173398310948) (lf 1024113) (lf 1024113)) (lf 3375445)) (node (node (lf 15503646887) (lf 1135024762163740756) (lf 15503646887) (lf 15503646887)) (node (lf 1071978770998050958) (lf 108856349065224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880279) (lf 846770195413827626) (lf 16577880279) (lf 16577880279)) (lf 138549404860440)))) (node (node (node (node (lf 1106053) (lf 981890282822516800) (lf 1106053) (lf 1106053)) (node (lf 499755) (lf 105015306608690) (lf 499755) (lf 499755)) (node (lf 50033618231379) (lf 972875381952888840) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775325369) (lf 9002857885863061717048) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112710479093893) (lf 11677319192) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 1098955282677751820) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 6789167508031340363788) (lf 136903762043081) (lf 136903762043081)) (lf 9445859000902036996286)) (node (node (lf 14429905047) (lf 117659421818926) (lf 14429905047) (lf 14429905047)) (node (lf 1135012671898730652) (lf 972882534281707562) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 6936804515414115024916) (lf 1990891) (lf 1990891)) (lf 3162419)) (node (node (lf 1319067) (lf 112163608428616) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1004423677678944344) (lf 1663051) (lf 1663051)) (node (lf 925801) (lf 972888576092618788) (lf 925801) (lf 925801)) (lf 3309923))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 122607894986760) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113170) (lf 1098981670956531720) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599019) (lf 945859282820808764) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706443) (lf 1080973869248479256) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058262908952) (lf 1004421474092253204) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8191345281055680184474) (lf 8117396131735627300876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3195139)) (node (node (lf 10537361555) (lf 927841584434233398) (lf 10537361555) (lf 10537361555)) (node (lf 12953559201) (lf 1004411580903374904) (lf 12953559201) (lf 12953559201)) (node (lf 7986798631) (lf 945837292588253204) (lf 7986798631) (lf 7986798631)) (lf 3440961)) (node (node (lf 2214830105) (lf 9298086866831360507980) (lf 2214830105) (lf 2214830105)) (node (lf 129207314768011) (lf 747674506507681800) (lf 129207314768011) (lf 129207314768011)) (node (lf 9224480056519836713138) (lf 765703203097755686) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173))) (node (node (node (lf 891803995751956615) (lf 8043483056850111528976) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11289920815357025861650) (lf 134148203995144) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103366625961301253300994070) (lf 666609713080860684) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139105067245757) (lf 1098993765584797778) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3422724115) (lf 16912449560) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648923) (lf 108864469516324) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788972978204) (lf 8117540246923703418892) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3195157)) (node (node (lf 85837127663781805736280084) (lf 9150449853951027707962) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15302459524) (lf 1099000917242314812) (lf 15302459524) (lf 15302459524)) (node (lf 876619) (lf 846770192460890148) (lf 876619) (lf 876619)) (lf 3490127)) (node (node (lf 1400995) (lf 13825114190) (lf 1400995) (lf 1400995)) (node (lf 14832738445) (lf 828743699054886920) (lf 14832738445) (lf 14832738445)) (node (lf 16712114405) (lf 6936777505910978658346) (lf 16712114405) (lf 16712114405)) (lf 3383707))) (node (node (node (lf 13624270987) (lf 927820693713305616) (lf 13624270987) (lf 13624270987)) (node (lf 12685090965) (lf 891789698409218060) (lf 12685090965) (lf 12685090965)) (node (lf 9076798001593970114710) (lf 828739301008506892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974943)) (node (node (lf 46731190542357) (lf 9298059818845317169180) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107771) (lf 134153237332004) (lf 8389107771) (lf 8389107771)) (node (lf 1827035) (lf 1098959680723779604) (lf 1827035) (lf 1827035)) (lf 3473695)) (node (node (lf 121508719730837) (lf 900825484228100160) (lf 121508719730837) (lf 121508719730837)) (node (lf 963883583378350214) (lf 990902975072010314) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1957999) (lf 972878680487821348) (lf 1957999) (lf 1957999)) (lf 3424599)) (node (node (lf 1507494) (lf 16107044948) (lf 1507494) (lf 1507494)) (node (lf 7583948877) (lf 120952453365768) (lf 7583948877) (lf 7583948877)) (node (lf 16577650871) (lf 8117513241818613563434) (lf 16577650871) (lf 16577650871)) (lf 89620667334684)))) (node (node (node (node (lf 1138823) (lf 13423108168) (lf 1138823) (lf 1138823)) (node (lf 303117) (lf 134153237332063) (lf 303117) (lf 303117)) (node (lf 102158438020456222141603906) (lf 891813885987192840) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956054201) (lf 7969903268128231079992) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 918820095555379338) (lf 1080963973643681816) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968320663) (lf 122605478903828) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354006221000) (lf 8117333081340843999244) (lf 136354006221000) (lf 136354006221000)) (lf 8658034801)) (node (node (lf 31337759285257) (lf 837769591886659638) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 93465468461098) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 8117396136133673811988) (lf 1876069) (lf 1876069)) (lf 3359031)) (node (node (lf 1826977) (lf 8855365006862502707272) (lf 1826977) (lf 1826977)) (node (lf 99740291179273090748661770) (lf 1098997069152944216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 972892974139195428) (lf 7852679251) (lf 7852679251)) (lf 3228009))) (node (node (node (lf 1220741) (lf 1135026963804553306) (lf 1220741) (lf 1220741)) (node (lf 8781505959233624260750) (lf 111063492804616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 108858631045128) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315707) (lf 990895279094595644) (lf 16846315707) (lf 16846315707))) (node (node (lf 7600842263877932630150) (lf 981896874993221656) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711622839) (lf 122605479460884) (lf 16711622839) (lf 16711622839)) (node (lf 1810525) (lf 7453331359479384997900) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 12550627475) (lf 12214501430) (lf 12550627475) (lf 12550627475)) (node (lf 17248559265) (lf 1004423675531460664) (lf 17248559265) (lf 17248559265)) (node (lf 16577781959) (lf 990873288862040084) (lf 16577781959) (lf 16577781959)) (lf 3162439)) (node (node (lf 4362346521) (lf 1080976068271833164) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173263995018) (lf 846753699786227720) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 68727597867093) (lf 7969840207837843128358) (lf 68727597867093) (lf 68727597867093)) (lf 3375481))) (node (node (node (lf 9740205143286557491204) (lf 6863008529720864587792) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12550824083) (lf 1004384090159480844) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415315) (lf 6789068428839538032652) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664395965) (lf 1098999263142936668) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 111057050353700) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1098955282677825548) (lf 139103053766813) (lf 139103053766813)) (lf 3375385)) (node (node (lf 121506572230805) (lf 112162668904506) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 1004418178912763974) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 972870983906312228) (lf 16040943787) (lf 16040943787)) (lf 3260753)) (node (node (lf 30239724199943) (lf 8855401038958056620110) (lf 30239724199943) (lf 30239724199943)) (node (lf 5302214671) (lf 990873288056143880) (lf 5302214671) (lf 5302214671)) (node (lf 8121147507) (lf 7969822195638356869162) (lf 8121147507) (lf 8121147507)) (lf 734172510832263184))) (node (node (node (lf 1155085) (lf 8855364976076177129488) (lf 1155085) (lf 1155085)) (node (lf 103366442500244) (lf 1004413776973873164) (lf 103366442500244) (lf 103366442500244)) (node (lf 48934106603545) (lf 945832893064970252) (lf 48934106603545) (lf 48934106603545)) (lf 2105583)) (node (node (lf 10182981046450943836164) (lf 117658213859356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 1004400584578973734) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 8117315071340380995604) (lf 942181) (lf 942181)) (lf 3227941)) (node (node (lf 8117414157133615939732) (lf 112163071557696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1646665) (lf 122609103339594) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 891816085010481188) (lf 7449731119) (lf 7449731119)) (lf 3391835)) (node (node (lf 7181033515) (lf 119861129461846) (lf 7181033515) (lf 7181033515)) (node (lf 7583948817) (lf 846767993437601800) (lf 7583948817) (lf 7583948817)) (node (lf 70926621122665) (lf 9003001993354556440618) (lf 70926621122665) (lf 70926621122665)) (lf 1134996726765027356)))) (node (node (node (node (lf 1335435) (lf 1080976071694614604) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 105013292728328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 101162049536008) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1121531563521802424) (lf 8117540271112959230008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3154255887) (lf 1135009369000722456) (lf 3154255887) (lf 3154255887)) (node (lf 9076653869361651826838) (lf 860288693830090772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 7969795157547918180364) (lf 50033349713947) (lf 50033349713947)) (lf 17249050865)) (node (node (lf 84628054252200188107210772) (lf 7527136373262611120182) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 1004418177570586674) (lf 1564847) (lf 1564847)) (node (lf 958565) (lf 7748479269057321205780) (lf 958565) (lf 958565)) (lf 3309881)) (node (node (lf 1826971) (lf 117661166649416) (lf 1826971) (lf 1826971)) (node (lf 129206509478091) (lf 122610311299164) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846332147) (lf 990910671452045348) (lf 16846332147) (lf 16846332147)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 1135039058432458864) (lf 2617319431) (lf 2617319431)) (node (lf 1581201) (lf 122609640030216) (lf 1581201) (lf 1581201)) (node (lf 51133264076821) (lf 115455700910088) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072701) (lf 945864780378947654) (lf 2072701) (lf 2072701))) (node (node (lf 2214731785) (lf 688152) (lf 2214731785) (lf 2214731785)) (node (lf 16711688377) (lf 122606686879780) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605901) (lf 7453376395475658784780) (lf 68725718605901) (lf 68725718605901)) (lf 3211529)) (node (node (lf 14698373275) (lf 8855419040162426601526) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 1099000916973879352) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 846767993437601828) (lf 66528037642313) (lf 66528037642313)) (lf 3293511)) (node (node (lf 12953329809) (lf 9150548943038434689100) (lf 12953329809) (lf 12953329809)) (node (lf 5167996941) (lf 972854491231649800) (lf 5167996941) (lf 5167996941)) (node (lf 13724918087124272316500) (lf 8117459196424061763622) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3539321))) (node (node (node (lf 5033271307) (lf 7527172381168909221904) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 860278797688422412) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415255) (lf 7748299120674179547148) (lf 135804250415255) (lf 135804250415255)) (lf 1153060609606779068)) (node (node (lf 12013723795) (lf 7527136358968959959068) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 118760074313764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944732) (lf 828743699055018004) (lf 138553297944732) (lf 138553297944732)) (lf 3391773)) (node (node (lf 88521223348365) (lf 12482936890) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393167559) (lf 1004423676470984774) (lf 118211393167559) (lf 118211393167559)) (node (lf 1126030764498567338) (lf 846774590507466788) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3227987)) (node (node (lf 12282355879) (lf 131955220676686) (lf 12282355879) (lf 12282355879)) (node (lf 131405532717199) (lf 93461307228168) (lf 131405532717199) (lf 131405532717199)) (node (lf 16712130803) (lf 7305757423382114566186) (lf 16712130803) (lf 16712130803)) (lf 105564055535640))) (node (node (node (lf 5167620109) (lf 119856431841296) (lf 5167620109) (lf 5167620109)) (node (lf 134153036562580) (lf 972854491702034444) (lf 134153036562580) (lf 134153036562580)) (node (lf 66526426865737) (lf 1098955282677268492) (lf 66526426865737) (lf 66526426865737)) (lf 2056431)) (node (node (lf 1237015) (lf 138548935098396) (lf 1237015) (lf 1237015)) (node (lf 139101174472891) (lf 1004418176765280294) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 7305676346494193844244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 270363) (lf 12885590080) (lf 270363) (lf 270363)) (node (lf 48933166964745) (lf 1004421478253002834) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 990895278289027108) (lf 16175194287) (lf 16175194287)) (lf 3277149)) (node (node (lf 1053944579064422562) (lf 131956025983066) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7583899665) (lf 828755793682972680) (lf 7583899665) (lf 7583899665)) (node (lf 66527500640313) (lf 909824988243640370) (lf 66527500640313) (lf 66527500640313)) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p30481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcae188832a84470c5c111439b867a0e6a1abc33b06ad0d7619d835c85170c5414541dd838e07720edc1c703b5089618b8224843f0c5c10f4397867a0e5a143c315050d088618b8220849f072c127424b8396092a193c311064d0c96188832486470c44191441b867e106a1acc33b06b10d6e19d835a882f0cfc20b441f867e107a20cc33f08311cce39a8732831b1e140c646e58f0a1b92394c7850e9d1b2e3c286ca8db71e1436d400d8e52003237ec7290df91b1639486c48e2b1ca438a46b78f061ada3c0c7830f011dd63c187748eb31e0c3ac47638f061d8a385c7ab0e151da63dd87688edf1eec3b747918f921f1a3bbc7c90eed1c8e3e487228e0b1f24382478d8f9e1e3235dc7cf0d751c863e787208e2f1f3c38b478f8f521eba3bfc7a90efd1dce3d487728e3b1ea438e477d8f6a1df23aac7b50ea91d1e3da87468d8f1ed436347538f861d4a3c3c7c10f0d1aae3e086aa8ebb1f043ae46718fa219c23c6c7cd0ce113fe3c684fe8f171e2c27f47898f1213fa3c3c78709fd1bc63c884fe8ddf1e3c27f418d8de20632376c6ef03191ba6376818c8d771ba40c6400d8d76003235bc6b700191ace359800c8d5f1abc00646ab8d56003278dc03706a10b2618982c885970c4c165445189d61142227c4eb089d114e275845287b313b41ec4e6387f2398a1cac33d07290e6619e839887270cf41c9441d867e1072786c31b1e193bd618c8ef49def0c6c77b4ed58b5a3b5275fc33b1d7d3a9601a8ea49ce7135c7394237863e08da1f5c4f307d507f60e781fc8403073c10041ff839e07fa256c4ef09590f9627983e487c713cc1f143e989e60fa214dc31d05350a7e18e829e85430c7415042e386360b8a16ec31b05b90b6e18d82da83d707340f54203839e080a736c06d1cd911be278846e88db13c4236446b89e211aa14cc31d05310a7618e829c84c307441304205839e0812233c4f108cd11a6278846886730c6419c44b589de12d2258c4ef096112be27784ae896713bc2594eeb839e3baa74fc4f11d3d3aae18e8eaa9e3300dc3a546d98f761b62375c6eb03191c663dd87189e2f01140d54f158da61ec229cc5390c353c4e026853b06e918b60e886330c5a0982058c0b1015a008a788cf090b253c3e0d982e9024e053a373c7350dcd1286096862b081e1282786c63305b9342623a80ef1a1234841638d0088eb120c23a88c49e1315ec2bc85148f731eec3dc494f8cea19f432c48e58b5a3c2246dc94f11ca0b9c46d4f0b89e217ac1b2846c9e13039c2154f07897a2802782c0331d253a8e01a8ea285bf0c6c16f4f0387920d42780c0dd08593bfe27884929dfb13bc27884269df714e429a868e849b072c126494f85da0bcc4a74ef981ba10aa77bc63305bd3b0634f8ec09deb1a8419c4ef38a5601042a38ef180ae3bbe3cd86c38f061b0a170c31b05c13bb618d863305c13bae2ae807304053ba62c385830a293b9e242899e911b11f423d89a69093223403c884898972ffc67d81191bad310633e86730c411b4e3c186d28dab1ca436a4c3d987a110c21c8c40987b30f421d8c4a9dcb1a8432f4ee38ae60c5c04f82229dc31a541934edf9d9a1a743474edd89e613c41ba4edb8232110407a470f8f821c3a76cc5670ad2272276bc0ab018d3b56073842e85130c54144425d804639d412e829c9da701ac1d94ed189e239dc011812f03553b3e39587078f9e1c1a0cac195034e031a36fc7c90dbd3b36317862d0a29026e2aa858a812f025c008809a9d9701ac1da4ec98c62135c32f43e789e602d41f34ec780d60eda762c0331d12008a761c31b0c763b062bc868e82fb13bc18d863d0d1d05ee0bd818f02f9074e28e81d29d7f14c4021835c9d7b0154754c6f50d7f1f0c35f4e8d83de35bc283850304163aa47468dd68c47071437981d28c3f188c33a861e9d7705c404c4eb98d3e196275bc0b901293ad610b8cac8ed707140e946d78ed61f3c36b4eb38c86110c2e04eb18122054c0af81aa8f471ed43d14eaf8c8a1702756c58f0a893aae2f7810f05393aa610582171bae01a46564ea780220d3a752c5051d470f3c1a84ea18876034407b4e9f8bde043c2354e9d8df21b463d486d09d3700d41a64e998c0e3a5e36d87850f793a5618a81010bb60a2c30387170f9e1eda749c0690121001e1de80069d23157403983b49d1f01a4746c22704013a2606c80d703551bfe74486fe87cf16241f34e8389e616241f54d53841e3562331cd53041e35e2330c6610ce6198a003c00700063a0a3a1c4f307cd1cfe3c1873e8e6f1f043a146ad8d5a1cda745c7371d131f043c94e878aa2153c6a947618e721d1235ac6b50ec13a1600380010f2b14ac1ad46b18d621e52389c6b50e251ce635887389d07153c1cb47018e021f0c3884e818e861f043cf4e7f8f861c023a5c52506a11ae635c874a9cfb1f0437f4e7b8a5a151a364c7ab0d9139e60dd808902e939de084810d004539d60858107004539ce3188135096139c639087cf0f890ca618883289cdf01e40604e6d839a08c40fe4e6b832206640bc4e698326066c0bc4e678bfe047445d4e658cf619cc09982de9cc70fcc4d64e6187f60fb443a4e5f87f20fbc4ca4e5d808a01240d54e59806a396272dc02d1cb6009c0158c4e9cb700b45e3802f175500b6014802d00622eb272cc3cb06a1) (ReplayFast.packedGroup 6 0x2c1a533c76b14ce106a586c31b063e081434681a716aa2c345758b15005615441f4876b076a1bcc5b9873707aa018c5acc3bd072d2c3619d859903960ddc18d831f040a14ac7f286ad0f0e2d643a783d30a9e0ed45864fe586ee1e4c7564b918056074a5acc52b067626c25aac31b063e0814567820b16112ce652f86b7063e0c7428081eb001e0d2a54fcfe50f29298e5128a53841628b24dfcf570a8926c62a8878690cf219c4dd46b78d6e297c5318a49172e28c40d3868d07d20c6c18e831f06a228940078011004a00d40f581d31432142437983b5040a1cdc51b8a2d07aa017c4bcc553072d22ee45d88b592f224b2435c02b00522a4a434c01306a1219e4e3847d11711ade52f8b970d1a069c18e831f07d21adc1a8800f002207ac28483b48d6f297c5cb81a70d1a0fa4434844b14c61a0c18d819d063a0c7c1a8800f0022004c0128037006a07ac0ca85090a160814130842b0d6e12d452989b116aa02f4433840f10d521a645a8a6314be2e5c0d1868306361a340d3819d063a1a2418f83510692003c0088013004a00dc01a81eb07d20654284850b076a081413086b710d211bc247842d096607b413d82770cae174a4bcc2a5055225e24d8c0bd07aa2192434c0bd10d122d652f8b97116a2e445ac83810a5601041ae87410dfa0d4456f802503a522d6531868914be2e5c0d1846d116a046408e8a9f1362120c16089be953f19ec3448621153e26fc78c8b3894c7298c52f4a738a3629ca80ec35d09f6106a80dc6b50e793d6628e8f5903a54066291876aa02f11f443e4ff789da02940c64ba5819e3fda539c599201529b62918ba494cf1d8c37d4a63972e0c6c34681a7063a0c7c1f48351001e00440098025006e00d40f585090a1608141da82610d6e0efc529cb0d04122b5235bca8714a629b45338a7314322964531833b0396033c020806303a61adc37d50159cc226541f88862972f0c7418f8b3d8a7601340f54b3996722cf45cb85fb17212cf62ff85fd17492ce65998b390bf22cf2809c031022e3fda808c509002e07aa807c6fd0ed540362f9849886af14ac1ab4af589463b1a55ec0630aa60e6252fcabd14be082c57a500b8bf211042df500984ce07ba803c5251d45297e55e8fff14bd40162d085d2a007039c2d68260a00300d41a84fff86360c7c7fc4ffd81ea3c542df4ffb8b1e152a7fcc06903f93fde07a8e9d03a53fd61c0852b1fe701041ae4ff180623fbe07a8fed9d3a1daa7f5c5931fd30c7c18c82449fcf115477c4fe58f1e1be252fc21714bd3f8e2d08f009fc326944ca83f710c516ae212846e8b4f16ac2d34fdf8a4a3a6a7eec19909693cb63a183e907523cb27edc08d037605e27ecc0571faf3aa43b54fd5827e18f42584fd3814e02a40114eb19d620caa7e8c1270c520b227a7c2f903e63d3a7e7c2470b6209f27e6cfc500453f2e73a802304a60a72762c069039e3b12773c4c3097a27ca76cced9140e15ac4e2488d88fa120c4f24479911a23344568479118922364468ee713f53f26087846e9f8f17643014fc581ca03840d54fc382660c040b94fc1910a0fc44f04f73816615f47b94fbf82660b827dec135074612ca7b2c0531ec93eee0ef82369f730a944664f7d840216047be4fb7940a22141fb89e09f6b162405a83e89f670b9c7d8c1f31e613ebe0b08e889f5b0b2c1948fab8e461cb27d4c1bd06160af477a4ecf9d9e088a7b0c3051ec115be3958707044615bc2c94fa7861a197a7d2c88513c20fd44d34fa19f4222127d1c1331ded3e8650283fd138d3e7e01f81dc9f3b156c1014f8d9f1a053a7cdc10f08d93e661d28f97827a12ca7cac39d0ce619dc7c9c4b31f23066c3a14f8f8dce05427c6c6e50e4d3e2e01f852d0f993e26373864a9f0f00cc0484f85833612ca3c4c6b10f113e0e3a386b29f0306ec76b4f7f8db21cbc1954f7d8aba1d0a790c6311e413dee34f87c69ef30d8c1f24f778dbe05427bac20103fa157479a4f7386c60fa27b8c65f1edf19fc2c9414d81de05327b6c32902a23dae37287309ed302247684f4d824e3d327b3c12f0262008a7a6c2f11e993d9608081209ec7168477c4f6182663bb27afc6750cfa197a7aec5e70d1d169e2d3868e9eb715dc1114f598a8e3d5e35886f49eab18ec1704f53824e0ba40a84f2985ee3ca27a8c1f11dc53d3e0938f4d8c520b2a7a5c525069d3d263c8872c9e8f07cc1654f45826a3c827a1c1bb011a3b5a7a0c6b10f413cfe01a834a9e7b39d414f4f3b8c7a12d279cc4e509653cde2ee810508a5097e31b813704be0b8a79ac13f09653cce36f86ea8dcf1b9c3e54f31825a18ac1654f2f842e3252796c3610a293cae0fe8eeb010e0f422bfc57f0b253ca634a83289e4f04d42594f258a760dca791c19b018d3c861ce84b29e3f0e741f34f1d827e18f42594ef386be0f92770c0ef029d3b6e1af83e90d0a11b2760c1b31d671a6c1944eb18d961cc274ac12902a13a3e03580989cdf18c425947d18cca0ca23e7c6db0e6108962bb82248f9b1adc37747c98afa0fa23e3c57d0b251f0e1af846c8f832f1c21d8bf28f77147c32547b580663ac212ec31d04b91ebe1c08ef28f5700a476d47a985523a523cac51f1d651e160d88e6e894313a4250462f8c5e3b023c1c3111dc11d3e19d879483a707140e94735839e3a3a124c1cb0491)) (q (ReplayFast.packedGroup 6 0x317264fc61b1dfd31862d08efc98bb03742144a718be63bfa530ca711e2629825ddc63d027e0b825acc04d1e492c361818ef6960f1a8c3104a379f8a10aa4cdc18f1e45263680b88848ec7146c805441b8da61d8c07a847d083525be02181da924b1a8c30c87c18d0a164a3d5c5f9090d1c0e31884ac872315741db4113806a00dc01280110a4a0d1c1a28113072210ec38187c1042e2f12381c011004a0e44381843b0a2e31fc28187aa90370b0424c47ab81a2082c10a8c9b197a080c16282cd0f56328a3d9d04b049d1c0e0088025072210ec82e80d10a06085c10882191aba360c1018201058a0b3410e82271ace352c2cd852d007e1c0c0ed47ab8b36414412743918722418a366c4990d9e1a8c347439186aa0e443668713842e33ba366c5030b2e085c10882190d9a336c6708cd904060804296803f058a0b3410e8cdd03b60354381c7030e26093a3b0c4db026a139236ac4db09ca1b4609a84b48d9f12642f184908d9b084466d822704010e4628b8c4f18ce10cc0e98c610dea1ac41c3858f201a152a089c5030a2e14040128011001e0cfc1c8811306aa417c6278c67038a165c0e986f30d5a1cdc3ae86cd18ba153c3c3852b18b60dc41b983d30896106c0058b588d9b0edc1da849b07a6105c2fb844b06e6316a27fc52d007e076a271c05f0a9e416a1aacbc7042e2eaa089c5030a2e14040128011001e034466985970226138c5d683550eca1d7436a87ad0b2e3a842e08795028618fc2728bee86ab0cfc20d841d0896126c1b983b717ce2fa4295805f0a9e0f044c6881b06aa1f32271c59701a20cfc0e282170d9a106c20e844b09360dcc1db8bb9177614ac2a7849d09fe2f043c786d10b823a8431f814309c51b3658387648227145c280905f022517de295838100820d6a24ac52b070228da089c59701a2044c2fb876b0de61bec37c875d0da61e3c20d841d0f563a842e085bf0896126c0a1863f098617cc2718495199d17de2fb85970f6616fc58685fb18e2098c63745f78b2e034436a87ab01ea31e408b8c6f04c631c458687ad0eba106c22584908beb18cc32d41158a5a3e7a089c59701a2044c07a86cd0d9e1b443ae86bf0df2106c0e9844b06e61d8463941138b2e04640898c79193e403c3b590490df61be424d86d30f1e3a842e08795028618fc2718cce8227045408b8113070e165c068827b04fa0b0415e82b505ca12544cd896f124a112c2fb85f5064e106c39787310eca1d7438c86e50daa1c543d682891d42093c2e086431ea5334e28b802520d2334c5e2506f8a560e042a34cd381a231fc8098cb30ed61bcc37d86f50eba1b4c35880f50232334c16084950896106c27d906d870e3ab2835ce7f0d5d41a682f9067842e2fca82fc3c7070e263282dc3c1072d0e462808025001e418c82d839120bb36a410b8cd687230e44533cda1042e33421c8c0250022003c2cb80d10a06145c280905f18fa2f0c5339067201e106c20e844b09360dcc1db8cc319920e4482e4a6781a2010466183730896299a807d00f0ec9419e0e2859701a20cfc355800d0f5a1d94832505f842e2fc42cb80d120be106c3b2875d0daa1eb475085c10f2a050c31f84e51b49417e10b844b06e6417c6c55065883616fc22585f30929418e6769061842e319282fc3c720bb0dec4c6505ba0b60dcc225905f19ae2f0c08c905ca0bf417c08c821717e1417e82e82171b514176068859708361d9436a80f4a0b7416c66182171b15416e82d837f20b1416e455811920b32fc482bc2171785415633e867520a7174432d4fc98bde3f22828d04b0ed5413e73f86f4a09b148c2cc876b049a412e38786f28d771aec3954f6d83663db27f6cfed01ed412606a859b083919c67fb8670a08f046402b50458e661efa57ac3cd15e91bc612787150de1410e34c90418c061efc399832aa07f1a64195503d81ba03f281dc5030a1e174a81cc2750cbd40de22a8372a06b0eec04c50338026007404a4feb802e0252757c013003a024a742c013003a0262490c2a905562482586c43b0b2e3aba584d00f0f652b5601f8056959f001c52fc1d503dd28de0208ace8ec30e047f2474f8d621ade295858f06f21512003c7610e9e1adc52f9023000e14745cb868d0cf60c7c18c8593048a02e41058b09146314ac1c080410b1e28b602a8eef0a891ade3a786b714be28b450c83cb161928b652f90230e9e082451640078e9e00ac01787610d6e297c5cb8a1914620de41e58007146d2b3e1ea835a8ec31d3c52f820b20462c52003c3d5000e1d847424ac18d1a19ec7f5474f95aa1adc52f8b9720462bac5678ac1144a0de4020874ea06314ac2a24ad594b22b541088ac095ab408c52f474f87760f2c56a854f07aa018c3a7902f8ec20e5a816c00f069d40ae018886b143d40a62d0842a92eb05ac04c491d923a0aa44ba50278a1e0812812c73f0ddd408e18d831d063e40460ff901103f940860b780fca03f036c1304e979d2e047a7f2c04100ad2d5601881171fb12ce6020811700ad2c36341831b0d1a0c7418f8b0d0a12157c0f5801703f92c3618d831f041607fc5164b078dfa074a562c31b063e298e2ae807304091ade52f8b9706360c7418f86b70a02145c28185050a4a07ac01c8017003208145318b39158a2bbc1058b18958b0c6c18e8261063e08145868ac50416) (ReplayFast.packedGroup 6 0x80252bc6151dfd288e362874093a300ac01f8fd88f172a5c3c58aa72096082c54d478b952e071451180f10a3a052452b8a9d0e722aec4e8833d0f161e8c1de858f0ada190c8318ab294472a5c0a48a5701e22a6455b81d30056288a55bc58f0a3a1ce44df4a998a4a2a62552c4ef09e601ac1dc4a9d8a9e1544553904b15352a661bb8a4d806a0d3a4ebc4ef09e60f2c76949d189e213bc2cb859915563b5454e49b18b7e33642a149af94ca412c53b4997839214644d84881974619245a74871823e1f3c193486181aa166c378484d803a004407e4149842e0524825882584222b0a3cfc4c313d11d3e20789ce8ddf09140f682368d730f5459444138a3241b20a4c21715b2086410b83c10a9e052420980f10d7203c42c7851909e213bc2798acd15a605bc78984df157e28a431f852d070e15b47a085448d7314641ea84e30e9e1d1232ec52d0a8916d61bb84908a8314b42958415957e3c4c5694413954e105419e80f10e721a2c33c84f109de13cc1df83d506f219742c985190a9e163c2718997104a276c4eb87450e6e1ae41a086b10f3e1bbc4e885410ada165420985b50be618fc77e85d31a61197651180770352065c27980bd018e219220acaa701e22a9432e84f309e23c4c54c8a23007e009c4398aab038e017c19e87390a32153c20a879320d9105635584150f0d1b1e2c7856c8cbb288c03b80f10d1606a433c819709de031c2c980bd0b1e22020a4c1490cba2acc3638aa68e7313c4279852d0a562a647898aa48d8f2aec07886790d0e1b1c55786190bf22ada363c6c71556127403b81a9032e13bc39c8a23018e0e1c430473980ee06a40cb84ef09e60e2c5528a23018e417a363c05f067a13c42778ed5153a3bf421481cb0a16032400c8edd14462a9401383d500821abc39c85f68cbb052403b81a9032e13cc4268cd30d8e29344d789ed0716031c32e8b57147e0f5405e88748cbb052442686c7149a26bc4f6865d086e21c24f6c4f1092121c603b81a9032e0e2c5b380c714a20f5405e88708cbb0524426865d0d8d26be66986790d0e13bc30c89af1602127421889ec96032e2c55bc43d13e126be2778b9b16fe10dc4d74a4d909a05243638cd314e22932430c0bd10c129362778a4d17362e2c545c4311379293607885f916fe10dc32e49b9937217ec2fc8b3493732e6c2ff8b3e8d8f334c5b48b7b086e01dc3408679078a19641e88643137102063638080938713c42798b011e262d724dec49d13d126de27884f3160a3c4c5b349af893a27b2426cb71109a334c5c180f10d1619e427884ef0782164c2c789c3137a103c4db484f89e213cc296852b16063c4c5af4149909e0522437c4ef097a2702427cf19109b01dc1e8465d893a41420a4cc6100ee06a40cb819f09de2acc5538175155612740a48a23018e02f44274149954e2acc6308aab093a01dc03c81a9032e13bc063887e81e305245ca80f118c22e1c32e86790d0e21345cf8ba908622adc42582730c4121368388b4b01e2401c10c8a8a8d8f1b1c02a484b93e213c4446414981e214946308b87035213c40cb84f309220e2c59d8a4d16c62adc01b8149173e401c7818a8b018e2ddc05e83d510e221ba0a4c0f116762adc78c83bb09e212441c58b6320e22d2c2928c61170e1a0433c84b70292396432f8b770c920f544d74149896e03c45269071169631845c381a909e2065c0cf84ef151605e406380bd02922134427840f109541c60788ba904ea2ada5d4c65d16762e5408c8a4c967703c432e84f10926293430a811716752ca6021853106b527762cb8f151d4126be27784f313ba26bc24e83cb16ed03c65949063173e03c45d486810cf21964834c64313e52ca65268a8b01e206a40cb80c7017a21e2439c4f109de10a477e80190a163b72078cba90cba13c42778873156e03c421d8441088603b45c38b95173e3b5477e842909222ca42828ea500260e2c0e58f0315162d8c5268b770676010402f83d50d671acc3a384e290e72ea40d484f1032e334c5c3843708662e7c5ca849120c60e2c54580c716c6293405e887107aa3d245bb487189e213bc2798871081e21ca64fc6790d0e0a8c64f50638d0219e427783cf09b613740b8865aa0bf02f41ea8872a0a313bc4f4504b89de13cc805c0730aba0ee27a4c3c9209522de32b84de9167005c0484845817a0f54422465da01619747a486810cf213bc26e84db20a222dc459840f170e3bf42d0905b861a196a828c4ef09b61374340867920962ddc1e08a8b02e2401c32d504b89de13cc1d983b10022140c1a8500b8cba1a2c33c84f30b260f3c45e81a9032e232c1fb80c7108d197632e8b9f09de402c463465d8cba233a451c4f109de3b5232ec8a30cb93c5678a85c091471a0433c889b8cbe09c432c465d973e1a0433c889b1146197418684ef1116231c25e88bea02f0a7414f8255201f079c28a48a3973e403c27788c691372e7c277889b1146232644588c70986233a451c4f10b9a172477e8493170e2e5421888be91372e7c3408679032e067c80b8b4b067205dc13682df0cbe13bc80788a311360bac464501789de0c34463900f919e402e25d88be9eb702947ad4f4989e22312767c0a50aee3b3a363c6c70d813c9627884ef13ed3c8e7a4864a94872e541c38a4299bb0fdc4ea4cd98f1e1e62669c4f109de))) (q (q (ReplayFast.packedGroup 6 0x77c14f50138bb6181a7fdc26502e53fde09982de9fdf0f347654fed8466162a7f0c06901293f6638b8fbc95372a6c02a4fd7837605ca7e8c599019e093a7dec7b70c053ee600b82009f3701c41004f65846607fa430c33f10c1277621d89dc946f318451b4e618bce39827abc1b51ec92be623a8af88d6f146435b4f53862e3fda59dc10b167521be263886e8b57179c2d54f4585e23f427a0c4d51f793ca60d98f289e43134c7904f2589aa3d1276ec0ab0f9139ce2778e729dab00d41e58e8e943b10ec50e4ed389460eda730c5131cee008c1b3846c9c7f0e8405783e49a6317bc7cd42898bb60a225d4cba9134130fe5bb8fe0986304d42584ba990fe0fd44ec4ba5974a0e1c1bc8c30974b38fc1bd8c3e970f18d45c34b9f80960dba5cac199032205d25c3c135084213542584b7796ee0fd41ff89de96ef21d41f9888296c715541dc4b5d89aa10b25a9c53306e12d3e02381aa9697398443683f513592cfe59f888307f221b259fc3ff07f6271259dc1e5053d2ce64be83f512e12ca649883f5124d0f66052857707b12c760dd80a903552c2e1bd8d8a9607033c4de4aff84ca098c0bb4afd89e602ac0d54afb836e047a3bec77d0ebd27ee27589fa95f3233423b89fa95e7157403984d909ae0eda552c5810a292a462d185d294ef01a41014a658cee19fc32c4a618c66094418182df03320a6251dc1bd067128d60d98f5294570a9c7dc4869885214144344a1d806227724f5c5990499275e2929000938703440678b1e937b00c47f6441582d63c12076c68b0cf210540768593137910560a489c30a32105435b87930f3a1ab437e85f707aa275c52e8a772096082c53249d78a32275c56c89db80561daa4e1c52518c2105427784f3147e270c0a48a1d1d46275c5618a471476163c1ea849d13b5270e0768ac3137b163c4f7484b89e213bc77e84290a0a004c1a7442fa00e418a076c0ed0a0a149477e842f15e610ec56e442f81da141477e85251386418c217843b042e2a42217c21714f503b607584150352065c279884b1d463d2472d8ac3018e26f40768a5d085e2b624deca2910ef085c50e40ed80820e0419d851d01da3f5c7f240ed8a3a07142a0811901da1dac37986f50d561ac42a385f31dfe2db402f8a80909721dc4de89c3109610e456e8a3f0a3a00ac1c0804113d6015c08b8a571661212e43b89c315d2291c28e8381109627ae362879d0d6d212e52b884a9387270c5d1843b1705270e2218439171526f627884ef09e631842148efd003a143c1dc89c308862bcc52889bd16f5270e5748a4716e226f61ea8b910bee1cfe39f86fa90ef21dc63089bd174611045c749bd888610fc5cd487790ee26de21f843916fd21de5c18435171d212e59b8a470f1300a459c46238b2610be05e83d50b1e21da20ac42f082916fe08c88be882b13c42798414885f10bc3c585bf19a628d22dfc42f02922984515802b0a3a07142a0833f0b7e26dc2cb878915f6212c3c38622909715345528af916a51e2627884f31e2616fc4db8597067e10bc0a48a610a3a07142a087890f0e1e4c42547898a9a153c5528afc8b7f10bc3c4814914c213c427784f30a4a275c7518ac30b7e3c4c57e89bd160516fe27785bf16a612742c789ea909728ac28e854120d91e260a48a610f16334c51a84f309e214744258f1313860cfc51581c50a82275c2df8b53093a153c792906d08221e224e1c9b7086e418c5af484b8f16334c51a8afb109626dc21989c3109f0e2c4f6484b8f16334c51a814914c200cc57d85251d460d3c581838b0862270a217c4f109e6212c4e1842f109e28d421d8439136e16fc1c58525205a0dba2dfcb5f200e16fa427c4f109de31842148efd136e006428584431dba2d7c75285bf842e2982217c42f1096270c51590130b7e07b454e442f81a2033c2178a350b5a213a2dfcafb145600ac28e876b0dea1ac437c878f09e2404c54e8b0b06ee125c2f98615136e2bfc2df4b0b8a8213c42a385f30716125a425ca2b0056147408c884b174a213c4518a3501a23fba425c441086a212a582c9bf0ed510be27884ef019203442178a34960305ac7c34aff89e213bc2cb8599146a3b544274af98aa61cd45854af780621daa566c377069d2afe21d85be956f3d5c3b5484f89e213cc55f45418a5614b429385411386213c57d81ed156d213e27884f307160db2425cacd136d1506425852b0a5a15044db85f908e21a1c33c8619109e2302425c68708e219e42a08619109e212a2a0c52b0a5a1504566cc6114691ce601880f48a83213c55b852b0a5a13d413985410e7200c40688fef023228aa561c68b0cf2164a55dc7a30ad9213e295852d1576213c4db4abb8a5614b42198441158628d2427c52b0a5a318451a843508620524427900714c12ade295852d156e270c55d814914c22b3451a8af7086210cc4279007136d2bde296852b153a2adc4e185ff0d0e19e4310884b11812b3655d8ac399a61e2a55fcb1d1e262bda55dcab70a5614b44e18a9d02361a1c33c86210bfe233251ac4f109e62bfc7898b56945713c42798a351e2628aa55bc52b0a8213c477f84910be62adc015838b14692ade1bb84f50ed61bd43588ffa954f19e427886870c36124a54ec4f109e62cbc7898af894c313c42798a60953739f435e454189e213cc2a04a9980d2) (ReplayFast.packedGroup 6 0x19fc33b91998cb6401c32f5197a28a23c2302c6990c0a0caa884c699138a27bc465910911f546561768948a327447c0f751918d1a1a2c8c7cfc50851236617982e711b1225e15382ab112d463600a801f0131129688a8243094a26942b4898ea0b707cc7ad4fdf8376031a252c23b094a12641a58011224645e41088afd842e355a515c0ef1189199e0f98cfa894b090c11d84a522623a6a252cfdf018a090c11f867f0cee416c32d865905ca0c0c5159181222a12642c2868d0d0a236c39787310f721b9425b911700ee199c25283731daa0f92252ce9f021e129457e4a2b8cee19fc32c905b09b9236e8b688db0d320ca24a1ca2b12860aac44a46678cce459a844c68d0d16422287bc67f0d0a43da88ad115115a22fc23f88cca3171a6c1954891854e0aac448518992820a944654e6381b603f272fce631cbe263a8c3c6770d0a0b048be5185839a07ba8c1c5350a2942764c3909d12e125b6181825912d946064c3897707f225c2470c7eb154a23823eec2ab054e1f7246bc2f305ce235a8bfc1191a1d45f62e6861aa1fb173430e50418d3643f27e3c6990be6176c515904088eb223423a88be8ffb16c42e486031f8e2a942ed87fca2f702140458e74a02f0ad48759016a01f0ad4875810f2116404c807496d9e1a25b477b517999a245de1c38bbe9e1f1a6478782ab030945d60c891738342031a480c2b52235236e8b689010546250c88d88db1d662812480c32306561a6c4805171853a0644063516f92a226847d989069e1f1b9444e8f0f111528d64f784c71389199e34c916f146a24644a8866712c945be34c88d111d2199c47d490185e624028b6c1b70366222a8b5d16b05d60bdc46b516b92d20ba447f49439456250a8b4ca0513c20fcc4d3516791fa28d44b351658aaa1452302d0450c09458e02181dc9dc3132477051619e1614528afc5c904f9455634c9154a2a30fc44ef428b81fe0a2a4a5c62712953c5e8a880229c831a343458e411e2e07aa8aec0e708594466128911905bd456e2ed82a720f545661b5804e96732ce442e5115a22a12142418998a2af005400f80928dcf19fc34286e6a2ab1a4c4c55153915a0fcc45e4ffb82663fec16f51518d1a1a2c06f9096a27b01c489e4e8d89323a32288c50d0a22162a8a7c699064d4536471894d05e2262a8a5c53306e9452605583e4a28f1a644c3514587de23ca83dc69920f5450e054804ea28314845aa4e418092447a619ce41070e0de46194e41988a0dec720513f96763f2a89ec557040944ee25e8984a27334c423c51318a0244c289bc8ad0556269a89ac8a5035e238a899c98712fa0fbc4bb51318a06162a897c4cb098627027b5cf6b02953f36346868b0d0a013c7e6846ea23f1a3433f868b0cee447a896c555076944ae0338065035544a601a8090a24f003c00880b6a24b011c1b851238aae0802890c0710355447e77d81eaa23b054c04c511b84a22c3488cc1990539445e0078017013144564f88481134d444e0198099003a03f2888c0fd01ba12d2887c48312fd44362fd8e52a217120c34c9109855643fa87cc67f0d0a108487c51078556120c8785105802e0dc2881c62712c544062ab81fea1ff0bcc07784c7030943f617980ef097a061274bce970c0d428e08090a2a1f719fc33b865a9fef0c0412c8ff6a1f309642d750f78b9216ba87ac01b06e143ce285850f0b1506160d78185064d43c607781b705ee13243c181858e5e1cc436c86e5030943be08085db21813e6e16e8f9b05bd25b609d82008dd325b4374414f8992053a430c1cb10c143b6099830104a20b7a875c1cd03a20a6a874c557153106160c2811ea0b719fc33b905aa1cf1a34345815701f63f4c0d550e589923e367a282f1024e3e32552c5851549438e12c82dea1c31a343458e8901f921c615288708ccf14fc33350df806603f286ec6770d0a0b042e3861aa1b711ac233810d06e143660e885ad0a29435e0ad8098a027095414e4667854e404a304ce7708d9181630486670c09435603f8a34a1a716dc32550d1816e06aa867c4d3096542ae23690ab08cd433603682008dcf12d40cc846e829f192c373814ea1971c8c37550c981a226f2836c2c120d9431e15a90b8a18b04d426a84b2a187135c79350c19d2e180a85fc2cd03fd242e48483f1121542f6206846ea177007400c80b6a173094475550b7820a114285ac2b90c3542ce0208ff514460152858c9a5090a2812857c1bb15f942b615a827ea157042421650a984a22c32853c1990541429608082888d5f1afc35750a3848e0a22850c4b3095a04e421544538bb2114a84fc52b1eb1417e020905f206142761f9897ca1370b540d550998bb60aa4303509781c606aa84ac6490c8a3892849c13f026e10b2848c42d08d5423e3c98e7d12dd42364b7904f0ed5422e087829e92df14c44b750899f8a10b23d9c5990f65414e166827a932719fc33b9052830b06140a7496d8e320a22454c8a912da0aac4c95087859a0c3a842c3cf069541ce0339072a107134c32c5081a0f2281283fc13f05c53a662ed8e991ead3ee67dc81eaa0fb14b427f86ff8dfe151283dc327208a181a83cc8cb090627ba83bc6bd00a941d6216846e9167003c459507382b20242838c06702b20262836c6770d0a173c30d506382e2025a82fceef00a9414600e8090a05b)) (q (ReplayFast.packedGroup 6 0xe344b6804d223e3f2c053807492672ff42228003095608ec1218893068202e41bb8933071a14cc8408afd1762085c108858f1ab52ec6844820b1e6a2ec2844c58f18f93cd675e8c37841632025ffc03f16c52ff62228003095608ec449834101720ddc1c68533186e2bf60e7896d8aae07fc4b685149127000c49991151e6a14d40f6844509a6090c11d84ab000602e41e4917515fa224c8a4858b0aae2ffc78b8bfd042e010466048938d0a01345ac911f08d6404c4494f2f84163cba79ac00312664454121823b0956000c05c8afd186e448c2ab81ff00220c0c4c9834e986f2ffc61b8f1798f208446ab4c37986e3af601f8bfc986f36b41048c88980b00fc28e8b6295fb30cc8bc853304222bf40e7855703fe162c18188da9807148428c8da097ff3cd41088c06846708cc89149338cee1a1416090fc89571114045808500061a1411d8243018624cc5ff81cd227e447c026838d09552ffe222893303dd2ff62908b6297eb33a408b8d6e96c700ac75e876a81370f6c04d494783a23c5a499c3cf1135224e780915d0151000e8c380028d8f16b48ae45118a421daa255c3cb069e0f9489840a984ee195c13d4003888a126400191750476090c249844b06ee08fc1dd863f01721a141a18341071611bc36380a7015202ac89185111fa6108c06e80e716c612ac89f911f1266224a255c1ed1cb612aa363c99b0476090c11f844501721a1406381bb207a1b1c61b83e507a2251c87984d322ba10b48b88b0d0032440488f8933a1c2300c844821117fa2fd46028bff0506163c1ea8932a11342245da4c039772084460150e1a1c23e0c7fa50e1a1c208448448dd4a1c3329c844c58f112f261c44b8a04986f19fc33b85551e0619642e481ef039a460a4a3c243047602e434283e507a243cc269842d22ba007400c91712246447c449cc37128e0104449802700aa1af43568ebf06b20f546e2489398ca32846588c8b1992045c14183d511251b1e1dd863f03da226c72d84d307920f94879842d003a448c255c4ab0d8e3f3679a821704222f7a79acbb104162eb2363d0b31e6a085c7438d41007e1b1a79acc93041631ca255c947095630de6058bf104122f0a4a3cd8b1bd6082466144ab808244d2001c23b0486111424c84930172023404280c3018a022c4a3868d0d16124c2888e77035643cc87090e9089612641bb83bb0c7e19fc342910f1f9a11bc0f685352112108c25583cf227e162c24d8f3504c2008c2a68039186e000c693852b06ba3e0e35687930d6d349e601820b17cd000e69390b31fea000c01580290e7633943a383989a4f1b1c015802919c51b1e28c80550d821e8c3634c379a4e30dc6058c1117b230ec5f8833b1f05349e6939135005600a4676513580aa1af435f86ad0dea0d741ac84f50ed60f546c94d279b1638548a08d269f07018c1cc81c5019e00c47c1510f87161262884cc0b04162fc23eec7dd11c5251e22280c306be0f2c1f248dd97fe082c5f146678cce23741768946a1cf11542484e5fa2da44d2684c2ab1171236e33f86770cb6264c46d489b8cfe19dc44d48db8b922a92222d18708890fb672f89a5138a0fb44ef48d98e423eca3eec2ed1299199e17982e711a512960938f6c888b090c11d84450336064c0d080ab01861444252830d1cd205cc07c90e6894b111412180ab047e44cc222819b014e030c33f823b22463424121823f094a1f7433388f105e6236c32b91a0894b19fc33b865f0cb20b942524667888a066c05380ab018619fc11d91231a12090c8968f0f05e6199c32b88da8fbb090c46c90810fb93c3e8a288fa894b09c413a84a48ccf01fc3334d0986060b8265bc499186528d610b8d7292030aa48774667877a32da222c243047608fc22282e506060c34684827104ea2404252d101094a28d42b489c711e2255c45c89b512120aac0778666946b28d447d44a5894a3c3c3f0c7e1138d3c3e8ce856920f13426186830305ca090c11f88db120325dc2b4898691b719dc33f8659096e090c11f868511b61cc437287dd120223f44e3807f22cd240683c85690fc11f7611f8243096e129634288db0e62467c884856911e222e44da80ef1e1d111633f86770cb6197c22281bb200e031a222c67f0cee196c2e489930cbe1294121823b047e137448084450fb923864c4910f11491f764c491010fba44cc1e98aa52326238400a802103a21f7c4068803092603f468447dda31a2a9489944458486467c8cb919b0cfe19dc32d89930b9212943ee84448fc322e424189b48fbb090c83c91750fba1f8447882f32343163c3feccbb042e36023f0c3ef117a120c4e747dd8d0a2a943e18af9111a1f82222c2430cfe19dc32d823b1326465c8cd823f22da12948ba87dd088a0e341a8800f2295111633b867f0cbe12dc32d899309ba24042d8916d22121f743fe88f10d0a11ac20684448ffb451417983c719711f7634c85c90d0a160455287c3202e1f7419590450ff9465e8cd867f0cee196c4c9865f0b9212942499193047e08ec121919f22ea465a8cfc9c7233b15a450251978cfe19dc32d849308e2197c26e8901096e16c43429109071611bc2069197088b0bcc46d872f0e561da43838445139e257c82d890ca3271a142c08aa506be45d400f83e51da611ba480c6851776240409f8b0d2246099c00b9192a337) (ReplayFast.packedGroup 6 0x13a457384cf8c86133a243c50509da13a450e8a5b0b1e0f1c20087510eae1ab439b87730efe0d5c1ca8ad115ae293c243898f07922b9c2668643099e101c56d8145087a1d0454a448789d60e2c5138ae10bf2122c243811908662a5481e8ada949f0d141a3898e943b141428b82170b1e28740098113143629e42158b910de61bd435686b106ae152c53785f908aa29fa50ec58f09da1dec1a583bb08021d6c37e8b9114351dee50d802b0a221bcc37a86ad0d620d5c2a58a6f0bf20e2c53f440388062a2410b8aec8ef313a426a89a088072bb406684ed09d200d43bc83bb079e0f2c5ce8b750c860e4c3a487450efe1d4c2678403028602e41058e93162d1de601a8aed0a0603342748af1028628745278b9d0c861dec267805d00d61de45ba87370731293e0b88a4f169219144e4477b89da13a432184cf0ef61d4c75b8402943b050c1e183bd173a2dd457a816d02e22e1455a8b490c8a2872578c03509da13a404c805d00d62dd42a783bd07361d143a984030172025a39fc73f06ad2ae60358094951f11542134a4f89d2135c4e0439589da13a41ca49b38b32092a3bec4e913d1101e27484068e833f9c570441789d213ac2cb8416899b13a42758597086e13343be8416899b13a432184370999106600c842a880f190c26640cda37603344d983bb078e3cfc54740cd949e2e9c4d983bb080e2ae45788b8908322e641c591c316ca1d0406680410d8a0d4401a8a8f017a1ba2066c517019910662758119086a122420c875d0ee12bc64d98af10a060f1c1e183bd151e2e8457a8b7895e326cc1dd8af120022a3a578c3c713672e9c2038ab913661d6c37e8af11637146457b4a1780ca01ac3a1439389da13a41c949b3a37613b42c7840086af13b42758356872b017c1ca441989d213ac0688418880f2e9c2c784068727153c1c9440793662de481a84ed09d22bc42a783930e8a1d4c20382170172082c10a8a8f163610545a649b3806e26cc5788217237a2a3a4d9d035006e13b42748ba1142e15cc1a883770a0a141c5d3858f08021d4435691c3173247044d98f0108622e228e1c4eb0716293c7fa8b64a3832e842768b99136a26b44e284311ee60eac5c480dd0045285e5d0803709da13ac50b83a507460e7441189cf13aa39dc8e08b9908622e242109161132a0e0c5d35161868245828e0d03509da13ac5d3858f23820ddc1c58401149e2d943a886ad1fe947062768995237746ec52750bd8556430250bcba1006e03ac50b84ed09d2139c0c1866909d627dc4ec883113d20e8473b91c108e22e9c2c789ff0afa164c33a869f0d4e280c4c284c90c920ca447c8b4d0e5e05540b087690356111c1ee90bca38300dc5cc84311712037478085051cc20d3a81ac3bd16f20f1c547806b206a05b41e18ba0a37f1d543cb5035806e40d28dec16d079946ee1c38ba6849b166c12651b98bfe0e242a543998a9e0e62374c02700a9033635687930ad240c2065c0cd0196033c3745015a02a263a8dbd101236b298c3a151b3863a17943474e99890a3a621c8c073072146ae02691aaa3630c3433051af8bc6186a8d6c015003e025272ece5d03d546ae29d8370a35317ac2364f9d85a63e728d3c5a90b4a1a3a7a6ce8b206139c634986291e9a39c432551a58b3e167434751a383620be403c8150966b06e417a8328966703e407d80b0844b27f41758960814b029411246d7966a2ccc0d5445181de11dc08f86d708a146762f085df0a29466e367861aa32f1a9415f8058a327178c8c3c35f0f8606841f44453820611f4229516b86be0e3202dc245016a16248b54059860e28ea000c05b000201628c1c3011f7d45e62368609010e39aa8b8c0fb011e05ea86dc5010a0a436c855842d00320dc28b6c1cd046d45ae1f38eeb046d459e0dc83289d3b00c43b58e9d01e543d628690f49f5b168c1304eb3841e36022b9c0370695060617381f30d3615cc75982230302061c7d64eb38e121c1c391872b059605fc75951658b260912076c0ed01e145368b5914ca2bb262c2618984a28f27fc50384c311f545164d4897105ee23a250ec52314393fb62ab8feca26b1a5c8a350138bd2404a852c2a921493d962ab8f649fef18dc7fb50c38c62430a845c5ef211516ae08485aa9e8318e47a04fa3860a3e8a378c1cb0de1106e068841a99530f1c1de8ca89d1f14cc28a4af9842e3532174c2e911f9223657c89f1111a22fa1e6c3cd1d1d44c68988219041e085463551319e5e31c41058c909e5f085c7974f079e0e23f2698c35f1a611f3e09087cf0645259e26089e885d30ba44b3491991a20ba448c510f8202040c49d4fed8a6a3fb287ecd730416376a870c51d070201045b1418581de061254dc02715353cbe10882191a9d3c5e7978f16998b0f1c1de8cc491af0fbc4f047dd91ae1f724bcc06312f1393621a843f1c9934b6220843d086634b2104ccb91afa08246f1508986123bd279ac0430f99398e6cc8ceb0876369a5fec27f1cc609e25d8c46309692bf62cc85c09327165c2e0496d933e11dc456489b8ba2226a499c67f0cee196c4c9889b8b923c22252c2e90949224e40b84ab903a0fe441c44458b023b1c8a440038956111433f86770006196444d85d10b9207bc0e6853522ca0f42001c23b0956111400186851126266c1a18341079224cc0e681ed0a6a)))) (q (q (q (ReplayFast.packedGroup 6 0xdc55a475b9cb22a2220bc4ed09d6105c1ce89d50eb6105c1ce812106ae100c06684ed0efe123c4f0475b882e0e740908357080603343ad877f89da0d644e7475b973a13b44e785b7086e110c3ad89e28db719bc0c1818b0cd23a5a20bc12106ae2e7427484171402033436d89a113d216dc21b844314061d6e5c28ab5068646c481e46db882e1b6a303c66f030619a41558607208a462a3a8c0ab07d1105e090840706ae100c06684e9091e27a41accb9d0886075e55a814d806e0d3a090c4e909d604840a689f709da13ac537414d86ae100c066814d0ea2128c5c2838b16c20ddc27684eb1496075c020841720360d623a8c121080d0ec627684eb137627544cf83f907f627e476e887c829b100c1a441218806053409083c907620edc008806f069a13a41af87c91382136c1f489ff07fa000c43f47418d0a0f6c23746e185523aac49e46db86ee1262090c3c909460d5c20180cd03ae0482267c015004203f20ebcf1b170a10ec55a41218946100c37084ed139e11c41ab8403019a060c0c5866913e212641bb835f117e3f247da8937121a1ea484c82a903ae1ef436d81211d462bb45448523017a2d8a0a6c5590aaa133c25183a307521eac3a083c7096e100c0a686e1891e0d220a6c47106ae033427684e70312060c0c5866913c216dc4f18e7311e622f4077814d0dc21b643dc811f21320aac498897d063a17bc350868e8e8313b44d644cf8ea21d04267475189da13a41cf89d88e8313a42b489c0899f155427684e913fe27642c9869f073e136a203c4e909d627da1abc40706ae1d04201838b1d460d241dd83c9099e1d441c38757842e289a3a8c58f149e085c56b44cf9436296c1c3875a880f0d5c3a084030716101c1dd83c3078e3a6c5414407880e29141c38ada880f0d5c3a0838b0b1e033420184ed099e0e1c3ad84010eae1dfc2038443069e00dc54a44cf86ae1d041c58403019a133c221834f006e2882267c0cd0a36163c32184070efe1e043d287b10ada13f42e044cd899a10021abc58f099e0d5c20184ed0ef610043a886ad151e28cc3ad8ad08ef70eec1e183c706a200d4541435786ae133e1bc838714650d5e2018357099e085c56843578b1e100c27683570e761d5420083c7099f3a8c2674741819a163c28d84ed15960e0c2fc877b0e82100256dc75b15cd1dee1e383bb0b1e2b2c1c180cd0a36100c56d877b06912b6e1dd840320012b2e2018acb07860f1c5c68ea314fd2b2e52083870eb62b82547c37906ad29be1ce89d4947b00dc81e4a3986be27923d5c4ed139d1d26558844117191cf621e844315591ad61c68348899f286c53784cf14b513363aa873a890f13b427480630aa60e6a204c4ed09d213ac4fb835f13b1100e06684030812121c245cb93070a292a243c40906ee1414243848b170a044c1a5448b86ee0d2c0098a4b08560dec22a8b60890f102457685050a06121c1e5848a890f0eec5ba83930e921ad43bf82151692121c5c284cd173a0f44203844304162ad458b8f011e3a29da266c3cf0917085c544448789d213ac2cb8417083e10ec06a8ab504d22c9a204c3770a2e0de41c383830b1e122c26681130812121c1dd8a390b2e13a427583930e7a1d343a486450dfa1ad420b841f08760014064851115ce2b2c8108a94899b163c28b8a27099a0eec51c873d0c86291410b83cf14351cf62a783931d0215b2266c5010e79122e1c1838706f20ddc280848b099a1cf61a5800f1466290481b8a3c899b14042828a330e7a0e74266473d86da290422a8a3c899b29045478a3c89170e1c0898409090e0f24522448786ee0d2a204c3c30999100e2818517019a100c243858f09161cf452787ab08122b5c7638af515b62874565864516a205b426b8a95087627ca5a8ca4f1daa2b5a50ec1711da91026243873d1722163c5278487006a145c27686f30df61bd435687590d620d5c204854b017217e455c8b51143a2daa3d5c58f149e1eac39e803509da2b9c5b7806b17221bec3ac8eb708111d6e2c784ed08021d6c5a6c6fd1721293e27683bd072610043a9c7530e891eae2c784ed0786190c20087530eb21e843cd87738ada13e4209473d8b1e13b41dd83cb08021d443ad87370dfa0e4c5c88ad68917100c066858f090e13b439e87ab07760f3c1e584010ea21d5c39b87730726122c21e8b6e8f570334201873d0f5617e42388b4d14ea293c4d34b4d89da13ac4ea89fb15e315f453cc6a30b25293e06684030e7a11c42438503149d29d635185e30c31293e276838d06be3b2c4d683bd14711eae20184710b1e13b427589a513f245ac4ef473d8f5629042c784870a0e140c276873d07760f2c20087510e6e0e4c51c473d8b1e00d439e8357146628761c5834a8e7b00d427684e909d61cf439d86b50eaa10041e183bd148a28e41a5806b1fde2bd47b98a3d0046165c064841e8f57163c3d58f8306ad1eae5208a33071626923a0c7590f36152a39fc01901f9133e39f8b90891713ac3d544878b1e121c28b8741143a13b420087510d5a0d5c3ab877f0ee6050c26784eb0ef6085c568838b144e2b842fc848b04320464565816f152928761e3877b8ef6296a3a0c741131e140c1e383c3077a2a0c53a834b0022044c7698a788e83121c0a184ed07760d0420087790eae1dfc267c74109d2085c2678a828e83) (ReplayFast.packedGroup 6 0x4841b0838c891713b4201835702420d640eb848b139e0ddc0668b9316ea10f42208b9d156a3c6c26989e30ace293a303c4331709122e276848b139d04e609c8022891713b441184eb13aa075c1ac812106ae100c0668b93071a10cc1b38365170a108c21084a30a2a0ebc01180370e7a1d2223fc4d52079075e27681d7132a04841ab848a83af0d640908403019a139c33481d708fe1084303881713322a94373846106d218d428a83a907ce1d0c483819b034e02ac259868f10c61d5c4d283fd131e1de479089a90b6e269c3528971228a459c395855f0e0e3d423abc4e70c5e1a8c4d485b7134d1b9e55283e307d20ea40d091a90a29181e0908403069e00d4303838514fe085c57046078eae286a23fc12106ae2e4c275899f070a0d5c52541d789d611fc1ab8403019a075c4f2447f86b20484234847f0d0a121633f83db1fba11aa23fc35908fe06843a18403073a0d2223fc12108d20da41ac840308d619f42f384090e860ea41ce8515002a0d32204c19b07ba12d21acc12106ae100c27684e90cd213ac1ac89f713b23a7c49e847f08d210244d086e7090a1d6c23580ab0bc621fc5008607118d1b9e274812106b213ac4fb84ed13b211a420483570d0a19dc30c86e68eb713a4090835909d627dc27689d908d210244d0836908fe20c41ab84030e86121423585e70a2a0e7c4e083f907f627fc121887e890b13a441884eb13ee13b44ec83690812268427381a308ca3b7c4638485140111a6234846703421a141f4447f89d20d640908403019a11fc50146e789d228044d088c7090b12145c9460785523a6223fc4e909d627dc4f485b71402178c23388c7081226842408b7d08760534556407b81de01ec52a43598242100c06684ed09d213ac4fb89d90c0e2684373836b06d211843ad8359034e02ac057887f07fe27fc42d8013085a13a4273847f234e1a8c500485b89d220c427589f709ce008c212851513d218bc50185b714ea28021acc60708060d2427684e913b21d6c3a1860706ae100c066835913d111fe27489e909ce16dc23f8a03142a1a7c8d3435987920d623adc4e909d627dc37384610c0e268409083570cee27a42748619172611fc50046e789d2181c4d08121118e27a42408b5b06f62902303c4e913d213a427689d90812048427589f70806033430389c10dce27fc1fe887f01560fa4342844522ea11b2373c40909da13a44ec84eb13ee15f43e483e32326068403783b714021f0c2ac85b70cea280c4a7865b061a1372303c4e909da276420484eb13ee20c471f8607068639da303d1a90f861a142f383e307630e7c28a412186ae033427684e909d611c409086e7076227dc4ec875b08aa0f8c8a483e50cee15f443f819313fe0ffc4d0848f118e28042db86071406261418487bd857a0ce23adc12109da13a41d889d909d627dc37383570806033436d840903af2e1421d81d68db70f8c1f286850b5f068423743b182421b6c1d885af07160f8c1f2867f033612d22d7c6db02421ef41f181210db61ef45139149080615f42d784d30eb6108455288390fb60ff440e475b89d61d6c4fc47bd87160ec23adc4eb2292289c43e84d307fa26ea2d7c3b10db61b9c20180cd09d616bc41789fd154a16dc86e89fa8b5f10842478aa5107616dc41e43b18db6048420184eb0b5e1d6c3de83b113fa20f452243b18db604842d7875b0f7a15f4201885b144e134c1d888931489216e873875a8f7b13ac3a183e3033602ac22a887d13fa267c1fd8f2113751d6e2d786db0242100c3de875b0e861eac0cd883d0c6212d23adc6db024216bc3bf84030eb6216c4d4475b824219fc25a86d10db616bc3de875b06d61dfc52d83ff1506134c443883d14dd2a0e2be84e500062cfa52dc1210db615f42d7877f0806281c42dc4d306911ef63bf84eb13fa267c31884d3096a26ec0cd83f90e8615f44fc45af8922048420186db0b5e2a243d545af82421b6c541875b08b6251c3738403030619fc36887bd102e23a44a88aa50b5e22b412380ef21c91ef620186e70db6048452d84b71506251c3ad845b0cfe1b443de863f09ca12d41b583ff10b629bc544c015069d29be09c813d031e29bc01147bd8afa19fc0c1883912ca23ec55287bd1195216e33f81830fb6214442d8aa5108e1ef62d780ef0f792a0e20181210db6124422a842107c645242be8aa5102e1f6c1ff883894b71dfc8738a2787c60f9433f8f848eff12b4257867f1f211b6e37383570806033427684eb13aa1b6c4f185b713c2123c3bf84ed09d6275406686e70db6278c2db89e1117a123c1ab840306920d3c01b84d511e603bc55a4947827e3cea36dc4ed019a100c1ab81210dce1b6c2698a2713591b6e27690c311e618c4259818f09d613b44ea8471117a03bc3bf848f13c21b6c15182ab211225f2373c4e913d213b44e78403024228cc373882b0f551b9e2be867f0d0a100c0908a3314b620ac4cc89ef154a0fe41ff8421136a21e437384b50b5e02ac1b5818f027a251c537c08b1dad296e27684e9139e20ac4f4835f0f561b9c522c421154928ce27589e4944f04841ab840306a200d454483bf16e91ef61238f8c8f570f8c3a1845506d2066c3d4c63509691d6e37383e28c6b18d431c8514882f15f43a1412186ae100c3ad812106ae2e7420b8403019a0f144da83510886)) (q (ReplayFast.packedGroup 6 0x27bc2c78392858f01ec27489e9073a0eac06683e10b42144c1b4832700f626d4163868d0afa0f7c3a089ef032204341fe8879018e3da400184e4858f16742d184e7234a05f418e8007158a2834507895f126e0b1c1418a1304e228421f0c32700f60f84286882b08062a943d583a9073a14542f583fb08fd14360668525064e0f8403d84e710562a9409086e70c6a14541d48743034e18e434743e180f61df21b4c07b09d227a419380cd0c0e1dfc51385a106be0da428683e11f25143606685810a19181e193807b019a139c1ce86070336069c1ef83dd234a0fec33e84b108ae20ac3bc4607873a0ea419380cd08fe181c33f859f07d20d7c3ad80150a0e0d323adc75b0199181e27380cd064e181c23f83a90eb601ec41546078b4212c40cc819d0e824692193ca3300f70c9c2f9807b019a181c3bd881690b7167c2d08c30902f1f1c27589fd09d227dc4fc87c3073a1dfc3e5c5a1090d1dee06685250ef51f0e2b289ba8ef712dc19385f3019a181c03d84eb13fa13a44fb85b10ba616843bd89bb073a3c7c26a8947121e23dc4b082f103e639c23bdc0cd0c0e0c9c2f985d30b42167c27484eb00f627dc1dd84e50da239647c0887d07fa1f1c4fc460789d213ac03d89f7019a181c3bd84d313761f0c78c87828f8713a4275807b13ee181c3bd84d7145623da3c1c0cd078e401c52a477b89d213ac4fb86310cbd181e27484eb13ee18c406686570c0e0e744dd875f8a4a1dea303d0a10b421dfa1edc13f0c7a0b7a193c07b09d60c9c46243958c0e1f2c3998328864f01ec4fd80cd09d60e5447b882f09d227dc2d8866d09ce06240c186690b9e17342e3919713fa2a944c183db064e05f44b086070f8a1f2c390873305921e0c12382a3054a24ec8d9829b03ce18d2303c82f0c9612dc26289bb073a3c941f183d10c6a00d41b0834e864f19f42f28f25127626ec15284c51e460c9a1edc4eb05ea27f21cac4eb0b6219b40c481830cd217344fe835985f2122a1abc2f7091501ee1ab81a1015601ec1ca84e910fe28041ed835913410f6e2f1848f0f850e5603d84e9072a120c463439589d201ec1ed89a106be03342d8866f09d2060c0c58669118e181c49e82a9218203bc7e3839511f1181e7e486c7056a3aaa1edc07b06ae13a4055887f06b30ffc3e389fe80f70d5c1ed860707f601ec22b863907c6128c1d485eb0bc6069c27380cd234a1d7c29283588ebf0f143af87788fcb0cac82286008ef3033429286e68ebf20ec24187e4878b03345c683c514fe149472c407b87b60d5c30383fb0c720f8c1d485eb0bc6069c27380cd234a02ac20185d30a2a39cc40e87db0fca1fcc267915700f51d5e4c7886307fa269231cc67d08c210221fdc0ab034e0684273868f0c720da41af83fb080618d231cc46f09520f8a1fdc81d102e0fec3ed460787b60d5c0cd8f21034e139c06691a5090e0f6c1ce83e306d20d7c1ab81a709ce03348d285e30d1e0f8631c850c87b70d5c0d080cd0d0a16142c083e108da11bc2d083db091e14321edc68506ae06841f0846f019a16840cd83db1e42121e29285d287b71a141ab81a107c211bc06685a1015616042c280cd07b615f42018aa510720ff43ed43db903a1d6a1abc0cd0b62060c334835708e211fc1ed84870c0e123c1af83e50f920e741d4881d1172271c3ab85a10eb7149428a47579f9224ac15490ef01de23c47398ed88c0f0f6c06687570c0e1d0a3abc3570932160423f80cd0b8e14323a4d189130d181e1ce841e890f0d5c243848f0c0d121e3a483db06ae12641af83e50f920fa4243883907fa000c3ed4487819a1d5c3a085a1090d1d5e31880cd03321164258865711b51d26303835f0f920eec76c473d8a0e144c2e9460787761212245c4c91f123b8220fc52506910f6e1ed841f0e86122c1f2450d8a4a0d3c00a85148917160406684e910621494747441f87b60334274841f06be20c41f484878a4a2a9223fc58506d20fa2234c15701f9107e1ab83db0932033427488311342107c1f483690b2627fc1fc89c1073e173c28a441f9062173c55243db86ae03342d8866f09d2060c0c586690b420f6c2e3849887b711c4247835f118e28043e48fc913fe24f415490c10c0603bc3df88f90e66462c1cac985057a01621c9c0cd0b42168c282859507260eec1a4439389d213ac5ba8b27170a035420f875f0e8e0e4a1abc0cd09d213ac1ab847f0b0215f42c4848b0b2a168c2d0846906be0f6c4d089ff118e0fe42408b6b16fa2c8406a841f0ebe1d1c243839516222a6453f448b8d0a160406690ab06be14941a780151d1d11fe06684e70e860fa423f835f06d214941a78349002a0ec21abc3570e860fa41ce835f090b100c1a4447fa34a16842ce81a308d50d662d0881d0a290d5e0668525019a0d642d085810b0a0d5c28a44038a4a03321acc685090a11a21abc01506ae0eec1a843578cfe0d5c0cc881d073a2ec41f24357802a1a143e1834e83af19dc33a91868243142c28683690dcd0336090848b03ae03342758a390719033630380cd080604841ac848b0eae075c1ab847f1726110455a447f8e7a13ac01b80dd06a211fc513835f06c620bc01186351f3111fe01b847e8c0f03341ab860702420d5c5c9473d873a0d4401b873d0e92128c3ad844108762df23adcaad08662aa23abc48b03ae) (ReplayFast.packedGroup 6 0x104a144c1c71e69062e0c580f1070e291a0c5c18b18c22e0c2928215042e2d1c542803505122d7c13a8ab3148e0d3c1c58b8f023210d445f4289831608545a38521051209d45594289948e01045aa8271166d062e0c5820b162508962918b091325062e5d180f120962dc419e818b0a4607142a0854f0f0e1e4c2098a46831716642cb8b2511462e0a0c4c0d10876165c20e4183879600d4049414f85fe3bda09ec5e308cd03363bb876c80a704f406685c709da014c4e7828909d6275409e848f0bc611fc1b2814f11e6100c41180cd0b6219b42738189030619a428a88bd01de062c5058ab506b2278c317858f13bd062e45e89cf11e616c42e6827313c6188424586a505ee25f209ec4eb09da014c4ea8289029e23cc20180cd0cde060c0c5866913c2273c09e8357117a13b44e789e109d627542d8866f0306062c33480ef0812120c15183ab155a24c41368eaa827b16c42d188bd044a102209cc13d02710a26029847f235613b40a788f3080613ac4ea84e913b203342d8866d09ce06240c18669139e0d3c007803506e22d4c28585eb051206540f782c702fa1a3c4ae863113c60bc424588bc858f0a8c2018053019a13b41e28613066a277c4f082c712f90a26029847f08060d3c00783710a162d4c0668289187d11fe02984ed117a014c276847f132a053c4798403139e03bc1a7803715460dec510447f80a613b40a788f309d6275406685b10cde060c0c5866908fe16842ce8fc908ce273c49888bd091e2784154840888ff014c276814f11e6100c066835707191026077848321810f8601b80fc87570a8c15482a513c225f42f186a50c410d5e27584ed13aa16c43378183031619a4238848f139e174c4f088bd01de430415182a9055624c44be85ef1d56446c184826d12ba0bb4550422585460aa47558930829f014c27684e913b2053c26a84d7080613ac4ea80cd083e0d440088225091e174c287859f0b420ed4368422580a613b427489d9029e13540668f19200e26b445e8783078e286c08c8a7e829f033402984ed09d2276427589d51046100c0a7885b026a19bc0c1818b0cd208941a780371cf230fc7848289878a164a112c823044a216c7a085150bd60d0c1b2828908da45e413a8b948513208c42d88bd044a16c4238848f0ba62784318830d02f63b9407590bd12f908967a0885b079600d404390c31cee0d3c2e9848f22c1053e2768053051226b2090c6731edd01ee7c7864a80a7033429283ab00f60d5c0eb822500a619dc090814f07c2224c28a83a90e8602ac1fdcb3f0ead0f8603d8053078a03320a7c3ab00f60d5c0eb822500a619dc33980cd1f2a0e7479286530e86174c1e2819b01561a941f0814f140e26a41ff888687c326644f783ff10f1053e1d5807b06ae075c2048673019a16c43368189030619a41f080eb04da09d40a782df22990f861d5807b06ae075c20483fb07c11026474840791f60ffc42843fb875601ec1ab81d7019a16c43368189030619a424580ef228a2ab41c18ab487c322b446583ff108d0d5e112805300f619cc06685b10cda06240c1866909d6100c1f08f951e4a194c47b85d313fa2794352898306ae23121f0c40309d620bc112805300f619dc06689bb078a27e41fe83f910fa267c0558f2c878b1a8c34f85d28757089403d86770ce6033430883ab073a0f8c1ef845509250eae066807b0c2211c411280530cee19d42d8818309d60eac4dd89c7078a11541f183a90806174c35089771f8e403c49543c5819a01ec33a86770c220c9a1d5c0cd00f6184402982890ca6100c2e943278932124c1af832685131d7c066422585120a8c27484eb13ee08941d5893d072b3aac3638e9e844b01ec1128289072a40321d5c4e900f6089414482a7130a1a841d58a02872b13a427589f7054619dc33a835f064e231c36386e0851308942f9805300f603342d8866f09d2060c33484eb13ee0a244d081d708e2180c29287bf0ba61ccc19586a113090a26112807b09d20a2450186a10d3e261416389fe851308941ca87bf0e661edc38b807b0ce613a40c1818b07562614144914e875701ec27486a70ace27fa1cac0cd0b6219bc334860307061802144c2e505ee0bac47c89631cca43b4123828912790b1e06685b10cde060c334858f0fc9089603d840700a619dc06684e91062280430886a3232627fc4d0840307f20ffc4e0887f015611fc1d8874280a7089406685a10a0a01ec33b867509d213ac4fb832706be2684163846b0342231c3a1805309d227a42408a4080a713a4029887f1cb245d2163c22509d201ec33a8677019a168427589f7058e0c9a112c0cd0b4201ec33b86730cea13ac1ef839d044a12c46188199072a0eac23583c513ca23dc2638b81086a3c6455843ab80f619cc33b80cd0b420f7c1ce82250962066c1c983e8872b01ec3398677019a16841ef839d044a12c40cc819b07d219d427589bb058e11aa1c9c38b083d089603d80cd0ca619cc33b85a107be0e7433681830cd213ac1c984e5075627f44f285050cee16c435389831fee08941ca43df87c610243a143ab89d627e43e189fc872701ec06685a10cee19cc33a832706be10243a1839d09090da64d289a90aca263a163c611058d0c9e2d783e8858f0d7c24c407b819a01ec19383e10b3e168416386db06be1df420487430afa))) (q (q (ReplayFast.packedGroup 6 0x1a7c16d811e8387070c08f83cd011a047c1cd8e691fbe070a1e6c2bf039e0eac14281f31a9e07346d581c301721484600803f09562d8a1cdc11f01a6141c00a84d906a10b6e26c8f70857f07440e780d31e1a0afc1738806857f204411f82be859702ac3a142bf850a0b9c408824103850a160e881cf01a63c3440341c381a6047c7d48180830f200c09387ea823f047c0e881cf01a63c341d581f3100d06061d5821d0489047e0e881cf01a63c3440387f3023e073c17680b91802073c6a781cd1b56141c00a8acd1d79047e00a801f01222002069c01f039e005406984e90486047c0bfc5671071034e15f881107560a140f981cf0ff20b6c898808d023e0604320856100ee07446e7862915ae1f5c398872b0d961c1c3908f5b1f660b2c0c3817f01a604ac0e78d4f038620c43e987db104603041ce802b007e0e6c6f042db839e44c416d91ac850b0a144034181850a201c0c087f90756073c0f98de5039e44c416d83cf23590b6e0e7811f0ad644c42b3808d0486207a0c0c285023e0afc1d5801f039e005416d87eb0fd218a40c087f5151244c216dc2850ff2047c15f83ab039e1dfc40181f3024e3d3c6f287270e4a1b9438591a30ace1f6440983cd05b51dfe142811f07563ca439587211e9e201a1e6c1cf002a1dfc1e6913085b73d6c405428583a2073c16d8133027e047c14282dd85ba1fca142c1d1039e0b6c099880100ee1fec142813f0ff2090c32547fb83a2073c16d8133003e0054274c09122610b762618830850b07440e782db024604cc16e813f0ff2047c15f83ab062e007c0e68015101e1fec3f584e9098620243ec8091150a01e452d8c83050a3272404c2bf023e090c2b388129003073c89847f9823e0afc0e881cf05ea0be45628a210fd5047e15f81d1039e205408f82e705e6202451087f6823f0afc40a87f905460ad416088010fce21040db8699229e1cbc08f848310591fe60e881cf07562b6c0f9880905b604cc3fc4adb857e20540e881cd039e36ac6e78dd30506200415d884105561f9a3ebd1670fb51c4634a91671e521f5a15dc1d1039a0aec38847478e8e25e216ec1d1039a073c16e82db0cfa429a56bc3ab039a073c0f982ef1b550afe15e81d104f20afc39e4ad183220ce215fd19703a20afc3fcc4cf04ed0eae3fc823d107208ec1d54acb8d2a2cd241fc69f0b250eae3ed87f9075620de1fb8822906720c43f984bd1055192e41b87f5107e192c41948378d36159c3fb883702523db2562c81505de200a414c8290fde203441680790c952ad600a8507069d128603c8a3885d70bac8b343ab816a16241d540cd819a1282544c243012128466b4820b1ba504fe09f8a888e0307440e783031e19180e33e867505f6284416f411f8bb6040436c87190f72047c852860301d63f3a0eec03f00560774379876b09ee13d412587011f3d077673e870f03ba13ec1254ab385be0b6c558c55b15312ab63518f109553182c308868e954726a447484c313412a862f0853c952b1a547918324851314c41444a8f897a13245014a8983a2073c31e82e2950b06cc0d887d8950712d4257863109c929fe0eb87c694fb266c0b94a459ade082c6eb45dd8bba291253ac69d22f929be35286a30489296e04f8f332345295617e8a3a949f179430d42a78bb60a9c30146e18252130417986e08d5f1abc02b4a4b836e462a0c2c6990556061223fc47f0925291e6f8820b1b3d291620790b694833a2c8374a3985ee192a519cfab1e8928ae03c8f6c9447067c3474a15842e35f2388c5e505350936141824d0e2239fc50a4a2182660b6a50dc0d11d390e6e006874d073519a6128829b053219f43344a158a62458a509c67d0cb528460c78338941f06f41858ef4941b094413c4a0b833206440bb49fb93f637941058d7e93f708546a949eb8afa0f8a4efc0b51d0526ee1288356933f08f4100412f825e03e40bb4963a0a609fa4b0c4c911e112a634784a90eed25662e7861e927744ac868490b8522426a336c66d19d1236e0738e9e90ab1684216482f972e01c40fc882f0355172e34286770c410eb605783ac8b8b17142e58514905f043c59e44eb8d4a13aa40bc67508d517d635085f48fcb08040fe855b05bd1f0e2f1846a8f7f0fc44be4425952209da084c365021210923dbc90b10a9109623584250a291eae6b985f91ae9106e21a841a875b0eb43a147838afa452a089c34b02260d223bfc0ab082d1df61af87508ef714ec0f68eab03d51de62ac84a7076d1576039855d04011dde8d3842c8edb288c7f2475f89360e423adc4a308591d5e0fe80af236d1d060bb900702e51c5e38b8b0f1ffe1d0453e41d98e1e071c2cc80cf0f0e1aac0ec89ea8e83085c56f47338a1e10b238bc20b15bd1b9e2788f5c8b4f169c13046e180fe3db236dc59701a23ff2362c46506e91a9e0558edb06be45d41e591488cdf232c45c83ef117919b63368443087e368a336cda70882367a334c19905bd192e34a812909863db231cc9470c7a239417146078c6e438a300c6331dc916be1af91488acb13648d8450d83fa01b489044eb85721794310448b8d8e3f22242c1b71efd093606a824c88ff19f42374409843231ba201c2f505ce25621d5c1cf22d90d6618e8107212e0d5e2f2829c83b741ac0ed42f1836e06e4423418b83162ba2163c6c50f3a) (ReplayFast.packedGroup 6 0x163c4ff40598396318405080590d0219e425b865f04ea2aaa02cc1cb0a4a01640828c610a5e26dc51f83b914f60f2c01a8b69069e0f541c58b56877306a40cb8077028a02f406388508397028425b86810cf21962050c059039602844f941cb89de2a3c0e584bb11fd072e2778a8f11f1041608284bd09de13cc4ec410589e623ca050c05911ea13bc3cf40598772072c63085b500b226dc5578431155501662778059014227a202cc059061a27ca050c1cb00b206940cb82710d0e09ac14e8301060e14bc25b819f077205d404682e509e2139c279887912fe257c4e789e5126e22fc0da83110d2a459c09680a1020a1aea2dac3b900b2072c1358c6104e213c4078878b01da150477f85f30d9216d430c46c9834a1a1c14e8ac715ba2b2421c8283126d18660188f5883970ee43c581cb005200c451441cb8d9218640e5805902861c3436987b1154e098c38487948e1b19e4278868701ee124c38682630c351c465c880f08d9318642788491039614bc25b819f032e0ee40ba84f307960e2c5bd8b6707aa273a0e5c4b7033e065c1dc81750a5e13c4277878b088610e45c588a3084e21cc42583cb165a16545b3837716f629440e5833b008203c42a783d50a3215043eb46198d9219e434386188e1b13c427780c90852270a384c5950b2e166477e8b1e8d93016436482630772050c278888d17362abc5718b230886148c58146c9877219e427886870c3a22345cd8aaf088603c44dc89f08c8f03b452b8a5e87730ee402c84ef13d205ac66986c8881f0c440508acb03721aea1dcccd301d6016417281a509e21a1c277830d060e09bc134829d077212ec4fb8985118e24f434a81b708ee040c43843b9881e262c4678945054a2cc202cc709096e065c0cf817719a614bc7ed867907722d0c388870d13e60bd4323805912fd1c4633c84ef14060bd4323898500b32e2c13980588e1b13cc25d89e3110e0fdc5618a06877313c427784f3077227643a789d487731c240cf84b70a5e3f6c207819702f2021c277870d13d221e424e84890e22190c1dc4711833e12dc0cb81770cf22d0432382ef05ea2dec4af897f04e62952386c40f09de12ec43f83f7158627fa1dcc4b70d1613bc27983b914f240ec440440f89e213bc4fe8a03081e27ca384c4b70d0219e432f4701854a24aa364c7010d92412c10b88248d93085c364470194ba29ec105849d135d1b2656c849d15b914be364852e8db7432c7a346c98d921b6a378cb6d093a2dfa371c24309d11b6e1e184ef0cd719ac4e046c9896e1a0433c8fa68cd7272425d89b48ccb1b0c2ee456f801e3faa0fbc04103ed14be277852f11ea23c425c88f88a5f13bc43781c313690ace159860322320a743398ad089431a94568835689130fdc4f7444d8b9e171c28a42eb8906278216ec1651d2507de226811901a212243b886ad0eba40720eeca411fe9061e08b86da82ff01f40bf83090756061c10e8f7b048905fe0bf883c8303088c3358f4682ff1f6c0c0824102fd06060ee863f030e01f40c081f705d60c3c09f82dc85d701f418084b700fa0b941d58811100e0bac0dc869506523e5439588d9106107de0c081dd030e07dc25084d51f2a1f1c0c344a1902220c40dc869500fa0b94194872b0e420eac1808fb3100d07de0c387f300fa18fc187881100fa0b940e881cf0d2a28ac09182e30ce61f1a0eec56b103906c63189082830f1fe403e81dd0e020c3441187db00fa0b941d5880703e63d6c38686e503ee061c3f581b100f21dfc0a541f78fb606e403e82e507561fec0f986651eb61c243918f47024e1fca0eec7f900fa0774180883d03ee208a175c3ab03e6027c2b782ea83ef1f6c408880703721a543fd41dd8ff2014c03e82e507560c5c28981d10042007c00a81dd0fda1fac3fb85770d2a1c44395872d061e024438387910fde0b1409f80a51eb61fc421681f70c4e12ec3c687bb0422082c2978c6d10c231da0eec7f90fb601f41d5851303a2008400f81cd039e00540ee87d5061e02443f3882d01fa0b1409f807901de10b46298c5f18a231546278c6503ee03542cd852d0a3a1bc20eec7db0ff2128403e82e510020b1409f87e30e1a1cc4388801f002a02443ed81b10ff20eac04f8053062e0744010880f00f2130c09480a52346296c3ef877f01fa1b8c0808c55189e1b240ee87848fc706c403e82e50dca1f8c407807909863a523f1c07d05ca073403c8a3903de1f8c1608829220e20d2400c30f00f912863ed807d061e04fc3f688271016128441047f98ff2090441c47fb80fa0b941d581f31d9e0ca23fcc8370fb51fd60258b4e8f9b01043e647e99b9e082c6af47d98166008a3ebd02506b51f4e318865a8f9f019c88e454b8d0a19dc30d4549810a031a27ac54b09ea15222eec029208d033606685dc8eff1f7c3f580ef10191dee5858bf08e4f082c10b8c808e4b31a41088d3c8d97033c2cc86f08d8b06dc3e74641833a288a2c0c49307190bae34a82ea8ac301343bd44e99696405212ec51304b912ae15b89ba888b14dc36243cd8c62433a0c1c06b03050eb62c083ac816308741d580b0873711143a842db86023fea15fc38121650a162d08a3684bb17a412e41c3898e259a08fc4411c99034e29a8e4080fb0eac14281f303860afc0e782430fb6034c40e91ad00fa3242069c0d30386)) (q (ReplayFast.packedGroup 6 0x8446ad497b89ba1f4c2724723863a1c8a4a4cbed042e2efa391c10f0e463aaa494c92904222be2494cc6f0416323a48eceb51add0d360ff81fd0a060d32201c40312920bbc4bd48bb83fe07f42849104916b1a7c32d4891923a0a9415589288f3f22ec3cf889111411e7e3cf88b49557046c08e8bca955317b414e4aa78abe1452542ca85061d2a7673081090b5518de1718637135d1f3e01987ce869b00441a64a9784a20c3a544c5ef0e11236e46d8eaa94f719f453d46178c2e1432542c26305c514e629c861b0bca07aa540c0831ed129462ad8a5094f7157c2f64a75a162232a538c63d20fd29a6343809894bb3a4c0348a5b860207f2404c0171011295e0ac86870d7e003c04a4a5185a607fa521c2e3061d29061d087428e1b1a943864a3f837605d248fc651123d28be8118193145d28de8508426945f433428486789457000c1874a298bca0adc53a4a2388e244e2510cd6b07aa35b24f6c0e900451b9e37385eb0a29270e8cd849890fb11dc43e49bb86ca14f24dcc4bb130926de1c08cc0906b248c41a898883bb146c2fd81dc84bf097c17189af8c761452309c5090c25263630c842a923f19541dc479f8f3e0aa448f496782d2070249ecfb5201524ee1688159061d24de68b8e25087638722f6c5ed0bd21452496c98d108d242e2968c84920318d446cc1390965232622d8f129147080c2878260910315641dc46138a1e17c2306c60d0c260ee2404c01d02211886310816102aa202230bc2d10355183e3078617077120d615488a4906320d408e883090ef01b405b484f909e21dc71d85fd1c6521de2fd85ff1c6903de78a80f690e739dc5cf479795761e5a438c87310e230b2439c87106f638a2438c379070e308a437d19d0c35218607c8fd2909f383c70685f91c11212e40f867d14e921160348ab303f921060338090907b0cec19e8e26906f2cf4702483597a2046c6144831822e3482417cc1522fe3822416cc07022e3402414c06721ad209e22c8a8309b9209608b88c89043075400381ab1cea19e240fc5cd0d3a196a40ec19b032605da40ac67d0ce6186a409c16702b606aa407c44b0925150603485411f0d20361c0905e90173be463b454180d215040af80490c39202608881aa900714b46da48019af20f546bb47fb807e14b451647f98d0e02523fbc0db0045189e06280c3035501ee094862700f51fd6290851918f91fce76686588fe3421c13d47ef8c6a12b23f6c0df02211fae2918af68fcf021401147e387e6281a3efc3f311e51f563ea820b042e324a3edc9e307ea221a3ebc6350965081616c82048fab31cc1088d508f7735641088c7a8f6b082c6b547b1827604dc011479f854a0aac49647918c5e445a3c5cfd3018d0ace12882fb05651e1605882368eff089c2ae4777809201140d5474f80820e043a747718a3639ea3a7c1170052015a391c2d503551c4603881aa8e1b179485a4709856a44fa378c3b50766156425846d78dae1bc408e811919bd1bc65f1811b178d1b5e5fa8bec80b301643fa46cd80b22aa2364c059105d1afe02c893a8953016425446bb80b21dda347c0591215143602c850c8b4f01642d3435980b20d62345c059231d1a1e02c912a8d0301648d2467980b23972323c059236518be02c8b1c8c470164366462180b23eba30ec0591d89186602c8fc48a8301643da453180b218ba279c0591df513c602c8ede89df0164761442f80b23a221dcc0590d1d06ae02c81aa83531a4c86941a581de120c480419787ce3df20c5c0590fea0dc20a4cb0d0ba503c627c839681db3f044e340a18a621e1a02cc0590d02052202cc0a100b203b464f4059829201640c580f1085e13ba078c68701420a8c33c83b901db0524076819700b2062c0158037200e14941a7837709de03c42a08646832f03b40a480590316065c80384ef02923bfc078878b0be6150430c419789e20ddc2488a4281db0e140a480a1023a03b20a4c0a1054619e427886870292187457141499452028402c818b0352065c2798149022e213c2178f4915a62974063884515b1052654b8059031603ac0a4842f14b9028602c818b0d1606a433c819709e602840d28621145229744278f4901e22b4c56c80c70c451886340802b014203c42a08eff0c4227b2340c1a510ed191e5388f588c430ddc2f98f588a5f2e4437a86b1082502860508ae3034a13be10b8a80834b0164217818a820b166c12740a181420b04082419f80563d62050c1a9034a19e42788197033e1a1c050837713da1b5c31084788143065c0d28647145e2b240d4819f09de028436b80590316213c21780f1165e29a405e90e089df13bc35f86f50e2113be01584ef1fca2a72076c0f101da14bc5c8464780b2062c0a4842f14d11876310888c8b6b165c4cb452f9d5213be0158ad489cf007410143b98c3a04120e5c52315f90416278888c80b3072c078805901d9028608c811b145d016602c810515c6072c05084f10b9a223202cc1cb0a4a028434581a9032e13cc1dc834f006a20fc02c80c716ed0ee61bb805983aa07bc28e83b90f16041402c81cb18c2139c5bf80d1137a09c40a38b4489cf0ee43c5854109e211d430c44898912273a1dcc1cb014212dc34086792071041677f81cb0b9a028202cc1cb00b210c421c8c610a5e13bc07881491586191c54083cb0de2) (q (ReplayFast.packedGroup 6 0x26e64dc898a9c6b23fc25d88f896df2dbc4da4abd98ea2af463548f391f621441fb88f28dcf19f434286890dcd389e6bf8ce1028a31c24aac09701f6057c3fc44e782ce056c35f42ed85da0be44aa42d78ab60b5c27385a691bf1a7c090865a8427084c8ca88de9c3b1a7c49985929aaf00fc2968d569c0b02f43fd4df19be2262c17c88e29be30bd417988fe92c325844e44b879e822e1c28a4de5a00618f436345c18ad617021d4c3a909b9378e766865a9bc30c3c1348a708e2301b43884abb95761bda6e9c01320a12606538855d128d061e2fd851b030d24e649c82a51301373e0ae84e48e031c044bb48038a56200a4a2c945131536d64c582e712d136ae121817f168229e26afc10d016645623a9cfff0ea629da6aed13712e123560d088d49a1308f42ae4c9392ee34244e34a118cfa14f2453c4c31401227e6498a109133227c45382ef11312d6e5ad827e9aaf3bc42a24d5584f2407c13f47bf8f7e25da4b6c96d1331354e05b842e993b006464e4d4f8a56067a51aca3519612e7e8d58b9e9a7b367c10b8cce9a5f0cc452883b89a030d9c0274cd39aaa084463b41f983f208da3f3c08b0fcd33062c784f4973f422c1b68b9f0a6e0a7a64fcb91209e13fa2c4c589193d0926067824898bf317c10a820b1bc532e65f683811b0d26de4db8bbe994b0e1c5f64c9f816a08da433c51d172214b44df447d88fa219a44fc2f505ce227a64ec01702821dda39fc00f0e7d325663f82111ab9324e10782151a99035e86f884d01b2035c3138f8697eb0cc41978a512022440473683b9052e185a561cb6904c1170e03480988b7b2cb4780440997ea2b0c204447388e622fa27bc5c309ee16f2640c35f111931ee0348c618456448a62fcd57041e35f262acaa5059530e6261887e980f190c60e4c018d4a28ea5facca5042e35a25e5c1bf0d4a0ce25e3d1150f052ec655283e2974f462c195913514092b7e4bf8a8f11c51e0e3c18ade95ab353c56a8d3e925b0ff48a847bf8f7e217223ec47d12592c1628e852d16092e8e5d18e4f086a34ea5d1c433088234ba5d0ca07110e0fdc4f14b9d93fa11dc46741c3838623d250ac3ef139d1e0e10c8a1487631e0c2c9417386c20ec20b4c19902e505760b4815d03550fe61fc8748973704e425a4b9980fa05ac267425f826e097a258c63509612e5e0b2815903552e4e180874104f929ee3428a7a971f122c2494b6981be2da25bccb7913dd2e362cc89968eb73b4c287875a971715541db461b8d3a186a440d0f30d0115562aa88809713454c4654b85954a1d42306c55b0aae18325c1c3c7077a331a5c0cfb507692dee5bd855c90df1a744374b7f85aa409c1304b7d8bca2dd25bdcfb51d212a5e13f8a9704f52de6465847713f121b643689ad07ee2712309c61307711f7e47487df11f52ba64c388fb119643c45034a2f87ee25722eccaa507d1150633f83e88207176408141db819e076a0b9c19102e513b68118540834b06bc0d2440f89da103a0c3c43b030d040e0d7810290e70e0457446c9846228ba2a4d0f510e50a9e34c82a689e7029c2a444a1806a421215cc2b90941111602584448947090c0bf445189460f2428183b7003a1414216431583aa13ca0edc1c703b5032e18a80ca8207040c228418589060612347c06d0d910c7618e868e96eb43ac7e5493380fa24ca23ec3f11f8222f423e89d496e3131447f4b6f899623d25b6c0b703552d86121817f16c103a62d180e896d70a748758e7495532aa40e68298928743ac79e4835928620d24a2c8cf054a2512380c70111712da607181aa96cf01f47e944cb898e132c4f947d38cc21f4c26e4b659cee11aa5b0cf09154d0426010810896bf2d5c73546e78dce0ee2145c5db051503a62d080e892eb00cc4ba4b5b84f60c0c1304b57810602240114b2f80fa2cbc13f4b539cee189a45ac63311692d4633f865e969f03e407d802296970de461c4b49837602340634b4798520e1c7194b45806a0f3c4144b43963a0a7a56ecf6715b92d062bc857b089a152a279c00709e52cde0ac8626894f129c26d4b3593360f442ae82e29663146c3fd4b2f81f62182596c36506ce2402593c139095d23560cc80751ce9084e17382f311a908367028c151ad2438470642098412083464a820718f1083610682131aad2c964cd8a3e964704043624937888624da590c42f01f92c7e4e089b5097a23c2252c6990949288e238838d14452c768bd9174937717ac4dd45c580fa171432d4af595ea085457a820b1bcd2b8e34f85930cfe466237fc16b15c51a3633d868d0b25045629686ff02292b2e565820b042a36aa58bc51d0ff52c4e01a8e768f8319d43e04b119d7a36da587c50906e92c36187825105c52c261de8cc895fb082c10b8c9895d314745744af995f22f7c1078be495f3082c10a8c0095eb3acc6ad4aed885e437a167c159059e0c3a574c02b20bd2b9e01587fa95c709a45214ae1842e08646bb4adf98f2085465c4add8f620c3a271c3c709c52b6e280850b0ba52b661c38be695af0de41bd8bf0830f00a40c34ad59af22b246bb4ad38116008a568cacd09bd2b262a98ac8959b0c3c1318a70959734f41078d3e9593018c1ea902f0d712b1e2ad81fe85130cec14447538ab60ee2271c3d509c61d4c2024ac5976a085c5f14ac3842a085c6524aaf98fa) (ReplayFast.packedGroup 6 0x8ec13e82c10172206c1c5834d061a000c48f865109261374225845f08ae158c72d899b096a2dec4f04563806a20a4313434d84fa02e42728493037605c47e1844b1cb645d428689e0830b07b411d82bd05820a8c2b18c03030a0d324abcc9b1369061613e830d00060c0c1728185133645d41c5894f1382255c2ae81ff03fa1d5c5878e6f0a1e0074848495786ee02e44ab8fcd155e1eec28c8bff078e30da4e0ce5f04860f0c4e081f10eae44cc4e2c3230e561c1c4d649c18786255e12189c50dc3163c557418585ca090c06180351daa41c47378743038619bc89981850ad21b821a6cf3f180609f4181823b05820d3440d91151e2d24264ab89c11f62242264dc56913dd1b1602581108ac707b411d827d057a0b0415180b918060c3418180030ea2326c1c685631cb6266c3628b7b0926361e22589e092b7163c3fd46c59cbe0b94121913306461cc4372866f08e239bc89981c30dc21a6c0c28f0f07de435487f895a830b271c4da818511e1158e1c6847106ee0b9412180b9018a3fe401a8ed520e229a473780ff0dc219bc89985690ac61b1264dc0030ea2090c1f64c0384863b622b1c5630b1e300c6c58d491ab62b246c94c0384162ffc6d749b7955e0e247e642898512299c64d8217136d26b64d68f5b12110a2672d8f171806157479682171a8e358c6d18ce91b0e363c2cc80cf00be153c1444f2d99122efc5ff8c789e4b090c50389871282190c7e34add95ba06aa4f0c7d5155e0afc7e6461394a2185c4048c610c260802489c9e11eb6244a791ce7722853c8626f84930846251a2f8c4591319169623085370b4a17c278ad14308de108c0114f118aba3c5a5b3c16f16ce058a786c19b227a46d277fc58f1b41235e6d08d470b1e2cc2320c8d71409081603886410ab6081277ec05f0731122e2458eaa8f2f14642c787970d6d3bee02681ee9bb33b5452687430a020db20e6c1cd009a008a6b8cdd9041635c2604c20b181137d66d2820b1be92b768a18adc9de33b5475a4ee1a1ba41b45524ec18a4a0532194d09d0fbe06cc7b5832895a720cc56981c291eb25fc4e789ef11ea24347678ec090ef12d433f88769dbf08645f2463784d618da451c63121411b2e2a786ca85ab01c45b482d511453b7689d88e28dcf1b9c23748ef9dde0002469c6671dee4512177c58f22b50bb617688ef05de234a587c1fd03fe005c5874ed38bfe443265ccaaf1f9a0e043ea45b98a3616e25a3c5190a3e36a2498cc291afa2d1c58843f387e624c2370c6e113892bf610c8c7c955f2bf45574c9b99720e241be8be68b7317e42dc4a11877a25e24edc1ab16d2276a370ca05130e27fc47d91350dc127de17889f7036a2172150c20b19350a3e0bf8e75051e0a824fbc2f11149233e8ae83230e5e1dbc4678453098627da432c09f10c9282632d8a111bc527f62bd89ba93eb025c0b387f893cf0d7c5d8492d90ba24b44c348c79402231c22989f6918727d4461845313cd233e50489fd08a6233a1f8c87907e226d225fc9f3097e27a2378c6f1095d02de03280b69d97003c00c891a9d8b2e842db84888edb1db47fa4ec38342404a75bc31503d53ad61c583e49c9b19d472649ed9ece27b2758c629220523e656d90050f51130626088f111fe12fc47c40c183723ac4060425584aa07aa6a9c87907e30fc44e74877877214f431a4231846221da212c42504fd34e61b085d89707034421c89bc96ff1b0c004805681fb21346a980fc96fb0fdc49844c5806e2ff225cc4b9098a280a3c8c7910add07de21a81f693bf277c69c446981b211a24edc07116fd17ae1e18b8284bf0adc5be40218042097a233c52313b502ce0598f7883f317ac23340ad815a07e22fac2ff0be91b260cd86c8846b155c11a47f783a21fda41cc17f048620e240cc17f0486206254ec5051539209e0cc88269363146c4d8407b898601ea410c1cd1041171634e85c496470a945914e359c6a23d2759cc611d11122624488789d03246c4e447d78fae141477c48a7914e23f2517c5ed1d01246e1b18e7290af246c5178856953702f454d423783c608da74cd02d03423eea74bc1ed0b12091274acc6107713a3e755849291ab235414e4e8ba066025c7b082609d130b5c1dc4e8383be091211ac23521993a0646a90168dcf19d43734e2583d607ba711c5ed202d387e7128e1f0bf2388a260d12f0981119e1b284668b0b16145a34e7f8e5e1c64852458587060e14616413186c216141f14075826201d273dc74307ca16141b94093903a024a729c7d91c932a943a14d3987c60f94022911e9a67047c6968d3898bb34cc729843b1c911f5e62e81350fad39e68d583e7098d39ce3ec83e89ce304e43d44a41909a40f45b249c980461f6452044c1939213045014e6d80da011e02380b690ff21fc43c48a7914e2822734ca090976280243fc887097621fa5b6c9f111fa1324504487584ca0f6a263cb591d3e2cf20e1c4c703851f5e77c8c5d0a161f5a147c777051e2db2436c87510d9223e241888e9cc336046be85f91b0524b61fb897c9107211c45e83f7119521d6496887507de220a3ecc0af0fb1397602283e89c9f2da42d34e4d8cee14f20b1c16302ae06aa5efcc6b017a2f7a58fc0bd18e1227642683b68387070c58f40cd912a231c44e80cd1189131e58f84b9098e23e2720c135095d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c0a081090cc20ba4084866109ae1b1c04681bb1e7e3a8c1c6905502050ba6041808903a20b040ad8b53092505060218021028245d413181d105821984174832909a61b1c1e683410f060bbc44643cd85822f1a194c23b00060b043c191310aba0b2c121866f0fc242041f782eb85d6273a177cf0b102e378a174c2630cc207b48ba800303a20b0417484d30932124c363838b068211bc33a8a0885d3098c330823b00060af416082a31036397c121838b0ea225ec899866f0d2244c419581f10e561c1c4d689131e1e442c17988f48283010c010826302820a261e7866082830af402181411cbe000c0108263048e0b0415a82a304861984742862d1daa2d1401a82cb013201a41708c5f226619bc144890885a70bcc8994289974e246473f82e8830b25c417988e88283010c0108263058219842498ed5104e158a021c02104c6300c02180e3811a0422021c02104c60af4160804301c607b46f88243017224c48d0908081c70af46f882c10042098c6018043011602140e88141222a22341c68e7706ce008c0718626828302e40f68930808705040108263057a0a8c6f88471048646840214141903607b4601802103a20b0406180c5010a022c5b48023092604fe1b38f22826f190c4ce4109837629f2081c1d101860224041881316d22d943624043934627ba010c2bd05820ad4151824304fa0b9411d81ed030a008418683030006010c0818109026e420409f855d0dc104fe44686a7071a000c181830d05ca0f4448f85a504864204169858f174504de1bb8e5b0172299c28c813e82134454788827d222a000c18180b905963c5c45d82888207397c06180c5010a022c084838d07960f3c4a782cb02062384446832306ce1cac38381370c32008c1d5880720b6208a09bcb650e0620ac4198d3282070b2c4a783530116021406280c31cbe040c1b381370c320504011413796ca1c0c4198c5d1055040e177840d0d160f340918e5f04860b4c09b83231312260c4718103114904de397876f026e231479b8894826f1cbc3b78731221e113c09b42ef8e060bbc4bf8edd18b90bbe72f83230e5e1dbc12188c705a6317425e8f071116114c47b410980ee090c1e583cf149a253c165810921b606c41e6869102461f7c5c4832901de0b4e48688f503e6257a084ca4d0a0a0b2c88a8e5f048637644518c33021104de88789d51ea6243a021c185004207b411d82bd05820ad415181370926112c00184990efa0ddc72d847104fa0c34181863f07760b9412180b907160b4c48f84d30baa27840f881ff0a9a23d4021824305de281447e89891402410446642ef80a6397c12180b9226a0bbc4a688e3130a261c452897d120a248c18981270c5604042b8867085df41ec821851b042e1e5c2c78be70ff63502021c6bb0fea010c3cb890a85a712641c584930896396c05c83d10aba2782084d09d02120c8a09bc27d00420c0c11d8ff9030a022c0428471061a0af472f81ed05ca0b0415a83cb079e253c24c8493071604dc1e681991e2a05063ff883910760bbc408413780ee090c09b8df50b1e259447d8a05094a261a09bc8331cee189c23780e502810426395872122dd00860c281ed04760af416082b5026e00848ba810903763f0c28682431e2e1b84840410984fa0c3c8ba82430d520b4c4468109222a2b4426f8343071a0d9c0e789810846108401181fb22c10426446917507a22cd42ac867d0cfe11b4235911509520d0408442d39cb602e4533851902fa04fe09f82171e5905f68bb8217194904fe6d188d717d9008613e808d061e022c04280c501860b941e583cf1e3a04fc88a888d11c20e341a0836506ce257403b824300422b4c3258022827f09f406283cf011a0c3c1e58f1d0116021406182d3027e0e341a0836506ce25740108ad3148d04fe1878f1d00ee29340be8503153204fa169c243018a1aa4061807705ca0a8c309813f02fa0e341a98a471cbe2db471a8a8f119e22fa0bec243154619442c78e50827f119472f88a71e4a3bfc72f820b1e4a14fc6f94137830a07b411d82bd058204dc8ba8e5b017204fc0dd8fc30a1a1264249838b1b0d04fe4cd8e5b08e209f417282a3048602e418782c505a604fc53889810c7a07c42ae84b30d5212642498f2106ee0d0c1a0838b0896108422b8e5302fa155c2c5852711ea1aec365858f1347090c57446cb842e2d1c6c58ced1b52364c6b2833b0d951aee3fa80430a66074c5d682bf18e514ce37a86b11d59010e6618c7d19162f0c0218b6285a709f4187917504861aa426f849909260d041c58b350cfa19fc169846f1376008435d4137830a07b415e82c1026d026e299809a826f09f4046830f0116021406280c300ee0b9412183cb079e3c7424c8493071626ac313914315ba04dc56989a29357090c73b88331347192c408495d839e39dc30b48eb91d60e1c5a548eb9c860dec626465192e623ac4d18a39135511966fa838708bf30245f7434d8a1e3b1a0c2c18503da08ec13e82e5057a0b0415a82a3069a300c18683030006247c328845f08ca24243a88c812229242672f84b7048644cc19187310dca1f8478790d512ba0fbc4b244659336397c12180b905123c5c2d2855d0eae12d4662913306463eac484445f8486030c50e91171d0a158c3a1811108ca0e341f64369848630cc1b4434d830a) (ReplayFast.packedGroup 6 0x33c07943158c9a194c18a48d78bf641ba467c215041e336a44ec48f071915fe351857e8ee71f641f24771807e1dcc2fc87708ee70e242ee47719dde1dc23afc33d00c63e2a3adc7a30d621dca39cc1f31fa103de32180f6823f24c408f84430872392a389c1b3207d0f361c3890887030e0402083cc8cbf20a431389f48b833bac2ae83db1279028619d80a08b733b7c5d645478106054c73a86268a870b0430f445180821c4a21ac5f90b7213ec2a144338bf2272a1bec52b06fa151a20ececd0cbd0e461e79062840f0f1c63e844507760f0c66a82071996093622883510022004c3ad4207849a319422283bb0722335c20e8cd1086a2f0c01882070a2110765e185210726330c0208817196209c446b420781a21bcc37d875d0da61ce408b8cb104e2099c65d8ca1040e41243af8c988723093463284450776170424d8391155d09361e18cd5088a0eec78c8f1b19ae140428184511996284c65080d5119e05bc20e8cc304de2f0c658802b209a09341408c8b109a1cfc5c081ea883b0f0c66a83bb088a15cc78c8cd71e3611446658a13119e05bc65080d50b2e140c1c58cd10866264c20e849b1139264e290875d0f5a264a509c269119d28263bf8aae940301a475d49d980621fac7f88b7f0df5264e2b58992888b0ef42228a009233059c2f88812907705b4272444593b20f0c722817113b20f0c72284451075170628f8597087606243ae87ad0b8120ee1dd84e488371be43c786fb0062165c20d883a888b0ef41e18e45168a246400182cb0172401c723851f16e6189c222891f140338ac10a8d92888b30ec2228e3d1b2601041bd8b6292330ef41e18e45200e0eec48c906321f5246601a83bb107e24624ecc3c71611144e287851292ab0aec4ec419d8336067248dc1a312a9006e00d891a85af19cc16b41f786fe07da30ec1a30c3918061f78f748b070bfc3004231808a08c2056c5830159235687588d4899f133c5204319863234ba4ffc1bb1501278e0998b928a27144c54e491b801e246a16bc67f05ad035e0d180d693c314541d18b6093b31794384425f83aa001c33c877704bd27561608b4093a31c4410049c7942a27ba3bdc77b15ae2b624e0c9c11c2a0dec60f49c186f20e1c60b49ab886e2f4a4d1ce63134633bc21c8d9c934710dc2218ce693070bcc106497ba2d242741558b888fc71f8c4d4496181de26623f1c7e313c5130625b83d10981257e35183b092bb25845b7495b8416377225dc489174212ec43f89d907ee27fa498c11f18b9248e62085cb0abd14be2978bda8e27017c01380bd01e241da297c52f0e25246604a8a1710d914be69d852f19de082c68388bb121f258c7fc452f83da14bc67747138e26319a297ccf90a5a14ba485cb4d0f39242605e8b3091fb074c28e86f50d621514818852d1b8123de008806b1ce10d6e0cd819302e903c639b86ad00820f54078835a8e2f39dc373429ba1722d6414d468d9e260a6a344c92d05ea2e82278c16d0cc111b67af84a509e1069e13781ee834723dc2368b990d1a001c0ea81a3034e1a24019849909260e2c027846f01ba242481e446d91fa1c5c47b868d03461a240198b99111a11ac520846d01ba0d9c484cb571fd123f638b911511ef0b0456748f5a12a383c3218e0a91af31f4467c2151975231e7588a94846b0f8c11a83e49177089c0f7419d8332067430b48a38d42228a381cb6915861c0c1488686914f090c33791330556190632089c6914706fc19c4895842e08546414139827210b2175c2eb117917b682a85ec90eb195c30d480990121c4241dc597157d1f4e34e87d290731734160861a80a300240288e9c90671494526482b8ac22d62403cb1b022e3aa400047ff9ace1ffc10b8ca28fff201c6868d670ffe08546fe48079ace380c4038db1182616461c3803f0a3a2d542968b9113a2067c37986f5023239f43588f9f0a8a42942ed85911fb1209e8df8404904706ec3c5481786f62d52408c1ed04f5201e4038ca3042e359a403c80703da09e2403c1ed04f61ffe0b58b2b01ad0ade15b83568f9f02f44ad47b58a5a13fc73e879308251eae1e58e9a872b11c41ca888c8e933b3455347038046079413046db85e20caa365c67514251aee88a8e8c8d4f1ed46ea467183c20912333c2450ca308b40f7464b8be206aa31ec8150cb118b63d585ff0bfa36a2309c29303d505e60ba826f02f116d619f85b48b4b0e1c83e42d9a342163c16c8afc8b17199c776914481ef166406780f685b308548d042058a1a0b6410285571f3515c67ce8e948ab31574494454d98a6082c627453f94663ca226bc977036e22e2269c2430e910fce121909d04862e24152918907e6249a254d08b0f3d129633b8b5086270c4c04f86da88cb09bc43a4453967a39740f5444f89b21982211ceb30fc90f3602a8eef20dd008616080208653023406b402180420ca48ba899b08460ca41e6442384de0da2194c329011a035c01043ef8ab60802194c329004209bc8ba899b06d20ca41e6c23b13360084132826f226221343f24369837605e407c80fb16cd0ca6010832900fa00cc3e780c3018a189c21783cd01062d5c0b68e7700b21984249888d071a0da21e6d11300410ca6137802085df3bdc1ed84e085d33c44662414182262e92081c84502663fe2021c0691ef9008615a802104c6)) (q (ReplayFast.packedGroup 6 0x125a14acf0f11e102b618680ac846f08a40fe40ad8ba202b205ac4711a624452056c5a303a202b4784883e815b02d432980ac816b08dc05a826d02f508de0de86a104ce0ce205ac0b5048a0f2c14a8245094a168c0e8826d103a08dc3a443ab906a227a05ac0b51ec2160c1228295844e402205acf5f0b4609b450580b500d23f840fe8013044e0984133829e816b12947af85a304ce283c4ff8e8a815b3b241d5864d04ce0ee45078245015a44c41338a0f11760912056c5a304ce136405688bb1d1502b626c81d10bda0a4c14a80ad102608a405a83b314f50eae2d18677150e0eac122826714751ef60de87bc91b7030c46d4a87848605fc7844a818e96004c81443ab843a0eac774431384564402029c0530625032e02980ca8dd7014c37546ed80a61bb20c6c05303191e36029878c94e31fdc5b5463d8d3a18f2536c2c1109513c60b584f08b7733642dd4a69858207ba52cc2f51671295e1c58f4a929705ac06b467b871619ea20dc523083518a6314894a943f135450f4a53809207944c941cb8c8610f40e54a49878e2ed2434c869084d29060908eb8946704cc17e8176944b464485d842885870b0c6004a1f8916124250cc23b1219156e2ad86cc8b832254634453d8b8244c220ecf5f0a7a1072377c17f048a3ba43774a15845e09122a3c451195d047e2a3811f1a5a14ba2a6c54d0422085c66d402f83a62e440178bb49427091411bc587046d26ae61e852f13562f5a4ffc245056a3a622a3c11f18ba14bc21b8d2a800f001c2a3465f800e197a48cc007123127d60038ac293cb001c85749db800e2c82404c00710111c0e003870288db001c2364205800e0812388c0070e2127460038a569397001c5fa4329800e0ca22b8c0070ae10da600383688847001c21149af800e2bb243bc00710ed0b5600382d48be3001c2f8428f800e0a3a4c9c00713b503f600380fc931b001c7594973800e3a224b6c0071b9d058e00381629273001c72744e7800e139a409c00710251fe600387f885af001c16b4921800e327248fc007171523b60038b6882bb001c0ae48db800e27fa306c0070c192316003898c915f001c5cb4555800e1552440c0071101185e00386169143001c59b4891800e247a435c00714d1188600386208c1f001c3074777800e1dda3c8c0070f21189e00386268317001c0c54059800e0162366c0070d991afe00386be8a1b001c28645a7800e169a345c0070d151a1e00386868d03001c3404679800e19e2317c0070c5d0a1600382848c47001c3114619800e1862298c0070a611f460038ed0885f001c21743b9800e0ee20d5c00703551b76114912688e725b4239848108f62792239c4731189192e003864a8cb3001c0a98b4f02be0162164c0070dba22ec03481fd18c22ac43668a990a0607bc32c82c90ebf2cf4371c38d1499196654c850900d207f45588c6105a20c0436f8647095629bc0c881a10cb11b7e00381eb0cf20314459444d839e08040f1844c8dbb01a481d88bb04011ace71a8ee7151e27a2341d03b04050fb637183ec836706cc4504669848e29c231bcfb510d9096e009825b16d516d62ac8ca88ac705cc724451f9ece1d0227ccb3d1d3e3c4a209c637061d08d67da855d0469052e0a58d24849b0f2c55c414b99c22f445c88bd119c2085c62c814b1a460f0c1c3858f0a421bdc37a87a30d621adc209865d1a3613e4679856d049a190c1c588330a5d052e28f8ce10296085c1058c5919fa00d47f0451f99c20f3c3344435887a10d2126cd2103da343c2c791b88297052c1dd83c7077a0f0c62c8d1d1a4609348038bd11a3e14bc28f856319e634942c783870a5a16942a2821d0f2615742da8cfc8ac7001c0a583bd1a3a0eec1e18d23078e3164803807d00d600d42b18e751cee01243f6827c82971a0c0a580c3018a2f44670802b06ee02e4692858f162e21cc6798d1b041633f4034877f044e07b40cb81fd167a1c8c789468399c219a610b8c5882972f4412180b91a4a0e1c2c78991115e038c11f866912e6052c68746698a3207b46798ae719c100860038020859301f42f28669141a44640f385cf0b8e26ba0dbc77f03dd052e15182ab0d0631640db832104fe09dc12386b3112223b41288953024e052c36e86df0e421cb43e882c88d67173c5264683842e338232cc0c70e6a01a42848035104113de27b8219042e360a27bcc7f042a32f218fc00713a10c6e2cb843b01a24192163c2c7124222fa163c9391181068e46d81cc832b2c6c37c878f0bf6110c32184f6800f001c1638525149a0652003c31b063e1964003821704162a347fc8b18800f1964003831b063e085c1058a871ff22c52003c6590346001c10b8a18800f0e1c003467b829a14147f34485890a2bea0d1c6590ebe19ec0d18007800e00fc32c875f17222d8c37a80b90d6219742c68fe88347068c0038a1f0fd61bd4358858f0cb919ee32c831b063e0e1c7fc8a528cb32bac51286b3070e0b1c0d18a9315de1a0c33d84a10cb22b94321844313391ace52c8aef15d6001c51280270d651d7e28e8a6c8d67163c1e645538aa61d7a299c33d00be1aca163cac1032a14cc512800715d614b40d1886b007e0ddc05c82c700a914ce0ca81a306ee001c56080b92056264c003852d0a3a14cc0e949939d7a29220cac195158124f61e4824c9263) (ReplayFast.packedGroup 6 0x5860b08a5f1b6635bc48e820b006a375c10a822714ba3822256c0270a320e1c3e740cb81961aaa18ec5d70c4a16cc349878d1f7905861c681ef1ade08ec0268b3d042e32b406280c30416375c034804303fa0c740b1415582aa05840d5447f953e1faa0c1cb4f02e9056e1bb815b095e2cfa0adc37707d903962568c310305024e01a874b0226039428381c90a2e056c0b3809314163c6c2818ec71fc20a8c15e82c103420f9450584f101d603fc23882618f7e03b44fd915507e2121425c88b88127145c0e4850701ca00d43a5811302b6059c80085030a0a0b0415a8ec701261f04249903320e9024e7f08093085a098448d827c84c3098423f8fbe812703e404983e510d9145e283828d806a1d2c01041c98a0e00d43a580210a0e056c79f803501ca194c0d0817102ca05ac0a1874b022609341f290010a2e141418685f11fc20ddc19682e5054627dc0f6886d0f7e1634191872b0e0e08f40e483f1134612e410589ac839337d424181c900620a342a088fc8a0f039401a85070e960604283807d006a4004281815b1d8e044c3a580e504fe03e43b9886d01ca020c062850700fa00d43a5827f02a62d3c3bb81ee8a0f039401a816b02ca194c0d090010e961414180827b11da098413d829103dd137617a8db481cb025c0ad8113073603140618243006a170c0b382950cde1d2c07281c3135e255c4d180ef0416340a049c0c300ca024a146c20b1bdd0396800850510d210b422c8eaf01ca189a0b3c15b09ba056c75185031d8e141c2808ea5006a1d2c089816d02ce05c426d8ae321f6197c1f181a110da020c73b84930b8a18cc1464541887643220adc035022615043a58ea31d4a140c28385a902da059c0ad81710c96030c0418627123239dc249866501060ed41f480210a9519964a3828c8c97150401a864b0342197a19ac3350d51192e12685410b523a9448c8f3f1d6a1994368428d84fe09f4476828d04c116a604b80350a8220a42a080351d463a1406280c30a0e3a9432585a90eee008c0358a828b5300d43a583928a8316a408990010a0a15041268a271e4e1996090886c8a8304d406180c50106192c61885410de116a601a918d012e026488b8ed50186031403388d9164e16a4325433f8bb21bc20e4cbef19d600a46cc8da71b4a36446ac8e871b120cfc06885970a56018c0e487cc8ca722840b287f88aa707242a944af8afa04843114393804207ba1b9cfd514c63c34257411387160e4c79f83490696044c2b98e5b0a02003c1b984550ca6199463b8beb1b360f1c05e858f1322090c42f46658cca19342c78217199a2e4437a8b050d62321c27a85fb03da32aa329c38b02260d2c00783490a020dcc22a868d1e7e194a346cbeb070e366a329c6530ccb085c6654653870e193610b8bbc8b2336f46178d830b2238ea29bcf1308c213e21fbc3f713a5130680584c08907340c1058cea88eb12242418fb6849b00d41264435810a01a40328a1287ab374c7498784853f3fc437d80090cc9041e21a8c57020e0f0c68b9007053d041e66f8d190a32163c21a8c5707aa140c292852f020e0f2c1e78d131a2e153c321856d0f421ac423a8735041633ea23acd190a32163c23a8cf087ab10d462b90011a3210d462b83cb079e0f5452644758a6e197221ac21719bd0f5668b858f07760ddc28c8d1307a20f54688838b1a2a1a343d287a10f1e1ac43298475086a14ba23ac5190b1e197467884f50c9a41e423a823d15c609ac2b0468d8a9e163c28c856d0ca718fc321852f0c9b0b2467d820b19bd0f562c7837707aa193439d8495179d19363aa84008a6f34641c38bce820f2f3c68c858f19be085c62b80350a6e34440f79185009a082c67d82151fc222ec2e18d0f020e2cf229bc873041602e47f08cfa889f06f4519429f84fe0ef450e8d12853312541ea87470e7507ee0ae8e648277453409d86070a2a07ec7aa418184fe3c6c28085030a0a048411e81ef030235540f58fbf052f005c4cf418184fe3c6c2818a0d04f2090c11e81ef03fe0a4448d913082c73aac1ba85370d19055e17a82e7055625aa085c10b0546173440a830d103d042e15181810216136418691711ebe2cec5ba80871cd605ec14e826d089d042e186810b030238741518a0f1d06298402d886c82170c3403e81810546042c0b1829702ae45d414c429782b602240418e750c4d055e15181810216000c186827904ee1934329815707720a5c1b4416385460604085830d00fa000c12987030d960a7c14881630f23193432983b882c742b45978162853f0604186807d0546042c12987030d9606ec8b9829e8d9706ec18686cb04da29f2381c15b0112020c5ab8e750f21042e186807d037604bc8d88f5f0b92446c085829f053a09b40bd881d01121c0a085c07d02162d7a083c8a1020e2d5a0c0c2a3141e20d2093c12703e60602375cf770dd5214628d89d88ec717e401887eb1eb21be427d878f0ec5191e047808710a1183e323860f0dc73adc0f740b78a4a1b8a022c045016d214612d802290272eb410a8bb68ebb14843f586431575169e121817f13910f7e2be839d07be11544f544c384f60c042d3418980620622112c8511872221a0c4c7eb0df61b4c379875d044a06242618ea088a30dec22847ef9ece1afa3a4c29703550e8e1d187ee8953011452943b38952))) (q (q (ReplayFast.packedGroup 6 0x3222381cd4717da36844848da286db11541b642f7a13a1f7c17b87e28db70d7c367c0930719196619b83b8853f148408c829f0a21186e1e583e28c33098478240b18162300424c44518fe209fa1dfc3bf08a10a8664a8217054117661e38cb28ac714b42958dc0827306ac30c81388a1720c441744f189e6060a20cc48f0c3d0b4e169829486df186c367861e86db0db41b7850b083112161218a7488cb158c2ec4457865e0912223c70312b90fbe28e83ee85c700d4385884105c510a60bf87ee851f14646ab4261858202c40b5807d02da057c130828f0106021c03586870fae118c22b428f8162057c0b5807d02a609cc32c838d169e1ddc14780210852357c61f442984c203740b5807d0cb202c41c6911502da10a43eb84651dd6317a130c27300420a3c058816b00fa111c130865907190986139828f09e20af40b5816d02be03ac151808700d601a43438e4101fe3a5c1304447a22a111c0b5807d0cb230fc11a8c5e888f021c1fd428f851e090c0198265016205ac03e816d02a6057c07582a304e613c412082c10f82048411e8845088e005c032808700d61a1c20b88d901fe098613087e113f612e46a94457871a13a2223c16b00fa00cc32c8608881b285c1f6428f81620b04446816b04ca054c11e884518bd02c605882c1092509563528498816300cc0b580b100fa39dc04380928163206c0a98627123600cc3bc815f03560374058827309e205ac03e87d9008a1a1c22b8265051e2acc422816d01d61034126850b13760954780440d891e0ddc22a840d077611c403e824d06822e1c15e82a3048a1634223890d12fe27c445f86990db6121439581010e4224d47d98916888f2b2c57c89fb137239a434c86db0e5e1da422385b70f0236d456a478180562c1457a477982a6189c0af81ab02d601f43bc846f0cea1a1459982bd22c91de60af86870ee705ac03e86588edb190c47545e78f76082c10b8c968bc31d3c77790308b4f02f44064167879e059a0c4c437031114e62be85a6821b0434680451b8a36235a050c1c70141007e00f85388a6f089c4e545358a0214d2289c5e70a2508de00885e08367232429b406d80da08da0d7c1af0365096e00e825a833b063c0ce42d583360b5200dc01900351cf64408514851f0a3c5b544a389462782102c18f04091ad60b289d081fb1cfc07e413f801e04fa329c2e511a517b639e88f88b970c845d3455580fa17b21e6c027079903c61bd80f08537094414d4539802e23da1b4c3691fad14d62858d3885ab063c16a4225844a2a8c1ff914687df26fc58d42558cfe3c9a0c0c0ab1de63b6c76a9174814b05043f080a502c2090412a8141071a30cc45440a58482135c11e825504860504049815b092607bc22581d503020b941f7853503e208d464987b70f7e0c8c3958707014a219410f45359cb618dc55787d50eda3f321f7c181028207bc2498093048208f413483ef1d56108e3cf89288303108c01b8f1903022ff2211c1410ca609fa1f7cf1b04d214042818eab1f710dce2b8842284bf00dc4ed42558482044c0a08c930fc205820a0c1410c3e3c644ac900104aa22ec31b88b884ab05044ac86b503de172c53c8b3d09d63a0c0a089590d6a07bc59e861f0e960044800917509560d5c0fe826b226105060a08093022607bc8c283730a9629e42aa82550a02140c1a283ef0a6a21b44cd825f003a208c426425f92aa097c0f581bb0e7d14d61f483e308a601bc4aa43ef8a9629e42aa918503de09ec13f83ef10da29bc765853887df1d4485f877284ab20542a581ef0226024c1a88f1b001e004413d860f14de0fbc285825487df46145c2866f0c6e258c0fe4373828246140f7848f0226024c2928f190b9a1d2c2e38a81001e0044556855506e619fc7708fed0a6a44b4436823f0daa266c592841322610dce8c285c7155a184430585cd0d9a0dcc5c283ef0ee719bc31bcfcd1252045c2a64373936a22e443683e907c6066c0c9891f0ef20dcc0c188f112ba03bc2414555847618da1a5c5090aaa1ea21a4c23903d505063b9841f0a96044c1a4834b0a0a004c4c781410d461e041f64141a35e10ac0a047818ea20fea3b9c41f0c3d1dc65828c828e8f0cb4566470b80d244a22dcc813042e16e22f0c01d00d21e1218ac5e1062a186a381c4cb16e22dba378c67d04d20a720a7c5f504da053a376c43d026d1b2e8a4817f0ee51aae29285a3150d194e32980930e961aac0f79131002208cc41f46ab9e32149421246538f821854049874b226200444cf85312075049e3838721024d13460b0821511ba30543498bcf0d5600c428886fb0f0201a429080350ca644a47f08c1d02860eec21f84d1137a190c0678c2104d63032355c8dd042a305403480c3018a08ec54c819d0a1200d441081ee8d27237410a8c15082b01a420a832912e919961b8848f06e9197e2f289428347422c0d1860889d30fec4f584e88ca70f3c500464b80fa3c14034815302be1fdc0118845045210ba312ca7b11a917c662f8783079e3f822ebc8f301de220a2e2c7fd0b77085457e45b3823211041c488508b530e243b845418a3617ec2dd88d684471bb438582228a2f0a4c75b4507893212be88a8161983638840b08a5f1b6635bc10b8cad095e385c1058dd7042a01a41138e0903fa0b344158e111f061252257c77f1489) (ReplayFast.packedGroup 6 0x22fa263c3311385129e2c784d288c33b84165445b90e6238a21ec58f0aa110de75583570925062e0dd808d1e86266c0c5439f873e3152003c033000e39d44354431969e444a215c47f09fa1d721e1c4a70d990dfe2ac83d0853701f40718861169107de026853b0cc9053610b877a826f08fc6ae40e5826e35f45f2838501ca0a6c2a885191d82052c292814d1af604dc6be8be50b1e07dc6bb837f1cf2131c3d5822722610dfe5f280290aa204dc6be88d11a7d0a6e2a880e5026e35f421b83c301ca15cc2c7814d01ca04dc5f283cf079231c458f8d79095a138c69f8e791aed053607281371afa2f9414d837f029600dc2b9814d01ba3b04282842b0aa211841c483c316ba133a1e1cd83087a35fa1bfc1371afa03941bf8d8308822f9408c838511550dfe09b8d7d17ca046403e85250b4229341bf8d7f127a2c7c1c28843048631545c4437f8a4a293407581371afa2f9425b88888537039422d814b086200d47a58d770aa204dc6be8be508b6052c08c829b1afe0dfc0728d830cc20f0a22dcd770aa20a6c6bf81371afa2f941bf80e51d82360c21ec6610dd910c66388d770aa20a6c6bf81371afa2f941bf80e501d610fc0a2817b11cd0f0e32188b0853704dc6be8be506fe24f46bc829b079e31c458f858f09c50a6e49e8d7901ca04dc6be85731e7e107c0a58c711b060f0440940e581ca154428c8377026e35f45f28b1f0b1e0a6c6b4811d11de46e214dc55101ca31c45f284ad053503962a881371afa163c0729007079e10dc0b6883111be1f4c84040e597ca04dc6be85510b1e14641bb8d7f078610c420587590f3646e46b4843d0a4a09cc0a5843f13de090c07244318aa2163c09b838d006a35f403e80b908b635fc1e184cd087a396407289ef087e10c40a585bd1af5039672c8d79026e35f46bf838d006a2f9403e81210cf616f46bd80e5151516f62d085bc8cf7052c2dfc43f0b7d10f609b8d7d1afe360c330843d20d1133609b8d7d068214943fb8d8288b702e409b9007079e398421b816d1062237c3e98fa0886f360c2a881371afa2f940a5827f0b520a6e0f68d3e826f2f9414d8c7101260eec1e581370716116c2a841378aa20a6c6388093079e35fc09b814b1066360c221864305122f941c3899c826f0a6c6388093079e35fc1e583bb006a2f942a8838708b619ec1c58a571af6360c1448437026d116e2c783871af235dc40084cd09290a6e2a88be5095a34fc2c7838700ee2c7c4848917079235e42718d771e5e14ec1c58b59009a46ac11381ed08b61d5c14d81ea922f01dc48483d10aa22f942568d3f0efe44c2484c11300ee2f9458f85511aee009c28c8a309113389c0bd814b1afe10fc08c88888c033c743008ac71f2d1fde21e89b48aa3171401a87f703de30b46dd803f1b0214842a8802b01aa2bd41268fe10e1631ec46b876b079e050c0a586f30df638dc40e8e7d0d862e0c3a18e2f057a091410e896f1c520db471985850bb91fde2a880d50b8a00d457a8fe10e1601a411383cf020607f43fb844f048915462a8823d15ea03542e281030e151546616823d1212153c2a88e2b0aba379a484c0d50c3a3604290858d00562bd42e2870b18f601a44cf8ae302861dac53c87cf0a061bdc1e787a31c6e15b43218e3b04da40140a58b831c5d1876103824d0889062621f88be81ab245c65d80c5018606240a58af501aa1874484873e831336042908c2d005600d40618af500d2144437d86c312320ddc2c2887110d212847a583cb1c6e38ec0cb818906da38ba48ccc2d017200045ff81171b7607b4706491780ee171206acd81185a00ac019852103de089c7fc82c50ed61fdc3798dfb02061c3c06a903d1c5d1fde6c085210b8a01a401987f7185a00e448b80b916c60ca4434491780d200cc3fb8f0502be054c3bb88d6921309842e248fd8d46090c0bf89d50b2523e66b28217194123de0ff8531061d23ae0bf88d91e4e22ca46bcf0504c207ba46ac15f0951234e13080d691a30e2408c8d56919f110414f46839e960c040088682862f089c8084223862e088a464c30d1c3922d652c87da915b2adc27a4547983a384c2a38e18820b0e2c08248a98ac23c4a450c38d036607ba3edc7db135109e613c8ec104ed22066c58d5b15923522439c8d1054a222a434c0930b091ae66c686b91b2911e623c849702c10aae12189870486281415588ca901309c40104571901215c2432c42d023d217e21f843d0a5d21467a580209077090c4568971120e26944ca8ecf149520be269856712891c9e5ce89f28e4b1c9c39245bd81ba16f4215410583de20bc29d8f1307ce07aa06ac0d5020920c61e7883a905f01341c646ab94f21aac492460da0761834164482da3560f9c415482995b607aa411c077017a3f3240fc3c7078632ba409c44113691ff60188b048ff310242ff85c4800b00140e947efa35607ba1b6c38b06d9192e11d8b3c81370ee404d84b28953192c25481ee845708ac4b946af819e1aba3ebc5d30a1e167c2d18f9a8b3b40142e9859d08d51f3e01a80948f9b2aac41647bb9f9a3c5c08e89288f532f8410b8bb28f4b317c54c87828f43317c7fc87828f3f143c1cf89e68f1b01f401a851e8f0b233c0a546e78dce124a38bd005092640ec38b4781860622d2248c49102c11de6638877119751da66688c79160a)) (q (ReplayFast.packedGroup 6 0x15fc09086e285df1d2c00a801101261494089841f1e320884223835b172a0adc2478a8105a20b4e09a885b067d0b4625c84be856f1494802903b0dcd0a2e10b8cea836f06dc265814084430f1c15b41b7828213941de807f0bce06dc66341978ace04920cac19517c9049606589a480c3065c09280610dd5065e2a78399072e04a41eb86ea832b16e457c8197032a08842a8858f0a3a00d47f08c7b0e160544126861907760f3c53c8143184a052c615854f0eba30bc29290051706309a0cbc1950442154457c858f0b7200d40348fe10e16093430c81ed079e052c40e8bf70062065c5bb8b04850f09142278ff8832b088457c8195117616e412280351fc21c2c7fc81bd079e040c254844e832b30541108af903de22ec3bf8c25077a085c0528bb7079e00d43858c2b020623540ca422195f215442c7807d0b72030c01a822103da2fdc11d83931ff209cc133814b108a00c40cc87b1160a450c52b8584844303140348035182a08ec0f78a991ff214244108b45026630ac2e18329032907d62c786f70eb61bd20eac23f018a35741c681cd0c960a4434341958aa2052c01885110dea1ac437d8775032a30bc01a855102960a8c35b8c2314ae30a42858585087e17fc246415183aa054412183cf012d07560a8817115c506d601488d082a3090c0bf883f11362902093ca23196d048e04381c10d0d028e10a8bec813f087c110809f014614a451640cb91fa049c1b481d503da08f4093812311fa0bbc1908d5d0b1a0c041378e5b02a22abc7e687250a9a146401f81c7160a355c2d2865d0ff604545ef81b503ea07cc04f879312a6201406541d5824e048c11e88fd05de0c846ae892908120c040a8c1ff03fa140c75341278246049c17782f5024208f447e83211aba05442a881d503de305444f8d69172215747fc86f31c0e43b43568495106d075609382ef05ea05442a88077024623f41908d5d0d2a0c943968705047a16340f68261029607540f881030436091c13380310b220b4c5828643079e36e20eac58d15f22b2c0148b0501c905460918171047a0c040ac88fd05de0c846ae81270d2a0bd4192872b0e420484121916f049a12ca091c24302461c2c093812303e207540f688fd05de0c846ae869505ea0c9439687050b1a054410d82f711fa05440ea826f1cb607b42c6828709321da2143c8fd22290546121886300f223a2091c1d503da090c17782f111fa0c846ae81270d2a0bd419287310dca048431f858d02a244c45578fcd0e4a09bc09185191cb638120a8c1d503da090c17782f111fa0c846ae81270d2a0bd419287310dca048431f858d00ee048c2a88af91596219c07241238e8e2a14551812302a223a20eac8fd05de0c846ae81270d2a0bd4192872f0e3208f431f82430b1a11e40f7844b03aa0a2c494889f11ba01dc4598097061e0eec8638b3d03d61a9c2938ff30e761d5414383d308010a1e4748fa5124e28e42ed82870cd22ea2145c1ef11fa0bbc1908d5d08f2090c0e081270d2a0bd4192872f0e3208f431f855d05160c14204428b83aa0c3c16882cd218e20b4364823503563e94145892686d312645e3412786d226a411e88fd05de0c846ae858d1032090c4748185134e218c4838713013e1cac0938951107e226c3c04369919226a2182c2430e16227a17bc5b900561de2177c24112e10b4e2b5898e856f318c657811717810abe7d18305015a198205ac0b5026e07ba106c84d03f904de05a917513360da412180b90b7204dc1bb820d047e08ec01082c10b8a09cc13382af056e181c16f867d05ee0a5416982ef1c4d0bde898834109890ade3ee80e4855f301444a420da262266c1064137a262266c09b820d847600843ab855d04ce0b7c33f82ca826f08fc2dc917513360da412185c5070e008413982670ca6052c5c489610fbd02d609b864b056a04dc32582af0476083441591ab16b209443ab80b509320822106c23b055e45d409b864b2026266c1b4840d0a4a174c854820d026e192c4cd82af04760e2c8ba8369081a149402684f90366058c1d286c6855f45d409b864b095608ec157820d23550abe8ba899b06d204dc29d823f0c9612ac514914d0aa208ec15b85f30502013405c837705ee150c072826d1cb6142c0e986fb0df21b0c38e8001055e305217bc665041b1d5c898413783da0bdc11f8137106a102209bd17513360da40f68137071a10341bb82f701722f2c425860b0c2208346f8855101ca08ec89885b906e6201c426814a841b37c4106413785ee07b48ba899b06d2090c05c807d026e2f2c0df87df213a0fcc4c141bf9dc21d4209bd17513360da405c81371dae08d40df883509a504de12181370fbd0bde0f684cd22ea266c1b4824300fa404c5c284370fbe0bdc09bc13705f20bcc3f188a3213904de05c820d10e204da17bc2430fbe2f2c15b8a290956427412382f70fc621c429f8950886f0ddc0f684cd22ea266c1b480b9071a10dc1288293081a09b472d84fd0be62f2c425914d0aa20834072814b213e201c61144fda2ea266c1b4840d086e01f48098b85171e0e96129899b00fa2a4445180030f2218c459d84090966229c1d284e38686008a269c20d1382162a266d17513360da4292840d0a4a0082262c99b0292174c53180030f220f421f0c0db07c11036262827e8133103404c40cd819a) (ReplayFast.packedGroup 6 0xf244a740e3819a00bc046823f01c617bc11d84931141038e121897a819b010c58e823b047e001c1218b3b053a094c13482510fce03340dd830f145622441e8855d01c61c244e483a71c4618dc1a08b8881c708ec0218b3b163a0a7412987e7000e094411f80cd03760c3c515889107a21574046802f068e0d0c0e78d5d173e32e2066c04316762c7414e82530fce08fc046802f05e23b5c6ae8b9f024d023607d8043011a001c0f780cd01ae08fc07183410186031475181b710221734417802e819b023408480fb01c6001c11d81ef167a22741c6804306860d048c280ef047e090c4cd83d1019a294418b8fed06061b3426f91110fe103368c2823f019a0c3c51585cd10de20542af40cd860618e426f408d821203ec0718007047607bc59e838d08e222740218343230a06ec0468b4906021e2c1e886c901f212dc26a86370199042607d804306860d048c283cb1e0645d44cd8109037618bc278410981f6038c003823b00860f2c2ae802f047e07bc59e834306823c0c2f387d51f9a28244cd85f3017204242a68e5b07021fd40a2845a821309d413488150c7a290a07dd185047e038c01783f3037e038e02180070bca0aec59d8b43163a079c1ab80e3037602345a4899b014e094c135818305e2187c0c58a1e81c7010c15d8b1d000e035611f84ab14520c3a021c141047e324c01740078086031c0178007047e1c02003c02f0086042c11f807d018e22e400381090112020c4aa87091cea229c33e868513ca1d448768f6708060d8c02683b30a15001e0dd80fb01f21e2c0418006818f0a6c07d80e2808708fc06381c301aa010c88d81e903a21f740d941e9818e070c021911b1676212c001823f00fa00bc45388b90426065408b80b50296285c2184043818e000c06a81c300fa15542f48f5f20aa010c0f483a90595010e06381c3047e06cc3ee90a904a2010c4cd40d5838608fc06a87dd04a209e206ac02f047e031c0e18a291aba06541c380d483d302ac23241c3818e08fc017884b106906fe11d80ef83de2cf40df40c7838603bc063802f047e090c21e889681df03bc0638195047e00bc0e18551070e35740e888b9022e052c88980b483a301f41a081cf963a404c1cf8e22838717cc06380ef07a606542a883870b1e02e441384f481df031c07781b3832a00bc2a88387036602d40a0808b010a25520d9c23f114e35740f7823b00fa02d404580850e122a240d9858081df00bc11f80c7094e1542063c23f1be1010e06b8276805f00bc02180c7028208ec11f837f079203bc3f7892903e2270441d40ef956a1182063c02f0a0d010e017803500861aec1a74043805e010c0a080c703a2021401a823f01de3d2c73b836f059e189a063c0351e960ca413d402f808608ec11f802f006a031406180c702820d042798b49079e0f2c8c281ef06520bf4778848f036e09ec305861103860a145b585711d6e2c9c6b8864f0d65070e8c2827b03de090c00c81e90eee06746b890290e7a0e8c2e686b2836f07bc8c288ed04d60bc431e82cf0eed031e01780c5006a010c11d80c702c222341c6836506ce0d7c8c281ef03d622842b082910d0e068a063c0c3018a00d411d80b901260e2c27981b7230a0ca42258e77020e185c46e86a700520afc87e402f86ee010c11d823f048645d44cd802f1252157452881ef05d60e2c11a84931fda0bdc18b86c9018e06ec0e7837f0966070c2a341cf839e0c0c15b84df08a228f44a342f78bde122c1dc84b30caa1aa2175c23b125215740f8802f00860b9411f8161111a16bc12188e121021a6c192872b05d61c1c4898f5b111e2862017d175008608ec0f7802f07162cf430f826b06ad00be0a0823b06fe0f2451a85f306ee02e4660858f0f361e743ac86fd080a00bc510404385ee050402180b506820d0c03e823b047e023404283cf06520bf444f8c7b15322ac428486cd08da114217ec1ef071a255459e404385ee08ec05a80c30942090c419863d11ea1f8c021889e85ef0bdc24c84af05ef08ec0f78409018a030c17b8161071a223459e889f021e1c8c28642f78812030c062807d0476024c1c5808d010a06dc4d78b13113e1434391899304ed0bc627984e285df29dc2ab875285a7256c6ba420385fa399452a41b78b02125a0b4c61f0a960e2c3a840ef88e6124200ac0ef09ca003e0db80ef083e1d2c00a8011012614940898f1909b61d84007860b0c22123c30a8a810696171c0b48877089a18da0dbc00f0c161844292841f091e2a0407787610e96005426d834b0c2a004408985c71b5605a45d8866e82d30ed455283c2801f03bc29285d30b3e2b6c548903b200a1d2c00a8011001e024c0898f190daa0ed47da816904e23a3c712417b9172149416985d301de13947fb903b0e9600440498f1902f6080c31b417b85a603bc272874b002a024c0898f1904e205a60b482b681df06dc169817b11e226d40498f1905de03bc45c42ef92ba0a2e1458c6285a718540a0417b8a4a3c64049817b04d62e543a58011207609c418083071552080c21141b781263c640db817b04e20b4a0dbc09305e2185417781b711150bc63a580150022024c2928113200a40ec56d85eb076e12c40cc82b685a7149478c809302f609ac5ca835b164a1d2c00a8011001e044c20f82b70c161844247835715020b4c48f83e510da)))) (q (q (q (ReplayFast.packedGroup 6 0x235a003c00713d90f560038a2e8787001c3cf43b980061f3a023c003008d089600182248273001c09c43b7800e1cf21dac00308ad0ece0018428875b000c27443a980061a221d2c0070c49068e00381a28747000c385439f800617c2126c0030499056e001815a8737000c23a439780060f521c9c0070c8d0e460018a5c808b000c022413b800e04ea056c00301590e060018a2486ff000c50a437b800e10721b9c0030ddd0dbe00186dc86d7000c7364369800e104a1b1c0070a3d0d660038b4e86af000c59c434f80060e421a5c0031d050d1e00184ba867f000c894432980061ad218ac0030ccd0c16001867085fb000c74b42f7800e1fca178c0031d890bae00189f685bb000c48d42cf80060fc207ec00301f90b2e0018856857f000c49642bb800e236215bc0071d010aae0038b9a8463000c11842a7800611f214ec00310fd0a6e001887c852b000c203428d80060fea142c0071ce509e600389c884a7001c3ec42458006220a121c0031ba508fe0038b8682e7001c0b9423b8006139a110c0030add084e0038bb083e7000c3db40ed800603b20f4c003116507560018ba083a3000c43641cf800623ca0e1c003091107060038b64837f000c3df41bb800e29ea0dbc007165906ce00189668317001c480418380062c020c0c00309d905fe001884082d3000c7f0414580060b7209fc0030d7d04de0039160824f001c31a4109800e3d9a07dc0032065016e001805a81df001c44d40e38006449a06ac0070c1103360038708818f000c83940c5800630fa061c0031f6d02e60018848816b001c3e840ab800e3b32054c0031d25029e0038e748133001c73b409580060252048c0030121025e0018096811b000c122408b80060702011c007004502260038514810b000c42940838006221203fc00310c501f6001887a8087000c42c402f800621e2010c003108d0066001885c801f000c443400782fe000e0078003016a008400383bb13ad001e00c800700062024063401980060b0411f8019000e06ec001828d1dad006600182a30486135c89985cb0e5e1ee432087e1004216c415382b51255001e00c80030042275c0034019800600841388019005e001c06180c5000607b400180210c2a01f4003808501160f3c2928f4b14ae099c38b8493162604fc8af8f5f027211ba017c0030582000c0108525000e0f3c0f680c3018a01f4042808b005e010c589813f0a26167409c8f5f16c9010e003800301160f3c0f6802f06ee0084133823b01860314446804322be231403f821504863bfc6cb8ce91b3e10e44f7407f817206545888d7c8087000c010903b0f4900be42880028033035c00340158d66137c2f3400f9012000a003c003101204da001c0070ad2001c1dd800307da003c7c0823f002a00bc1558018805f00540018125000e0eec1f6800f1f02020c0448243047e010c0178b590cbe0fe400c402f8006049400383bb07da003c7c080830112090c449823f073604d44f28e75005d010e00383bb00060fb40078f810486224c11f88db0bc62cec1b5802f87f2270200ac243000e000c09288cb07760fb40078f81010602244498471090a11ec4fc88db0bc60dac304400f8486000c00a8125001e232c24089ee802b15a4003400f800e0eec121800311f601fc0078f3f002900660498160802b000c0928007077645d400a8bb502c20dec0898ca6802b090c0038003024a08fc15584ab07f1003e00382430776000c09288fb00fe08fc8c082f307da25940079175047624443ab81f3191e324415580d507f1003e00383bb048608fc0019181024a23ec179800f145600d404c400f800e0eec4344003800e0eec00186cf000e003c1dd801906be124c4468161002a000c8898e8506ee07bc01a874b03aa204200cc00707760054007823f048644cc33782950c82442c4e340158006001c1dd86cf037608ec0018083011246140f780c30a7601347b38820801f000c00383bb0d9e003c0dd8089010608ec0f780c3167a0d640e6400f800e0eec00186cf047607bc59e823f1452444c54b85cf2001000e8c29175002a004400e878b037602d4001800f01aa010a001c0150022001c1dd874b047e00548c28011003a1e2c0dd80b5015208ec0538535002e07bc0f5884d075a2a5c4088003217e1df40464015816a00bc00780a91f0208ec0558f7d002a06044468f16802b00bc00780a922ea001c1dd811300320052054c23b000e0eec11f88a70b69006600383bb01561d44001896c802b00bc0078493000e0eec0899175230a08fc40f88a7106a2a2480983451709003e11d917503de003c1ab8b3d071a005400c8839019900560f7823b22ea003c1ab8b3d071a02a400383bb002a2042007c00f04d6187a007c48f11ca003c066826b0c7903364cd8a3f000e0eec1218447002a08840b4866e8033266c51f8007077608fc305894f088e1fc42f3400f83de08ec007869d062a21d432b8a4f03d6177c00c8b5a801f001c1dd824309ca003c26d8f81102a1b443378e910c6d00be134802f22ea010c1ab8eab0476140c100808d911a124c78b40438476266c8ba8007077607bc01b83510a0207ac317873e805f001c1dd8f1a800f4614046823f005e20d402180cd0d0a001c07183cb0595001e4cd80e3019a1a1433e8043047608fc0038f43039e0b2c2ae8b0d0ba2) (ReplayFast.packedGroup 6 0x154402f820b1bd9002e0ad8055048207b4005823d01962fc44698da5006a33b4014805900c605fc0998f2b15e9018e6768da50aa2051c324802902420f2c01a83f915ea21141338b471b521b1c4ee8d9a80b3352401f81c7067a048401a81510776031c02f8d5b150a018c0438165035e016401180c9001a1d34508839907a6127409f80e11b3506be58588808197015411e80350016032c10a8df507221542065c0cb02f708542a840cb8a9e056c02a823d07761634137805f04e2082c682875d1bf1017e01a839080ab002c0ad823d035e0f42005c15b079e0f240f6800b18fa364c6a48bf1077e009c19e805f0a9e071c01f8d8b0b8a098c47c8271168e36a402a8377070a36841378ced019e0764299800d0f5a0f4c3b2831b06da1a3202ac00b02b60f3c63e8bf103da352401f802700aa032a005c15b079e4164103852102b607b411e83c9079e00ac557821704c6332464588f9067a153c005817b19ae406437981d9080105ee13882068017002c02e81fd058a05ec1388cd6840f056c1e785c4835f1574557415b840e056c167803502d22bd20adc1af155e171411e815b00ba296a0bdc7b308cd056e10383ab178631f40ad801b155e3a44664823d0b8a0d940d787c104c623e420583a702f60e2c66b8cc308ce03c437943a7840e2f0c0f68c8b007e056c00d8aaf1d22332419e8c7d0b8a0e9c533440b9f4614c40ff43a782b600ac0e28377040e0e9c200c26f18c90eae1b28207155e07b40ad801b1d2206bc0a18377042e41646c98d4900be00fc05e8081804e02021d3c1190d5d0d960ad801b155e3a4422241af8802090447881af12ee081c11e815b00360a8c55785bb03e227120adc2070b1a04940ad840111720d9424089b486cb3684533821506c9056e2c6815b02490d961678550840f029410380a5049a111202acbf118fa0ddc2c683c7017a015414dc6c10eaa102a139c58d04e60a6c5828d8d17ce0f34639429b9a82085c6424273a0621e4c3ce86ad0dfa3fd475f876b17b907e62c68725155e1f5475f85191e9904f60e88087018a1dcc1c6411b98be1e1408d889e81ab0314139813d071a0354136827503de22a445d8c5e827b09cc0f781d1027a035c0af81530eee058a09ec27304ea0784046826d027a00dc0e891310a7a0f4423487e5109a465c507820303ef40ec0ff41e183de07440f088bb2262058e06b808706b104f60f78efb02c622a40fb88bb04720eaa06ac1c3006e149406281d108e2091423b839b188203542e3813d16f2337414d413d818a07443e1813d03f2064404c8089074e07bc347892281ab3d8c7f1903d047e13541b28f9901a9061e0ca85511c1638e40a581871c5901be0378046878324dc083414587823bf20a0c40d028200d45624141883a23745f18141020e104c31f8c071842085c5da81450746183413589e314ed104e209854f18320934562441397c6307c2c78519082615b43d386fd042e1fac3cb8bb509a2308452b8c16883b065410a8be2828305048038ac48283104c6108ac5079e024c052814102c2307c2c7843288270ef4524824d18311036562869317c5101e10a8194803300640218b230041101647e82c114da0c24186808b011a1014328825e880b29b434e83090b9a152c514830d01160c0c13d8315127108160cc820488072ca402143df8f9a312a168c2d10cd50d6e21d835a8767130c13f413b85ca04ea093c127094508160ce820486c3105437f435b8a464322194c329012d0c9e0208816834717bc0d142b782ba0f42147c4a110661982142c6750f8d01fe474807900fd096e18381bd14160eca104ce1f1da6395c2fe8e5082e7157430040d58bc6035207bc59f0c76022206cc8af03d101ce2c68fcd155e0a3c392401b8afa006c57880d914fe0e341b08073047a07bc446845302421f0407b8209014a0d0429c801d04b609743ab817316c108261dd82e903af285c1dc40f7868600d417480a480e7036453f8af1111a03642be807300360ddc0f6823d0afa0f4c2c680db142e00d41dc824d067e0eec1e78743028604240c9881d15fe0e4413880dd17aa2fb462287fd17f1037606e8ce91b462d1c6cf8d630cda00a407b40dd8b1a00ac28886f30e6e03745828e551ca210ac69a40dd9b5a25e46e140db9cb61da43c18271042e1c0a06cc0d90f822bc42be838b13d624f419340d981b201cc1c587c913d609341ad40d9824215f441f8af101b21acc24983df088d0366578849306be27ac11a824d0bcd01ce3e38af101ba075c4468073056e19cc2be801b006e14e406c80db05be08f43d040738f8e19d4578857d00e6082451e8326841301cc3e3869f09ca111c20182b715e2075c4468e310432333a039c403056e2bc42be8405002200740578285082e0d7c039888d09260822202c57d00360d62201c57d142e00cc04a42b7806e15f400d87c704de19d4578823d03de037453f838d167a29c400e8a17056e029444682e881bb00dc3e3867515e215f41c5828501ba0c9a1bdc4a506f50bf614686db03a10b3e0e4832d006a05a417e81d08393048404b817104c207241dc824d00ca105c1388035049a0a1e1fc80fb20020b3c28288648007000c14341238006048a171c00305c50abe00182ae8803000c30e43fb800622d21fcc00311d50fce00187da87e3000c2eb43d78006)) (q (ReplayFast.packedGroup 6 0x18c2db8988805f001402a801900b223f42dc8301047a3f340fe801103fe140c036855d05ca04841a88f2b218a00bc0ae8a0312d2003c48a80ff0c5604b40dc8052805f08f47e681fd003a07fc287806d0aba050c00d81211e5643145ae903b02de05741aa80ff00c600bc1ad864c805f2fa45f5843b139e00bc4f4849f081d018e8338bc480b3001400c87c1047a00d402c90e902d229e41e78ff900d20c040668195020620d412b8141004607b4469881d021a124c44680a280b32be400c88fd049a001409081711e4e01540ac8361006a01dc00d87c10016016415181c904e2021c28c8063013a01c422f829d1372030434c8e6880e325fc4f88699018200ba031c26302e205940a188af01321a2c446849313562f545f68b03181d01660b880350282016404980ed05a2275c1044059810e033441a400580320154090823d11fa018c03883430682001402c8fcd15f20f141268243079e05fc1b084b3150a2c34216814113560b1a002c3a30b72006411e812100aa0ddc03883a30aba0f4426f849b068223f4005858d033a0c3c16685ed058a1ea428c8005175a2fa45f981450e9a1d1438a86b11fa213d41aa85fb04de0502002c00b0b1a085c5e28599000a1e7427a865d0bf62ebc0f68140800b1c5437e8005049d01c604b8fcd0b7215740ce808e80c70154090823d0b26018c04b8fcd0aba3184038808f9e721acc2708bc1042e2fba031c5930032015447e8341150e018c02ccfcd15f20c3c12c805880c7164c543823d0aba44048748c6100e20f4400b84df0bda43e41d885808033018c00c857d00161634092838707060484311894880c700642be8a79142e018c04783bb07960f3c01a833f082e094c0c9812f0306002c2c68125070e0e0c3e0823d019a2cf40f782710932310c6238bed08562f52047c57d03ad018e50b861b07710066005858d024a0de41c3805500c61a8c1f683f307f6065400c808f1a4e0f3c1d186830eda30d2047c01900161634092838700aa0fec0ca83ed024208f48d581ef011e0c3c13182e2811f021c047815902ca011c2a481aa8033018c02a83fb06ae1a44005858d024a0de41c38383017246ac0f782a3064a1cbc36c82b50032100c1fa8f571179018e2c9857b001616340928379070e018c63d8af91a4e0dc4892804b01b1018e2bc800b0b1a04941bc838700c602e60a68bb880ab1f0411e800b0b1a054434f883f0a621f1c02a8125070e0de403187d52202267c0088f4b0f01018e2bd8371052e3f3202ac377107e0544005858d01de24cc3c08519062601540f6826304de396c15087251f9a153432e85a5160a0f343c98c6b18da1c3c39c405580aa20fc077878106261f0441c869f0f8e05440058929054217ec076405f8a3224a41508fcd0faa17ec3d7405591fa01543e0883f06ee1a7c3e38151047a002c2c688c901de24cc04587810a3206c447b8343068203f454389290a9a07b4131802d0e4a3f3487b88d107023c5c225838b03f101563e0883f0a6205441518835223603bc1898a4106860d041e483d48017002c0f7815b00be08f400d80630af615e402a88a901720d0486c40b980aa017c005801b03de08f41c584f880ab018c0ad805f00aa002c6b9824106822a1c47e88350b023f24210848a80c7002c0f7805502b6017c6b9824114f220d40f381e500c616041a183411f923aac245810f01ce16b411f8023024e022c388406380be0e2c0ad805f14f2018c02a800b1ae6090400d8835107e2fc40f78121047a368427c83cf127a04741ca87cb18fa431431680b880c7017c00d800b03de3c4c0ad823d115201546b98241106a079c0318da109f20d0c1a0839521b2068c1d781b680c70e2c02fc0550b1a049402f857d14f22fc41c284991b41017e00581ef2356163409280550ef5016609082e280ab002c0ad8521042a1544105805500b2050c043808f02d605640b281ef047a1ddc01180c900c6017c6ed40638eee023c04387351ff214240f5882107260a14022405f9816341408b8e9c80b301540a8820b001608542a8824100b2018c6ed4059801608542a8805502a20904065820b00b2017c20a82691ba1017e00582150aa201540a8824101960164187823d03de082c290805f1ba234141288b3d064e37aa065d10900c7105402fc2c90fe10166123805502a2002c10a855104820c3c1628dab047a07bc0f4820b00561444379870f00b2035c68282c904f5016612380eb049209ec140882880ab056c1dd858d00aa153c00582150aa2085c2908aaf1962090411e805918ca2bdc37986f70e1e1e8c2b6863f00be1fc4187826b058a23e412482810506322c59e8bc3064e330a02fc52102b6015410b800b196201646328af70df61b4c0188aaf042a154411e8a51071e050c8628bc3022e286c4988ccb0d8e328202cc15b00aa08542a8838f00b205bc1e8405980aa153c10b800b042a15445578cb1047a0164120826911f209d466b85990a420cf40e2830f058a017c379870f0f0e26cc29382810506322c39f81ea80bf085c10a855104ea335c233905880b3042c181820c80ab05ec02a8d0902b60f2c55740558a42002c70d8217041633246f68241047a05447fc841512762a6416282cd1a5214246ff8af70de61c3c12482810506371436f81650cf1002e0ad8055079608f40058d93042a) (ReplayFast.packedGroup 6 0xf40f689fd002a004411e801b071a118c0288341047e0d9c1a18109002601841e8805900de0092030c34306820934043851316c1016600c800d002a0e34231801100a20d0401e81ed13fa0d9c1a18109047a048400d823f002644c2012c03d03da0014006801906ee002c2c688af02aa09c400ec0db05421c942d4854c802715741b58013115e0ada009c7e505be007439981fe8023005400c800d071a118c1b380550026143c282842120020d4426d82d10022267c2f340138032006c11e81f3007a0a8c175802f001a0e34002837700aa002c2c680610022004c0128035068a038c47e842d0ba62a1c07685190b2640fc02c872f0e5607c40fe81730e321c1c04f81fb022a428c6ab4061824208f400583510e96140c49280ed00c201642ae836b133e007421682bb12da0e7c2fc84f680c31d2c126823b05ba0a1a02cc2a10bf23c5a00ac019001a0e34231801b00aa08f40458015012e139422385e706d60c7c28681ab0a1e424a00ac08b003200341c6846306ce00f40f689fd0036015411e834106860054023851302710056045801d02461c4402c842100290166093842c807b0064006838d003601543e0823d160e07bc27c88a91e262cf423187cb007a01641a18051099e2a5a02cc1610f822c1c00580a501da17e42ec82d300a701a41dc40518b5a016201ec00b0f820034583801900aa0e3411e801b03de13e43e58519115216b47898463167a00bc00283770b1a431c01e805300a2018402cc0590d8d018619480a501da17fc17440599e8204da029c15711310146072884f005622b201ec3e1152d003601e823d0032006c00681ef008a01441bb8055071600d40498053010e018402c8d51041e039406388af02ca0264053858101a629e2030c01b03de01141648181121d0166005858d041608546ef894b018e059467f88210a4e0fba029c121007a093401a816707f200641c5805100aa0e8c3598d89041637a2028c03d001a006400d8377047a002c2c6835303de011400286cf00a61474028405387760934005852b00b201843c986ad092a014c0b581810cc50186005858d0a32151202cc24d00160cfc1d180d700ba014c07882990d7a35343a78cda80a7002c2c68d6d19ca14642f0403d800a00641bb800b0b1a016428e803d00a3242c818403d80c6002c02c851d0032014c00681ef00360ddc11e8ca714d61f542ae8231197e0ef410a80a5196a0f4403684b718b62c6c8a088070de600f405f80510e6e0182036c03700d9018e10b80598032014c00681ef00360ddc11e858d00b202f40318d6b078e02941a182111aa2157411883d115c201b4671811705360002036c16f0366276a031c23d00320ddc006805300b202f4013800b0b1a14644064059801616343fa8c6f18e60cec818852b008217843c98c4f0d5a12541ae8c750896157463589970b2a3be463b85970b3631fc1368c6c80a70e2c00c400d80320ddc005858d03da0014031805904c609bc1388e5b0a32014c0e3852d0b4a045432e803f1aae1fec58287930f3a040405f80bb017a31b463f870f189e033c2cc8fd1071631cc19d80a1001a265c2ba812b0445014e00585190b1a01b463485a700a501b61bb800b0b1a2e4437a86b12062085c1c58c8480b3018c02c800503da0064005851906ee1634036865d0f3a1bf45c884ad18e1018e02c800503da00641bb800b0b1a018c28c806d0cba1e7437e8b9101c901b6005851906ee163469f8b910dea1ac42a2838b1005018e00281ed00320ddc005858d04de09c428c806d0a5e00a403b807100c6151203bc3770cba2c143c986ad0716093435c406d8032002c28c826f04c623f40028377047a1634036865d0f261e7435686fd17220e2c1268035072201dc4078ebe80ef35846718d85019e166401485531aa101b6005851904de07b41bb858d00e2151481884fb00a62e4437c878f00d901c63c9879d0d5a1bf45c88053049a12546a1406d8716059c67a87951b7d018e1c5856280b323f402c82e500320154090802f09ba018c24982f505e623fc099918305be099412b844b03da0ddc1c5806d00d200d40b38023103a0432036c00b1cb609ca031c055005e048411e82e504ce40ec7cd84dc80b31464005405387163502017c8fd0032006c0df897f068201544c5800506ee08f4005858d131216dc8aa802f058a014c02c80630a320a842ae82cd0ffe0c04471806d0056144437986fb0dea1c3c36186b10a8a13ec127824b0012069402b406d98fe365425683bf1a9622a46c6406384d61f2c180898115be22dc1e8855d0bcd01663eb84f680a7015400c801b131606fc4bf89890b6e0d0c090823d049a0f3c1fc89b900a627ec54c903b1b4e085471c405380aa006400d81bf12fe04841268343079e0fe403b898922aa262c2db82e50602397c471807b130900be02a80190036262c0df897f131216dc1a181210f8208f4017824d079e3fe41fc89b913f60c3c063808702ca03340298df70416369a029cadb04e219e40f7402f80aa262c4bf89890b6e08f4029802f061d014e89881f709ed00be02a80190036262c4bf89890b6e048411e802f054209c413a8637114900be172898912fe262c0df855d1e56431425b862903521f14383894d12fa416c482400580aa08f4002805911fa16e4180802f13163f344bf81ff2076))) (q (q (ReplayFast.packedGroup 6 0x1a615e803c80bb0f2c1e780351c7e1b2c1f2833f032604ba027c04f07160c24003404f8716000c196800680530c24183801b818a016a001c0930682093401a801f0036024c02d83cf000601a404380d7018a02ec241400383de08e419f81bd01260f3c014877702a6056409a8003010a27ea014c33f01260f3c01a816304b5007e0988e3f1f6a084c059825d1c49001e00d82c1007a3ed400d86cf0682001c0b3803503da007c33b83970aca00f400d81671f6a1b3c1a08007013e007e0f6801f0d9e0d04151803d043a0bdc014806900ce021c11b813b0cfe2a145658af901ca327c2a840298d9e0d0401e8fb5067e160403a806d008e028c11f807b010a38e418088c6803f00f42c38aa113761602003c16703da18540038e4d15b609c41bd400784ce18544698167049a00d401e84710052021c00381f1045209c42d881ed0546282c027818b0212008c1b180e9035a01d40238149056a1a6430290430656176c39580770e420b9c798858f003d001e0f68271103a282c046804f0b42001a014c24d006a07b401e833f07460e5c138805d007a0874252878515962be409d803f0052154441e87e91006076a00dc03d1f6a006c0f786cf1176078c1178089006a093429280c102fe02e400cc3690b920062060c1ef007a022445d80c102ca02e605c889e818307bc03e803502c61494803803d03c609340c5808911761e3418680b9010a35c200dc03d1f6a006c06b816b018200f200dc0d5007a3ed40b381ef1176022400d80b980ea01bc152804316fa00ea00dc10705a635c4221801b0171035601e8fb5006a093404981670c7a02040f788bb0b020d045328fbb03c601f400c85ab0046048c22c883505a60f0402d40cf89b202ec02d40cd8b3211fa00dc5670035032e119855b0899032684786b6803b065c4d4400f801e0ffc00e401b803602e2062c061099201b2041c3ff01050016002813c8187001406a40c1800a078205fc00505f9000e0028002817700141f8409b800a026a05cc00513dd02ae0028224814f00141db40a5800a0ed2051c005075102860028434813f001419a409d800a0e6a047c00506fd02360028372811300141a54085800a0d1a040c005062901f6002830480f700141784077800a0b2a03ac005057d01ce002829480e30014146406f800a0912036c00503a9018e00281d080c300140e7405b800a070a02cc00500b501560028fec80a700145bc4051800a0312025c005233d011e00280c2807b0014046403b800a2502017c005119500960028a04803f001449f401d800a281a00dc3f700f90066055855f011100562238f2705a1004e2fc88c080231a04243400d997226dc0898f16800b0904002400b84621ddc3a48eb6800b00bc00c800d071a006c1bb8055047a0bac01e81ed00220014587800b00260054446858d04de036a00aca7912be005c630401382421f043c1888d0d461aac10282de8017006c11e838d161e15740f881ed05460d4c09087c1153243a41eb80530a1e13bc53c860d079e223451b8691023e0cac486872f0e561dbc3838f5b056a273479b892e800b004401e8019001a0e3400d823d001600d400281e90116090c0bf813f056a1b12005c011001a3c5c47e888c800b004401e8019001a0e34002801b024208f401a826100260f3c0058fbf0029002e11e8019001a0e3400d803d002200d40098087008e048412690c5079e0eec130814303da0a8c175802f06220d4c002837700aa002c2c682e5115e0594191804b014e1a2c39787310e56257c1ba87ed0ede1ca43838271111a149c28c811f01ba151448688c313e23d6c1ec85770f260c7419e8996802b1e843c285bf13f5004e09082210392257c08482e1054e1e82008c03d03da0034002805502421f04005858d002211ac0cc81910026005400e801f039200d41308177073e2b2c3c285190369007e0908055003a07b40068019000a0ddc78b913102f205bc72d854d023201ca00eca85012e44c200ac0190036004c00687c1002211ac0d081910332001402a8121047a157425a8053002a13042708d3d003a046412f828a803b17ac45c4015847a1574009800d0f82004423581a10322066400c838d06ce01540908015016a00dc36a8174802b050c00687c1002211ac0c8803d05d600bc02e8015001a1f042358199024208f42ae84b503e203fc0f682a306220064002837705ca0c8c398872b0e5a1c1c382801f04de007200fc21b078e007a009c00d0f820044235819101fe00641c68367007a07b415182eb005e0c44002837700aa048411e83bb0686070402e801303e2157403483d10556137c0a1801505ca05bc19187310e561cb43838705003a086c00fc0bd010200ec01f818d043e350c6a2849f0109007610b800b1cb607b400c800d06ee163428e8271160a1dac3b48c87191a106c6284015807a07b40178019000a0ddc02a81210b1a0b6c26e80e50056085c3bc4013801a00443e08019068607041a0846b033200f40f689fd000a0ddc02a81210016004c09d8a8501ca085c00a83cf003e1acc4fd4015805616343b84013834206440cc808700ea3c0c0bc4011803200341c68367007a07b44fe800500360ddc090823d08c6005400883410686014411f81090026018401283c916c2168400e81a722610076005858d003900960908019001a) (ReplayFast.packedGroup 6 0x5411381ed007a005c13b83db0406180c00d86a1040a053a00dc00f001a002c26f83d0802f00641138b3d062e003c00a85c503da102401e832105aa096400b826d029e13dc00d802106ee09544e14021801e089c0f68015081217142fd8019167a16e4010802318e2353c65a4023842e0392010c00f044e07b400a84090b8a006459e85b9043208543228c730a8227cc0ee84110896202a00dc4f70bf614642dc8783023a0ac438e86f90f322e441be80e5043231ca00bc01905ae089c007801503da09fc01086751d6e005c1008503003629b406585e30f06014c2b38726803700540f6800f0b72102400d8227002a07b400c86c9001a2cf434283eb04fe16c4007840903e2002c23884251ebe12dc067805b00de011c22482a90ece1c1c48180431dc600ea010c019044e00f400a81ed04fe0b5401083370d4a1a8456d867880430b5c1138eb7002e263200cc015044e07b401e801904ee0a4414982b31eca143456386588033089c00a803d00321c3413682b88033003c00a85b903da102400c801b8f061fe408e88cc8033089c0f2801503da00f4005849909263aac00c81bd109a07f41368a0c803317bc08787110a1a0c7c53887230a060f0c1b7400b8032002c00ac227007a0bec29b400b801a006403181ed0016003c1f3804b007a0cc459e807106be013400a87bb0036124c13a854a80370f9c3a181a10de2183c2494019801e44c4031800b044e2cf401e82b30ead002e005823500c5002e0058013801e44c2005c00f001a002c03183ad13be0f941f180b303da02bc342804b006e29c2005c227046a29440ce803d014a0154198800b0631003e006800300260064007803d044e317c1f38076801f07b400c80130006003c803807304723fe43d0811b13f606243c2401983da003c4eb8035018e003c2928003200e003400c8073065e14dc3bb801b0042079c27581bb031609ac7558b6b111a021c52383090d65008629280030ebd006e11c8019806a003c006803d011e01f4044865103c6089c7a58035018e149400180b7003204140b280870169004e007800d000a00f41f380c2801f07b4007827f000a00f404482270006227c30f80051069003e0f6801b007a01f40408227001e05ac457827b01be000c01a8023010e005436b820b07bd003e4a58003003600f411381ed011200341a7824304f6004c08f8035001e37941fc40138c3e0b1c46e810705a643f40b081190025006e183801b00ca0cfa00dc1ed000a09ec197833100e608e400d81ab0522034c49c401b80ce056419f400d801a0f2c3bf801b008a0a8c31b86e1005d006e3bf801b001a0e840109131006600a40aa804906b100a6006801b07421dfc010913100520cbc019842f073a0bec4908037004500ce3bf801b001a0e840108aaf226201141e983dd0faa3f342fb86ad0f26146c13a82a080531dfc00d800d0742008402282a3007a01f432883590052022c2174029801a006c1d0803d1f6a00dc0e64021800a00cc048803d03da01f4011815f0ca210ba00dc051018600343bf83c90796179c89880290efe011415182a12262179c01e807d0112194455785fb008e101420c8621003500363bf8085012e003401081ed00d5021601081ed010a0c1c040408580420214457808d0112088407d80bf022102361838020810b00840f6800d0efe01ae00a82750c6d012e31b8014804307b43bf8af92262227c035809500661e1408b8014801b07b4006806b012a00cc04b80fb0efe09fc50e81650042023c0448081076619cc8c1827b200627d4618834c804300340358095006609fc1838096801b1dfc89882a1008a008455785fb001a3f34134804b0faa0cec020852b0a36017e0cf87930f361b0c02f88230dd1017e6358b8d18d9012e3bf804505422abc2fd804b0efe011415181130c3d00863bf8aaf008a0a8c7e68e5b0c6e017c0898f170c3e0084733404583da24a200ac0211171001606b803300e606f41308307180228ec07c8ef50ce619dc11c800504a601140f740059ff2054c01981ab002a02643b9849307d2001200ac16d010e01ac00a89fa80ef1e1457c811900dd01ce17d82bd00bb0acc039813314aa19cc1708239153214240de867907ae01cc11c813314aa19cc1708a990586017481d827e80e7035c15e807314da09fc1648bbb09be01da039c2bd04fe01cc3398339031e08e40f7805d04fe0acc56d86de80e70af411c81e9010a01cc0f786750a2e180a042c1e900ba0b840c781ef067219d488c882880ef1e144fd889f104a2be2039c1e9153207bc284911903d5017635082ff0c663b9432d805d015a3e8a02ec2ff0bea07a411c82bd1dea063c5598eed21d22a643c881ef0a12184a010c02f07fa0082027c6c71d561a2c7618426801f1b1c42a827a800f2bcc1578eea8007001c0018093079601441f3803c800f000c01a8f4b000e0cb42634007800e024c1e58003079e0144007874301622072007c6770f79001e04983cb00060f3c02883e7000e00d47a5824303d20cfc1d180d702fe1b2c12982791cf61a1433b867f08aa117404d868701560ccc19782e1030e0bb403982f9001d001e01a8f4b01260f3c1478a650616285c19f4003809e0e2c04983cf00ba01dc003805b00060a247af85830d42283c06182ef01761e1203bc077000f0e2c00340778472)) (q (ReplayFast.packedGroup 5 0x5c04b801904720f9c004826705820a2400a4009803e025c01a8091003208e4050817f0152090c00b81ef03be035c13f80090a4a03dc170401f802e002c13281ed057a396c01e8511043a1bcc73e85c50b7213fc44a401d832a13fc2a8401b80ea011c03d9042803301a4005401784c6002a00ac05b00c201d4023806f220e01b2009c85f053d00461c6888d06be0274037400f8002206a006c0070079002613f8fad04ed000600081ef001e00440068003001100361388b4680130044009800d007a08741bb838b00122fc463e8d8b007e2a6c4b74009801203245f3401380022f746a48c69071614640138d41017a28c2008c00f000207bc10b800300222ebc645838b04e200ac6428c8d0d6e1e7437e90188023000c2908217001a00f410e83770716004482c8cc300564232008c58f0b4a19748478bb8801f003c00080e5042e00440018c828023003c0ca85510a32003401e821d06ee0022007c003001a00f410e82e5043200042e085b90b760ddc3fa82d920f9003615e800a8013163c83e4007801a001c004800f02fa299a007c009000e003c1c29058801f0e0c0034009849a0f9c02840078472007400380710002002403f82af00b20142004c4d900fd001e038805112e200042c483e71e3e049400e800700121a5c4d0818511d204a47b684bd133100368068009800207bc160800901060092005c00103dd00264d38a690003002400085f3002a003c022801300320c24198832d0016003455785fb0542005c1178010802f149424c8adb20760e2c1a1801f014d00260008015001e011478b85ff155d000600d800f002a005c2a6804500260064197832d0642002c1dd800d1f9a18dc72d82b10e361c7c38e87370da61b0c37c80210f12015c00087d5001200e429d80f3069201e4027849b157a074c557402186ee00540078cb9136e2d6422a8f16803700840078015002e153402280190642006c158871f0e3a1b4c37c802d01ea03442888cd28043003c00a8aaf002e1534022801300320c1c184832100160eec006801b05621c6c38f871d0e6e1b0c37c8b1b19a610e42f384df09363f3455e83871046000200dc01300320cb400b8015001e18da00cc01503da005c0078637007a08b4047800d0e8601ba00bc0170026005400c816f0036378426f401b802e005400780450112101441a40198016003c00683d0802f005c1408321001e004c00a827505420114134826f0016003411c8aaf1f9a17ec156871d0f32146c3ea803710560d041d24017801e004c00a8275054201141348239155e3f3459e85fb0a321f5465c906f067614ac020805e8027004c00ac019062e) (q (ReplayFast.packedGroup 4 0x101c004817b001e234c10a800f000a002413e900717221bcc73e802b000607b415e814b007a003410e8377003a36dc6dc843f053d003e00485b9001e00242e2401185820042007c00903da085c015858f070e08543bc400983da0af4002826f04e2003c001834f059e00f41dd821d0012004c5ec8c11189a0334624401380262fec2978c470062163c1c18b048027004c00a83830ec500560028c0f019a310a009c005179a2f245ea8bd70b3214b42c785f910be26c2004c02b0a221bec37c86c30f1e00240098dcd1caa14bc01f83850bb9004e0158013002a11041c2829e802b001470080cd1ca1004e0028d0b1a6a072c69b40098056144429086f31cfa13fc01580150a5e00246e58389002500563798e7d09fe005c2d980151b8d005e67b80158c8607d2007c01520ae09bc1388e5b0a221be43c78015001e085c0028bc517562ecc5398bbe802b003c138826f1cb614443798e7d03da0af401e800d042e08741bb801520c2299c467905c802b13fc6448c8d0ec63142000c001001900266e484ff188d001600b801f0012001401e800b05460b0415a826703da0054003809f05d6093400183e7002200f462f822b0baa006a00ac035051243ec11b8094800b0af402e8005147606f413f86750e821e342d1819b167627d2004c01f049a) (ReplayFast.packedGroup 1 0x2c15e8001057a000c01e81ed043a00146a38da10f6a2fb2002c03d0022001a001c00b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30481 : (runProg 6 (evenMask 217) (s30481,get4 s30481 0) p30481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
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
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h98 h104 h106 h112 h116 h118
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
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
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
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30481 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4466,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1072 u86 86),(R (R Z5864 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R u40 Z2051 40) u48 48),(R Z6782 u68 68),(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨Z3093,(R Z7624 u116 116),Z3093,Z3093⟩⟩,⟨⟨Z269,Z4895,Z269,Z269⟩,⟨Z1341,Z6084,Z1341,Z1341⟩,⟨Z2257,Z6917,Z2257,Z2257⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z518 15),Z5190,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1532 90),Z6276,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),Z7077,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3500⟩,⟨⟨(R u15 Z728 15),(R Z5736 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1828,Z6659,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R (R Z7245 u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4630,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1151 u24 24),(R Z5959 u68 68),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,(R Z6828 u68 68),Z2121,Z2121⟩,⟨(R Z3122 u116 116),(R Z7679 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R Z5003 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1393,Z6127,Z1393,Z1393⟩,⟨Z2318,(R Z6968 u116 116),Z2318,Z2318⟩,(R u127 Z3294 127)⟩,⟨⟨Z590,(R Z5601 u106 106),Z590,Z590⟩,⟨Z1606,Z6431,Z1606,Z1606⟩,⟨(R u54 (R u49 Z2548 49) 54),Z7123,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),(R (R Z5779 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1901,Z6699,Z1901,Z1901⟩,⟨(R u113 Z2946 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4730,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6011 u68 68),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2152,(R Z6873 u68 68),Z2152,Z2152⟩,⟨(R u54 Z3191 54),(R Z7788 u116 116),(R u54 Z3191 54),(R u54 Z3191 54)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z5040 u76 76) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z6174 u82 82),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2357,Z7004,Z2357,Z2357⟩,Z3353⟩,⟨⟨Z669,(R (R Z5647 u48 48) u112 112),Z669,Z669⟩,⟨(R u98 Z1750 98),Z6504,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2668,(R Z7179 u82 82),Z2668,Z2668⟩,Z3651⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5807 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u54 Z1934 54),(R Z6727 u68 68),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R Z2990 u26 26),Z7369,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4863,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1287,Z6040,Z1287,Z1287⟩,⟨Z2229,Z6896,Z2229,Z2229⟩,(R Z3228 u118 118)⟩,⟨⟨(R u65 Z447 65),Z5140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1497,(R Z6215 u82 82),Z1497,Z1497⟩,⟨(R Z2398 u112 112),(R Z7042 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3454⟩,⟨⟨Z709,(R (R Z5694 u48 48) u112 112),Z709,Z709⟩,⟨Z1797,(R Z6591 u116 116),Z1797,Z1797⟩,⟨(R u54 (R u22 Z2762 22) 54),(R Z7218 u82 82),(R u54 (R u22 Z2762 22) 54),(R u54 (R u22 Z2762 22) 54)⟩,Z3703⟩,⟨⟨(R u84 Z949 84),(R (R Z5833 u48 48) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2022,(R (R Z6751 u68 68) u82 82),Z2022,Z2022⟩,⟨(R u127 Z3049 127),Z7436,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4094 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1082 22),(R (R Z5871 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u40 Z2055 40) u48 48),(R Z6789 u68 68),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨Z3097,Z7638,Z3097,Z3097⟩⟩,⟨⟨Z284,(R (R Z4914 u76 76) u106 106),Z284,Z284⟩,⟨Z1364,(R Z6091 u116 116),Z1364,Z1364⟩,⟨(R Z2264 u48 48),Z6927,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5477 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1539 90),Z6314,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2530 113),Z7102,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3538⟩,⟨⟨(R u15 Z734 15),(R (R Z5748 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1838,Z6671,Z1838,Z1838⟩,⟨(R u127 Z2852 127),(R Z7261 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4654 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1158 88),(R (R Z5964 u68 68) u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6834 u68 68),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u63 Z3128 63),(R Z7702 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z5012 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1404,Z6147,Z1404,Z1404⟩,⟨Z2338,Z6974,Z2338,Z2338⟩,(R Z3316 u112 112)⟩,⟨⟨(R u15 Z622 15),Z5615,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),(R Z6440 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z7149 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3613⟩,⟨⟨(R u79 Z755 79),(R (R Z5785 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1911,(R Z6708 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2955 113),(R (R Z7291 u82 82) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4749 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1256 u26 26),(R (R Z6018 u68 68) u116 116),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2162 u34 34),(R (R Z6878 u68 68) u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u54 Z3197 54),Z7833,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z406,(R Z5050 u76 76),Z406,Z406⟩,⟨Z1470,(R Z6188 u82 82),Z1470,Z1470⟩,⟨Z2367,(R Z7013 u116 116),Z2367,Z2367⟩,Z3395⟩,⟨⟨Z691,Z5654,Z691,Z691⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z6523 u116 116),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R Z2672 u20 20),(R (R Z7185 u82 82) u116 116),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3666⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5813 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u98 Z1955 98),(R Z6732 u68 68),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u90 Z2998 90),Z7391,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4870,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1320 90),Z6056,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2237,(R Z6901 u82 82),Z2237,Z2237⟩,(R u63 Z3235 63)⟩,⟨⟨Z455,(R (R Z5153 u48 48) u112 112),Z455,Z455⟩,⟨Z1503,(R Z6220 u82 82),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7048 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨Z713,(R (R Z5704 u48 48) u112 112),Z713,Z713⟩,⟨Z1808,Z6608,Z1808,Z1808⟩,⟨(R u54 (R u22 Z2769 22) 54),(R Z7227 u82 82),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,Z3710⟩,⟨⟨(R u84 Z953 84),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2028 u104 104),(R (R Z6756 u68 68) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3057 127),Z7457,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4538 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u54 (R u22 Z1086 22) 54),Z5907,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2086,(R (R Z6815 u68 68) u116 116),Z2086,Z2086⟩,⟨Z3109,Z7655,Z3109,Z3109⟩⟩,⟨⟨(R Z294 u86 86),(R Z4982 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1381,Z6100,Z1381,Z1381⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6935,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3264⟩,⟨⟨(R Z562 u76 76),(R (R Z5503 u48 48) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6331,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),Z7109,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3555⟩,⟨⟨(R u79 Z743 79),Z5758,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1880,(R Z6678 u116 116),Z1880,Z1880⟩,⟨(R u40 Z2876 40),(R Z7268 u82 82),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4694 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1167,(R Z5994 u68 68),Z1167,Z1167⟩,⟨Z2137,(R Z6850 u68 68),Z2137,Z2137⟩,⟨(R u127 Z3153 127),Z7723,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5020 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6155,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2344,(R Z6979 u116 116),Z2344,Z2344⟩,Z3320⟩,⟨⟨(R u79 Z646 79),(R (R Z5628 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1647 88),Z6472,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2610 49),Z7162,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u15 Z760 15),(R Z5796 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u97 97),(R Z6716 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2965,Z7331,Z2965,Z2965⟩,Z3848⟩⟩,⟨⟨⟨Z146,(R (R Z4764 u48 48) u112 112),Z146,Z146⟩,⟨(R u90 Z1262 90),(R Z6028 u68 68),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2212,Z6885,Z2212,Z2212⟩,⟨Z3213,(R Z7843 u116 116),Z3213,Z3213⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5123 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1481,(R Z6199 u82 82),Z1481,Z1481⟩,⟨(R Z2374 u48 48),(R Z7028 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,Z3417⟩,⟨⟨Z695,(R (R Z5668 u48 48) u112 112),Z695,Z695⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),Z6571,(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7193 u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5820 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6737 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u90 Z3009 90),(R Z7420 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4877,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1327 90),Z6068,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2242,(R Z6906 u82 82),Z2242,Z2242⟩,(R u63 Z3247 63)⟩,⟨⟨Z474,(R (R Z5161 u48 48) u112 112),Z474,Z474⟩,⟨Z1510,(R Z6231 u82 82),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7056,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3465⟩,⟨⟨Z717,(R (R Z5713 u48 48) u112 112),Z717,Z717⟩,⟨(R Z1814 u97 97),Z6616,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u63 Z2814 63),(R Z7234 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3725⟩,⟨⟨Z1023,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨(R u40 Z2034 40),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3068,Z7479,Z3068,Z3068⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 (R u22 Z1096 22) 54),(R Z5954 u68 68),(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z2105,(R Z6821 u68 68),Z2105,Z2105⟩,⟨(R Z3118 u116 116),Z7663,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4991 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1388,Z6108,Z1388,Z1388⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6943 u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u63 Z3271 63)⟩,⟨⟨Z580,(R (R Z5594 u48 48) u112 112),Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6346,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7115 u116 116),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3575⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,Z6687,Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R Z7279 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3797⟩⟩,⟨⟨⟨Z88,(R (R Z4710 u48 48) u112 112),Z88,Z88⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5999 u68 68),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2143,(R Z6855 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3164 127),Z7729,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z353,(R (R (R Z5025 u48 48) u76 76) u112 112),Z353,Z353⟩,⟨Z1427,Z6167,Z1427,Z1427⟩,⟨Z2353,Z6987,Z2353,Z2353⟩,Z3326⟩,⟨⟨(R u79 Z657 79),(R Z5636 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1655,(R Z6482 u116 116),Z1655,Z1655⟩,⟨(R u113 Z2635 113),Z7169,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3644⟩,⟨⟨(R u15 Z766 15),(R Z5801 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u97 97),(R Z6722 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2986,Z7349,Z2986,Z2986⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4834 u48 48) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u90 Z1268 90),(R Z6034 u82 82),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2219,Z6890,Z2219,Z2219⟩,(R Z3224 u118 118)⟩,⟨⟨(R u65 Z437 65),Z5135,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R Z6204 u82 82),Z1493,Z1493⟩,⟨Z2394,(R Z7037 u82 82),Z2394,Z2394⟩,Z3434⟩,⟨⟨Z705,Z5679,Z705,Z705⟩,⟨Z1787,Z6582,Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z7198 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3694⟩,⟨⟨Z937,(R (R Z5828 u48 48) u112 112),Z937,Z937⟩,⟨Z2003,(R (R Z6745 u68 68) u116 116),Z2003,Z2003⟩,⟨(R u63 Z3024 63),Z7430,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4006⟩⟩,⟨⟨⟨(R u22 Z261 22),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z6079,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2250,(R Z6912 u82 82),Z2250,Z2250⟩,(R u127 Z3251 127)⟩,⟨⟨(R u90 Z491 90),(R (R Z5183 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1520 22),Z6248,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2514 49),Z7067,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3493⟩,⟨⟨Z721,Z5723,Z721,Z721⟩,⟨(R u40 Z1824 40),Z6627,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2834 127),(R Z7240 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3742⟩,⟨⟨Z1065,(R (R Z5857 u48 48) u112 112),Z1065,Z1065⟩,⟨(R u40 Z2042 40),(R Z6774 u68 68),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3085,(R Z7487 u116 116),Z3085,Z3085⟩,(R (R Z4354 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4470,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u86 86),(R (R Z5865 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R u40 Z2052 40) u48 48),(R Z6784 u68 68),(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨Z3094,(R Z7631 u116 116),Z3094,Z3094⟩⟩,⟨⟨Z275,(R (R Z4898 u48 48) u112 112),Z275,Z275⟩,⟨Z1343,Z6087,Z1343,Z1343⟩,⟨Z2258,Z6921,Z2258,Z2258⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z519 15),(R (R Z5439 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1533 90),Z6280,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),Z7078,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3503⟩,⟨⟨(R u15 Z730 15),(R (R Z5739 u48 48) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 Z1835 40),Z6660,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2847 127),(R Z7247 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4634 u48 48) u112 112),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1153 u24 24),(R Z5960 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R Z6830 u68 68),Z2122,Z2122⟩,⟨(R Z3123 u116 116),(R Z7682 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z5007 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1394,Z6135,Z1394,Z1394⟩,⟨Z2326,Z6970,Z2326,Z2326⟩,(R u127 Z3295 127)⟩,⟨⟨Z618,(R (R Z5604 u48 48) u112 112),Z618,Z618⟩,⟨(R Z1627 u24 24),Z6432,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),Z7124,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3591⟩,⟨⟨(R u79 Z752 79),Z5780,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1905,Z6700,Z1905,Z1905⟩,⟨(R u113 Z2947 113),(R Z7286 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4741 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6012 u68 68),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2155,(R Z6874 u68 68),Z2155,Z2155⟩,⟨(R u54 Z3194 54),(R Z7795 u116 116),(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5041 u76 76) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u84 Z1438 84),(R Z6176 u82 82),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2358,(R Z7006 u116 116),Z2358,Z2358⟩,Z3357⟩,⟨⟨Z671,(R (R Z5648 u48 48) u112 112),Z671,Z671⟩,⟨(R u98 Z1751 98),Z6512,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2669 u20 20),(R Z7180 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3661⟩,⟨⟨Z811,Z5808,Z811,Z811⟩,⟨(R u54 (R u40 Z1938 40) 54),(R (R Z6728 u68 68) u116 116),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R Z2991 u26 26),Z7372,(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4864 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1315 90),Z6042,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2230,Z6897,Z2230,Z2230⟩,(R Z3229 u118 118)⟩,⟨⟨(R u65 Z449 65),(R (R Z5144 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z6216 u82 82),Z1499,Z1499⟩,⟨(R Z2399 u106 106),(R Z7044 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3455⟩,⟨⟨Z710,(R (R Z5698 u48 48) u112 112),Z710,Z710⟩,⟨Z1798,(R Z6592 u116 116),Z1798,Z1798⟩,⟨(R u54 (R u22 Z2766 22) 54),(R Z7222 u82 82),(R u54 (R u22 Z2766 22) 54),(R u54 (R u22 Z2766 22) 54)⟩,Z3704⟩,⟨⟨(R u84 Z950 84),(R (R Z5834 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2024 u104 104),(R (R Z6752 u68 68) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3050 127),Z7439,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4102 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u54 (R u22 Z1083 22) 54),Z5883,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R (R u40 Z2056 40) u48 48),(R (R Z6790 u68 68) u116 116),(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,⟨Z3100,Z7639,Z3100,Z3100⟩⟩,⟨⟨Z286,(R (R (R Z4917 u48 48) u76 76) u112 112),Z286,Z286⟩,⟨Z1366,(R Z6092 u116 116),Z1366,Z1366⟩,⟨(R Z2267 u48 48),(R Z6929 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5484 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1542,Z6316,Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R Z7104 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3540⟩,⟨⟨(R u15 Z737 15),(R (R Z5749 u48 48) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u98 Z1846 98),Z6672,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2855,(R (R Z7262 u82 82) u116 116),Z2855,Z2855⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1159 88),(R Z5968 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6835 u68 68),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 Z3140 63),(R Z7709 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5014 u76 76) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1413,Z6148,Z1413,Z1413⟩,⟨Z2339,Z6976,Z2339,Z2339⟩,Z3317⟩,⟨⟨(R u15 Z632 15),(R (R Z5621 u48 48) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1631 u24 24),Z6446,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z7158,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u79 Z757 79),Z5787,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1912,(R Z6713 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2956 113),Z7296,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4761 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1257 u26 26),(R (R Z6019 u68 68) u116 116),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2189,(R Z6880 u68 68),Z2189,Z2189⟩,⟨Z3200,Z7836,Z3200,Z3200⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1471,(R Z6191 u82 82),Z1471,Z1471⟩,⟨Z2368,(R Z7024 u116 116),Z2368,Z2368⟩,Z3397⟩,⟨⟨Z692,Z5658,Z692,Z692⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z6524 u116 116),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R Z2673 u20 20),(R Z7187 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5814,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u98 Z1957 98),(R Z6733 u68 68),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z3002,Z7394,Z3002,Z3002⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4871,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1321 90),Z6065,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2238,(R Z6902 u82 82),Z2238,Z2238⟩,(R u63 Z3238 63)⟩,⟨⟨Z459,Z5154,Z459,Z459⟩,⟨Z1504,(R (R Z6222 u82 82) u116 116),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7049 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3462⟩,⟨⟨Z714,Z5707,Z714,Z714⟩,⟨Z1809,Z6611,Z1809,Z1809⟩,⟨(R u54 (R u22 Z2773 22) 54),(R Z7229 u82 82),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,Z3716⟩,⟨⟨Z969,(R Z5844 u106 106),Z969,Z969⟩,⟨Z2029,(R (R Z6758 u68 68) u82 82),Z2029,Z2029⟩,⟨(R u127 Z3061 127),(R Z7458 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4542,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1093 22),Z5911,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2095,(R Z6817 u68 68),Z2095,Z2095⟩,⟨Z3110,Z7656,Z3110,Z3110⟩⟩,⟨⟨Z295,(R Z4983 u76 76),Z295,Z295⟩,⟨Z1382,(R Z6102 u82 82),Z1382,Z1382⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6937,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨Z567,(R (R Z5504 u48 48) u112 112),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6336,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z7110,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3559⟩,⟨⟨(R u79 Z744 79),Z5759,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1892,(R Z6679 u116 116),Z1892,Z1892⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7269 u82 82) u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4698,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,(R Z5995 u68 68),Z1168,Z1168⟩,⟨Z2139,(R Z6851 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3154 127),(R Z7724 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5022 u76 76) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1421 90),Z6156,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2345,Z6981,Z2345,Z2345⟩,Z3321⟩,⟨⟨(R u79 Z647 79),Z5629,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1649 88),Z6474,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2632 113),Z7163,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3619⟩,⟨⟨(R u15 Z761 15),(R Z5797 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1919 u97 97),(R Z6718 u68 68),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2966,Z7338,Z2966,Z2966⟩,Z3849⟩⟩,⟨⟨⟨Z159,Z4808,Z159,Z159⟩,⟨(R u90 Z1264 90),Z6030,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2214,Z6886,Z2214,Z2214⟩,⟨Z3215,Z7845,Z3215,Z3215⟩⟩,⟨⟨(R u1 Z423 1),Z5128,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1482,(R Z6200 u82 82),Z1482,Z1482⟩,⟨Z2382,Z7030,Z2382,Z2382⟩,Z3418⟩,⟨⟨Z702,Z5670,Z702,Z702⟩,⟨Z1765,Z6572,Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z7194 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5822 u106 106),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1977,(R Z6742 u68 68),Z1977,Z1977⟩,⟨(R Z3012 u106 106),Z7423,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R (R Z3959 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4878,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1330 90),Z6070,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2244,(R Z6908 u82 82),Z2244,Z2244⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z480 u26 26),(R (R Z5168 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1514 22),(R Z6232 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7057,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3488⟩,⟨⟨Z718,Z5714,Z718,Z718⟩,⟨(R Z1815 u97 97),(R Z6618 u116 116),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u63 Z2815 63),(R (R Z7235 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3729⟩,⟨⟨(R u22 Z1025 22),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z2036 40),(R (R Z6763 u68 68) u82 82),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3071,(R Z7480 u116 116),Z3071,Z3071⟩,(R (R Z4174 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4593 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5955 u68 68),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2107,(R Z6824 u68 68),Z2107,Z2107⟩,⟨(R Z3119 u116 116),(R Z7664 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4997 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1389,Z6112,Z1389,Z1389⟩,⟨Z2295,Z6945,Z2295,Z2295⟩,(R u63 Z3273 63)⟩,⟨⟨Z581,Z5595,Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6347,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),Z7119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3581⟩,⟨⟨(R u79 Z748 79),(R Z5772 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1897,Z6688,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R (R Z7280 u82 82) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4714 u48 48) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6000 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2146,(R (R Z6860 u68 68) u116 116),Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R Z7731 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z5027 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u84 Z1429 84),Z6168,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2354,(R Z6989 u116 116),Z2354,Z2354⟩,Z3327⟩,⟨⟨(R u79 Z658 79),(R (R Z5639 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6484 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),(R Z7171 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3645⟩,⟨⟨(R u79 Z786 79),(R (R Z5803 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1924,(R Z6723 u68 68),Z1924,Z1924⟩,⟨(R Z2987 u26 26),(R Z7350 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3861⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4845 u48 48) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1273,(R Z6035 u82 82),Z1273,Z1273⟩,⟨Z2223,Z6892,Z2223,Z2223⟩,(R Z3225 u118 118)⟩,⟨⟨(R u65 Z440 65),Z5136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1494,(R Z6211 u82 82),Z1494,Z1494⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7038 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3437⟩,⟨⟨Z706,(R Z5680 u106 106),Z706,Z706⟩,⟨Z1788,Z6583,Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R (R Z7199 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3696⟩,⟨⟨(R Z940 u20 20),Z5829,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2015,(R Z6747 u68 68),Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R Z7431 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨Z262,(R Z4888 u106 106),Z262,Z262⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6080,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2251,(R Z6913 u82 82),Z2251,Z2251⟩,(R u127 Z3252 127)⟩,⟨⟨(R u90 Z502 90),(R (R Z5187 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1527 90),Z6260,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2515 49),Z7070,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3495⟩,⟨⟨Z722,Z5724,Z722,Z722⟩,⟨(R u40 Z1825 40),Z6628,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2837 127),(R Z7242 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3743⟩,⟨⟨Z1069,(R (R Z5858 u48 48) u112 112),Z1069,Z1069⟩,⟨(R u40 Z2043 40),(R Z6778 u68 68),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨Z3086,(R Z7585 u116 116),Z3086,Z3086⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1075,(R (R Z5869 u48 48) u112 112),Z1075,Z1075⟩,⟨(R u40 Z2053 40),(R Z6785 u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3095,Z7634,Z3095,Z3095⟩⟩,⟨⟨Z277,(R (R Z4899 u48 48) u112 112),Z277,Z277⟩,⟨Z1355,Z6088,Z1355,Z1355⟩,⟨Z2262,Z6923,Z2262,Z2262⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5460 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,Z6292,Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R Z7079 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3528⟩,⟨⟨(R u15 Z731 15),(R (R Z5743 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1836 40),(R Z6663 u116 116),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2849 127),(R Z7257 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨Z35,Z4637,Z35,Z35⟩,⟨(R Z1154 u24 24),(R (R Z5962 u68 68) u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,(R Z6831 u68 68),Z2125,Z2125⟩,⟨(R u63 Z3125 63),Z7684,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1400,Z6136,Z1400,Z1400⟩,⟨Z2328,Z6971,Z2328,Z2328⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z620 15),(R Z5610 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1628 u24 24),Z6436,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z7125 u116 116),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3594⟩,⟨⟨(R u79 Z753 79),(R (R Z5783 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1906,(R Z6706 u116 116),Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4743 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6015 u68 68),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2157 u34 34),(R (R Z6875 u68 68) u116 116),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u54 Z3195 54),(R Z7812 u116 116),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1447,(R Z6182 u82 82),Z1447,Z1447⟩,⟨Z2365,Z7011,Z2365,Z2365⟩,Z3359⟩,⟨⟨Z689,(R (R Z5649 u48 48) u112 112),Z689,Z689⟩,⟨(R u98 Z1754 98),Z6516,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2670 u20 20),(R Z7182 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3663⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5811 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1939 40),(R Z6730 u68 68),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2992,(R Z7374 u116 116),Z2992,Z2992⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4868,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1317 90),Z6044,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2235,(R Z6898 u116 116),Z2235,Z2235⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z450 65),Z5146,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R Z6218 u82 82),Z1500,Z1500⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7045 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3456⟩,⟨⟨Z711,(R (R Z5702 u48 48) u112 112),Z711,Z711⟩,⟨Z1799,Z6599,Z1799,Z1799⟩,⟨(R u54 Z2767 54),(R (R Z7224 u82 82) u116 116),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3706⟩,⟨⟨(R u84 Z951 84),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2025 u104 104),(R (R Z6753 u68 68) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3051 127),Z7440,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4526 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1084 22),Z5895,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2083,(R Z6806 u68 68),Z2083,Z2083⟩,⟨Z3101,(R Z7640 u116 116),Z3101,Z3101⟩⟩,⟨⟨Z288,(R Z4919 u76 76),Z288,Z288⟩,⟨Z1370,Z6098,Z1370,Z1370⟩,⟨(R Z2268 u48 48),Z6931,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1545 90),Z6318,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2533 113),Z7106,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3542⟩,⟨⟨(R u15 Z741 15),(R Z5754 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6675,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2859,(R Z7264 u82 82),Z2859,Z2859⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4670 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),(R Z5970 u68 68),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6836 u68 68) u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3151 127),Z7719,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5017 u48 48) u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6151,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2342,Z6977,Z2342,Z2342⟩,Z3318⟩,⟨⟨(R u15 Z634 15),Z5623,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1643 88),Z6448,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2598 49),Z7159,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3615⟩,⟨⟨Z758,(R (R Z5792 u48 48) u112 112),Z758,Z758⟩,⟨Z1913,(R (R Z6714 u68 68) u82 82),Z1913,Z1913⟩,⟨(R u113 Z2958 113),Z7302,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4762,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1259 u26 26),(R (R Z6020 u68 68) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2191,(R (R Z6882 u68 68) u116 116),Z2191,Z2191⟩,⟨Z3209,Z7839,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1478,(R Z6192 u82 82),Z1478,Z1478⟩,⟨(R Z2369 u48 48),Z7026,(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3412⟩,⟨⟨Z693,(R (R Z5659 u48 48) u112 112),Z693,Z693⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6531,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨Z2700,(R Z7190 u82 82),Z2700,Z2700⟩,Z3670⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5817 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1959,(R Z6735 u68 68),Z1959,Z1959⟩,⟨(R u90 Z3004 90),(R Z7396 u116 116),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4872 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1324 90),Z6066,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2240,(R Z6904 u82 82),Z2240,Z2240⟩,(R u63 Z3239 63)⟩,⟨⟨Z463,Z5155,Z463,Z463⟩,⟨(R u22 Z1508 22),(R (R Z6223 u82 82) u116 116),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7050 u82 82) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3463⟩,⟨⟨Z715,Z5708,Z715,Z715⟩,⟨(R Z1812 u97 97),Z6612,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u54 Z2774 54),(R Z7230 u82 82),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3718⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5845 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z2031 40),(R (R Z6759 u68 68) u82 82),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u127 Z3062 127),(R Z7465 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u54 (R u22 Z1094 22) 54),Z5935,(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z2102,(R Z6818 u68 68),Z2102,Z2102⟩,⟨Z3113,(R Z7657 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4987 u48 48) u76 76) u112 112),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1383,(R Z6103 u82 82),Z1383,Z1383⟩,⟨(R (R Z2292 u76 76) u106 106),Z6941,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u63 Z3268 63)⟩,⟨⟨Z576,(R (R Z5505 u48 48) u112 112),Z576,Z576⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6338 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7113,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3561⟩,⟨⟨(R u79 Z745 79),(R (R Z5764 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1893,(R Z6680 u116 116),Z1893,Z1893⟩,⟨Z2912,(R Z7271 u82 82),Z2912,Z2912⟩,Z3794⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4702,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1171,(R Z5996 u68 68),Z1171,Z1171⟩,⟨Z2140,(R Z6852 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3162 127),Z7726,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5023 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z6159 u116 116),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2347,Z6983,Z2347,Z2347⟩,Z3324⟩,⟨⟨(R u79 Z648 79),(R Z5633 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1650 88),Z6476,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2633 113),(R Z7164 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3620⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u97 97),(R Z6719 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2968,Z7344,Z2968,Z2968⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4809 u48 48) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1265 90),Z6031,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,Z6888,Z2217,Z2217⟩,⟨Z3219,(R Z7847 u116 116),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z426 1),Z5129,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,(R Z6202 u82 82),Z1490,Z1490⟩,⟨Z2383,(R Z7031 u116 116),Z2383,Z2383⟩,Z3420⟩,⟨⟨Z703,Z5671,Z703,Z703⟩,⟨Z1774,Z6578,Z1774,Z1774⟩,⟨(R u113 Z2738 113),(R Z7196 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩,⟨⟨Z917,(R (R Z5824 u48 48) u112 112),Z917,Z917⟩,⟨(R u40 Z1978 40),(R Z6743 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,Z7425,Z3018,Z3018⟩,Z3971⟩⟩,⟨⟨⟨Z244,(R (R Z4879 u48 48) u112 112),Z244,Z244⟩,⟨(R u90 Z1333 90),Z6071,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2245,(R Z6909 u82 82),Z2245,Z2245⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u22 Z1515 22),Z6234,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2509 49),Z7059,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3489⟩,⟨⟨Z719,Z5715,Z719,Z719⟩,⟨(R Z1817 u97 97),(R Z6619 u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2821 63),(R Z7237 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3730⟩,⟨⟨(R u22 Z1026 22),(R Z5852 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨(R u40 Z2037 40),(R Z6764 u68 68),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z3073,(R Z7483 u116 116),Z3073,Z3073⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4606 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,(R Z5956 u68 68),Z1129,Z1129⟩,⟨Z2108,(R Z6825 u68 68),Z2108,Z2108⟩,⟨Z3120,Z7674,Z3120,Z3120⟩⟩,⟨⟨Z300,(R (R (R Z4998 u48 48) u76 76) u112 112),Z300,Z300⟩,⟨Z1390,Z6120,Z1390,Z1390⟩,⟨Z2300,Z6960,Z2300,Z2300⟩,(R u127 Z3291 127)⟩,⟨⟨Z585,Z5598,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6416,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z7120,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3585⟩,⟨⟨(R u79 Z749 79),(R Z5773 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1899,(R Z6691 u116 116),Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R Z7282 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4718 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z6007 u68 68),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2148,(R Z6870 u68 68),Z2148,Z2148⟩,⟨(R u127 Z3166 127),(R Z7773 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z6170 u82 82),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨Z2355,Z6991,Z2355,Z2355⟩,Z3351⟩,⟨⟨(R u79 Z659 79),(R (R Z5643 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6490,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2645 u116 116),(R Z7173 u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3647⟩,⟨⟨(R u79 Z787 79),Z5804,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R Z6725 u68 68),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R Z2988 u26 26),Z7352,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R (R Z4855 u48 48) u112 112),Z194,Z194⟩,⟨Z1277,(R Z6036 u82 82),Z1277,Z1277⟩,⟨Z2224,Z6893,Z2224,Z2224⟩,Z3226⟩,⟨⟨(R u65 Z441 65),Z5138,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1495,(R Z6212 u82 82),Z1495,Z1495⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7040 u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3451⟩,⟨⟨Z707,(R (R Z5683 u48 48) u112 112),Z707,Z707⟩,⟨Z1789,Z6584,Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R Z7201 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3697⟩,⟨⟨(R Z941 u20 20),Z5831,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2016,(R (R Z6748 u68 68) u82 82),Z2016,Z2016⟩,⟨(R u63 Z3037 63),Z7433,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u22 Z263 22),(R (R Z4890 u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6082,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2252,(R (R Z6914 u82 82) u116 116),Z2252,Z2252⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5188 u48 48) u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1529,Z6264,Z1529,Z1529⟩,⟨(R u49 Z2518 49),Z7071,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3496⟩,⟨⟨Z723,(R (R Z5728 u48 48) u112 112),Z723,Z723⟩,⟨Z1826,Z6655,Z1826,Z1826⟩,⟨(R u127 Z2840 127),(R Z7243 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3745⟩,⟨⟨(R Z1070 u86 86),(R (R Z5859 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z2046 40),(R Z6780 u68 68),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3087,Z7587,Z3087,Z3087⟩,Z4446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4498 u48 48) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u22 Z1081 22),(R (R Z5870 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6788 u68 68),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨Z3096,Z7635,Z3096,Z3096⟩⟩,⟨⟨Z282,(R (R Z4900 u48 48) u112 112),Z282,Z282⟩,⟨Z1363,(R Z6090 u116 116),Z1363,Z1363⟩,⟨(R Z2263 u48 48),Z6926,(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5469 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1538 90),Z6298,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2529 113),Z7081,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3536⟩,⟨⟨(R u15 Z732 15),(R (R Z5747 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1837 40),(R Z6664 u116 116),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2850 127),(R Z7260 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4646,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1156 88),(R (R Z5963 u68 68) u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6833 u68 68),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u63 Z3127 63),Z7697,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z5011 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1401,Z6140,Z1401,Z1401⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5613 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z6439 u116 116),Z1629,Z1629⟩,⟨Z2594,(R Z7142 u116 116),Z2594,Z2594⟩,Z3595⟩,⟨⟨(R u79 Z754 79),(R (R Z5784 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1907,(R Z6707 u116 116),Z1907,Z1907⟩,⟨(R u113 Z2953 113),(R Z7289 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4747 u48 48) u76 76) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R Z6016 u68 68),Z1235,Z1235⟩,⟨(R Z2160 u34 34),(R Z6877 u68 68),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3196,(R Z7816 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1452,(R Z6184 u82 82),Z1452,Z1452⟩,⟨Z2366,Z7012,Z2366,Z2366⟩,Z3375⟩,⟨⟨Z690,Z5653,Z690,Z690⟩,⟨(R u98 Z1757 98),Z6520,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2671 u20 20),(R Z7183 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5812 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R (R Z6731 u68 68) u82 82),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u90 Z2995 90),Z7388,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4869 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1318 90),Z6050,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2236,Z6900,Z2236,Z2236⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z452 65),(R Z5150 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u22 Z1502 22),(R Z6219 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2401,(R Z7047 u82 82),Z2401,Z2401⟩,Z3458⟩,⟨⟨Z712,(R (R Z5703 u48 48) u112 112),Z712,Z712⟩,⟨Z1800,Z6600,Z1800,Z1800⟩,⟨(R u54 (R u22 Z2768 22) 54),(R Z7226 u82 82),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,Z3707⟩,⟨⟨(R u84 Z952 84),(R Z5842 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2027 u104 104),(R (R Z6755 u68 68) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7441 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 (R u22 Z1085 22) 54),Z5903,(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨Z2084,(R Z6813 u68 68),Z2084,Z2084⟩,⟨Z3107,Z7642,Z3107,Z3107⟩⟩,⟨⟨Z291,(R (R (R Z4962 u48 48) u76 76) u112 112),Z291,Z291⟩,⟨Z1375,Z6099,Z1375,Z1375⟩,⟨Z2276,Z6934,Z2276,Z2276⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5495 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1550 u86 86),Z6330,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),Z7107,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R (R Z5757 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6676,Z1871,Z1871⟩,⟨(R u54 (R u40 Z2871 40) 54),(R Z7267 u82 82),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4678 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1162 88),(R Z5984 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2135 u97 97),(R Z6838 u68 68),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3152 127),(R Z7720 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z5018 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6152,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2343,Z6978,Z2343,Z2343⟩,Z3319⟩,⟨⟨(R u79 Z645 79),(R Z5625 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1646 88),Z6460,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2609 49),(R Z7160 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3616⟩,⟨⟨(R u15 Z759 15),Z5795,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1917,(R Z6715 u68 68),Z1917,Z1917⟩,⟨Z2961,(R Z7304 u116 116),Z2961,Z2961⟩,Z3847⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4763,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1260 u26 26),(R Z6027 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2211,(R Z6884 u82 82),Z2211,Z2211⟩,⟨Z3210,(R Z7841 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5053 u48 48) u76 76) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1479,(R Z6198 u82 82),Z1479,Z1479⟩,⟨(R Z2372 u48 48),Z7027,(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3413⟩,⟨⟨Z694,Z5661,Z694,Z694⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),Z6532,(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u54 (R u49 Z2706 49) 54),(R Z7191 u82 82),(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3686⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u98 Z1968 98),(R Z6736 u68 68),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u90 Z3006 90),Z7412,(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4876 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1326 90),Z6067,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2241,(R Z6905 u82 82),Z2241,Z2241⟩,(R u63 Z3242 63)⟩,⟨⟨Z472,Z5156,Z472,Z472⟩,⟨(R u22 Z1509 22),(R Z6230 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7052 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3464⟩,⟨⟨Z716,(R Z5710 u106 106),Z716,Z716⟩,⟨(R Z1813 u97 97),Z6615,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2806,(R Z7233 u82 82),Z2806,Z2806⟩,Z3719⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u40 Z2033 40),(R (R Z6760 u68 68) u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3063 127),Z7475,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4574 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z5951,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2104,(R Z6820 u68 68),Z2104,Z2104⟩,⟨Z3116,Z7662,Z3116,Z3116⟩⟩,⟨⟨(R Z297 u86 86),(R Z4988 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1387,(R Z6104 u82 82),Z1387,Z1387⟩,⟨(R (R Z2293 u76 76) u112 112),Z6942,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨Z579,(R Z5591 u106 106),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6339 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z7114,Z2541,Z2541⟩,Z3572⟩,⟨⟨(R u79 Z746 79),Z5765,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1894,Z6686,Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R Z7278 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4706,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1181,(R Z5998 u68 68),Z1181,Z1181⟩,⟨Z2142,(R (R Z6853 u68 68) u116 116),Z2142,Z2142⟩,⟨(R u127 Z3163 127),(R Z7727 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z349,(R Z5024 u76 76),Z349,Z349⟩,⟨(R u90 Z1424 90),(R Z6160 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2348,Z6984,Z2348,Z2348⟩,Z3325⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1652 88),Z6480,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2634 113),(R Z7167 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3642⟩,⟨⟨(R u15 Z764 15),(R Z5799 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u97 97),(R Z6720 u68 68),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2977,Z7348,Z2977,Z2977⟩,Z3858⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4826,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1267 90),Z6032,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2218,Z6889,Z2218,Z2218⟩,⟨Z3222,(R Z7850 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5134 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z6203 u82 82),Z1491,Z1491⟩,⟨Z2384,(R Z7035 u116 116),Z2384,Z2384⟩,Z3432⟩,⟨⟨Z704,(R (R Z5676 u48 48) u112 112),Z704,Z704⟩,⟨Z1786,Z6580,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z7197 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3692⟩,⟨⟨Z934,Z5825,Z934,Z934⟩,⟨(R u40 Z1981 40),(R Z6744 u68 68),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3019 63),Z7429,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3978⟩⟩,⟨⟨⟨Z247,Z4880,Z247,Z247⟩,⟨(R u90 (R Z1335 u82 82) 90),Z6072,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2246,(R Z6911 u82 82),Z2246,Z2246⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z5179 u48 48) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,Z6244,Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z7064,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3491⟩,⟨⟨Z720,(R (R Z5721 u48 48) u112 112),Z720,Z720⟩,⟨Z1818,(R Z6620 u116 116),Z1818,Z1818⟩,⟨(R u63 Z2826 63),(R Z7239 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3735⟩,⟨⟨(R u22 Z1027 22),(R (R Z5853 u48 48) u112 112),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u40 Z2040 40),(R Z6768 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3082,Z7485,Z3082,Z3082⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R Z5958 u68 68),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,(R (R Z6826 u68 68) u116 116),Z2109,Z2109⟩,⟨(R Z3121 u116 116),Z7678,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z5001 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1392,Z6122,Z1392,Z1392⟩,⟨Z2313,Z6966,Z2313,Z2313⟩,(R u127 Z3292 127)⟩,⟨⟨Z588,Z5599,Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6428,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u54 (R u49 Z2546 49) 54),Z7122,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3586⟩,⟨⟨(R u79 Z750 79),(R (R Z5775 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1900,(R Z6692 u116 116),Z1900,Z1900⟩,⟨(R u113 Z2943 113),(R Z7283 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z6008 u68 68),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2149,(R (R Z6871 u68 68) u116 116),Z2149,Z2149⟩,⟨Z3177,(R Z7784 u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u40 Z371 40),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u90 Z1433 90),(R Z6172 u82 82),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2356,Z7001,Z2356,Z2356⟩,Z3352⟩,⟨⟨(R u79 Z660 79),Z5644,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6492,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R Z7177 u82 82),Z2664,Z2664⟩,Z3649⟩,⟨⟨(R u79 Z792 79),Z5805,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1928 40),(R Z6726 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2989 u26 26),Z7366,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,Z6038,Z1280,Z1280⟩,⟨Z2225,Z6895,Z2225,Z2225⟩,(R Z3227 u118 118)⟩,⟨⟨(R u65 Z446 65),Z5139,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1496,(R Z6214 u82 82),Z1496,Z1496⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7041 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3452⟩,⟨⟨Z708,(R (R (R Z5689 u48 48) u106 106) u112 112),Z708,Z708⟩,⟨Z1796,Z6588,Z1796,Z1796⟩,⟨(R Z2750 u118 118),(R Z7216 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3701⟩,⟨⟨(R u84 Z948 84),(R (R Z5832 u48 48) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2019,(R (R Z6749 u68 68) u82 82),Z2019,Z2019⟩,⟨(R u127 Z3045 127),Z7435,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4078 u76 76)⟩⟩,⟨⟨⟨(R u22 Z267 22),(R (R Z4894 u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 (R Z1340 u82 82) 90),Z6083,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2256,(R Z6916 u82 82),Z2256,Z2256⟩,(R u127 Z3254 127)⟩,⟨⟨Z512,(R (R Z5189 u48 48) u112 112),Z512,Z512⟩,⟨Z1530,Z6272,Z1530,Z1530⟩,⟨(R u49 Z2524 49),Z7073,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3498⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1827,Z6656,Z1827,Z1827⟩,⟨(R u127 Z2841 127),(R Z7244 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3746⟩,⟨⟨(R Z1071 u86 86),(R (R Z5863 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z2049 40),(R Z6781 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨Z3091,(R Z7609 u116 116),Z3091,Z3091⟩,(R (R Z4454 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30481 ok30481)
