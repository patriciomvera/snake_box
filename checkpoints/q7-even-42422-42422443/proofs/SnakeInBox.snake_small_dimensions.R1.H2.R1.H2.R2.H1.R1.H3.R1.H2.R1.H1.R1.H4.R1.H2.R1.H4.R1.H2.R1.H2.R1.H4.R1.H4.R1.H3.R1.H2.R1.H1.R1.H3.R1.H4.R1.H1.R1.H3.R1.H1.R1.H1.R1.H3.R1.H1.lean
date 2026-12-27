import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24303 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1116999921649516590) (lf 90119) (lf 90119)) (node (lf 57728185999399) (lf 9150666016837537234984) (lf 57728185999399) (lf 57728185999399)) (node (lf 134704470204565) (lf 111060070252556) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419772) (lf 1098992671844630602) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 702640716170477700) (lf 1134986279256260624) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16308920467) (lf 1080977167783411784) (lf 16308920467) (lf 16308920467)) (node (lf 1990887) (lf 13153894456) (lf 1990887) (lf 1990887)) (lf 3522841)) (node (node (lf 5838921751) (lf 783718697226534936) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 860268902083624972) (lf 12685107357) (lf 12685107357)) (node (lf 16040943787) (lf 76973062094860) (lf 16040943787) (lf 16040943787)) (lf 3359067)) (node (node (lf 10551960966120767406094) (lf 8855256896282189807644) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 7315480589) (lf 12818251824) (lf 7315480589) (lf 7315480589)) (node (lf 13724936103172250681428) (lf 127550597431332) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 1080971122617221136))) (node (node (node (lf 1597587) (lf 927848738104918074) (lf 1597587) (lf 1597587)) (node (lf 12550791339) (lf 95663954657326) (lf 12550791339) (lf 12550791339)) (node (lf 2031830) (lf 13959856148) (lf 2031830) (lf 2031830)) (lf 1007735)) (node (node (lf 13892968591) (lf 756683908678221840) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 1135023662652194900) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852564549) (lf 12617351228) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 6107389979) (lf 837769590141796376) (lf 6107389979) (lf 6107389979)) (node (lf 1441222253529661472) (lf 114358605307916) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 16175194319) (lf 990907376138338316) (lf 16175194319) (lf 16175194319)) (lf 3342691)) (node (node (lf 2214830105) (lf 1134992876326617116) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092566125265038) (lf 14765514808) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147479) (lf 120959432949808) (lf 8121147479) (lf 8121147479)) (lf 13087014936))) (node (node (node (lf 4765048839) (lf 131954482479176) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 7822257256844736544822) (lf 26941189349415) (lf 26941189349415)) (node (lf 139103053766869) (lf 1802276) (lf 139103053766869) (lf 139103053766869)) (lf 9445859000902036996286)) (node (node (lf 5570207763) (lf 8855256889685120040976) (lf 5570207763) (lf 5570207763)) (node (lf 8120639543) (lf 778276) (lf 8120639543) (lf 8120639543)) (node (lf 15638257831) (lf 115462277578826) (lf 15638257831) (lf 15638257831)) (lf 3506491)) (node (node (lf 10477894764999764770828) (lf 138546787188760) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 116561454579844) (lf 891817739512496148) (lf 116561454579844) (lf 116561454579844)) (node (lf 13577380161132323209264) (lf 8560199058696801173524) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3424633)) (node (node (lf 1368227) (lf 7822239234749645635624) (lf 1368227) (lf 1368227)) (node (lf 120410953392339) (lf 1044942878508122180) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306077753) (lf 945863679390810168) (lf 66528306077753) (lf 66528306077753)) (lf 1080971123422527516))) (node (node (node (lf 13624270987) (lf 131954482479200) (lf 13624270987) (lf 13624270987)) (node (lf 3288719377) (lf 9298239977124063477814) (lf 3288719377) (lf 3288719377)) (node (lf 1827023) (lf 13153894448) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 46731190542357) (lf 1080943082923098128) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 13288333382) (lf 103916399648939) (lf 103916399648939)) (node (lf 132506789404841) (lf 16376365172) (lf 132506789404841) (lf 132506789404841)) (lf 3457353)) (node (node (lf 121508719763613) (lf 7822176177757792567324) (lf 121508719763613) (lf 121508719763613)) (node (lf 57729259987013) (lf 13959421988) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577896691) (lf 882808885621522468) (lf 16577896691) (lf 16577896691)) (lf 3506559)) (node (node (lf 127005338443943) (lf 1134999473396187176) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832804051) (lf 120960373481554) (lf 14832804051) (lf 14832804051)) (node (lf 8389615675) (lf 936859786321412164) (lf 8389615675) (lf 8389615675)) (lf 1080971124227833896)))) (node (node (node (node (lf 1106053) (lf 107214598111286) (lf 1106053) (lf 1106053)) (node (lf 57728186064937) (lf 819750794525327406) (lf 57728186064937) (lf 57728186064937)) (node (lf 12618104422856248573974) (lf 127552744914956) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139105067245789) (lf 120960373620818) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3154255887) (lf 6862891436130552741904) (lf 3154255887) (lf 3154255887)) (node (lf 16443220147) (lf 136347495694408) (lf 16443220147) (lf 16443220147)) (node (lf 1925315) (lf 14093533240) (lf 1925315) (lf 1925315)) (lf 3490077)) (node (node (lf 14429642887) (lf 927833887449874456) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021021) (lf 765688908842614796) (lf 139100906021021) (lf 139100906021021)) (node (lf 1126030764498567338) (lf 114358604988428) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3318163)) (node (node (lf 1564833) (lf 837755299040804892) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 127556167467056) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 936856485773213734) (lf 16712114419) (lf 16712114419)) (lf 107212852920344))) (node (node (node (lf 2483134469) (lf 107214866743354) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 927837187193028654) (lf 15772115115) (lf 15772115115)) (node (lf 12765696389844702937114) (lf 9932996628) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2105595)) (node (node (lf 1225005488064806924) (lf 6715398548333900709904) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11437512781245968695318) (lf 1080983764853325914) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 15638241477) (lf 13960249412) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 14698127515) (lf 1080963973643681816) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 120955675074572) (lf 581699) (lf 581699)) (node (lf 16040911055) (lf 81367081975828) (lf 16040911055) (lf 16040911055)) (lf 3375473)) (node (node (lf 2214797329) (lf 6715398561528040243240) (lf 2214797329) (lf 2214797329)) (node (lf 14027440272) (lf 882810542942093372) (lf 14027440272) (lf 14027440272)) (node (lf 7986798647) (lf 111057922768944) (lf 7986798647) (lf 7986798647)) (lf 138551552344088))) (node (node (node (lf 11208417415) (lf 1080977173353726030) (lf 11208417415) (lf 11208417415)) (node (lf 11142049619144025096206) (lf 100062001168438) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 138553297944788) (lf 11140464678) (lf 138553297944788) (lf 138553297944788)) (lf 8658067553)) (node (node (lf 10403094675) (lf 837748701971038224) (lf 10403094675) (lf 10403094675)) (node (lf 3825541145) (lf 12819185706) (lf 3825541145) (lf 3825541145)) (node (lf 16577781927) (lf 134153975529546) (lf 16577781927) (lf 16577781927)) (lf 3408193)) (node (node (lf 10478020867438799912972) (lf 1117009263874179096) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1630279) (lf 120959098060820) (lf 1630279) (lf 1630279)) (node (lf 140753663541480) (lf 120956212051988) (lf 140753663541480) (lf 140753663541480)) (lf 3187075)) (node (node (lf 1315106069458231330) (lf 9297978760649094119464) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410819158163) (lf 945864786217418822) (lf 120410819158163) (lf 120410819158163)) (node (lf 13872528070710259417144) (lf 114362765885496) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 878297596123529256))) (node (node (node (lf 7453250302387237781643) (lf 1135039060579942512) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 1135009369000837178) (lf 7583703081) (lf 7583703081)) (node (lf 1585337444088922144) (lf 14093533232) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3457287)) (node (node (lf 117108525670547) (lf 9298239956233342550032) (lf 117108525670547) (lf 117108525670547)) (node (lf 138001260109995) (lf 14094426194) (lf 138001260109995) (lf 138001260109995)) (node (lf 136904835899561) (lf 8559955859918876213260) (lf 136904835899561) (lf 136904835899561)) (lf 3440975)) (node (node (lf 6936696433977169445004) (lf 9297915703657241051164) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7181393995) (lf 12818677796) (lf 7181393995) (lf 7181393995)) (node (lf 16577880275) (lf 114362363183140) (lf 16577880275) (lf 16577880275)) (lf 734172510832263184)) (node (node (lf 127005875364007) (lf 954855486422417448) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785989) (lf 1098993770618060882) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599003) (lf 1098992671441977412) (lf 16980599003) (lf 16980599003)) (lf 1135014319756378152)))) (node (node (node (node (lf 1138823) (lf 981891933365026870) (lf 1138823) (lf 1138823)) (node (lf 15570641062) (lf 9297978763947629002798) (lf 15570641062) (lf 15570641062)) (node (lf 16577650887) (lf 93468420816916) (lf 16577650887) (lf 16577650887)) (node (lf 139104664395965) (lf 1099005867192123496) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 9731956875) (lf 9150287701274697891856) (lf 9731956875) (lf 9731956875)) (node (lf 16376103090) (lf 1135043453861691464) (lf 16376103090) (lf 16376103090)) (node (lf 1876069) (lf 16375513144) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 1261025489527685140) (lf 1116985074618007576) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1564859) (lf 76972189745164) (lf 1564859) (lf 1564859)) (node (lf 13429788193594314408036) (lf 990899679556829196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473761)) (node (node (lf 1564827) (lf 1080949679992668188) (lf 1564827) (lf 1564827)) (node (lf 114912858300559) (lf 891817741525762098) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582645) (lf 114361155076144) (lf 16980582645) (lf 16980582645)) (lf 107214597963800))) (node (node (node (lf 10000375941) (lf 1135009371618508858) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 9298113871936450363438) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138003542139035) (lf 393252) (lf 138003542139035) (lf 138003542139035)) (lf 2105535)) (node (node (lf 114908697059469) (lf 7895990169053459496976) (lf 114908697059469) (lf 114908697059469)) (node (lf 135801968320663) (lf 9298276037806919712880) (lf 135801968320663) (lf 135801968320663)) (node (lf 7449944167) (lf 134153572876356) (lf 7449944167) (lf 7449944167)) (lf 3162419)) (node (node (lf 14698111115) (lf 954865381221548056) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 105013292859412) (lf 1630403) (lf 1630403)) (node (lf 1974385) (lf 882786895388868628) (lf 1974385) (lf 1974385)) (lf 3506545)) (node (node (lf 6509830161) (lf 7895990182247599030312) (lf 6509830161) (lf 6509830161)) (node (lf 1728595) (lf 1098983325056270396) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 945870282903142450) (lf 16712130775) (lf 16712130775)) (lf 878297595318222876))) (node (node (node (lf 2885787659) (lf 117660831187030) (lf 2885787659) (lf 2885787659)) (node (lf 96218744414351) (lf 954863183003811894) (lf 96218744414351) (lf 96218744414351)) (node (lf 1135028616763703452) (lf 107763548586026) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1056889)) (node (node (lf 14161207443) (lf 79171280240656) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 11946156082) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 1704044) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 103914386186381) (lf 138546787385368) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 105013293449236) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 140753663492304) (lf 103358119936036) (lf 140753663492304) (lf 140753663492304)) (lf 3416479)) (node (node (lf 1368103) (lf 837761896110571560) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 114362766057546) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130793) (lf 13959528504) (lf 16712130793) (lf 16712130793)) (lf 878304193193394216))) (node (node (node (lf 1946263557) (lf 783705503086870544) (lf 1946263557) (lf 1946263557)) (node (lf 11289668611578869858322) (lf 9298113878533520130106) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942187) (lf 16375513136) (lf 942187) (lf 942187)) (lf 3490065)) (node (node (lf 14295474325) (lf 819740897712504856) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150619963546) (lf 1802335) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117020816129425576) (lf 909804095509135372) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195219)) (node (node (lf 8117414155484147122316) (lf 7822203199355556839452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 129206509461643) (lf 882810541734133802) (lf 129206509461643) (lf 129206509461643)) (node (lf 16309182643) (lf 107759387836452) (lf 16309182643) (lf 16309182643)) (lf 878301992559493136)) (node (node (lf 8486322021408760414342) (lf 963862685677174824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832804037) (lf 14967079020) (lf 14832804037) (lf 14832804037)) (node (lf 16846250203) (lf 120959433277508) (lf 16846250203) (lf 16846250203)) (lf 107214061240366)))) (node (node (node (node (lf 1204363) (lf 1080971125167358006) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 8855274920576303972398) (lf 1400875) (lf 1400875)) (node (lf 16711868629) (lf 103364025614356) (lf 16711868629) (lf 16711868629)) (lf 1139548161054572732)) (node (node (lf 11745222795) (lf 6862945479326081286160) (lf 11745222795) (lf 11745222795)) (node (lf 16376103060) (lf 8855401042256591503444) (lf 16376103060) (lf 16376103060)) (node (lf 7047258149) (lf 13960183868) (lf 7047258149) (lf 7047258149)) (lf 3227941)) (node (node (lf 1261038684137005076) (lf 954858784151683096) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3825606689) (lf 882782499154460684) (lf 3825606689) (lf 3825606689)) (node (lf 7449927727) (lf 945870280353005580) (lf 7449927727) (lf 7449927727)) (lf 3162467)) (node (node (lf 1564815) (lf 9150539909450900865052) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 1044940128856637490) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549845) (lf 7248216112) (lf 16980549845) (lf 16980549845)) (lf 116553870237720))) (node (node (node (lf 1105927) (lf 13087014984) (lf 1105927) (lf 1105927)) (node (lf 1392780) (lf 1135002771931267118) (lf 1392780) (lf 1392780)) (node (lf 8191345281055680184474) (lf 13288128548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023663)) (node (node (lf 114359947894926) (lf 9297942718657935556624) (lf 114359947894926) (lf 114359947894926)) (node (lf 1107989974220062870) (lf 12819005460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6912794663) (lf 14765572166) (lf 6912794663) (lf 6912794663)) (lf 3424567)) (node (node (lf 15944730714125) (lf 1135009369000722456) (lf 15944730714125) (lf 15944730714125)) (node (lf 5704851525) (lf 105013293023252) (lf 5704851525) (lf 5704851525)) (node (lf 62129722695729) (lf 990899680093700116) (lf 62129722695729) (lf 62129722695729)) (lf 3309941)) (node (node (lf 303139) (lf 9297942731852075089960) (lf 303139) (lf 303139)) (node (lf 102157552558725185994768402) (lf 945863680263340100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 120958896013368) (lf 16577781975) (lf 16577781975)) (lf 107212853280796))) (node (node (node (lf 10403029131) (lf 119859854442586) (lf 10403029131) (lf 10403029131)) (node (lf 1071961176664260750) (lf 1080963973644025910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 127554758180906) (lf 778327) (lf 778327)) (lf 17249050873)) (node (node (lf 7748434236364146507923) (lf 927820694518611984) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584825526706189451290) (lf 13154902084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 108807751488355205487820840) (lf 14093746258) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342661)) (node (node (lf 103914654638229) (lf 6420223628153316507676) (lf 103914654638229) (lf 103914654638229)) (node (lf 1035945575865442498) (lf 12818251812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7986896979) (lf 107756703383588) (lf 7986896979) (lf 7986896979)) (lf 3359103)) (node (node (lf 88859811084653856798556166) (lf 954855485617012776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734814781461) (lf 115462680338514) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018089) (lf 134155183489080) (lf 17249018089) (lf 17249018089)) (lf 981891932425502760))) (node (node (node (lf 10537246859) (lf 927820693310210064) (lf 10537246859) (lf 10537246859)) (node (lf 12282388627) (lf 1135009369001033786) (lf 12282388627) (lf 12282388627)) (node (lf 1990885) (lf 13960101938) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 1677910035) (lf 85768349646872) (lf 1677910035) (lf 1677910035)) (node (lf 8389107771) (lf 884831) (lf 8389107771) (lf 8389107771)) (node (lf 7315742795) (lf 76969572433932) (lf 7315742795) (lf 7315742795)) (lf 3342675)) (node (node (lf 270351) (lf 9297942725255005323292) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 120959098241066) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528306159701) (lf 111057922768932) (lf 66528306159701) (lf 66528306159701)) (lf 963877532305375248)) (node (node (lf 31338833174565) (lf 9150566937645734903848) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295802005) (lf 9395535884) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 1044956073117417542) (lf 2072701) (lf 2072701)) (lf 981891932828155950))))) (node (node (node (node (node (lf 155655) (lf 1135002774548742190) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 9298239969427482083368) (lf 31339370061861) (lf 31339370061861)) (node (lf 9003002017000365523092) (lf 13959790604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14020102025499227619388) (lf 990907380299087946) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1171471) (lf 6198808649475800924176) (lf 1171471) (lf 1171471)) (node (lf 133602945163411) (lf 116554675683400) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892547) (lf 13288128568) (lf 1892547) (lf 1892547)) (lf 3375389)) (node (node (lf 12282159251) (lf 819747494782369816) (lf 12282159251) (lf 12282159251)) (node (lf 16980091067) (lf 666609717040283660) (lf 16980091067) (lf 16980091067)) (node (lf 16846250187) (lf 801717703244398604) (lf 16846250187) (lf 16846250187)) (lf 3391835)) (node (node (lf 1319067) (lf 9150404801462079504412) (lf 1319067) (lf 1319067)) (node (lf 7315431437) (lf 107764957872176) (lf 7315431437) (lf 7315431437)) (node (lf 13724918087124272316500) (lf 134148204101668) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 1116999919636250640))) (node (node (node (lf 7158066364012550996100) (lf 963877535123947578) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1080959575597318190) (lf 11745452171) (lf 11745452171)) (node (lf 2031828) (lf 115458653700116) (lf 2031828) (lf 2031828)) (lf 1007727)) (node (node (lf 1187857) (lf 8855193839290336739344) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9150666041026793046100) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 134153036005436) (lf 7852564517) (lf 7852564517)) (lf 3211559)) (node (node (lf 10537361555) (lf 100060390408216) (lf 10537361555) (lf 10537361555)) (node (lf 1441222253261226016) (lf 945860934504169484) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 16175194287) (lf 945832894810177548) (lf 16175194287) (lf 16175194287)) (lf 3211625)) (node (node (lf 2214830097) (lf 9150666010240467468316) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 127556167467064) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 107759387836464) (lf 8121147447) (lf 8121147447)) (lf 131952334995480))) (node (node (node (lf 9666409167489918418951) (lf 963883583041880142) (lf 9666409167489918418951) (lf 9666409167489918418951)) (node (lf 26941189349391) (lf 837769592691966006) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733455517) (lf 15570108452) (lf 121510733455517) (lf 121510733455517)) (lf 2105473)) (node (node (lf 5570256915) (lf 9150404794865009737744) (lf 5570256915) (lf 5570256915)) (node (lf 31339772715033) (lf 1826852) (lf 31339772715033) (lf 31339772715033)) (node (lf 16040911047) (lf 14765604938) (lf 16040911047) (lf 16040911047)) (lf 3522875)) (node (node (lf 10478020867438799962132) (lf 113256140750872) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 125357547602052) (lf 114359142178836) (lf 125357547602052) (lf 125357547602052)) (node (lf 13577380161132188991536) (lf 1044949472692207636) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3449251)) (node (node (lf 1400995) (lf 819747497601056808) (lf 1400995) (lf 1400995)) (node (lf 133605092925651) (lf 107764958199876) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710259515496) (lf 120959432949816) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 1116999920441557020))) (node (node (node (lf 11476885643) (lf 136352529055840) (lf 11476885643) (lf 11476885643)) (node (lf 7583703087) (lf 9298276005921082507318) (lf 7583703087) (lf 7583703087)) (node (lf 193522637217886) (lf 13288128560) (lf 193522637217886) (lf 193522637217886)) (lf 3219847)) (node (node (lf 10182981044251920580612) (lf 1116971880478933008) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 13557555274) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904835915945) (lf 15570141288) (lf 136904835915945) (lf 136904835915945)) (lf 3162443)) (node (node (lf 121506572181645) (lf 756690505747988508) (lf 121506572181645) (lf 121506572181645)) (node (lf 180326886875206) (lf 115461539381284) (lf 180326886875206) (lf 180326886875206)) (node (lf 16846332147) (lf 891816085010481188) (lf 16846332147) (lf 16846332147)) (lf 3539327)) (node (node (lf 100616656707719) (lf 927833888658145320) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295916741) (lf 120960372695122) (lf 14295916741) (lf 14295916741)) (node (lf 8255135803) (lf 990902981849858116) (lf 8255135803) (lf 8255135803)) (lf 1116985077504344104)))) (node (node (node (node (lf 1138821) (lf 927848737836482614) (lf 1138821) (lf 1138821)) (node (lf 10920940896786848227366) (lf 7822239238048180518958) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14430134471) (lf 9396125708) (lf 14430134471) (lf 14430134471)) (node (lf 139105067049149) (lf 14765654124) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5301739535) (lf 702640711539064848) (lf 5301739535) (lf 5301739535)) (node (lf 16443138197) (lf 138546787385416) (lf 16443138197) (lf 16443138197)) (node (lf 1990851) (lf 1802296) (lf 1990851) (lf 1990851)) (lf 3522845)) (node (node (lf 14429905047) (lf 954855485616750616) (lf 14429905047) (lf 14429905047)) (node (lf 1548445) (lf 860285394758287372) (lf 1548445) (lf 1548445)) (node (lf 7584194667) (lf 120955674755084) (lf 7584194667) (lf 7584194667)) (lf 3375457)) (node (node (lf 1826977) (lf 8855274910680699322396) (lf 1826977) (lf 1826977)) (node (lf 12322920488879339913230) (lf 134153237332016) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 936859784308146214) (lf 16980549875) (lf 16980549875)) (lf 92369915805720))) (node (node (node (lf 2483200005) (lf 1080966176089964602) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 954858784957300782) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439179) (lf 134150351650836) (lf 121510733439179) (lf 121510733439179)) (lf 2105591)) (node (node (lf 10035244966473436872716) (lf 6862972500923845558288) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 11437512781245968597014) (lf 1117024657037197408) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16443547845) (lf 115461874925636) (lf 16443547845) (lf 16443547845)) (lf 3326251)) (node (node (lf 12550627475) (lf 1116992771199516696) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 105012756578316) (lf 614467) (lf 614467)) (node (lf 16040911023) (lf 882786895388770324) (lf 16040911023) (lf 16040911023)) (lf 3408241)) (node (node (lf 270361) (lf 6862972514117985091624) (lf 270361) (lf 270361)) (node (lf 131955422773392) (lf 882808887433527356) (lf 131955422773392) (lf 131955422773392)) (node (lf 7986667575) (lf 14764834864) (lf 7986667575) (lf 7986667575)) (lf 756694358065217564))) (node (node (node (lf 13355901063) (lf 1117005970372755534) (lf 13355901063) (lf 13355901063)) (node (lf 11142328842871013457934) (lf 1080963973643829302) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 121510666338460) (lf 11140530214) (lf 121510666338460) (lf 121510666338460)) (lf 1056893)) (node (node (lf 12013707411) (lf 8855274904083629555728) (lf 12013707411) (lf 12013707411)) (node (lf 8120639529) (lf 1564720) (lf 8120639529) (lf 8120639529)) (node (lf 15503777959) (lf 14094565458) (lf 15503777959) (lf 15503777959)) (lf 3440961)) (node (node (lf 86322065875085) (lf 1135023662652096536) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 120956211945492) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507124957392) (lf 1044916484659019796) (lf 132507124957392) (lf 132507124957392)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 837761894499958824) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8929206034056162730178) (lf 108864469827654) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13872528070710125199416) (lf 120959835652152) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 819747502097350696))) (node (node (node (lf 1155085) (lf 1135043458626453624) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 954865382027067450) (lf 7583703057) (lf 7583703057)) (node (lf 843877) (lf 1802288) (lf 843877) (lf 843877)) (lf 3293453)) (node (node (lf 14295408787) (lf 9298275985030361579536) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 14093639762) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136905372803241) (lf 76969572335628) (lf 136905372803241) (lf 136905372803241)) (lf 3457359)) (node (node (lf 8117288054694580748428) (lf 6715398554930970476572) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6107521035) (lf 105014769352746) (lf 6107521035) (lf 6107521035)) (node (lf 16577880243) (lf 945863679390810148) (lf 16577880243) (lf 16577880243)) (lf 878294295977984016)) (node (node (lf 6715398561535624495238) (lf 8855392010868080934952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134705007206611) (lf 127558114336872) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980598971) (lf 8560235113882099269700) (lf 16980598971) (lf 16980598971)) (lf 878301994572759086)))) (node (node (node (node (lf 1204359) (lf 100066497658934) (lf 1204359) (lf 1204359)) (node (lf 15570641062) (lf 837765193034842158) (lf 15570641062) (lf 15570641062)) (node (lf 14430036119) (lf 9932505108) (lf 14430036119) (lf 14430036119)) (node (lf 1153060609606975708) (lf 1099005860212736104) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731956871) (lf 9297861653864642740240) (lf 9731956871) (lf 9731956871)) (node (lf 134153036513428) (lf 8855392031758801862734) (lf 134153036513428) (lf 134153036513428)) (node (lf 7315726437) (lf 107764756545596) (lf 7315726437) (lf 7315726437)) (lf 3522847)) (node (node (lf 10330428900450345598996) (lf 1134999473395925016) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564855) (lf 860290892316508172) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 936859782563315724) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 1826971) (lf 1134992876326420508) (lf 1826971) (lf 1826971)) (node (lf 131405666967751) (lf 114361155444786) (lf 131405666967751) (lf 131405666967751)) (node (lf 16712114405) (lf 107756703383600) (lf 16712114405) (lf 16712114405)) (lf 107214866432024))) (node (node (node (lf 13221601413) (lf 113262784528456) (lf 13221601413) (lf 13221601413)) (node (lf 12684976269) (lf 8855401021365870575662) (lf 12684976269) (lf 12684976269)) (node (lf 138003407855819) (lf 458788) (lf 138003407855819) (lf 138003407855819)) (lf 2056439)) (node (node (lf 114909770817677) (lf 783705506442493968) (lf 114909770817677) (lf 114909770817677)) (node (lf 855784546461073558) (lf 105012756471820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7986815079) (lf 111063962566726) (lf 7986815079) (lf 7986815079)) (lf 3195187)) (node (node (lf 14698373275) (lf 102261024309272) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 860280997248581652) (lf 1663171) (lf 1663171)) (node (lf 62129856946281) (lf 990889784488902676) (lf 62129856946281) (lf 62129856946281)) (lf 3539313)) (node (node (lf 794657) (lf 783718700582027304) (lf 794657) (lf 794657)) (node (lf 50033618231379) (lf 909834883244310596) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 882808885621522488) (lf 16712130743) (lf 16712130743)) (lf 878301993364799516))) (node (node (node (lf 5033271307) (lf 1080981571400237142) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971431) (lf 8855392018564662329398) (lf 131403384971431) (lf 131403384971431)) (node (lf 138553297895580) (lf 108863060230186) (lf 138553297895580) (lf 138553297895580)) (lf 8657969249)) (node (node (lf 12013756563) (lf 1080943082922901520) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 1564728) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 16376266868) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 121506572230797) (lf 1117024657037197336) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 81371108990996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990771) (lf 107756703318052) (lf 1990771) (lf 1990771)) (lf 3441021)) (node (node (lf 56628003266567) (lf 8855274917277769089064) (lf 56628003266567) (lf 56628003266567)) (node (lf 8929206034056095482002) (lf 945866985240674378) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 120960372588600) (lf 141303956283625) (lf 141303956283625)) (lf 107213658587176))) (node (node (node (lf 9887580933094851559428) (lf 819734300642705424) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11289920813158002606098) (lf 981886979791339578) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 106994141370981130044981282) (lf 11945836594) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 14295408773) (lf 837755296490422296) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 15570821224) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465768) (lf 114358604824588) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3227987)) (node (node (lf 8117414157133615890572) (lf 783712103512260636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1053962173398212802) (lf 882798991828877354) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224480056519836713138) (lf 1098986069003108388) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 837759150552727568)) (node (node (lf 8486322024707295297670) (lf 8855401018067335692328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482325) (lf 134155184103540) (lf 16443482325) (lf 16443482325)) (node (lf 16846250171) (lf 1044942872938086468) (lf 16846250171) (lf 16846250171)) (lf 927848737299611694)))) (node (node (node (node (lf 1335435) (lf 1116999922186387510) (lf 1335435) (lf 1335435)) (node (lf 32438747488267) (lf 9150422825756193669166) (lf 32438747488267) (lf 32438747488267)) (node (lf 1753300) (lf 107762072190996) (lf 1753300) (lf 1753300)) (lf 1153060609204125884)) (node (node (lf 13892706443) (lf 756683907067609104) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 981901273442500692) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 115461338054716) (lf 7852630117) (lf 7852630117)) (lf 3260709)) (node (node (lf 1269787) (lf 95663954444312) (lf 1269787) (lf 1269787)) (node (lf 8657510449) (lf 891817738975625228) (lf 8657510449) (lf 8657510449)) (node (lf 7449731119) (lf 120960238845964) (lf 7449731119) (lf 7449731119)) (lf 3195235)) (node (node (lf 1826959) (lf 9298113862040845713436) (lf 1826959) (lf 1826959)) (node (lf 8781650092566125297862) (lf 105015306715186) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298276040563618513108) (lf 120958896013360) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 117658683621400))) (node (node (node (lf 4764852231) (lf 131948912115747) (lf 4764852231) (lf 4764852231)) (node (lf 12617859212) (lf 9150666020136072118318) (lf 12617859212) (lf 12617859212)) (node (lf 9224371956933029675162) (lf 13556596772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615)) (node (node (lf 114359947894924) (lf 6863008529720864587792) (lf 114359947894924) (lf 114359947894924)) (node (lf 9076653868811560468630) (lf 9932890132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040927463) (lf 13288439878) (lf 16040927463) (lf 16040927463)) (lf 3522871)) (node (node (lf 18143888187405) (lf 6443040792) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926681115941660810297348) (lf 860290892853379092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13577380161132323242088) (lf 8560172037099036901396) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3342709)) (node (node (lf 319523) (lf 6863008542915004121128) (lf 319523) (lf 319523)) (node (lf 102158438002440724053245970) (lf 120959433957444) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 103361341259832) (lf 16577781943) (lf 16577781943)) (lf 963877533110681628))) (node (node (node (lf 11476770955) (lf 1080983770423492698) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664227982) (lf 1116992771199860790) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 11409391658) (lf 778319) (lf 778319)) (lf 17249050865)) (node (node (lf 1220629) (lf 9150512881256066826256) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281258) (lf 13154115652) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 108807456308923179341512744) (lf 134154512400466) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162439)) (node (node (lf 121506840682645) (lf 6715371533333206204444) (lf 121506840682645) (lf 121506840682645)) (node (lf 963883583311200390) (lf 107764957872164) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8255332435) (lf 111055640920100) (lf 8255332435) (lf 8255332435)) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 92365419773992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158293) (lf 14765654111) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284712) (lf 990899682778054716) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 92369916264488))) (node (node (node (lf 9731940485) (lf 79171279847440) (lf 9731940485) (lf 9731940485)) (node (lf 16308953267) (lf 9150666026733141884986) (lf 16308953267) (lf 16308953267)) (node (lf 1876163) (lf 115460666966066) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 3691192343) (lf 1080949679992307736) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 16376127604) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 882782497342357516) (lf 7315742763) (lf 7315742763)) (lf 3424597)) (node (node (lf 221207) (lf 7600878299267658596380) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 1044940128319766570) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867109) (lf 13959528484) (lf 68727597867109) (lf 68727597867109)) (lf 89619862126608)) (node (node (lf 57727112241189) (lf 1080956277062631464) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443416725) (lf 9395699724) (lf 16443416725) (lf 16443416725)) (node (lf 68727732019261) (lf 945870284513755210) (lf 68727732019261) (lf 68727732019261)) (lf 95668451147822))))) (node (node (node (node (node (lf 155659) (lf 1135014320159031342) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 9298275998224501112872) (lf 57727649128485) (lf 57727649128485)) (node (lf 1761367) (lf 115458116829196) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227553852) (lf 945866979670638666) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1140973579) (lf 6420169578360718196752) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 119853210615880) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892515) (lf 13556596792) (lf 1892515) (lf 1892515)) (lf 3391773)) (node (node (lf 14429642899) (lf 837761893560287256) (lf 14429642899) (lf 14429642899)) (node (lf 12685107357) (lf 76972189581324) (lf 12685107357) (lf 12685107357)) (node (lf 16846250155) (lf 882782497342423052) (lf 16846250155) (lf 16846250155)) (lf 3490139)) (node (node (lf 1319063) (lf 837755297430192156) (lf 1319063) (lf 1319063)) (node (lf 182526178574404) (lf 115461539381296) (lf 182526178574404) (lf 182526178574404)) (node (lf 13724936101522781798484) (lf 114360349753382) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1134996725959720976))) (node (node (node (lf 1089541) (lf 981891933633462330) (lf 1089541) (lf 1089541)) (node (lf 15772016811) (lf 1116988373153153070) (lf 15772016811) (lf 15772016811)) (node (lf 1794139) (lf 14765162516) (lf 1794139) (lf 1794139)) (lf 974959)) (node (node (lf 26939175854093) (lf 9150341744470226436112) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424633258023) (lf 9298239993616737894484) (lf 65424633258023) (lf 65424633258023)) (node (lf 6778560549) (lf 108864805060676) (lf 6778560549) (lf 6778560549)) (lf 3424553)) (node (node (lf 10537361547) (lf 954863182198259736) (lf 10537361547) (lf 10537361547)) (node (lf 1597507) (lf 945832893937762316) (lf 1597507) (lf 1597507)) (node (lf 16040943823) (lf 1044956069225103372) (lf 16040943823) (lf 16040943823)) (lf 3244397)) (node (node (lf 270365) (lf 9298239962830412316700) (lf 270365) (lf 270365)) (node (lf 132505178595473) (lf 12818677816) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986896951) (lf 1098986069003108400) (lf 7986896951) (lf 7986896951)) (lf 131954482479128))) (node (node (node (lf 11208351879) (lf 113260637192270) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 8855274924974350483510) (lf 26941189316623) (lf 26941189316623)) (node (lf 139103053766813) (lf 884772) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577)) (node (node (lf 5570453523) (lf 9297978747454954586128) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 12819152934) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040911015) (lf 127556905664586) (lf 16040911015) (lf 16040911015)) (lf 3350935)) (node (node (lf 10478020867438799962124) (lf 116554675683352) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1026937276495052932) (lf 945860935041040404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192074449) (lf 990907376675209236) (lf 132507192074449) (lf 132507192074449)) (lf 3506553)) (node (node (lf 1466531) (lf 8855256902879259574312) (lf 1466531) (lf 1466531)) (node (lf 118211795902611) (lf 107759388057668) (lf 118211795902611) (lf 118211795902611)) (node (lf 13872528070710259515448) (lf 107759387836472) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 1134996726765027356))) (node (node (node (lf 13624369291) (lf 138551552344160) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688721) (lf 102261024423994) (lf 62125695688721) (lf 62125695688721)) (node (lf 1585337444088922144) (lf 13556596784) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3285391)) (node (node (lf 10182981046450943836164) (lf 1134986279256850448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 138001394393259) (lf 13556768842) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803301) (lf 134155988795496) (lf 136905372803301) (lf 136905372803301)) (lf 3391821)) (node (node (lf 121508719730837) (lf 8855193845887406506012) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663051) (lf 14764728356) (lf 1663051) (lf 1663051)) (node (lf 16443662547) (lf 120958896013348) (lf 16443662547) (lf 16443662547)) (lf 107214597963811)) (node (node (lf 127005875314855) (lf 8855364989270316662824) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443416787) (lf 115461539594322) (lf 16443416787) (lf 16443416787)) (node (lf 16980599027) (lf 120960239304772) (lf 16980599027) (lf 16980599027)) (lf 1116999921246863400)))) (node (node (node (node (lf 1204357) (lf 954870335600754742) (lf 1204357) (lf 1204357)) (node (lf 1384614) (lf 819750796135940142) (lf 1384614) (lf 1384614)) (node (lf 16577650899) (lf 134149814779916) (lf 16577650899) (lf 16577650899)) (node (lf 141304224719069) (lf 134154378182764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3154239495) (lf 702640713149677584) (lf 3154239495) (lf 3154239495)) (node (lf 16443220117) (lf 1117024657037197384) (lf 16443220117) (lf 16443220117)) (node (lf 1990819) (lf 15570108472) (lf 1990819) (lf 1990819)) (lf 3359007)) (node (node (lf 963870385950048390) (lf 92365419511832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2072765) (lf 801717705861644300) (lf 2072765) (lf 2072765)) (node (lf 8389501035) (lf 76973062160396) (lf 8389501035) (lf 8389501035)) (lf 3408225)) (node (node (lf 1269911) (lf 9150422815860589019164) (lf 1269911) (lf 1269911)) (node (lf 114912858300615) (lf 105015306289202) (lf 114912858300615) (lf 114912858300615)) (node (lf 16443662549) (lf 114360618188842) (lf 16443662549) (lf 16443662549)) (lf 107213658325016))) (node (node (node (lf 4630683653) (lf 1080971125435793466) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 8855392014166615818286) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139083) (lf 11140382756) (lf 138003542139083) (lf 138003542139083)) (lf 2105583)) (node (node (lf 1225005489071464462) (lf 783705504831881232) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 100617327796375) (lf 1135039055815114848) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155989721284) (lf 14765555780) (lf 134155989721284) (lf 134155989721284)) (lf 3359023)) (node (node (lf 14698111123) (lf 1135007169977434136) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 76973062479884) (lf 680003) (lf 680003)) (node (lf 16040714415) (lf 120956211462164) (lf 16040714415) (lf 16040714415)) (lf 3457393)) (node (node (lf 6509830169) (lf 783718698971414568) (lf 6509830169) (lf 6509830169)) (node (lf 131955422773392) (lf 114361826533436) (lf 131955422773392) (lf 131955422773392)) (node (lf 16712130803) (lf 134148204101680) (lf 16712130803) (lf 16712130803)) (lf 878294296783290396))) (node (node (node (lf 13356032135) (lf 1135020368882270286) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013425166) (lf 1116992771199664182) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1135028616763703452) (lf 13960003622) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658034801)) (node (node (lf 14161191059) (lf 9150422809263519252496) (lf 14161191059) (lf 14161191059)) (node (lf 8120639513) (lf 1826864) (lf 8120639513) (lf 8120639513)) (node (lf 9076870068535266164902) (lf 1802448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473729)) (node (node (lf 103914386186389) (lf 131948912312344) (lf 103914386186389) (lf 103914386186389)) (node (lf 47833655336967) (lf 1044940126843371540) (lf 47833655336967) (lf 47833655336967)) (node (lf 140753663541456) (lf 9003056024455457079316) (lf 140753663541456) (lf 140753663541456)) (lf 3375485)) (node (node (lf 10773348921001831055364) (lf 7822257249148155150376) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 108858899685446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905775554793) (lf 111057922768952) (lf 136905775554793) (lf 136905775554793)) (lf 878301994170105896))) (node (node (node (lf 1946263563) (lf 702640708586242064) (lf 1946263563) (lf 1946263563)) (node (lf 11216124826914795094032) (lf 8855392020763685584954) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 942181) (lf 15570108464) (lf 942181) (lf 942181)) (lf 3375377)) (node (node (lf 10537312389) (lf 756690501989793816) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 14966997074) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117024664621465828) (lf 882782497342259212) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3490127)) (node (node (lf 8117414157133615939732) (lf 6862972507520915324956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 860285396771553322) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846315731) (lf 120959432949796) (lf 16846315731) (lf 16846315731)) (lf 878297594512916496)) (node (node (lf 8486322024707362447522) (lf 9150539916047970631720) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510330785941) (lf 14765514860) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315739) (lf 945863681135755332) (lf 16846315739) (lf 16846315739)) (lf 837765199141748782)))) (node (node (node (node (lf 1335431) (lf 107214598307894) (lf 1335431) (lf 1335431)) (node (lf 15570641062) (lf 7822257252446690033710) (lf 15570641062) (lf 15570641062)) (node (lf 16577650839) (lf 97866467393556) (lf 16577650839) (lf 16577650839)) (lf 1153060609606975676)) (node (node (lf 11745239183) (lf 6420223621556246741008) (lf 11745239183) (lf 11745239183)) (node (lf 16376021140) (lf 1117005965339394126) (lf 16376021140) (lf 16376021140)) (node (lf 7852597349) (lf 108864268189756) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 1261038683667218452) (lf 837765192095219736) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564847) (lf 846753702135431180) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 7748542315054057996300) (lf 7584211023) (lf 7584211023)) (lf 3514795)) (node (node (lf 1237135) (lf 954848889352650780) (lf 1237135) (lf 1237135)) (node (lf 114912858267791) (lf 945860937054306354) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114389) (lf 111055640920112) (lf 16712114389) (lf 16712114389)) (lf 13086818328))) (node (node (node (lf 13221666949) (lf 117660831105096) (lf 13221666949) (lf 13221666949)) (node (lf 12617859212) (lf 1080959575597514798) (lf 12617859212) (lf 12617859212)) (node (lf 138003407790235) (lf 12616957988) (lf 138003407790235) (lf 138003407790235)) (lf 2056431)) (node (node (lf 87970662170764) (lf 8855220860888101011472) (lf 87970662170764) (lf 87970662170764)) (node (lf 1107989974220161190) (lf 12818939916) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047274567) (lf 13960265798) (lf 7047274567) (lf 7047274567)) (lf 3309875)) (node (node (lf 8043618171440365453450) (lf 1080966172666970136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 105013292957716) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 120956211626004) (lf 62129856946225) (lf 62129856946225)) (lf 3178869)) (node (node (lf 10805813393) (lf 8855220874082240544808) (lf 10805813393) (lf 10805813393)) (node (lf 63227757764691) (lf 114362363404356) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880279) (lf 909830483788398648) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948))) (node (node (node (lf 5033517067) (lf 1117010368419266646) (lf 5033517067) (lf 5033517067)) (node (lf 855780147877691534) (lf 9150539923744552026166) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 794719) (lf 13960036394) (lf 794719) (lf 794719)) (lf 1056881)) (node (node (lf 14161240211) (lf 1116971880478736400) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1826872) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129453998121) (lf 14765670482) (lf 62129453998121) (lf 62129453998121)) (lf 3195205)) (node (node (lf 121508719730843) (lf 1135039055815114776) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821735768159698950) (lf 1098983322371915796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852679251) (lf 134148203610148) (lf 7852679251) (lf 7852679251)) (lf 3506557)) (node (node (lf 88858040197222780681601030) (lf 9150422822457658785832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 122610312101962) (lf 1744981) (lf 1744981)) (node (lf 17249018101) (lf 1098993765584617528) (lf 17249018101) (lf 17249018101)) (lf 927848736896958504))) (node (node (node (lf 86321394720907) (lf 837748699420622864) (lf 86321394720907) (lf 86321394720907)) (node (lf 11289920815357025861650) (lf 1080966172667281466) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892581) (lf 107764085456946) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 954848892909928580) (lf 85766739034136) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 15570108511) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449384) (lf 1044912086343516172) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3277139)) (node (node (lf 270363) (lf 8855220867485170778140) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 891817740988891178) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007157) (lf 114362765885476) (lf 2007157) (lf 2007157)) (lf 107212047974416)) (node (node (lf 1384489) (lf 981877084186689576) (lf 1384489) (lf 1384489)) (node (lf 14832803989) (lf 127550597431391) (lf 14832803989) (lf 14832803989)) (node (lf 16846119099) (lf 9003056050843736145988) (lf 16846119099) (lf 16846119099)) (lf 954870335063883822)))) (node (node (node (node (lf 1597579) (lf 1135014320695902262) (lf 1597579) (lf 1597579)) (node (lf 10994736874783047434250) (lf 9297996778346138517550) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16644751572) (lf 108861583835156) (lf 16644751572) (lf 16644751572)) (lf 1056887)) (node (node (lf 11745222791) (lf 7822176171160722800656) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 8855419056655101018196) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 14765490236) (lf 7315693637) (lf 7315693637)) (lf 3309861)) (node (node (lf 3959660571) (lf 1080959575597105176) (lf 3959660571) (lf 3959660571)) (node (lf 1441222253529727024) (lf 909832137485139980) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 16175194347) (lf 114358605414412) (lf 16175194347) (lf 16175194347)) (lf 3260771)) (node (node (lf 8191210140627507527822) (lf 1080949679992864796) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8191291231262545068174) (lf 107764957872184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 103361341259824) (lf 2023543) (lf 2023543)) (lf 117660831105048))) (node (node (node (lf 2617434119) (lf 131952334995528) (lf 2617434119) (lf 2617434119)) (node (lf 1540236) (lf 9298239972726016966702) (lf 1540236) (lf 1540236)) (node (lf 9224371956933029609626) (lf 1703972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111)) (node (node (lf 1204243) (lf 819734301850910736) (lf 1204243) (lf 1204243)) (node (lf 3825655849) (lf 14966489108) (lf 3825655849) (lf 3825655849)) (node (lf 16577798375) (lf 134153707094086) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 33537050976269) (lf 131948912115736) (lf 33537050976269) (lf 33537050976269)) (node (lf 125908377182341) (lf 882810540257738772) (lf 125908377182341) (lf 125908377182341)) (node (lf 13577312605488510992432) (lf 990900779605344276) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3252619)) (node (node (lf 352291) (lf 819747495990444072) (lf 352291) (lf 352291)) (node (lf 102158438020455122562727954) (lf 120959433171012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 909834881834975288) (lf 16577650871) (lf 16577650871)) (lf 981891931620196380))) (node (node (node (lf 13624254603) (lf 1117012567442522202) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 1135007169977778230) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827035) (lf 458800) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 15944596496403) (lf 8855391997673941401616) (lf 15944596496403) (lf 15944596496403)) (node (lf 11585104750433446281242) (lf 14966882372) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 108807751456828358694338600) (lf 15571058792) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211591)) (node (node (lf 103914654638221) (lf 6862945485923151052828) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035941177349128326) (lf 107758515421220) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255332403) (lf 14764408868) (lf 8255332403) (lf 8255332403)) (lf 3408255)) (node (node (lf 100617059377319) (lf 1080956277062434856) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135043605) (lf 14967079120) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 936859785784541244) (lf 2056315) (lf 2056315)) (lf 107213658783784))) (node (node (node (lf 10537279629) (lf 1080943082922508304) (lf 10537279629) (lf 10537279629)) (node (lf 12550824083) (lf 9298239979323086733370) (lf 12550824083) (lf 12550824083)) (node (lf 1876131) (lf 14765408306) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 5838675991) (lf 1116978477548142616) (lf 5838675991) (lf 5838675991)) (node (lf 8389107741) (lf 16375513183) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 909804095509233676) (lf 7181262891) (lf 7181262891)) (lf 3359063)) (node (node (lf 221199) (lf 7822239228152575868956) (lf 221199) (lf 221199)) (node (lf 7315480645) (lf 105014769844266) (lf 7315480645) (lf 7315480645)) (node (lf 68727597867093) (lf 127558113624100) (lf 68727597867093) (lf 68727597867093)) (lf 107212048171024)) (node (node (lf 31339370061863) (lf 1116985074618466344) (lf 31339370061863) (lf 31339370061863)) (node (lf 134705007206597) (lf 107761535320076) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366077) (lf 120960239353930) (lf 68727329366077) (lf 68727329366077)) (lf 107214061436974))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878304194132918326) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 6863008546213539004462) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104422856248672278) (lf 14765096972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025498824900668) (lf 120959835930698) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 1140973575) (lf 6715317483540607893520) (lf 1140973575) (lf 1140973575)) (node (lf 12685041813) (lf 131948912312392) (lf 12685041813) (lf 12685041813)) (node (lf 1990891) (lf 1703992) (lf 1990891) (lf 1990891)) (lf 3440925)) (node (node (lf 12282159239) (lf 92363808899096) (lf 12282159239) (lf 12282159239)) (node (lf 16980091067) (lf 860280996711710732) (lf 16980091067) (lf 16980091067)) (node (lf 15772246187) (lf 909804095509299212) (lf 15772246187) (lf 15772246187)) (lf 3539291)) (node (node (lf 1319055) (lf 7822257242551085383708) (lf 1319055) (lf 1319055)) (node (lf 1695823) (lf 14765514800) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250566740) (lf 936852087726637094) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 1135014318145765392))) (node (node (node (lf 1409392645) (lf 102265520914490) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 1135002771931070510) (lf 12550758539) (lf 12550758539)) (node (lf 12765696389844703002650) (lf 127553281785876) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 14093889000144529899614)) (node (node (lf 1224996691971784716) (lf 9297915697060171284496) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11437233557518980268054) (lf 1080981565830070358) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 16443580645) (lf 111063828348996) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 12550643867) (lf 100062001020952) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 120959097995276) (lf 565315) (lf 565315)) (node (lf 16040943791) (lf 120955675181068) (lf 16040943791) (lf 16040943791)) (lf 3285391)) (node (node (lf 6509830173) (lf 9298275991627431346204) (lf 6509830173) (lf 6509830173)) (node (lf 16107839694) (lf 134153237332024) (lf 16107839694) (lf 16107839694)) (node (lf 7986798679) (lf 114362765885488) (lf 7986798679) (lf 7986798679)) (lf 136352529055768))) (node (node (node (lf 13355835527) (lf 113262784675918) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 9150422830154240180278) (lf 25841409253391) (lf 25841409253391)) (node (lf 139103053717661) (lf 16375513124) (lf 139103053717661) (lf 139103053717661)) (lf 8658067569)) (node (node (lf 10134659219) (lf 837748700360425488) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 11140849702) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577781959) (lf 13556875338) (lf 16577781959) (lf 16577781959)) (lf 3375425)) (node (node (lf 10478020865789331144716) (lf 1080980466318344216) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1026937276495052932) (lf 945837291984273428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 141303419314385) (lf 1044956069761974292) (lf 141303419314385) (lf 141303419314385)) (lf 3539321)) (node (node (lf 1315073083908046852) (lf 9150404808059149271080) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605361361107) (lf 1098986074036666436) (lf 133605361361107) (lf 133605361361107)) (node (lf 13872496543863466164280) (lf 1098986069003108408) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 783718705078321192))) (node (node (node (lf 13624500363) (lf 1117024662070427760) (lf 13624500363) (lf 13624500363)) (node (lf 3288670225) (lf 1080966172667084858) (lf 3288670225) (lf 3288670225)) (node (lf 1585337444088922144) (lf 1703984) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3293443)) (node (node (lf 10537312403) (lf 9150666003643397701648) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 1704031) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789388457) (lf 16375513196) (lf 132506789388457) (lf 132506789388457)) (lf 3359055)) (node (node (lf 121508719730829) (lf 9150341751067296202780) (lf 121508719730829) (lf 121508719730829)) (node (lf 6107553867) (lf 127556167467044) (lf 6107553867) (lf 6107553867)) (node (lf 16443662515) (lf 909834881834975268) (lf 16443662515) (lf 16443662515)) (lf 107212047581200)) (node (node (lf 100617059360903) (lf 8043735271623384268840) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295916693) (lf 115455969452114) (lf 14295916693) (lf 14295916693)) (node (lf 16980599019) (lf 114362363510852) (lf 16980599019) (lf 16980599019)) (lf 1134999476013858856)))) (node (node (node (node (lf 1335429) (lf 963877534855512118) (lf 1335429) (lf 1335429)) (node (lf 15570641062) (lf 8855256906177794457646) (lf 15570641062) (lf 15570641062)) (node (lf 14430134423) (lf 9932406804) (lf 14430134423) (lf 14430134423)) (node (lf 141304224522429) (lf 1044956073922723922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5301985295) (lf 8855139796094808195088) (lf 5301985295) (lf 5301985295)) (node (lf 12617924756) (lf 1135039055815114824) (lf 12617924756) (lf 12617924756)) (node (lf 8929278100447367282850) (lf 884792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 1080956277062172696) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091037) (lf 105012756152332) (lf 16980091037) (lf 16980091037)) (node (lf 8389533805) (lf 936856484028383244) (lf 8389533805) (lf 8389533805)) (lf 3440993)) (node (node (lf 1269903) (lf 85768350007324) (lf 1269903) (lf 1269903)) (node (lf 131405666967755) (lf 882810542271004722) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104933028053) (lf 936852087995072554) (lf 139104933028053) (lf 139104933028053)) (lf 107214061027352))) (node (node (node (lf 4630814725) (lf 1116999922454822970) (lf 4630814725) (lf 4630814725)) (node (lf 129204361715851) (lf 9150539919346505515054) (lf 129204361715851) (lf 129204361715851)) (node (lf 121510733373595) (lf 11408850980) (lf 121510733373595) (lf 121510733373595)) (lf 2105567)) (node (node (lf 1225005489071464460) (lf 7822203192758487072784) (lf 1225005489071464460) (lf 1225005489071464460)) (node (lf 135801968418983) (lf 1135043453861691488) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892455) (lf 13154222148) (lf 1892455) (lf 1892455)) (lf 3244337)) (node (node (lf 12550627467) (lf 102259413696536) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 1098983321835044876) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 1044916484390027284) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3482023)) (node (node (lf 270353) (lf 7822203205952626606120) (lf 270353) (lf 270353)) (node (lf 16107839632) (lf 120959098388540) (lf 16107839632) (lf 16107839632)) (node (lf 16712130791) (lf 936852088531943474) (lf 16712130791) (lf 16712130791)) (lf 783715955829489692))) (node (node (node (lf 891803995751956615) (lf 1080980469741125716) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 11142328842320922066958) (lf 927841585239539766) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 138553297944732) (lf 127554489745446) (lf 138553297944732) (lf 138553297944732)) (lf 8658034785)) (node (node (lf 12013723795) (lf 9297996761853464100880) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 12819251250) (lf 66524279021593) (lf 66524279021593)) (node (lf 1908841) (lf 15570960488) (lf 1908841) (lf 1908841)) (lf 3506497)) (node (node (lf 121506572230805) (lf 136347495694360) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687883271) (lf 1044957719029415956) (lf 56630687883271) (lf 56630687883271)) (node (lf 1153054011731804368) (lf 891806189405683748) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3391869)) (node (node (lf 1315106069256880132) (lf 8043618178033072422952) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929188018558074372242) (lf 1098987173548294214) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130805) (lf 14765654072) (lf 16712130805) (lf 16712130805)) (lf 837761900606865448))) (node (node (node (lf 1946296333) (lf 756683904919994384) (lf 1946296333) (lf 1946296333)) (node (lf 1466419) (lf 9150539925943575281722) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 884784) (lf 942183) (lf 942183)) (lf 3457297)) (node (node (lf 117108525670533) (lf 783712100156669976) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150620029082) (lf 1802431) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461608) (lf 891789696731217932) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3162451)) (node (node (lf 8117414157133615939724) (lf 783712101901647900) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129207314800843) (lf 105014769418282) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 1044942872669356068) (lf 16846315699) (lf 16846315699)) (lf 819744752043212816)) (node (node (lf 8486285992611741450374) (lf 9298113868637915480104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117112149942421) (lf 14764834911) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315707) (lf 1044956072983199812) (lf 16846315707) (lf 16846315707)) (lf 878304193596047406)))) (node (node (node (node (lf 1597575) (lf 1080963977066709046) (lf 1597575) (lf 1597575)) (node (lf 1900713) (lf 837765194645454894) (lf 1900713) (lf 1900713)) (node (lf 9076798001593970114710) (lf 9932570644) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153060609606779068)) (node (node (lf 13892722831) (lf 6715371526736136437776) (lf 13892722831) (lf 13892722831)) (node (lf 134153036513428) (lf 1135020364117311566) (lf 134153036513428) (lf 134153036513428)) (node (lf 7047258181) (lf 111063291478076) (lf 7047258181) (lf 7047258181)) (lf 3195173)) (node (node (lf 1261038684137005078) (lf 95662343831576) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4094107697) (lf 882810539720867852) (lf 4094107697) (lf 4094107697)) (node (lf 7584210991) (lf 990902978091761676) (lf 7584210991) (lf 7584210991)) (lf 3539297)) (node (node (lf 1564823) (lf 8855392004271011168284) (lf 1564823) (lf 1564823)) (node (lf 131405532717255) (lf 120959098306610) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 14764408880) (lf 16980549861) (lf 16980549861)) (lf 113262784528408))) (node (node (node (lf 107762072780933) (lf 119859854393416) (lf 107762072780933) (lf 107762072780933)) (node (lf 1540266) (lf 1116988373153349678) (lf 1540266) (lf 1540266)) (node (lf 9224371956933029675210) (lf 13153894436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056383)) (node (node (lf 114358941237388) (lf 9150368766067990708240) (lf 114358941237388) (lf 114358941237388)) (node (lf 1107989974220161174) (lf 9396019212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047274535) (lf 115462009143366) (lf 7047274535) (lf 7047274535)) (lf 3359031)) (node (node (lf 1286173) (lf 1116994970222805016) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 860285395295158292) (lf 1613893) (lf 1613893)) (node (lf 70926084186217) (lf 990895282047123476) (lf 70926084186217) (lf 70926084186217)) (lf 3277173)) (node (node (lf 10805805200) (lf 9150368779262130241576) (lf 10805805200) (lf 10805805200)) (node (lf 102158438020456222141603906) (lf 945863686705791044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 114361826246712) (lf 16577880247) (lf 16577880247)) (lf 878304192388087836))) (node (node (node (lf 9597722763) (lf 1135024766928781398) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664260774) (lf 9298113876334496874550) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 14765342762) (lf 778331) (lf 778331)) (lf 1056865)) (node (node (lf 14161436819) (lf 1134986279256653840) (lf 14161436819) (lf 14161436819)) (node (lf 67623924949035) (lf 12819333180) (lf 67623924949035) (lf 67623924949035)) (node (lf 66527500509225) (lf 127557442535506) (lf 66527500509225) (lf 66527500509225)) (lf 3293509)) (node (node (lf 88521223348365) (lf 1135043453861691416) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 12818186276) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679219) (lf 103358120001572) (lf 7852679219) (lf 7852679219)) (lf 3539325)) (node (node (lf 88859811120685952419553314) (lf 9297996775047603634216) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 64327135158341) (lf 111057922941002) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712114409) (lf 14764834872) (lf 16712114409) (lf 16712114409)) (lf 963877533915988008))) (node (node (node (lf 9731940491) (lf 79169669234704) (lf 9731940491) (lf 9731940491)) (node (lf 12550856883) (lf 1116994970223116346) (lf 12550856883) (lf 12550856883)) (node (lf 1925349) (lf 111062620389426) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 1237015) (lf 954848888546885656) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 1564780) (lf 4094124061) (lf 4094124061)) (node (lf 1925227) (lf 76973061996556) (lf 1925227) (lf 1925227)) (lf 3293523)) (node (node (lf 270359) (lf 9150368772665060474908) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 945860936517435434) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867123) (lf 120959835652132) (lf 68727597867123) (lf 68727597867123)) (lf 927848735286345744)) (node (node (lf 26940786663461) (lf 8855419032465845207080) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443416773) (lf 81373255860236) (lf 16443416773) (lf 16443416773)) (node (lf 9298289549712696230074) (lf 1098986069003436100) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 963877534318641198)))) (node (node (node (node (lf 1335443) (lf 107214866546746) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 954858784151896110) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16644751572) (lf 111060607123476) (lf 16644751572) (lf 16644751572)) (lf 1056879)) (node (node (lf 13892706439) (lf 7895963147455695224848) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 1080980466318442580) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315693605) (lf 127555966140476) (lf 7315693605) (lf 7315693605)) (lf 3326245)) (node (node (lf 6107144219) (lf 1135002771930857496) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253529727008) (lf 909804096918732812) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 16175194343) (lf 1098992667683880972) (lf 16175194343) (lf 16175194343)) (lf 3309923)) (node (node (lf 1318945) (lf 1116978477548699676) (lf 1318945) (lf 1318945)) (node (lf 8781650092566125297806) (lf 115461539381304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147495) (lf 909834881834975280) (lf 8121147495) (lf 8121147495)) (lf 119859854393368))) (node (node (node (lf 4764917767) (lf 131948912115779) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 9298276001523035996206) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 14093533220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 3422724115) (lf 819734303461523472) (lf 3422724115) (lf 3422724115)) (node (lf 3825655833) (lf 1564708) (lf 3825655833) (lf 3825655833)) (node (lf 15638257863) (lf 13960298570) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 85835946946058649289785356) (lf 136347495497752) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 125358554259650) (lf 882786897200971796) (lf 125358554259650) (lf 125358554259650)) (node (lf 13577380161132323242032) (lf 990902978628632596) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3375481)) (node (node (lf 417827) (lf 7600878305864728363048) (lf 417827) (lf 417827)) (node (lf 102158438020456222074355730) (lf 122610312052804) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2039929) (lf 114362363183160) (lf 2039929) (lf 2039929)) (lf 107212853477404))) (node (node (node (lf 11476787339) (lf 131952334995552) (lf 11476787339) (lf 11476787339)) (node (lf 3288719401) (lf 9150666024534118629430) (lf 3288719401) (lf 3288719401)) (node (lf 1827031) (lf 12616958000) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 15944596496389) (lf 8855401004873196158992) (lf 15944596496389) (lf 15944596496389)) (node (lf 11585104750433446215706) (lf 13289119814) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 136905372803303) (lf 1802348) (lf 136905372803303) (lf 136905372803303)) (lf 3260743)) (node (node (lf 121506840682637) (lf 756690504137375772) (lf 121506840682637) (lf 121506840682637)) (node (lf 1035945575395639430) (lf 108864469516324) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7718199347) (lf 7248216100) (lf 7718199347) (lf 7718199347)) (lf 3473791)) (node (node (lf 96218610196615) (lf 1116985074618269736) (lf 96218610196615) (lf 96218610196615)) (node (lf 1531270608053633044) (lf 13959528543) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8389615707) (lf 990902981312987196) (lf 8389615707) (lf 8389615707)) (lf 1080956280485314600))) (node (node (node (lf 10537246853) (lf 1116971880478343184) (lf 10537246853) (lf 10537246853)) (node (lf 16308986035) (lf 9298276008120105762874) (lf 16308986035) (lf 16308986035)) (node (lf 1925351) (lf 12616958008) (lf 1925351) (lf 1925351)) (lf 3490073)) (node (node (lf 5838659591) (lf 1134992876326060056) (lf 5838659591) (lf 5838659591)) (node (lf 1548475) (lf 16376389748) (lf 1548475) (lf 1548475)) (node (lf 16040943819) (lf 120955674689548) (lf 16040943819) (lf 16040943819)) (lf 3424599)) (node (node (lf 188431) (lf 819740900531290140) (lf 188431) (lf 188431)) (node (lf 5033730061) (lf 105015306240048) (lf 5033730061) (lf 5033730061)) (node (lf 13724936103172250681444) (lf 14764834852) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 1080953530431176720)) (node (node (lf 57727649128487) (lf 1134999473396383784) (lf 57727649128487) (lf 57727649128487)) (node (lf 121510330671253) (lf 108861046964236) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227619436) (lf 114362766164042) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1080971124630487086))))))
set_option maxRecDepth 524288 in
private def p24303 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c39b46af8e7a1aba349c7490d25197e3a4865e8ddf1d2437746278ebe189a390c7630c4d1c7e3ae86268e3b1d84313471b8eb2189a239c71d08e51c6638d84728d271c6423946918e4211ca347c71f08e5060634881808d1b1a4c0c046698d1e0602333c68d0301010e3348042800f199c003465f8cbe001a0e7c1b90936073a213c457084d101e22c840688131164204438b88b60e2a1dec32d0779118e22a84629d4306cc7594e8d86223a821a3c32f068d3a160e18e8c9cab0c4474244fd8cae395202ac4fd00a939ae1998e6a9cdb0ccc7364e5f8666397a722c49f1c8934761998d1c82e70cbc0b94e5d88ba3972716c3151c593b160198e269c5712a471546b3806a1aca12bc31504ad097618a825c874711841d1443788ba10da1a0c32f06810cfe197833e86f70ccc1bd437586660dd21cec46107390e6e230839a874311841d042b586260ad215cc31305710aee18982ba87970cd41e542f386220bca176c31105d90bae18882ea83e307040f841ed838207b20f9c1c103e50f4e19a83d2879b0cd41e641eb838207aa1afc33106bd105e22f841685670c4c15942b786260ada142c1c5050908c60e1823086bb0cc41ae435986620d621adc33106b50dde199837686f30ccc1bc43d1866a0f4221fc45d087d10ee22e843a8873117421c443d88ba10f26e2c3331b893a2e19a8e8a9c7b0c4c71e4ec3806610021a2c03506891a1622a84650e1a1d44342811d1c6e0514041806b01693b060898ebf8e1e19f63a1867c84b307ac0f884c504b11a963a186a48d731d0c35c4ebd8a46152275dc22105d53ae633b87388993132426085da9d6f027404c802286770c9c19d4eb58906005c0f74eb388aa195c2324eb18cae038474c8de71d553a0e74189071d5f0afc4de4e8385923a0a756c315012a38b2755c1a505ee3aa608e81429d4f3a64752c1a70e2e050c345c6d30d153a8e0d98e909d4317ac176446988aa11a274fc4c109e13a7628f851d091d3a6e38787418e861d0274cc455034e1192481c2cb059a0b044814e9785960b343c649c780fa05c2495c9c712553a3e74787c29d2b196c30a4e938fca0b243d34e9188aa195c2328e5706413a3e17b882e9d1b0ccc283848e85df0c4417746ab89f60144239821d0e421b1435549c785920afc4e3492b92560af44884e8b88ba117c1e54e89899213143204e8784420bb2139c1bf04e53a162f582ee879f0cd41e74e83857a248a740c7d505921e5a73fc331097e0d7273ec1c1098207b2178c31105e139ee18885eb05e1096e18a825a89bb125c26e4d2784ae345e2958527091d087e0de8051043d344668b8d1106fa349a73cca2504c223526f8c37f1be101560de8055043d1b5e38486d69cef030401583db1c7219d407146778e1219da33cc6c50cf139d666a83db19c1394623f84810bed0a4e17b81a502421c2c386875b0ea21af43428e51028609bc06d82929a27132c6894e7383620224337c7110e5e19bc056472b8c8e177c28786050a7e1d3c3a8872a9ce3192c18f446788aa194c233461b80fa01e430d8045004539be24f84fb037a0144722821d0d4e1a52358cdcd0cb2190205dc7490d6102de05d8187016d37de73784a3093e37da737cd71093635ca141c0231c420a0c15b4e6d80ba0dd2735c129024a0dd2356c75b0d5937fe22a84670282379e3868de18ea21a126e6c5e70bca123a0f7c1c103dd347602e83769a2707046e64d0f9a26379c6878de09a27344c1bf837d1a39344e6ff83831a250dce281837706e6006c2f6848e9cd332a4733ccd106fa32fa732c17d0155398e2f484450c2d398608f84289a1f0e041be8d0e9cbf01741bc4e5d8bda0f1c21d4e5b995233441c18c029a37346c70583831bc9396622a81b31caa119c72bc6cf0e271c543894e5583660c8a729c0310e46008a728c5e302420b72727c3110be61474320434388ba0c442fa864082e700d41a1417182e2060c0b94e4d87ba02fc07241cd89320732725c5230a9939260dc86950399391e23d847506b939160dc8029039d390e09b80e49c8306e40e747258e7a1c9271fc5fd0b0938f62de810b056d38ee1ed80c101c938e625181ce9c6f069c71ac18108ca1a343ad870a9c67039433ac69b0e4e19d22e6c5cd0ba61902718c0fd0b42045c2e487458cfe1c543a24e2f8a421532716c52304b5386607d85a30556172435b875b0e7d1d2e2e885d90c811546199874a8a97152c31685508e97141c03383768e470324063819c8deb0c5412c46e388c214b41d1461b8296055c03c819d018e1b8a30cc6190c52186a371c1c10102008c0a581571c310e7e230839e8db71d2437146618cc21b6a1a2c32f06891a9e3a486a68ccb199437a4353896a0d4a331c6630e451b7633186dc8d670cbc1fc83408d471a8c3a586b2868b12ac1a24401865e12a41a1434588020d1212ac31504a91aa6351874b0d5138ae1fc8e29865e0d1267acced095233d2350c7490d41389e19783429c4b1c44711c72f0cdd041608281090045388608381030045387e04482610159373602681f09b8b049409483789b7b37146e683831b7937161c0837f1b89072e0dc81ca9c3b18c4314812705dd1e0670e87ff04c21e02455c26304d622aa70ec26304d61db270dc0451c3301240ce4e1784c609ac45b434780660d1a70ac1b3063d) (q (ReplayFast.packedGroup 6 0x14427edc3a501713f5e2ab80bf1fae09cc35a80bb0cee1cd47ecc0e3059a160a7ebc2c1057e038c75c85829fab00ac0718675039513761b084b509b93f4e2058fd1897e0d7a7e7c55f018a0eea7e6ce411f97160c7e4c7270d353f1e2ab85829f8b1b4c7128fa69c6f0e9471b4fc38bc21c6a7e0c6b70d8d3efe0e181c104ad3ef632e84eb0a9115ae2b7856a9f7717843024fb9850203642b282949ed3008c75b8f689f6f00ac0e34fb580de068c0a241e18dea096c11281e1091d3cfe0478f3e88e719942394fb38c5618e42a44fb1826617d421d4e4d8c9239327a3c1ad1e8d3ebe048809300453b8677083229f5b04747d5c5e105b93ea632b8fa7836211a27d2c5ab02020aaa7d1c1a11de13e861378575052d3bc617d8ef09f3f3174646820518651aee0d686ba9f3b143c7cdc5e11cc11aee2348f930d761c5a7ccce21004609e415b4f9784fa0bba729c05b0386394a7cac1a7023e379a3a7c2c70e9d3e4e16380fb0b460aaa27ac11d05f6178427a4f9189a228127c3c10b082d381e2ef8e609bc706b408b4d118b4217123a7c0fb1f0d0356688874f1bc60e0c70340d181aa03440ce4f8f93a6280c79289649f1b0f042104f8b87460e9a7c4c0f102d13e1e3278f13835a3c4a7c2c127060205a278fc64b0bbe3c7a7c1c6290a993e0629680a107413c5e0808f169eff0b7c76ec6bf0d9139960d98edc89eb1af416f44f389e611d427a4671834619c43448e649efb01bc0d18e191c4a02aa73dc1271cf538d604e81e704b519a622a80fd1c69029608e81a31efa04fc052810f821e19a27bec687021f19f40874f6d8a5a3db27bdc255032a0aea7bcc1a71c313dde2ef86049eeb3dac0a146eb8dd61c42091c12301d205aa7b9c1ad1c9b11a472686029cc319247304f719d6e096a7b7c335066610e27b6c0a104b53c5e2d582a88dd33c5c3744f6b8d121b02778c11d0bc23bc40a24f6984461bd27b3c6bd0cce0b7407b826f056d3d960ee825704aa18e40ca82b89ec70884763c0a11d8d3d860e884cf04293cf61888f3c9ebf39342344f5d831e02e27adc67d0d960c8a7a2c1a701c23d1474c4f5981c205027abc7030e193d561908f53828a3d4634486ce8db31b6419d4f4f8cb6392a7a6c6351de939ee1108e7a9e97036c0894f23823a3c8a092c123024a008a791c2fb1e453d2607d81169e8f11a47a2cebf0231368e1bf8da29e8716d43204f4186ce3cfe28d83889e7b17bc177856b8ad61902125c51b04953cee33186969e53049c7944f398a0a08c279bc5f305e13cd634a8e409e67088477a818f1cf53cc608e82f702893cbe17e864b06413cb60d18e191dfb0bec77e4f2b9c461c447594e7381120984055426584ca39ca794c2211e4f3bd431a82f09e4b0474791c5e105bd3c863258f1f86423c763028f1b8e6e1b22370c6e10e213c660ee82b9032a38b278bc6ff0811150e041817d0a853c560d88f1388d23afc08b4f1180660d02787c1d104213c3608e8f0b828a37843868eb28db31a7c36c4f099c4a11a22f1c5e306ce10a2783c31f0cff19fc08b4f059c420ae2781c08f07153c062fa843e9dff01ec03b80229dfb04740d3870d1bc201bc0a24efb84d63a4277cc03101013bde04a8ef584421bd2779ced10a7d3bc630287578d161d5a777c2190471399673281449ddb13040f74eeb89960d7a774c5df08513b3e767853e9dcf04cc2fa843c8d0303840a1461f8d021c1a2a1c2df04321bd229ec5430c3e14f2772c1a51dc719541904ee18ce21b3a76fc0950de93b7632b83209db702547644ed99cae11a276bc4a709e13b5639685409bcf05146f384689da714541a5838a9da31b443994ecf8e6211a233fc67f0d9d3b362ef84278766109a398c7130e613b2e04a82211d93148c37a4ec78a5a1bd275dc51b04993a5e10c8e9380d608e2743c4a9067d19ce05686730a8139de2ef84269cc311a43028e4d8e6e1c32724c6cf0e263a8271cc1810e3919ce33987329c6f14841d04e1f8bbe1c526aacd530942355270cc64908d137fe60783db188d37c636086490e2611a2693c52304ad1b0e36187169257180c24d86048d0b069c342461b8062186a3b1c4a11c911aae0de86aa85070c4c141476188aa38da12cc1c104b11d7e18a8d268ebb069c6ff44658c9e11923adc4a31c7d1d661638e188ea30c4475d474f870237c23a4ce971d251d0e18a8e868e7b240c495472f837239da38ac4571cc10d4e19483528e1300ac71c41cd837207321b9c33306e51c160168e4c84e306fc13841c78372071a10ec1bd04390db6195836c8da706bc70f435186520d420edc1bb03b5075e0dd81d683b306ec0ec41d5837607520e4c1b9039109d60df827487770cb41dd435586520d521dbc32d076d0efe19683be87730cb41dc442988ae10a21c4c45b07111a36369868c8da31b4c36846c38da61b0a35dc6d30d751a0636986808ce71b4c33941818e2a0602344c7150d111bb638a86ec8d8b1c5438246718e2a19c233fc7150cfd1a7e362869e800f1c24003466b8e1219aa37bc7090ded010e39780428e5b1cbc39646eb8e5e1baa370c72f0dc11bee3a186fa8dff1d0c37f47378ea21d3a381c7510e051b963a886e48d7f1d4435f471b8eb61c6a333c75b0ccd1c063ad87008dfb1d6c37e46e78eb61b9a35ec75b0d791ade3ad86b68e4f) (ReplayFast.packedGroup 6 0x2ce45838fe10512065c0fc8b45005e2d541eb855503961a5434d86a70d421c9c2c18b35032e07e40cb823316662d4412084fb043a0b040eac00103a92ba630f802f037e3f840cb80a315a607e45748b4516022cec5aa83d70aaa072c34d8699166a1c9c3578585053208cc5998b510482143c1364b3b85122c1e59d831716692ba60cb8ad303f2187c017833b03961a7434d86770e4e2ba45834b31817a2cc25d4c24104d92c1e0cb81d106262bcc57d85d7160d2ba67f083dd15d203042aa8fd8971710142df842096eb2dd45c2461f837e2c5c30f8b3c970707dc5c14b758aaa0f6c06086950d3a1a6c37786770e4e0eec71d80e30b0616140d08b138c8a38c230fcb830c3e2dc41198ba9062e2e7255cc3db0aaa38fa30fc197170607dc0158fe1176e072c34d87270d3a19dc34a86ef0182086430f83db0aaa38ec2c283bd026e17e4212844f1775187e5e38579851208da0dfc33b0af2121c14381bf162e084c11b41bf832e00bc0df873b0d3e2ae40e541bf850e15e42a9828b1fc206fc5918b2f16260f5c3ad8b2a84270c4418a8ade837f00c414385790aa6032c1458fe1042606fc30f83d516ea0f5c7f78be096eb187c1ea803116e9187e2c18bb1062e2e2a0dfc5790aa609bc0df861f0b052f0e0cb8ab983f22b4a109c5bf0af211e42408ab904252c1e106873c8427065c0e883131746084c4814ab9832e074436ac20d09e1187e7f0826f037e0f5c5cf433b9fc2065c0fd86d5005e187c14585790aa6073434d872715d22bec19d83d70b05187e55c86d5005e0c9c0cb84b703f63f840dd81cd0d2a1a7434d86770e4e2c1c1ee8ae90dde03042aa8e3b01c61a4c1dd83bd0b0616140d080fd06d2177c38a85c10c3e045a583cafb05122b4c56b831715951b560cb81fb03921a5c3318bc30daa065c25b81fb09b22c1c5e3828917522e7418b8b82974f09045c14b078b822e72562cb07200e2c72194c4b509b506fe5d3828b1719065e5628329032e06fa5e4c02f157d2f0615f82cd14992b3e1fd8ace9723058c11e4b7581ea058c5f94b5f890e08c20cbc19716bd2da624f8bc296c7175c2764b3181822cc25afcafb0bae2bbc5adc3f308452cc618883131fc20a142b38be88e330a3c14a84a70c223f9a0cbc313062a39f40fa8ffd0e322b6455f84a1005e072c34d87270942065c31d8ab907ba2cc420b8ae9084215545a0c5bf0b052cc62ba8fe105291c662ba8313062a13040f9801300123ff40cb863b16622eec1fa841b0e32105a598caef06260c5426081f300260024571816307ea03d2571cab507062bda567c5d7084506fe19481bf159e126424b8b5a959f2f042528b66837f0ca40df8ac48ec719443ac47199fc20a440b280f48af30c44189850d81960a1226ec405083d0d4e21583ca86772bec2e08ad2837f2b641a98ffd09ba155c579833b16be3ff45e5837d037e2b8c27d900716e90cee57b8af306c20cec2ba863f0c6218ec2a48b5716b2176c29c85c115190cee2ab831106260c5419d81f503d607b40df801108fe13ec1188ac889bb0d4c57983271ffa15e45af8b91179606e40178fe109ba2f240fa855507ae072c34a869b0e4e1614805850d0d2515e61b08acf1fc213740fa857916d22f9401783d70daf1b640e5457989ba07d419d8abe89bb0c44189831503d607b40099000867700bc0dc8361096a0c9c0e587630d3a1a5c36b86630676137426d85790a17142c349435386220c4c38c8af3179e2b3c1a98013095f0a142b38afa86a72b3c189831503d607cc0fa84af06a62d6c5e181c90d2e198c26d86d58a722e0a1a9c31106260c540f98481050a032c0f581f51fc23ff4598835316be2f2436a8b4096632da45f28b510dab00bc0e683d90db10d4e1888313062a07cc240828501960064257847f03d607d47f0835316c62cc41ec802d06761b5433184db0a722d5a1a9c327037200bc0e686950d3a1a5c33086d70cc60df419d84db15c6142c1bb83530d260e1c1da8350979f0c441898315179e2f1c5c78567050a0a2400c801303e611fc806c231046d2f3e7fe836117222f3c5e5837d05122b8c804d007046d1c6638c8af295bf016c1184719957e2b6457b837d15c6401c38c84fb15911c661be8ae3037e154c2af8313062a0d4c0fa81eb03da004423f8ae906f210ac5774353805e3ff4189831515be2ba41b081cb0d3a1b5c19d838307aa2bbc8048ab4837f0df40178327201606fc38c86910dba1a7c1a981f503990d4e7fe8313062a07ac0f68039002211fc56f8ae306ee0d841c38352a0173ff425a8adea01310ac02e83d106f2004c23f81f2a00f0c4418a86df8a0e019c1184329958a3ff436f8491095212ac18a831308ea07b40fa81f3062211dc008823108f2004c1428afb15ee2b7c5798abf15922b3c27d8329096a06e42ab86930d2a0722802c47f06ed400624082848dbf400419f46658cca1b7a72cc6571cb1400e1608872a0030fc45774fff8d2a1a7432f867700da03927fec313062a3fee265804d03e53fe600880809fef1a7c7204ff58b7e108a7f9c59108453fc625a83509fdf058c07a4fed8856397a7f5c4ab067d3fa61f98452868f12ac1a3457f8d361c9c2bf43fd87fa0cfa7f3c5d71fcb15942cd434787fa0d1a7f1c6450eb13f8618883131fbf035c2b882849c5700d47154fdd8e4a))) (q (q (ReplayFast.packedGroup 6 0xed61f88c40870f04f41f88ce0867b38cc722427186be307210dcb070dee1ad209ec001067d03962f4843680e704f47198e40807f141c1bc4001806600d4012800b0762124423b84ab067a12a4072821b07b633946738e751bfe2bf457f8c0d15f6391434a869d0d321984335872504e211c42378559076a156c669838119920de41bb842d071a0e3c1c38cbd06aa000401f803b00e604dc09d813908a606042fc84dc80e701cc05184b5075d09c672286950dde03041c08cc906f21094138450b861e08f226ec5110a6e14cc38e446b847208f417f8230843711dc2358d4b1a9a34bc6748e451a8e1a5434e866b070235041bc8377085a10946748d47070235043778555169a2d3c6a1838f043612d621183510cba190210dcb4d169e0ebc1c780a308360d44202821a88d70cb46148c0f18562fdc0dc85551c8a1a5434b866309ba11ac1c084b5183d11ae1c0846b183d13761028c12896b124461081bb183a12d4285446b892230840dd8c1d096a11aa10dc3bf0c82001410d44d9889204a422944b78892114c094843e88d73fd426c427184e20efa1a8c4230b62106a10dc073026e114c32c842281cb086c07284911852303c6158bf70aaa391434d87270b06170460b40e586a20392228c38118750d46248855501820d4437787351fea160a072cc0d01ca339a1a8c2710775039623a8025001600240728350869b0e0466440e58182311c722869d0cee0394670813d194604dc34a86ef03720cb47ff830d08a210941dc8405069a0d7c65e4351818211dc1c08cc919a60de41bb81bb084a0e1c65e84b504e20d4433283b886db3c94113c64b1dba0c7a10dc491043633940128491044d0cee0dc86f904e71a7c3844227844e1554060827107761be437786790e6a38ec2c281370bf2114c6be4271880a106a113c555018206e438486950d361bbc39383bb044e160a10dcd4b1a9a34bc67485551c8a1a6c39385830436089e2df84dc8437155472286950d361bbc39383b70b0a10942fc84491a8d075e319862b03ab165c30a41c78b7a3e1a0ddc47708ea0e341ae801106ed02ee113812f05d500f60fb81ca80072afc0df8003007a06ec14b80bb07e62eba05dc02f094a390434e86770d2a086c05d83f3169102ee05d83d5017e03941f983e517c2157c17b8274837700f40018abf037e0a54252802f037608cc0e38b3703aa2cca0e3c1d7038e086e1f98b9683af12945a241c7817e065c34a80bb03ae0a740e3827283af0fcc5d041c78abe0f941f98be08377065c5858b01161e02fc14e81f903961a5405d82730abe0f94591403d80062afc0df8197171e2cf401e8197170602fc0158247178e071c05f8695017609cc2af8bb707d62eea001cabf037e065c5798003171e2c5c59e8233005602fc5b881bb04362e9c0eb42478946155c0e5827301761a5210dcb83032d075e10d8695039611b423582730d46075a10dc6a101760cea0ddc1bf171e065c01ec29d1739000e5798abf037e000c58081bf16162b1405f8ab3094a00bc1938271161e065c0dd831106260c5414e81f91482282c0e582d50482091c10d830b061a1a74003897d14ae00f40d28f2f0cce1b1a138c0bf094a00bc1ec83dd16462c9c5978565161e065c14e81f903961a5435080bb0db609cc138847108de075c0ed821b0072010458d840b06b60f2c1c3842508560db458e4003832e074431f8631062a08cc5958003166e2db41ec8b95172e2e3438c8b9b16fe07e45cc854916e9000e5958b6b000607541ec83dd096e2fcc5f58be1094e15942eb830d0b3512de5b584a5005e2f0c0e5869501760a541ec819703a20c4c18a8611096e090436a8ba3041e0a744d446d587ba0f6405f8197094e1c6436a8b9f0b360a742a98272896f2e2438c8b8483ab129401781971c822ce45a88b350d2a0a740fc84fb04821a9c35081d50439000e5988b4902ce2ce40cb84b703f61294017829d03961a5435081db00062dba598c19703f6129401780bf03961a543508b6f02ce065c25b8ba1053a2cc40eb4b6f832e07ec252802f03961a5405d86a116dd2dde0d28f5496df065c25b84cf05ea18fc318854916de18fc31884cf0a92065c0e88315174a2e045bac20f048214e44da4b6f832e0744189829d041e09c40eb895b138a0b5412081a50caa3d525b5c233032e074431f863106262ccc1ec8b7716f21c645b78b7b16fa2dac2a4820f053a07e429c89c4965708cc5648b2b05292c1e0628b0696d312940178e4096572cac0cb8313062a2e5c5d0829d14162cc61208b869657059c3088452960f157c1de4ac5958a0df45954af3837e0a3a574c6d10e8d187e3288322895f033407a433b83ae11bc13941bf957e06fc2528b68837f0cec0df861f15d22ad458384af15e5159e0fb8b88895f159c2df8b7517863f8436a8b31005e0c4418981cb0d3a19dc0728137167612ba5bac02f1fc20c4418983dd16ea072c34e869b0cee1c9c2c18553050a02f47218b3a96eb00bc0cb81bb03ee07e45ba8708968b00bc5e181ca8dab0f642eb8be88acf3f8436a83d507b20f745f48be1094e159c2cd861117ca0df48048bd28dab2d142ba86d516ab0c2c14c46d5832e074418883130da92d165e1802f032e074418883131662072c34e867701ca04dc36acb3b050a120423c86d49677003400c8080960f) (ReplayFast.packedGroup 6 0x3b0474c43c38786108a2e5c1c303822d3a2e3c5cb0c3a171a73dc64908c539d66ff854a9ce7063420b42c381f60b0a72ac1ad01f6377a3abcde10cf11ba604781010dd1050e3ab81429c8b178416d4e43859a2df2374c34b0b561ba271fc3e1087d38962108e25084538de07d8e36989f08140fb8c4e9c6f19247894e3387c6105a718c639171207cc02484169c4b0f040e3406d835a01b270ac0e1028d37fe29083a89bbf3b047594dbd84ee38f26bfc43f07c2114a036cf5f00d9101e08084069af33a942344d778c9e28026b6c2850529353613b82968dd31ba41c543b38766101a52fc2cd057e297a6a5c1b50dad350e17e88309a830b045b64d2f83ba083a688c2770049343666782051879341e07d82a89a0b03ec0894cf78ca6118a678c3a70db533b62688b4c99d31c8c0864cbd8b460b1c2e44b4d8ca62d342344baf8c962eba65acdbd1a1a34141be8d0698b7338c66283811811315e7c6842286ab12e41aa4c15826604ac1e84c1187e21acc1f18d470182383a3a2c1170e8a17125f5c10b05712fa601781ca8e073f7434c41d5836211a471280a6818712e40614177834a05d617e8e7082931c0c3644147828e05d40a441198c6a18b40ea4115823205dc08a4be582f6050a5f0c35d013a09525e9cba3009a14b43904bcf880a10825e5c42308420f8420b4bc794960afc49e4bbb809207c20ffcc8d03fe312a5dbc90f057e27125d8c1fd18592ebe0d58f06974f0fc41a04ba59ae233dc1bf8d7896d72dac6bf4ba3809a07ba5cfcc2d03fe310a5c0c65103562e025ceccbd19ca0d846584b9b8096104c1af4b998a5a0e9a5cac64f171f06b42344b8d87e23c425c4c393170b01341ae4b83850e38f25c0cf931f820c7a5bfc3e3038d1b8637084688e8f1cfc3a386b70da20aac0bb831e84e70c7c13986ca96fb06ac5b84b7b869610225bac195016920c67508e5710612dc632b8ed910612dbe06883d296db168c2e44b6b9ada0df46bb4b51824e0bba5a7c09504a92d36388872d0a752d26129852e968b2d146b3838119d92d161c1837d19e12cf60c1818f01692ce60da8168966f0e3c68e461b8382186a26ec3db09b92cd67df8f6883c3345c0f04b338c6a3e0a334c1ad0cd10a0e2458282966319247b94b2f83523d22595c02b03952c9e0478f4096470c1479445e38242178a58ec1af1ce52c6e0d88efa88cb1154232471d820e1c7258bc2fb1f592c3e1838e7a96170694797470983721c22418c6571c291f1604b8e368f6b01f43da883105ee1f123dac2f905fa1ed2580cf9f040608246214af388560de2562c4bb097a1902154c5a305512ace11080528f3b016c02b86f48f37006400680b302be02023aac12908750b0e1618de28ea718e431a85731d391cc6241847b09d91cbe025835a8e43130c1ae471f808e067238ec1e305711c660da809303391b6e6548ccf06c232d22b3c19703f6159a36bc461012e067236ac79b0f3a123a362c1a5035e06ac43646bf9bb60df46ef46b5811614541c546a180ca10bc1bc46918c5a18d43094679834e050a33ac1a7028919ae0d28f308ccb0b0415f894e8cc3193c68846279d4209a438b86d109f918460158e330395038e33a80e28c0f0f6c2c145a79f92072a071c02b01c5167e2ca841a8abb00bc36b407387d601ca29bc68b0e4112461fa84908a67059422545198e6214fa283c49108be165421044dd8aaa092c71d44b587e2106a248c45f083511be32784691d361722196c13706590ed62ab8584870f3b04234437b87e20cfa19ec0670a0e0dea196c5f9089d09ce3a085c884e33c6c300424b9d7216120f2c2b7057209ec0f2848e843f023c125413b827611a20eccec50169074e09c832282771cc42a041399daa1b3207fc00908ea389a039c5651d1501b6324860680a717d409982f080a315742f0827480873a6c234403b809a3baa012c3031ca9001e09e83b500860e1c09e806d000e15541ea800b1c8a1a5437783bd084a0de41f883811985001e012806d070e128c09e83d500a201cc0dc8555065a1c2439786950d3a1a6c37786770e4e0ef41dd8e3b0b0a160c22b80fd027604e432285df0b4218143a987550dfe1b14204842900a6001c01d8180818701040ec4051827a00d4028408d9fee1be2036c13d006a01b2021c13d006a010c036c0c100a30fc46124043827a0e1c021855507aa00d4012800900a2303c60f81b90946014c79a847f09ee0cb437786930cbe0eec202834f04e101461c3813d00a202341da8273076a128c028808d09ee15541ea8025065a1be434883bb00da0d3c7ff870880db002423f840506be01b2046c1b91889014602881b90769014624d84f70aaa0cb404680510d25023634a870907690146012804308fe15541ea8009065a1bbc1dd840506be014432f834f00db0fc465c405180a630ec036833c80870ed4028826f004a00d41ea850709ee155419681b90946010c72080c101861a5434d8abb1852304435386930e4e1d6c737821f0b0a160c28c85e10c8a167c38f86bf05b9014601a83b5008603140608c1480870f542518009004a15542838e410d361c9c2c185850c8a06e427b832d0d2a1a4c377847f077a0eec22b84050bbe0d7c237804307e2315a021c5a703720144737865f0a3203fc04681d3069e010c313446f98b632ec028834f0cbd)) (q (ReplayFast.packedGroup 6 0x2e431c864f0366238c436887110ea220443c8889011e178408e84551186350a471c8e31112390a475c6df0471238e467889311b70bdc72148918172238c4488977206223347bc82611dfa286a466c3c31701224605c88e309ea14841e18639116e236c0478b81119a23ac2f08891023a195c17e81b308aa40dc461c46911863d9c3854b8185fe08f251dc3f5084513d627a88a98786405a27ac3c3204202e481a84f5115202e451d83c304d6410c7b081a9059a09844ba8a1905fa39c436386bd1701411636086891163047417d8fb489eb0f0c81080b9206a22a470b80b9035628ec3288f61111213d444788b511960b347388edd116113d605c8a3b059a13d2458c11d0bc2144c31c8b171e4609bc1218e3d056e22c407b84590b4238e227ac3c31ec206ac11c80b91112086427a4b819dde3c8a507c50f1f7513d61318e71115613d444248a98172283c17a9035035628ec45482738b460b1c13984cf058e2e02507c3c3047922a650788a89b77098448f4db59b6636ec1be8db4917f194446c88e5117e23240d5845b0b460be47e186c7201d40e604580891451238e81c88e291130be417e888897033c3c5c0504184d64102821c261147941061308a2ca07f237413188aea07b0bfc1784a0f84d6283a4bbc26112ed40c61308a3e87870f0c10b501f8c6a3fbc2328e9ca007098c4424ffd81ae0f427e4c047082d3eb681882369adb0bfc6b64f618c6a18e417f8ea584ee3d8417748c18b460b041394465861a04621aac04106a90f0e1e1846511821082232c0b908ca28ec166903488cb0f0c2108465118312ec273851d0a423a92232c3c3084238f413b80b911c23eb42928adf203e08da1e1c0b9078628ec81a82cd0172238481a8a3b00d6075423243c389ce083429081c11ffa3f241e14465817228ec81a88e108ca22a645488c09187230c1669002918721fc15f88c288df06c423750379062238a819c2610f1d40b613087f0941f098450748a984c622a278ac357009d07563278f1502fe075270bc8b904c623a2519c26b2059237e70b88d2916328cc46f88b091c340cc4704a3384c228ca819c26b206d28ce1358a3291c340cc47048df84c6237a81dc261123540e61308a36a06f098451a4e1784c622b251dd0371c2e098451d50379c2e239a81ad03504d6098c438503590fa098448e503384c622ca818c05b0101006e007801b010140be510826111a13fe60048ff8a05b0984511502b80fa405a814c30b0469409e18580e702d1093e047824e86530d8419448f1858223c2812c2c11241408e1608790a0430c3411e501f85ea20c280ec2f50479406e15f881a81770bfc13b80baa033162c13d8290a02f0c2c11e44f589ea1b1a80ac655063d404e0318efaa0233d9c36346e1821610821b1c6e106c533b62878ceca01f194418f42a781f60a9a4c2c2f91309402e1318a38a013143c70343c9879210fa803c50f1cc14006667853919a13ffe04b839c84e7194413943c9887a0f2422940938126013a7f3c2c112513f260248f689ef72e0452c43c1857e0f0238ec71d1f313bee28082309c6306d403e80b496eb130c1ac46d7830a2dd2294c093020e013a1e0c263141102e631c842108463f2403b8fff0a4a025c7bd852901720e7420b83c106f114a67bd8fff0a523f2403b807b00fa108c2108fe70c7e02cc718840f07ca0f141e083e70dae04d417f823705ce0a5a718c1c70c72105c71882111df61cc423e81049ef73ffc2928fc900ee01ec03e842308423f9c31a8331072e0e4c1ab840b1eba10fc10b8efb1d86129c23e802320020c340758f7aa00318d431682370c2a08c422782ef0196100a7ffcfe71f5a085a7fec04d0e413f2621184211fce18e405b82390a023f2404b8393071e02d40c28bcb082e0f8c06a4ff784c6286a7fac93b059a2a227f7c30d0b163a52141c71d05053f9e10b854509ce3f9c05c8e9b07870f0c21040b9830a02e21e1c639082e0f0c19a8e9c9fcf1484390804d04193f860e182389f9314bc7d68fc89f073e0c5434fdd93223f66131896e9f9313141084fc1944a098c5464f8d9f1a26727d6c63f0c6a18f43168ac51df611dc2974f8d84c625ca6e4cdd11b7e0df46e44f698c7e18d431e862d1ed13e1e27f83769f07098c5104f7b889e100a7b9c05900ae0672023c04706b93da674481f29ebb060c7ae402584ee00947b0c18d056d3d7e00c80f49eab063c1794f41859a350a79ac2cd17c91b0e08f876085b3069c08e84670d860b621e1c3c3082d2e662918b9896a30c0413f8b509e63166430a4ed9838607040e28f7a9d4b18e438e8e3d02161c8475284168ddb1bb43674b8989862e2276ac34b1db211a23abc0e103523acc76a870d02f61d5a76cc6eb1e053a6e0e0820c95d3069417e8e7115d23b6220fc10b083d2f9607081ab05fa39c436586cf0cfa1a245f246bb856e0ad408381ee8173065405c4465835a119474d864f0d753cbe06d81409d7f3afc2344f298bc22cc2792c12706023c6e13b82ee9e2707040e282b48b8f3a6c2e34be597ca044a783cb1705f604747ba4efb897613b2775c27f05dd3b66322857d0b893b560708eb302233afc0884ec1824e009275cc1dd1d711a8e01880f484eb1a8c13a4eb984f60ad2752c1c5066a15c424746bb8d763d845b64e8b84f60ada30ec1ad01c2) (ReplayFast.packedGroup 6 0x169c81d462f8c7a18bc2a450d581820f6c869c555077943465d180a11885433e0d38e4c82df06d403e816ea19b069c6f350c3897e0d62098c1312185432e1cd90c1073d43260378b76a17742ec1d050c787e62a6a574c2c115d1431609985f505dd2f9e5f383d91789430e0968022a183063c1cc843e9e3b3c7418f50bf9ea20c7a85ec39b073a18e485dc195082d42e60c7843e9e0304cc78045ed8bda17c424750b7812e0e8200fc00f003e03d27afc00b1ebd16d625e85b5091d0f2e20583e108562bcc24383caa16b00cc02e80808e731bdc39c50b387c62baa858c01301e9011e1cc8046876f115c22c8555076d3fc622d84591fe142be20c8e86a15b115c22c80c1077100f6252803ca15717f424d8510a1530c4c2d98640807f019c01f4c43809a310a853c4e509be123a852c5b10bb5386e70d81f29887132c1ae4c39988630dc1b08c38a14711fc23b84f09ed704747918f6b1f693f362518fcc9eeb04747ba8f22a143004404c81f11c5915a62b685690c81427e2da86410ada105a84ece7f097e011c0268e2ca13713040f850998ac615843205097867e12a475e509581ce03b475b50938cba392a75dc08f1d7535b617e8d6ca12316bc2d6848e9eb706bc15f8f5b165d19ce0d7808b0caa14543394ee1835e099c77080aca11f09ac5c0508d8352045a845c4eb042d184e32c8612a11318942a04705859a13f2125c4a10e0a155c1255087895238a2840d081136a0984451503fa08240fa842c4c70c81420e56284ec946741dc27948df9466237a840c26b04c622525bac03b04b614b45ba507f914a09ac500507d8382097283dc1af064141e677080aa9f73122c2468fb9004541de10684c109d941d624084eca04f12040234b39830e063c03e8b39204e03b47d75073806a0d02838c4470c3141be31a86290a9141b656f8236a0d71644834c30d0c31419e008900ca0cb139426f8dcca0c713842738dcc9de71954779831c8a9f13ac32e854e9fab12941ec80c11fa941864ac826312c9417e25d8b62a0bb0be44ae4f9780ce1b7c7cb8022924f0b2415e8926934b0be44d25031946a40c2827c3dd0db1404654582fd131d2ae624d8ab8969314045a44d81894a3602636c16318d93fbe2f28fee9d1716dc7454eb98b6e3ae2683c2c71a0d3c0e28d8f0296a317bc5a84beb8b7a2faa5d1c4cb17452cde27f8b36949b413c1658a4c97a713145e94a4d857a29326e8c3930e4136fe16482cb1291364e6cc8d93070633e2684cdd11a120e0c6df4111835a0442352c4bb095213ba105c20b0d4a1b2a511d01104d2097c511505b84be09a451650598a8a02da82bc30d1d2933de165894e939f047c08e89ce8a33194c28c8cf6a0ab025405a5039861a18d43169038a0a713140f65051844240f2521c97f05ee290a51ac25f04d228d25cfc6531d9d07ee5cf81faa09f277c16089bca09b277c1668906a097243c1318900a08f411c5c0504984ee3a325a4c4c51691377e0d380e11bbd30268238ee297ff2ffc1b08c08a08f3b4429f4c4f838608da5cfcc4f173d2da64d7826313d51b665b484a5005e1b626f9c29914520a426d6c4a31b59360624e84971b01375624c849f094a37ca6d2c3e7095d35566aa84a3094a36926e0cdc107ba0f646ea4dc19b8e0f6c6e04c23a08e306c61183d71855411e82383dd07b2336a823ccb107b632aa636c03107da12ba0fdcc6d03f630c2821cc6d040e30c20fdc1fb189140ee2aa8584a0733fcc30a5037834e3c2a81ac9d305ee2592818c9fb04c626ca811d02304d2097c3ff50238fc2098c3e44ff38b323fca80dc1c70841404e6368c6306c23182808c9ad04c6277208cc6350c5a185408c858b1d3904ee329813a9ffb149472f8ffe9eb315c47fe4f0d8056306a77ec49f0395398e24e8df69c670bdc4144dbb834e3c3209cc65502723b92472c4231c66108246dc8db11c923c606883cc91b70b3447846658cca236c53cc2cd124d233653c88cc948b291415f89349adb047c33c4b818caa0c8a53cc2cd2045298e2c882988a7f195429f4a4794b20afc4a64a29819603d250ec1a11eb1286e2c885da941b3b447714573895e15ca4d3c62105bd079678981e49313088c03b8238930706cc0d581a511f125de4bb82f905fa26224bbca7905ee26824b6c221024e0c1417841438bc204740a1493784420c1c11b460580d608d20a1c1430c0923964c182bf11f9238e11082ff046d1b96372870c91b7199452d48d9926e0afc52343c9825a0f22466d01b0f4d232646482f905fa2632464c9a705ee29fa461cd6d053122fe15f8a6291530c3c73140438c9e010c33048918c7e18f428082312026017c0ce488d84d6410a43cc4410c250f0e0d883c290e3069c6f88f2289eb15f472640b9915202e21e1c06f1bcd02e61e190210171076e08f8668808301040ed40b9817221e481d80b910f221c427a852111220f0c5c08639035240e4166826112e6285c51482fd023a178422d8e710d9e1b1c0c080fb1ece283243cc3c3112202e45c0864f036621e46dd826111de245477e846890f322441e180b917020b3413088791a8625b417c8e4290f325e446d8a1c90e3098451c40b9912213d429080b90a2618e4466887110f622cc472888d1192236436282cd111222fc08e85e108b6023c8088e7090e3233444884f50a42)))) (q (q (ReplayFast.packedGroup 6 0x177c7748e770b3a1c6c1b481750b8a172425883bb0af611ca10dc0db01e2044c07d87b282eb15642bb85c480a31ea40d6886b0c9e11a4387867d06620cd421081c71bc62072021c57500861ea443581ad0c9e11a43878741059a193c19883350b8a19842d188568087010c1f986490aea0ccc19a821b086e06cc750870f0e1a1c5c3a087370da201443e1885d05fa180a028c17500a21e220bac2fd02ea180c166879e8bbb0cc419a87eb038e1fda10dc5750bba1edc10d82fd0f11086e2ba85dd0f6e19240d684690e1e1d0417e821a8b870cc419a87d7038e1f3210dc7c300a3014416685c480a30cc419a85a10b461eea021c0510aea0fcc09480db0c920c2c0b889c700d6010c3cf87670bbe06c472684690e1a1c4439b8e230bfe086c0b68187163a0be43c78b230f25010e32481ad08d21c5c36887111c461c3439b870f0e82036c185817100d6271c09485c302da010c0c3885d0f06180c58e82f910022c8c41745c38c9206b4234870d0e6e04a409385c32269010e0d6830b02e201ac4e390fd0c920cc419a816d030e0b3480780430b8a0be42ce841710461de45918b1d0fed170e0d680db138e0cbc19986bf0437049c094821b05f2209210dc11b0c9211a438587011dd217ec093818f065e10a41be8de5075e43e417c882080a30fcc02880f1065e0ccc69c8d3f06fa3522028c57507aa0cd41fd85c305ea0a246a28d33018a1edc2ef821b00a11ede8678e4d035a1e222e1cd370c9215d419783330f6e34e469f85c30f121ef40d685df08d21c3439b837d0bfd170e1988d3d066634fc1978d390c9215d40d384690e1e1c343a0873706fa17fc31085df10ba17142e183611a5a0b3c3cf4d2d865e34e42ae8d2c8f6f0ccc19a8f0105f20bf43db4ef18c8e3bc28a0c6570c96219289fc7fd04c62182719ce330f7d44f63df866b105144ee198833322730e9c1d79137812e0e8a89ac5ff0bc2177c41245418caa098c2a051338a2a145c898c84721fe1ff2897c3671c3d180e2ef864b0c053b7676e8b168327064c320512d856a1d225f4c4a517d13f2e5f483d71f950ad62d982b4a257049c17543bf88b2115c1df4de78c92379a894d0391dbd449e3eb834b0fa90bbe13b82b5056618cc1775125a1fe2002020c4b90081448e3198614a243071c42a511f83ba083242bc81d038e215a184c78f0e9e1faa0b7c309024e05ba88ec5990c31446e2ba82989f130c2c7c4511982c60a6288bc41b06a2105a88ad0391ded444e87f83a6a22301ac83e510f86620cd407d80fd221b20540e38850a2171dc40e38778a213382c6f28dfd86fa37f23ddc7b3038e1eea072c333066a0392883c06f20f944160788402a20709dc1484235844208d2880c2fb1f7543fe2968331066602841d150fd831a06140b650fba1f6099c12f876ca1f71dac13087c8a1f30cc4199852107453dbe27585da825304a47b750d18c6a0e8a371c0a10dc52e9613b86e88c5f11d424084df0c5d13262d982b509921aea5cfc50f173d2d165a28ba499e7434437a4bdd97ba33ca27ac2f909e91c867b6872104b510ce320843321e943de6a18996a1eb15a41e849ad84c226b2879c26113650aee13b82baa1e30e942a54e61834e3982877c6590bb6163c20d42e58a0a0b9411847c78fbe098c3e34de381f60b1c6f150ed9a86220a7cbc2691f2d43a64ea82f9140923a613388e88b5308842d4507f861605c253ed07f121d26964cb8a9f1a862a924c5c9a513160bf453e49a585ee2692293cf6d1f0e43a2117c22f0a4e3b7a447c88f04c225d2875c30b052d43a62a88256a0ff099c43e4f9790de09ac4874dd58dbe0bfc7cb4d819baa36046b884931add239e83f826904ce239a873c8dd04ce27aa376c6ed02ed439621290d2a1c7097c13388ae91e3121c47848b584d2097c13388b4a1c301e47af40b98a4602e202dc23d00b608da2aec4a50ab9437e04a825a827b04f41a0439f812e14841d2839ea1bb10ac7ac48f1844a1d7a207c0d108560f844788c77081e121c86e4c7b87d631ea86ec6a10339436e281842d06f143661c68c42a1af00fc763837480c301841c8837498eb120423c84ec800300041c18c74a00b07c473e80450de906ee0dd838d1c4e0024005900506b931f61c6835c800300041f88c7ca11312a41bd40018702000263dc56518ef10ac1e84001867e0d0423b8c7d18ee002c0008af318f541f608e82fb02893dfe290835707413d2615f8f489eaf09a413588a6868f05b41a381689e87117c7a14eeb890211e42784ab3874a1542355c56b050916a617f82348b4b1af42f0811d1e460bec7e18fbb125619d42d285a90d550b8e171828492a70bfc55940af94be254a054c0a902f202ba772c64d0d961b343a0872d21121722346c0fb0d190bbe0c682ee96ef192c08f8b7688530d9c2348f5708513b5e17b8ee5023a3dfa706c5ef1dd5283e3238a0e9bd307e462e4d1f9a3e37a41c18e0c9c27138c274848e99d318cc1774bf199d2067224bc49d092e12847094bdd870635ea5eac2c912a52efe23a835e8e570bd4395487b838641f2374c5b3056d18f613c82b28c5f3a742a444618bae3b5a22ec1ab035e21ea0cdc51b0dd1062e0c58461074e2f720c5c62f03362efc761818a8337062c22e84611cda2f541be8bf08317066c0c58461016a0ea45ee45a78946) (q (ReplayFast.packedGroup 6 0x195419a83331e0220440be84690e161c042cf83671dd2369c40e8317060637722cfcecb222514fe15f81ab059213d487f817d066a0ccc78080430b6609dc01282b503ba3a043f487d90c96177c21487dc89eb010c27a85b30b3e009429f459f81060cc4199808901161c6c3f9453f808613d42d98331066a071c0be808306663c042f1853f0cba43e432285dd011e1f54275859f0bb51776021865d0ff21f242ee84eb1d42176c38585950e023b343fa46458ffa020c87c86d28a7f13d40418331066614fc322876d0da61c6e7b083a28c8b13d432287fd0da7023c4234645808616cc19a83331e021984289863510b244fc430872b1d49178e4028787011e1914426453f89ea178c29f87ff011e2124322cf610cc1178e02185b301060cc419987810eda3a8c04782f50eee4344752453f82fa0cd41998f010bc61fe4750870b0e023ba475087110e5a40241b3850f062e1fcc29f85130cc1178e13185a18a2e2e7a27ac3330fd60224047877110160e7c33088190a2640e48a0881504c63b3c287881c88df16cc15c43879d6a1f4413b912c864317ac1838e948613168c16085c4858b0cc419a8823038e201a132d0390a99086e2f081b309e9076e80987d28087010c211416f995a32e41b08cdc808705bc18487830f4e010c072885d03b611bc431865704ca212c0458fa70436200458782c50f8509960b788630cae1e9c1848783035243fc4008469043705bc184878310c6010c0ed846f0bd60bd413288670b323a520edc16f10c60c240b783210436076a190c16f06121e0c045886303b705bc3d3804301ca217419883350cae20c446681c70c0621540ed87c2861305bc431830910620e1c3a4430982de0c24433886306422004765846e861305bc431832110021e9c0d68043061209a43f2838716e24454237c16f0086180c747438782de218c1908801008623340ee8325a072437a190c16f0086039442e83310cae118c38586e70612098c43387c5164e212a184c0430cae118c38b86d102de1e9c0d6832109fa0bd446685990c060a4413b8e8e858b047c19241758cb640e42a4416f80862f3c0b78331066a10840e38175070e0b145ca87111c461d3c2378771075243fc369830888df03943a78811172a1c2c38086e706660e7c4058b270bc617747658806858b010c072816f06620cd421081c702ea19143b385a10f221e54162878d0e36133c466846e858b135c162846e8e37010c072816f06620cd421081c702ea0e1c322801709060ea487f81f3042919163cf864f06660e7c3cb84630e161b9c3808b270bc61e3c7658792870f010c0ba833108420ccc19a90bd0cb6071c0b7864f179e03941c384cf0c8a2e54387870b0e821b9c65e881110162c9c72585dc8c8b193c3c884630e1e1d046a043878a9605d619883350842071c0b7873102ea0cbc19886db0f2a1d3c40442a9835a0e1a0bac043207244ea0b7cbcf00860cc419a8851038e20543d0817502de0cc4021832f207220e4398866119e105be0d58333073e211c16380fb01ca216422b82a90d6e3e4c0e88ead0ffa023c333811f02421efc414844702dd0aa636382a91052191430187be8c8b0bdc80742a98bd6166482b41758f420cc419a81c7102a0b1c07d80e510b21df40d481750cf62cba0bac77d02ea115c35b86670c8a0aa4090826f1d8220a235fc5210a9119861988333226d19163df877d023e05d433340e588820392301c447065e0cd42cc91048bff06d403e90548b43122c23d848909060cc419a85a10b461b540e387908bf718e41d1459d85fe09dc147457b8a363b522bbc33121fe1f1481141298596350a028c4430251010e02880430f7e03c443288630f4215dc185911a8aef0b3432281ab0aee443c3a2457786620cd42d085a32219086e3c1884b01124492028c04300a221920bac08b011244c2028c04305fa192c0d281370f42218c166831f0d9e1b1c36486890d7a1cdc0288829227a03e674b8f2280a30cbc19983351e020bfc22788590d7e3dda021c32f06660cd4021805101f204dc0ba85771e02113c20180db04363d0442e457782ea014407c8649034e11a438687371bc21c2c35e813707aa0bf46a18e43105e178483e8b171d561edc495807180e23f5a2acc2fb1d5111ce19883351016071c421436986620cd48854325834e11a438b845506620cd43b0868d01fa448440d421b8c92069c234870d1bc235b20bac05101f2010c3d38649034e11a43868de1026e0cbc199833502ea1d9c883806f0f263c043cf844f023e3cbc2014175834e0cc40ba879721fe1f143c787950f4a145c67641758c92069c234870d0e6e378438587010dce1af41998335225e1e7c780879305f641f47919101141e08641c087a51e7e3b6c3c740f980a21924021832f066a03e43c480f10806110c3cf85df02ea1e5c231870b0dce1c0459385e30f1e238c3c94175a1fe1e9c22a833106660cd421081c708c61e4438587110b46388c38d85130746020c0c78187012e1d9c0d88175206602aa0bac06b1f1103e6028864906620cd40d680f908d21c3c33e8bcf10aa071c40d80fb035a0afc08b40f9835a01443248ebf00a2010c1988335203623340d6864908aa0f54192832f06620cd410d840308d21c3c38587410e02378c08b87b30eca03dc0bd80fd01f2110c4078811082e) (ReplayFast.packedGroup 6 0x14461842d7899e074a16acb95058e0d8c38742a588fa121427742a384be083a14fc2bf1061083e23981c103862d3c107847308f6122c1d5420f854a11cc10781c50382070c2e58fbf1a4e095431c85130c6a1dfc041818f1db20bcc32981b30ee61dbc22a846305460c343c2829f06161da214fc5e10366115408e8f790e1620c435e8667053e0b72151c1c50382070c6d78d8f0546361a107c2a5036211cc107826b1d2211cc15282d5041e09ac0e281c31b220b4c6c6420f8386122c1078fbf0c723b6440b8831057e1e8a16ac473054a0b540e281c103863efc69382550c6a3d5441542d5836209ac2318e90854b11cc23d88450916217c28a845b038a07040e185cb1f7e09543bd86390c6a020c0c78ed905e6204c41381c50382070c1358655035e36446c68d8505470b5416b82a3054a38e2245c1c10386349a244c2f920f5120e1648ee088f70284296887a88e7313c3fd8473061a200a239c4730f5e0bfc3f68fe100d60e2e335868b0715006e239801b1fc111ce1858c4e88c70bd4627438b834e1c5c70c4389838a070c1818e8c86d306846f88b1686cf193c5b643638b4603ec33e86b90e82044c68385c501b63e821a5c40b00750cd604b8fda8667173c2ea86408663058c197c05d1df10c662d784cc8603005c2f785f3214d0b4645a9080858b10fc21c85e908a5093608585bd1795082667e8d9f070636a20edd0e704d609a444e41d38caa074a072cf9714f9029e6498361193d005e00b832f06663204642837d191d010e6408c8306c23232020c555005e0b4200bc32f002e31bc1998c6506fa3182010c5b30159005e0108043002e099c3c6402180420102021c0210086005c845876704d61e92020c0170ecd0086010857706360c640208017091611ec244848306620cd43c687970f42082415e83630f220d2c0534021802e010c010908b0f49029e0e386d480430c6c18c8043062e005c245802104c61e3c04a8e310f12085c10685d703ba238c3c98285023a0a5406d8d790f41010600b8794803b3d8477b4017802e122c01080a7003a0a1416281ad08ce1c346f082bf03b6201c148829505ea0c2c06d87b3023a19e200ec0a70a62010400b804308f6120c19883350536071c2d9841b0b2a06ac164801d0fba13bc2e187d30fa202b42ed84670fd218b438582f90bc2198435e86e71d223a0481185431da5007602080a7002e06ac0728331066a071c20d801d091208340ee8231049a0c5c13187ef06020c2c3d8811d1d263c2a180c0430b2a0a641fa8c9c849b083c74840e59072039426791330a6208340e881dd0ffa44fc2a087290e661ab4368824d1dc6020c7188e3281cb14c419783311a5e44fc80940a780860cc419a80a7038e16cc20d859501ca0b2443083010fb903960d68331066a029c0e3829b0082005c164865701ca1f842e187d30fa21f1407e91271d0215ec23187c90e1e1c2c04a85230dfe1af43738b7b1c62188431287ad07160bdc2a140e5835a010c1988335038e106c2ca85b30602214c07e8367008616cc2ca8301105a195c072860310b61f0474c830d05250d9e1988335038e214c41688410cae0074244833310d20be410681dd04621ffc2bd88491ffe025c71887c1047202cc34243018cba3dba053c043057e029c8458818858b0afc40a421f8cba3af2107c2f5046d076e0218331066a15d47f98595083610140e382c5102a207417c8f28815b196450d40a7857e0b243e640519bd23122020c051008211ec19784830662029c27790230592076a053c04100a23ad40218331066a0afc16490fb0f9a1f4c63181c708de449c0ca90f880a3010400b833121fe0afc1648e810fa2170c3b587d301160d2c63183170636325418587ad023a19a43ee4041802e02b415f81ab21fe010c198833500a20da410782c508e6071c20c808b102a20340208eb1014e1ecc0359016841f43fc021880f108616cc78c885304d619cc2678d2e80a301440d590ff065e0cc4199911f10161dc4045834b00823294659837f014d01460d590ff00860cc419a881f10121dd441981c70b663c6422d808b106a014442080fd0cce09ac10f40ad802e0cc419a820f038e0c0440f87750fe220d402881a90112116407e86670cda40b4056430186ce010c2eb81f50602010c2df832f066a31a46308c71186235542aa8fca86cf0cbc19890130603010c10b84eb0f010146090811d106e1ee4028841a85a30f5c7e6421f8cda02b2107c2bf041e1dc2020ce230e223ea440a4017857e0b2427a83010f9a005c3b88041041f1fac40a80558cae3f12020c04321fe010440c85230752153a020c7710356195413588150cde3e9a00bc2bf0602205415f8301066a0ccc78088110a32202c16482d109ea005c76588190a2a06ac233870b0dce0d9c1c440178f9a010c00b848303e61fac020881909d6083a020c519101606ac40a826308ce1c2c35686e71d76087c7818f3f00821aa402a4519866643fc1cf86610fd620642899039102a098c40e850f0a310c0616484f50602010c1c3c27705fe0a442eb82168603010c13b8ba5031a03dc2d98025066a0ccc78082d1070e1f643f4864b0fba1b0c3d683010ea113d616481ab057e010c27a90ff0a7e022c40587d503ba09dc15a453f8a7e0afc40a853f057e06ac16484f50ee23b2c40c90ff1016))) (q (q (ReplayFast.packedGroup 6 0x2042409c3e71fbe0f9414a43d381a20f4a408c5090fc9203e32d8548901b041421047498cba1d22405c189033202d2025c04b06bd20263c081ea8c1f201c3b4813486ef0ddc06a45a38b462ba2305c60b0c1d201e05980b1033920163f28506900701140f8480197fe2ff23ffc453089e0f8478047fd9062276a390cd130e411fee32c87628feb1fd443747f98a4608fc10783150cba1b4c28347f78582350a3fac2bf112d1fce15f89c88fe321d415f88ba8fdf17bc24745b99e8616e42474573851a15ca307c60f0a0d1fb64a382bf14a51fae6138c1b06c230723f4cd351bb20f6c6e947e58b7616dc24745038a06141a3b7c4190edd04460888b8e8fc31d1c14a4415882a10823eec56f0bed1f667b683a88faf38f421047d58dce185a3e9cbeb08411f46318863f0a911f366718caf06c232ea3e4cc5118a60d8462c40a7814e32523e3c5511a1d1f0e3dc87c18c6602b20b4cc4f031e061c36181688f7f313c32d81190a911ef622784530bda38fa162c2c508951eee0e88197033a177c3b247b98b221ede32c86148f6707c409285df03391ec620c803a8f5f063c0b6c18702d91eb631986290bb51ea60af815303391e9e3b3856b052d1e960db819c8f470c5412984c109da1e8636986028f3f245c1668a248f2f032c0114795917a0b0446a40e381c63eda3c9c13108751e4681c86028f1f17b421b478d8c5618e42a6410d8832033c08640af94be3f9c057476b8832105c31586330c7218ec2a6876a8f1338b4352825a8f0f09844d8424f915a097c44d40158026005400884df049d1c1627890a30ec20c44118430186220c04283412f825e04ac01143ad874a38ba04dcb951cae1c12048c09b01220eb23c2c36f0be242e41d1422d845a04bc793478398e208146724781809201140ce477f831e39ac6e2852507411df62aa871e8ef72f4c6798ba28ef3018c0ce47778bc20bec867437786ee0dd4281843a8eeb02cc333477384a63bea2b0c59b0ee615842b185450a8e141a3b9d0750b3501ce24f81c8809701cc02545d380e6174a398c0730e610cce0398332886701cc219477180e643d23b7c07317e11d2e039874a8d5701cc355440f80e6103a3b6c073213d1dae03990828ed301cc7b9456980e615a23b3c07321311d960398e1a8ec701cc854471980e61c623b0c073158915ae039856a8ccf01cc33340d180e603423afc0731e791cee0398e888c3701cc30d460380e6180a2e6c0730b991c8e0398e4e8c8301cc391450780e619020cec073033912d658090428923069417b90bf1d55117e039856916dd0d76039804b06b9062e240847909dd01ce283818b08be12d40c5849115ba2b0c57f84a315aa062c22f8abd0836108403983e10b7e2bb42aa85830e761a7c5f48203159901ce0c583dd07b22bfc0398aec8eb3047c753475387e204f22d5c167089d159e26084ee876b128c1da4409930a264a13ac341067e002472340c38b563c5c20384090abe09d40614207840e316a139c1ab04e5064e2b381928e9f0bf417c88f2880f16ac20347478b261624247473f8cb61a142a6471f81820f641dd46718a1e411a2f4c30d189d012e025871e8a3701bc33843bd826617d417f8f1a86cf0de4281861686070c3488e41d7860608a40eb848e866b01fc03c8104855303041de404f890a130425f804f0045093e2728301030717b409a408f806201ac06d80590192052c7ae854703060cd4275811b099e3a6c011820d03a2078c0ef86a30a360bd411b8219011e093c47c899f0ec625fa127c8db0cae3a84387870b0e821ab4127836711fa03ec154424f92d6093c4bd408f93060bf404786570eb9043e2f48614811f0bd4047810f148629742f58f30821f194417987590e7e246c4a186ad049d023e52d8a37152a253c15f808f08b6043a28dc9830a3604fc6f0870d0d923a843a7845b0e8e296c51b894f057e023c087c0fb021d1d1e3a38a79201d146e46d8831133e1d1c4bf424f8a36093a3a7ca4f11822a523a3c65105e60b042d187468e931ccc2a447458c8e143c7bb47338c7218b42ed4171861e05c22e9c4c10382129c2e985cd2132141424747318986421200bc0171ba918be00b862e8e57005c7b84729802e23c238ec0171c2517b600b85ec8b6b005c2da4131802e04c2092c01702491c6e00b8b388dcf005c83146d5802e4192369c01721211b0e00b90948d63005c78246a9802e429a08cc0170231079600b81e48d0b005c80f4681802e1c7233cc0170ea519ce00b8b348cdf005c7d741e1802e0782336c0171f31199e00b8e528cc3005c68b464f802e3bfa322c0171d3918f600b875e8c37005c30d4603802e1ac22f1c0171b99177e00b8e20820b005c0824023802e008a247c017091d177612982388aaf155c7e645d5838a070415a420189a63b920c9c19716ce08045ac41918322064a2e7c47d090a13c22e2c1a71f35170e0d38de68913192c24445418a2e1502151c2a30f8d16be1838f328b3f0bf45bb457b83ee37a22bbc5e910f100f6017803c891b129c82f4283891a0a0a2a7cbc3157d150e04f8f7e85c7034c171453f87ee3faa22ec1b308b914660d7908e89eb040c31e44cd86064122245c017047e083c75b447b859a3dea0a1c2fb028501b6324806c88e73ff485b446383421a02141c5b705050bce3288d4085bb) (ReplayFast.packedGroup 6 0x1c6471387bd01a9099610b801683f30b0449640ffa116005a027c2bf14a1007e52482bf1275005e00f873d002e17a44958016803f007c13290a30b9e005c0fc826d1cfa01ec03b807d099e260c07f80b1009e1184190887915be08dc17a835c84db01f432d83151db63d3c7658ead046602cc84d84c117763a7c00984a7021e183a132c01f002e137c2728265062a172c291843f0f41099600f8e7d002e21e42eb82650daa415a132c8ff0fb507e6810801681ff099400b401f82ea005e13680171d5a03fc84d801309823b6c1198ecb003e3bac2788285094e0a4200bc01f0e7a007c136807d01fe0dcc0fc8017074a3b0c8518d1d1b6a1ed43ff83779b86375c1be8dca802f07e41b980ff003e09b4851807d1b6e1ed45998c4f00f610847ae82f1002e34744788dce802f3d74599839f0a86005a027c4bd097e108c2108105082e0f14027437384da07e417a80ff003e01f4267898306bb20c44e188c113f907e607f8e7d10f1066e069819c803f09b403e80ff0cba137c272801f062a148c756843f0a9a426c5dd897b0ff1007e13680ff1d86197403d807700fa01ac1d6819b0f92151405980b1003e0d7426f865d0ba2139462787ef0f6a175c0fc8ad70e950d7607f801f04da1f2405880b30a8a066c32e83ad00f601dc03e80a305ea08cc2eb85d11d86139426f806b0f1607e631b835d03f20dcc31b84b51306197421885ed0ee2117c20d8eb308061c3406d8de1028e0dda3c5cec30a62250c3a541f98f960afc3c5401f84da1f2407f8545033619741d68e7d1d86139426f807d03f217442eb801f0e951f3e164874f149d1dc620c81050ee2105a00fc37300a21f3c0e28295003e0fd45b547cf88622daa1aec4df0cba430c73f835d0b6200540c847c99eba09b403b865d075a15347c38b3300fa03fc761871b91e244221bbc8ed057e256a0cdc65d075a03fc73e826d09ca137c03e88790336313c11b855106ee15142e887ef08621ed46dc43778cba313c03b854d1eba19147068efa833719741d6826d00fa0bd4418819a84db03fc05b880b0a8e0ddc13684a91c4e08f411c8e9f09e2002c75682e50ec109b61bb873d04d90dde07f80b71fc2151c1d2905910162cf426f84e50ba21d2c1b9837701fe4164405874b09ca1f2407f84e5016e0e9426f905910161d2c1b985471fc2174438d843101a90dde76d8ead044617fc21f909b08621aa400485691c4e0dda3e4ce27047a08e400582e4887f089476d41fd887e242a0fcc19703f207f45ab47ab85920af4492426d847234245598cb481ff1eac87887c904da03fc03e873d046e15443ff8ee7089e322a3e4c26d189e20e23d5c26d04791bb64af82fd13c11abe32e85da84db0bfc07fc7ab0e7a1f3c03e843d0f6a03fc1198c7e81ff1eac3e7807d087a152c05987b50ffa3ecc3e890f100f601dc035853101463b6c1368d1301fe202462e8d810f9a30e43e4811b00e613ec34c87250a2220c44c9426d887a1ff43578c5d04da3b1423e880d11c91abe41886ec84db1f3461c87c900e61a64357826d0482312a3e7c7ab0e7a3f8438d87ce929f32041c18c8e8f9f2cf483790f1047215444788d0b1bae0e046e541ff83fe31723daca4314491eae32e85491d7a414c52d807d00d620e43da894f03f61f3c6dd87aa94b73f8441c4a4f859220be41789388fe71fcc48949c1896a2702521c2fd05ee275a512d05d12d1264e4c98177034a3d4a376c3491ff607ec4ff89e31366258c3768f02943704ac32749f184fa0baa4e3c8f10ffe3ce20cdc9c10832066c4ed49c193fe24344f48be512c510c63de8431032126c63258f1c932725cc12f896284e3192c1388e70930b1864087844a92f70054403494f838207ec3ed4943832e2b6455f8bc9094a072c34c8acb15921abc5d4493f9df600447b4481d80d620743e844318862113a204c40905fa0bdc534492b861a16440ba86d51d29248e4918c0106fa302a491c38306fe331a48dc063046123fe62782f516fa1e2a478cd7f089d1dc60688770905f0bdc417471b9c620c2c38d46e78dce141a466cc43097e2fac1ac48bb84de2c5a45ac27b0c8916e62dc850690f7197431745c585f6171243cc051186515ee291905280a301442bd8203189521d671285f690d717f46694869849a0352433c3e7038d219663f85fd1921218e07d8bae90c30694191485d8daa175c74a485b81ce03b401145b58c6616d242cc4210b7a239242bc7031c812156216844890a707440f6873b832e1cea428c2c9059624fa426c285051d12d648682bf138510fe15f89c08337270c4d989f10336278a21ec4b51f3d0f3e21e843f07c20f3a126c24d0841060e3f78182909701742178374909336241be8d8a908f141428348459d46276a421c5d51071210672c89da907319743178fb30a92176c28e8746906f12ac71348359d4627fa419c5951fd503fe0f680ff03d51ff652687fc8577042c2de82ba905f1d3c47f482d978224fc16089228adf15bc14842658cb60992415c02d1a5120a624f8dac904f1f9415b48258466095a411c81b041920864e885e113fd172632685c8894312842528e631b05207e02e83a2903b3b0c001481b89821d9240cc2c11411205e129820c8be716f434045ef8bde17cc38e47ef8622141c391c7230fdd16d628485b4902b03ac01148118c66)) (q (ReplayFast.packedGroup 6 0x296e106878d1666005421184212146373c6e483e10d42397c68e84430a4238bc0db90bb0c62104c860819c949f220c17e88a69493253c5fd4a4391aa0b3443b4a299b86342c1c18dd6944b0fd422949bf922623b47bc890c8b87273c2e1499b87ea0fcc14c48c980fe01e409840ff81fe266a43fc993059a25ea141cdbf05051d3e16482cb10fd0b3e46482cf0e9d26b6114848e8a1b0a442868298933726b444d499384c224024c3c0e70c3525ee13089b68407080c61e482f809a04c23f9c00906bd13762fe84dc8e071c0c0e5474f8e9e20ba09ac01302691e863d087f28bef14142fb497581e20a621accc4306b1250e01d82ee925b15746d94581838616043a3492b802a0ea248ec3a30751242625f804a91ff426c02842dd8742027c776405185ba21e40288bb08e5f1d8424744c78fca0ae21accbeb06b21cbc26382b891e321bc16688a491b73cdc24748cd8982401209ac011026a1e0244ec6bb1cf9161e0168c168b03140428285cc84bb063c12e446d8b0e11b42c0489183562e0240ac0f3102912ae3c08eec87fb12ac1fe43d3889e0f4c201487597020c8c3288aaa90c7143c880485985f2272a394c72905fa0bdc538485185fe35320aac16102aa0672420c63d01c21ef20aece83108105460ae81510339204631c8810909b412c134825f1239066e01180cf819e066a425c5990531211e579848718ed210e17e8ea2904f13fc1bc47fd9b4236ac1c18cfe84131ff4104450397ba35a227fc4ff0a050f3621583cc873b06d47c2439b873a0e6c7c08187032a2242409c263135520367b683a69013188c7904805862620123d0c2c9057a24b23c5c78b176d149e29387a08ffb1ff46d18d008ffb0df43fe463d8c7a09a483047fd870233ea3fcc2e7050b2d7c142462f844a18ba3ebc30d0f851f2e2d983c48f930674128846e8f8b38f486e81c68e331f1438c890e8f8b0b2c5ea44ef88fe11dc27747bda0b62da219ec33d0dbd1eae1d187a1807e431436f433da18a0cf23c5c26313520afc48043c7878e1e3a295c7330a561d1a3c2c909057e26fa3bac831138627fc431890c8ee3098c4dc41fd8f5607f239dce5920211cae4f782fd12c115ce51485728547150c1514729930e0be44cd471b92ca280c4fd85c513a51c661668a008dcb0ab414a46b190a24132336ce350ce518f6830825f12e918be0f4848e8603197418045e981621dd2184c6510611173e7df872a8b9711dc394424b87ba092a0f0c54303c116f62a1863c845b14943c24099813208b22a1c5cb0035142621583e908ee0de400c847907a112f60e8873a88bf0bec7ba443f85f63daa1e2cf130cd90466627811885c70f947f242b781e23be2127d0e3113a09844d740ff84ce093a00bc29505c60a6200ac0ff002e16cc00a82b700f601dc13642b78dae03fc00b80150dd109b615b8f130bbd060e1368182870b209c0e082b286e70e14372846881ff005c3eb8015802e0c4c0e280ff0b660dcc1e2807d00f601dc05880b30bbe0674069864f108619742a280150a0d0f161b980ff002e16cc18988430cba0714317854509ca141c2b5848f074b141411c437381fe19740e280170a96153427288b481ff0dcc07f87c5002e43c41d2878d078a2e8c7638223009a071421f8373074a02da21fc07b0cd90f1625f82b917d6041c1af4373838a005c18983c500fa01ec03b85df06e609e413b843f0166183c4668e24887f07141e2837300fa03fc5998f5d0e7e3b0c8518d1d0e350dce00b83c500ee071403d85df00fa0c4c2a58fb3100e0ae40698c4304ee0dca1e2c0ff002e0c4c05b83c50a8a23342a390a31dd609dc3e982af0a0e408443a43c5802e3ecc36b82b9188608e42a8885910d10eb600881ee873f08e4170823c86e7389409a435d8aa208e2141c9ed059a242a136c2c919ed060e4fe82cd121904c678986b081ff03fc00b8e9b00f601dc141818309ce1914270848f0bbe0c4c340820d0c5618cc157878d03c60eb405980b1100e193c3208131051e39b41198508830701ec03b8e9b0bbe0c4c2a582151f66201c0f182b701a6193a07fcfe1011e1b5c05b8017062610842de821720b2139c2a38239108e0792047c4eb1071005e00b80ff030601dc03d8e9b1fde085c39f830d09c2139c05980b1041a08dc24781e1045207cc3dd8013011e2132132cec3042d060e81080ff84da01ec03b807d00d6005c13284e709c203fc21184211d3604140c18665041a07440cb835d074a151c2a280b1100e236c621876d0236023c24781e1206e07cc17a801306e608da1aec07700f604147ae835d04660e7c621876b07ce0f9414c439f80ee01ec082839f0a863a1432780eb1f710d765998edb207a3fec409876a830703fc00b8265084209b403b807b1d36041403e84e709c20834569835d074a151c2a280b1100e310c3b6808f091e07840f98013030608cc1b9c2290d560a3a0c1c4e109ce3a6c2a2820d18862b4c21081050a8e1db424783730b6a060c28443739096322a1aec017041a03fc210826d00ee01ec74d81050f1a0d746218bcb1b9d0d767ae8017041a03fc132842104da01dc03d8e9b020a108c2738097073e1f142a18ffb03c2435c72e83f51f7109b607f801704ca108405b8547074a1b5c4058b3d20b23a6c27384e1041a08e462185510eda123c21f81f30012) (ReplayFast.packedGroup 6 0x15da173c01505ce0ad445242e7802a16fc4378ab30a92196c18088a1172a1c3c35c82e704260bd408a8e1d04de09dc68388969567005473a4a95802a37fa543c4bf18f915f62be85c71c3124ae49583a68713175c1c44a7d84c2289a21fc9cb12be226c21f89e08ebf245c130887683ab344c3af81d5082d29e617e88d694e339644fd4a1784c6285a534c6471f45297e6918ded06fe381252dc50f1cc1283e5df8e2693bf294c5518273128d026604c8022937f005436f9137074d204658b8934821315ac08485068b47168c40849238c5a18d430a41f783ee3132398c73106bd20f6491883c90271ed405385c28323204c4e94065874601944df81908ddb1bb442247b78bd61eda411c823042d27763068609032112862508df693b307040268022939f175c27949bf886a0de24c7cea3131d26f61ad881e935b40c481b863c82733a8c09c44d793b6135c544413992c626cc09c89fa9327134477244d789ae134c54349878c9e1b5a496c2330dad24860ce80cf00c504e628b813890f7193c05a485f93f6143c4ff484f845208da41eccaf194e0e045fe480383ba3db23fccec91006095a30dcc670407080c64344bd897a07ca074c0e90c351e5e870834280c7018c3fc439d80fa0e72242c48510f5172e2a185ca838b07143cb47df8036005442f47bb8036005441e47b3803600544274101803600543ef40c38202030a2d2c6490b490d8e0e087b2858f0b1c1b1460f8166183a3d1c1c10f4516d631c85b48ac307043dd4389894e15821b3c05d06cd075e1c481d6923b03bc07480228d7707745f545b7890216dc35d491b8cc21bd247ec3d7207523c671a81e70c7204c230dc1d1032e186a2dcc62b0b7123ae48082cd136d23a64968d56919f193429d489389a2333a444c889119e0bdc449475f9a261b8c3af48db9eae23a4501486783be219a343c1df0ce5125e33981f2892b1a1c24b8d73092a35ba3b7c2fd1fb21dba460c22309151a86107826310790aee35082ba8873108462b8438911b223470b45bd9d8e16f21adcb75013a02841ad477f85f2274a1abc357084516f62de8c4308ea2f821d0c2f714d907de0fb8c3c87371b7c1cd416d81623e2a0a7c3a10efe05b2076c0ed020a053a43cc969141e2572245c48b04a9219e1298672909316f45d14825951e098c51347b98f72099c13488d2903f3b1c01f86e28fcb00b460747d993fe281404d8912833707440cb81c304a2077c111819a8fab01e403f80228fa707440cb89868f73226c13589dc8f4b402c55645bd9d8e310c2de902704a91de66868c668eeb122c37a476f951e0bf44c8475f974607ac829804507450d5e21083e706ae105a350cba310ce0a6211dc6a10475056e28b8ef2829f056c0a7819c8aff128c2bf8e408e9f255c17e88fc8d533b944484687892e128c24c8df4887339cc21c455d9aca15746ed45f79f22280a2b6c5f717010bb64ca82fd1541014e0298f5905da0bac2b68c148cd7002485840a980de02a22fbced10a7916e631986390c7616e22fac2cb11f905560aa84528b87276c4e589e110e2257a2d1c36f0fc90e963af89ad074915be008846a8a4f3f7c2fa8f588a3b178c30a41198cb604642a6443393be26f44f0895f0b46276202fc05f0ef10e963af88da867b1f34400838319590c063a788f085d3005400d87d485ab0afc52a41d5881a10ca025c04b03aa0ad632e80151cea152211dc391033904fe16482bd1241045645382f91131042617485f680970754084846f032a0c4c26f8185031a2fac025865d0b660ad42728015003609ec354864509fe24742a6410983aa042431b85d7022a415c1858ad915ee2bbc09f8383156904fe0358a25000504562758ad30c6e1ee416a87a08213075411d85450e960454084830b027e005400d85450e96174418085d70fb208e414a8505036e246c118801100be0cf209fc65d002a006c2b583a50d5104560ea84e5002a006c26f823b0a8a13ac3a585ed0ba2180c180806b022a1e8408482f50616209402884b50b86256444182611d4504560ea823b00d6139400a801b09be1514275874b0bda174430183010bae197408482f50616260c028851d052a036c08a813f11da258c32b8f46827f273c09f41158d0e378433e870d022a26fa28ec01516761aaa084c1d50476174400a801b0a8a1d2c18085d70429027e084809e867b1dbc7af423b83aa139432e80150036153471790930c8a1474687823b05fe23aa11dc23b0dbe09fc19e451d802a006c0ea84eb0cba153471785d709ca1914849851d0a4e2b7c39f856f061601446438c67096a260c3d0864908d21c346f0806b1a3a334462a88490482256433589aa8adf175c836852784fe0bfc14842d595ae2bec2fe8af6842b15bc28641d5841a07543e9873c80af015c40f41ff835a0b520eac01503aa08540ff854b08420ea45f585210a92196c29382f50ee9149e1d48f6d046e108c52f803f0dbe315c4cd8fb08687058c77c42e790622282109c8a121da229a0eaca4904260bd4267801500d608cc43c820d1a4e10845f582e703aa3172173c45d05cd07564c9897b03aa43ca173c8a51182225a109c23d041a084a04fc09f1e29084e52d85450a8e005485183a91eda297c1c8823700ba0de462b842304261b7c2938fb106860b9c22184150f49297e211899b06ed))))) (q (q (q (ReplayFast.packedGroup 6 0x9c0168bfc86d7069430f434f82f61c346f08a1c865714241f48e2900160034423408d893e02320dcc0c90d4500e65c6837b093e06e4662838106fa13e41958def1a4a00cc78886b307aa0f8c1fb8c111a8e383c708802b0e120cec2aa869506d61a4c377865f077600e4202834f141e37e21bdcd7d198a0df46b78cc507020df45c68cf506f5043e1ac84530896108c1a886590c16043a1acc3f31fd2183430483510a0d0326064835916750cee19d90d4866b164419a448183562b120e1c481038513f600285e884a70014333412b84a624fa069c12b13e1018e0698062893307c424081c108ea246c0f543c78e76263a061c0c31f490f0622a85a4874b13f443a421d862a1f220ffc0051039070e23c83c681ff070c317406d81fe005410e882503fe01b47e082cd1f0640ac6a18fdc843b408407f807b061a0f041d2821d09310f0683483a58b32108c036c06d0b2203fc00a806d14460cd6186851c843b01f4285406d81fe00541e0807700f620947c183350aea0e940ff86a11446087403688310a1e2f1a1e0c0ff002a20941d283350aba15d47c181ff047a0bfc59883c10bc2299a2aed02b01fd0cd607f8015104a3e0c1d2864b03fe0cd418582ff0782299c4c8811d06d209bc14a80db1d4d0f06131850f12de1714509433581fe005451183a503fe07d435082910532032c815823d00f601dc351821d07aa099419a43a581fe40ac07f80150ede209219ac8e907822f1a10ec5b30d01086e0e881970eca1e043e541ff922e098c49e40ff91be03fc3cb88df0436196c8178e79043a098446b81ff066a222a0ffc1ff04360874130862b01fe40bc00d830b202e016c03f86810f2a20c20ffc8df0436196c10e826111ae18a48178e790ca20bd417e82f91116231c79281ff1179087646f821b0cb618a48178e790ca222b451383a505ea087417e8a1312de3c940ff8a08874b086c31580ff205e39e400d83a512de0c2c80b805b00fe1a0440c8830874b086c314862b074a284c17f855d1d4a28222aed02f11be086c32d8a270fee39e21d2d02f115a39e432882e9823a0f0a10dc0ff205e39e432888df0172006c1d28261043625bc2a4855d144e0ba4509811d05ee0f0a2aec3a504c2086c4b7902f1cf20cd617e875e84370c2c1d2826111be03fc05c801b0a92086c50981270669086e81783a504c2237c3538a2701fe02e42a490171d860c2c73c81f5043a086c50f899b0ab90e9646f83a5118e1e6c48e86a711ad24768178e7905f21d7a3cdc3a5118e40bc0d98e790ca2222c08e82f70f36235c454cf7910e21c3410c8de1222208e23cdd02100d643321d2c8df01fe02e400d82ff074a222c3cd82e90f7d1e6e8178e7914f21d7e721875e874b0bfc46f80ff0172006c0938549066b139c27083a485d3139c188830706420ba4427833483ff07fc3af47978036023a369c0f116a91a9e08c8174835b06b470c463b82ca114a2dcc41106b512664cd8df287a341dc10b42598b720962194c6510cae2a22055c1b11e1202aa068cf6d09963e02030cfed0856121c03083d10f36034214ec38d125507360178499040a073479d832884b31b4c210424187ea1e5a10ec2f914f906fe27584228327247421141719d92096445481f2820f041c1594153857e295a056c3f51ebd00f61668966800b00140b18153061a2892002cb8702a62afc11981970d662b6401e86950d4e00bc2a7806b037e02b45f98b9716f209045f684fb1742087414e8005048d054e05686b300d606fc14840ad95a60a344c289cf15922b5c0c98637062218c431d8315156602b42c985950f6a058c0b8815305a22e1a564c98515a62acc4e7863b015a0a340c9831100fa1ed456b49cf930a18dc31883151c56175c0a984f2930b2b3c491cf0f032d217613d85b6870b14145cd86030bda04241c247439e9a1d0a303c5550c0d1f0e627885c8a3b14743e1420b8356195426a820b158924262c88659130922a6270821690a710f426080508f5f129c5b14783959213ca397c42b007d185e3c18c46861f0c3c2238616861f0c3c88e861782321f5c21145e39246203a08cc119061e3fcc28e907108451476627865909c613a428e45c78b8e2e52055c45d01550d9e28b813a829f053c68e41198232273c1b343a98c56448a1b3c50b061e446430c43358c1a18243b3872e82e301fc71441538626214c0254119802a054c1d4830f0231054e187823d15aa05c42238e870a420c3c035800302a63a542e6842282bf356c1be8d5e82a72b540b884471d0e01ac001815f02a601e4290830f189e17ac2f390db06ce06741d1833512110d9e050900c82e3148432d88a9061e313c30c861702e2129c2f18367097e1ebc1d14ad58cb60c3c6278add15aa0d1430b82e90daa2b3256ec30f1722186256ac1630a152b362538ac99d3e012a381c49f0e051fce19f834108ea1fca1acc0c7100d071e1ac81c683ef07dc6334427823e109a124c1d104911fee3fd85e50bce1c740104ac584d20b241914ac381fa423255ec0fd022d2ad628a86708d530b34354464d8c9a194c6bb464d93f619344fe4ab386261cf2499c2c911f225444998edd161528361318a0d0a81225e13185411da239922c1c015148d128e25184a51b8d072625181c90d361c9c2c18fc70aaa36c2437cd9919f20e046ca45778b32) (q (ReplayFast.packedGroup 6 0x43741be8bd080532bf40008b21006600a45a1834108ae2d8419d827280530fe409e82ed17b100060008bdb00022f7c0148383176900a60148bd906560e045e8402987062ed43a98bda80032be41c180ed005200041418af085db0fbc839428386562b92000c02900022bf41418aeb076e1be434f83f107f22d943848b4a850704f4575402995fa2d7457c800101da2ecc0148bb9177a01ac3978238805300a40b0c08d076d03b61c08af880030f5457e8af905060bb4495835500022ee41ed8b3f15f224ac15e8391071e106c0878165189e058403380ec82c30594302400188ae115415e842b21ba1cbc1c88449089600047608b73081e29cc0b082d317550d561c18af8864b116c22c835485db0a0c57c838317790af61c0838317650a0e57c828315e20cac1c08ae485072bf41ea86b3057a0f6c5f18283174d0af609e8b468507001c575427387c62f620e6c5390399095637181f3008a01242fd8356849f0b244a0420b802a0b2415e892883fb01240f1874a83b706bc83c413b8f7a076c11f8254811f108c107808f009e40fc41c808f009e108c12784eb207d023e02788af123206a4211820f18ba0afc1648a0b135e16cc0478a2d03fa133c27184e9041628c43018513027628aa105c1fd099e023c516804f115e246462e82c9135e108c15f8a0b070e285424486cd0e5a143c29e41fd8846246462e82bf1416008451882c9135e0e1c50a82f9011e28b402788af163628aa047c42318ba246416489af041e023a08bc0b90a99013e12a804f002a1ef40fe8919145a045c51784d30d51045e12a804f002a1ef40fe8919059228b444886cb0cfa06ac50f820b022e18bc0e880f708de282a12ac189012a38c41868909084507fe134820a831307f404a8e31031200540ff8947059226920ffc1fd04d207fc4a5884311ed07fe0fe82c90c4d06260c48015153e251417682690592114c6cd82ff0ec907f602789af13d2025471881ff12c2242c0d5801513d61954233870d0e2e1cdc368831f050607f412a89ef0a1e1d142e289e7077a27320ffc9610e560bdc49b89cc831306cc0d5894482a71aec20d40f9819e0a52027c723009e0bd40ff809520561ca411e807b1be6165c2c581e0809f1c8c00a80610a9e40ac0279129064a08640e88335130606244ef901501f220c44a240f981f229547218a5081f303ec1398a6f0a6e2662027d02b0e46018400a804f0fda2692027c7232056260c2a780610ece013c32a84691d461c2c3868de10e6e03e43cc894b124a23dc49883c10a6a440207cc2bf02a625f407c8a40809f013c4a24767a056260c2a787658caa405436786c90e261cdc23389951542218c5354723842e28ac3918a310eca350c81589708ecb24640d582cd057e28bc5058ea120560e1c4b880f914291c8e48c820f0eca0b3415f8a2f1416138c27485b30e451d96267891902320c3411e807b1be615d42c885c7145d0956186890880c302540ee90df102e0952001c00300c10d660018358821f000c08743cd80060f32064c00301910e1600183848ec3000c6a54171800605c202fc00300bd0e2600183888e63000c39841d580060752084c00302111d7e00188228e97000c49040ed800603b20aac00302a908ee001823a8e87000c3d444ab800612aa1e9c00307a504d600181348b03000c2c0473b8006209a067c003019d054600181508e47000c3c844ff800613fa37ac0030f4d182e001860a8c1f000c30746e78006206a355c003100d1a9e001878086c7000c1b145d38006174a199c00306651a8e00186aa881f000c20746a180061db2349c0030ed115a600185688d0f000c3b3466780061d92320c0030ec115ae001856a8c07000c30145cd8006173231fc0030c81141e0018506833b000c0ce4637801611aa318c1951f9118be0d58f488c5709a43b8461f80061d2a2fbc6330e4506e600181b88bd3068468245cf903e24aa189c00b06250c266838fa1061116de1378d06860b0c142c6c221046d153e17f81fe8a6f0474155c6cb0d8e1ae435e89a7055503e63868de10e161af407c907c83ff02542a181fe89b307747b282230261122e1d78db6862b1f4c80b431380322302188c1a50bc23c1c2488eab054214da178c30d14c50bae34385ce85bb3b1c495427f85fe08f402d884f091e163413f8b511df20a5a16ac0030cb61b9c2a442c187c231da142c5211f020b7211ac4a91d8a08f2118c59512e907fe11086f504aa077c31a823514360bc20eccfbb02861d3406d86bd11760a520ccc22105d6063c3a1419783be122a0c4c189059a0b04492418985aa2522002ca95075d000e001819703a20832001c18915960c5416881ff00060c4431f86310626152411c84011c56002c0068285000a000c1fb82948313153c18a8acb00060c440cc8189002a38c440581d9032218f4035807708ee0474118823705ea40dc81840059596000c18a84d9000a0b44788880a800b001449144d98fa200167438003800a01ac001400595c62b62001c005000512de2fe87a0858b0fcc20d892b07260a741f9840b0826104426c82c516b6175c25b8d4b066641bc1d744b787e618dc7f984b689b3277426c45a5898222722aec1c10c8a148c2db857a8a1719544304509802a243a1e5c40b07950f361f0806087970f841e6801907950dee2fb89e0804f) (ReplayFast.packedGroup 6 0xe446738383181a017486d850700a610941b782a90aa6123a029c05d03ea0de427b87030bf2113c20a8742805306f40fa8171037e0f541f080f317d21a7433b86950dde24ac01785450a8e139c0e3822d071a00a452f837d07063452014c0f312560e5427085450a8e139c00a801b00a600a2116c02f17d21a54377869d0cee071c1168cc106fa3362116c02f17d21a54377869d0cee071c34c8725002a006c2988cd90706301402e90db0a0e096427b822d0e0642ac2fc85ab1935071e2aa82a90b4e38ec212832c837b06fc1fa8c0f09d6139c0b881bf01e6151c2a282d5186e0fcc1f08c47187e071c495829d0942005400d85310de61bbc37b87250e6a311c622855515720e0c0de8d6319de08cc0b3805d1a9e436c27d85070a2217e4227832786de09620dec327002a006c2988bf9186a0174119816721b630bc7638ff90a0e06f427d868f0a2212e42fc8c2d089e168c25e42d581e615142a38171037e0fcc25083e107ea0f5427384eb09c2005400d8531168a0b546958d6b1ae635c46b38555018213e4210840507761bcc3928511215617e46b0823302ce16d421842d5988a0df461d4029805224aa029c4110a0e0b5402941c7979e1df2014cb9b072a00a47e840f382e203cc6b480f3037e0fd40b88f0d09d605c40df83d507ea0f841f980f303ea045e25081cb0d2a1bbc60d8cab038e32c2079c4e101e62e6c2758c67022e196c05c8171166606fc1f983f503ea00541b18be90d2a1bbc668837d07060d641ba8e69180630841ab842521a90dd61ea8d1f1c0230ac1ab80c1084a110c1dc8ff9080a3f421acc3e11bf60d6468c436389c203cc5cd84eb18ce045c32d80b902e22ccc0df80151af60df46ba83e10a060d661ab84431ff2067473f435780ba113c1ba83990e8503ce63384eb01721e340df83e1084209345e590bb031a06140ca875f02e23b2471680f30f8d0c9603f8036833b110c86590c1036e10bc0ce41fd80361cfa0e3c0c10aaa064e5e783ba82e305c42a28547002a139c2708401001a3b0c00d8239032615ac0ac8325091e141428341938a7e38ac14a4171a11233320acc39f0d4503ce27384eb09c2310c495878d08461084079876b038e18c402481710aa2372418b8233193103ce21183e118ae39b4884405f89d6139c27080150036108c21083e707f6017c01880e9036e03cc075814d0cf23fe424b414d81d600c4143805b046e20544338045808a07f2079c03103c6042c71e86930389017e21183e7084228ec00d823d0472017c0db8b8301e603ac17f886703e61b7c3c7813480bf05340ac81930d4e017c11186e103e5064e0a681590d4e064a1aac23909c2129c3fe8d1b01aa02e42a386871d090d4e1359002868b099c4bd409f813e24aa192c2af04190c4604480aa83b702240ed42ed802a006c32242d3847e083c330400180020c42162c0010d190b060008fc2814b0004052428380023d9a0c0c001030109b6136882b1aa509b6017802b1a6109460e2826c849709441b141618d4e07c2076c3950339014e2f68b9b0e86113a014c7431ff1007e2538687091d0006573800115c2014c5784001800200a4575400184962b6c00083e515ce007c578800302c100a600f8029006620dc000402995b600a41ec801f15ce2aec0b18af08053000401490ad01da2aec1458ad080531be4378869f0dba0c94563828315ea0d8401442838002129c2eb8e9f15f22b040fa802f1df9007e160892b058a007c160800105da0e3c1ac401f85a641fc1a283530886111416982c105060cdc00f800108aa0dfc1c18bd716a60e342158bcd17ce2a0c1b0838917e90d4e141800108ae11545428339218d0d1649582c085db007c141837f07062f5a169c001051a08f2162c283003e0e0c5f742c1803e0a0c1c18bde8507000429f8bbd05062f1215ec4a70a8e173432084f085070a0c4958bb48507007c15e8bb500020e3c1f98b5b0666182442a40299fe22bd200fc00100522c0c00f8345163103b62af80c5077d007e0008b21165a2ca4162837d163e00a458183fb08aa03b420d8b110f8a0ce400f4029965200a41f98000805300a4594424b8a7e0002014c00100520ff458c402980520f6459280010aca2cb41be8b1f18f610ac1a9801908921034306873a805300a458c8b2d06fa2c7c076cb210002115c22a892b153610b45ad838f0665014e162800080530ff4000c001156e00a45c68053169600a4788802915fa115c12590b280a71acc014caf115b6014c01480ed02c7058c1fa81b881db058455d8afd08ae0f740768aeb04970cec560416195f20df4572405380022c640298b0300022cb457e83dd06fa2c7c22b80ed164a0cec58240ed88ae11541f0842b1535014e0008b2d160a03b4592805306fa2c7a029c3ed085614cc02940ed805e00045968afd07ae0582029c001162a0fb422b845508561cbc86e8b0900a62c341698a728053000457e8b2117b603b41258bd900522ed41ee8c6d1685092e1eb8b8d176903b65ed800116422bf40768bb504962f641db86f90d3e3c441ff8b430e122d82125cbdb00022c840768bb500660fa41a040ed97b62bf45ef800116422d841258bd9050603b41be8bd11fda121c59d82c085070df45e88273885639b41e58472849700bc0b040ed826e058c0b38b43175a17f41258b9307c2))) (q (q (ReplayFast.packedGroup 6 0x46c0c6812d0126230c06c89ad18d501d6712873c80733b1423e84771cbe207c89b86910e660a6421e8217002a00cc035873d0e320a5403a8277007231bc426862b0c7a29a40c840398a1e0dec01c407580ea177c0a840478326011c0dd83f1027a3362136c26d1d0d06ee0238cde8327102c1f187f2808f064c0238f110479011e0c98f11027a09d419f8475068200241af840b08222e6c13f8d19070237ec0238397037509fe0c98f11027a09d419f8475068200241af840b08222e6c1ca8393037706ec305815483270fc462083f107c6335429f83d507f20fc46708c25005603042aa87091f9a1a542df86ef032506ee6908e09070206ec701426d895212fc200824b001210647e842598a52040e081898684ab18f47539030849713c400f84ec845b051c46c421b80663eb20edcf81073507562f7861e838f04740c086c105bd070e09a81f0837f2e2c1dd41bd8f5e007c23041b9803e0af2032c18f00c9058e018863f13b10536185901700b601fc34040ab815604e410b4147859a4092055c139002a006c41c873d015604e47d988c9202d02ae39e813920de3c9400a8301028e10f447580890616405c02d823700d63bec2a48643030621fc05541478e7a079c00a801b061608dc111885b051e09e43ea90168273007c0a6830b028e04e4566829882bf0b2c1668912829b06e40a3801f0272012c260830f029a06f40b181e702be088c192824a82bf19743b1815f1665058e2d9801f02c616920dec14d09ca007c09c804b002a006c322827b0ab906e627281390096005400d830f030a053437488b502c716cc272865d0982005400d87630bda2ccc084815f80ae40a20a6c4e50cba051c00f81390096130400a801b03da15ec466822506161bd4247414782720c5402541399c564224761907e8257249c25a412581fa0eca083c1e3020d045e00f854a820b1b5430f40f3805202cc00a80f3002e0834277818b054a02c459b806b2072045c31a863900fa01ec03b892b0a5a0494818884d0c7a195c5c7870d1bc204ac33a8e15028e046c09d80db0d5604141e983c9079d04ae10682f5046e2b7c3ff81311916338425b8cde824b00a4495852d01e6005c03e807700f62cdc81c812505ea08dc17a863902620a4403189c718d50496014892b0a5a01f400a8017041a133c02881388053005c81c8015167a1b5c4958761041a13cc237823d04720bfc17a82191306083428980510052195c234870b0d7a20c43d0805910e20b0472282a112b5016648282bf137500a64c18963096a27fc1b689d0802f2e640928b890382045c25d892b0a4a0e3c00b86d700523a2c38e8868805315bc0f94017838202cc00b86ab0d4e1b9c081864e802f02cc4958525071e40ac09280f31712070425d8639031a016403d868103e6004c00b866b029a0a4417f860f038209540b181c30e39005e31c81c1024a01640799039002a40ac495807b0d02063408d806b071e2e2408b8513099e0a6414a801705ea0bfc2b8855318ea105c2df841b07aa04ac0af802919223f342c38f0c82bf260c00a815f1f1a1e942c181718a1e3bc450b415f85ea40dc0a58b4d0a1e055e44b8978829700544c082bf11f504ae1368c5d18de3a8c2c18c3118e2143c2bf4125a0562e6400a84ef097607bc0088125016611aa092c639002a13cc25d85a504de07bc008804920a62e943b984ef0a5e002404b9039016a086c035823702360bd44d68c5d1d460054637893310bd045e76184a90c72005435286d7022e08e428081e4822f00543528ec3046a0bfc106812b047103ce00a848c81db0044417409f86e224aa02bd08b002a006c41c892b013e151402b8ec309ca121432e80150036187c2e885ed00a6207c1d1818f030e12ac02540d983ce1f2a04fc09f0d6603640ab814b009600ec621841301d9036604f86b30372106401d804a813f027c32e80150832001401d854901733b0c025409f802a3c4404f8013167637447de865d002602e42838015003600340928485061e15245cd84e51fa617b402580d90212212204fc09f1e22197400a801b1ba202e428380f3003e137c2728e7f1fa22e6c02581d5070a2122079c65d013e37442a4409f809a027c20d40b98c6616c4398405f9442076c46840538a0e17b439d402982be356200fc4eb02e200a40798355003e00a4620401f8052337c0298029184a017c0fa84eb022e02e407984e1094a2fa434c8725003e06fc1ea802906fa139c1718cd50d2a1bbc035801500363f540608611026e068421084050e3e0ee42ad811f0e2a1c1c380827f0d161c2c0a28eb312ed007e00a801b0a62007a08bc02918d5007e2fc865b003e13dc28840f380a600a40b884eb01e6100c21140f38052333402f80f306fa00a427384eb09c2005400d85470a8a15a42478421081a13fc66140f38052337a02fc02902e232b2029c17100be012a014c171037e0fd40148c1b03ea05c40df83d507c20fcc0de802909d60fd40158116805306fc1fa80291852014c1c18bf680a706fc1fa8029037a005407981c7185224ac1c8802f0a8a151c27384eb003614c402e90db0a0e0c9c02941c7837e0fd40148c1f06fa30a2014c1bf07e600a40e38ce706fa33220e3c1bf07aa0f841f980f3037a00bc0fa801512562fa40148cdb0d2a1bbc2a2854709ce13ac270801b0a62) (ReplayFast.packedGroup 6 0x12020b6c01502d9056e131815a847f148c3fc421583aa085430f41b9859e1ed20d3c14113f905a64048c08828305044b38169140a069c4ea81b91402178417d8a5a837305044b381a713aa04740b48a0505f6192400a83c31149069e0d38169028206e44528015010d06e64db8169140a05044b38089068a3df20d3c169140a05044b3808705fa005445281b91d4505a611f81691402069c1318937136d069e0b4814112ce069c11f82551c920e9212ac0250e7908fe11f89ed13aa05044b38eb1122108fe4ea814112ce04740b4864d05ee3a9c114c0db061a212a0b4c65b0282259c3f1891102d227b475889d5064217ac342859702f61cf42668229100905ee32b8f4482d3195c00a88a50282259c0b482f5060e0ba44ea41698cae196c0a08967034e15dc2cc89f9064211a414989d4828305ec1878141136e05a47514141836605ec0a08a01061e1684502417b8282280447382630bfe26da0a0c30f002a22940a0834502d202ac41841698fc60bd48748199164609f404e87d502d105060558e5882271c3c386867d1bc2044c0bd814083af377c1a78eb28373028c47385230b5e021c00a88a5068a28144b382fd13fa20c4796873d13aa09dc17f8198810f2804502850f010d069606f8fd6810f28044b38a0513fa0bf40d29009106217144fc873d077a2752042c695010e021432f419f8b12164c0f041918532003c6f9418996160bf47a88462824f049c13b875081e303c41ce4025861a406401284cd0b76075a0aac50f1de104fe2a281b8817b268c16688fa806b0ebc633400f8062000401a800f0016002440a885b2042114c3fe4017905a364a000c009001e002c42d8815006a00c406d8001002a08f436b8287051a005c0fa8b01027e1ba42794017847a0bfc17a86d7002a005c05e863d03220474818865704a902f61068217098207cc3748029825a11aa00bc23d061a0bfc05b86d720aa02540cf80bd0052083410b80171dbe08940c4815501a9062610b84230e3a106c2ec86a08053025405b87210312426c014825a831308fc0c486d713823acc38786fb04ea1ccc20d83511dbe105c10c83b10b860ce41ef42598d8a096446d400180620024005800f102a000411e828704fd0966129845f12ca09ac4414253913209ac4e941439b7a0bfc4a1400180120a8401882530b5200040dd413f83ea0962000c0090542003c005885b0d8a00c406d813f000209ac8108143057e26041548a60828723ec154895480030c6c36282ad10e621f443690211102000429a8142855b1b1415f888720422314154ceef08bd04fe522826b0fe1016609f805881ab346c54380d4854b1cf402142a18012003c005885b102a00d4018804b04ca08f4810828704fe096484d8d13107209d213fce3d083509d639e80430865099600f821684bb10d406a425991fe2c02129c2d1042e083426081f28497042411c42478a46147c29083ad1f0d05ce025894f17f6323c123823318fe30cc0b98c81005e127400a8531192217f40e7869b0d321c9c392837d215632142388c8b065e1cbc6118584848f253c5fd804b0982007c00a8ff9190e0b740f741f79a2619b45d141a1a0a2088412e419384b211ba086c9fb206a20c205ac253016903e631288ce81c7129c12540d7842e007c2eb84a71465031e0fb81730ef102f671e86e9083900ae15f88bc802700342008c330056305c2518c910026426c0fa8b2b0d361c9c34a86ef005a02f40e884cf01c6031c05e86110342320463980d7191215542d3871f1626181a063c557048e3f8c1da402b898206f41ea800d210e305c6e080d70529008e0c281730046065407c8265018e00ac08681730046064a132c2ad02e6008c14a410d8092130400f841f03e100ae2df80c702e6008c0ca8185052a0a6415680cf06160bfc18688c31fbe154c22987e9182e114c086802b1ab904366ae8fcd1bb1031e0b980230092130406386e503e1031e0b98023032a061400f80c7021a077414a80cf032504360b98264818f05cc01184c1018e05cc011804903ba043414a40c7830a0634063426d8982092a132c023030a063426080c78dca199a011c265004600c40248e2b098207c41588eed0bba08f451483f50c1618ea011c049018e09947158eed0382008c111823900ba43841fa837684cb007c0638049032a06140e0887b03770ebc643419398ea230a0b9c4c103790566166894682a300bc3f2402d805a00ac61b414f8116071a096c47f08ee092a094cec3095205cc713800b001a003c094853f04da15142a3814f003e08f411c812d02a212142f685ce82a3053c3198e9f04b6065415c81590529053e30f8641049504b6172861f0e0904a62548ec3075e24ac04b812909de159c3c486371c4d04a609484e3075e03cc49584a91c4e003c0058009025a0d7c89b80538bb21744029412da15e04a62548a328073235446b88d10252222a019c7d30d86096a002cb8d007200cc41b8ec3008e1acc7888ec507c611dc002812d0c6618d483787ad075e10e485a830b029d04b621b8755216900160238ec3006620dc01c8ec508ee397c04987490a963ecc002892b074606544724093875e333201ccb8d191609947618ec508fa11e478883e3171a1acc019883700d6011c03e8077199a02c449580391f62005421e80750f5a184c21d87930f6a)) (q (ReplayFast.packedGroup 6 0x8f208cc955141a247a089c49f10ad00b60168d2a820f06f42eb84c1020e08342794107837a1304083410d88e639b2001c3eb0005001e0038c88804b02a408680250226077449b85bd044a1e8c23c811882270094086830d1ff6147411e8237025a050c56f4025821a044c08f830d0a3a08f411b812d004a2b7a08fc113021a13040f98049061a14741d48bcb0c31044e054810d03ba24dc0898c7502330c342864113866a0436054856709e604648358465061a266c14c8291019619ac776800f0ce502a600a80a903f9041e29f804a815302a4062c129009502a681084c1037a007c1878545002a3fe4776879d1df20c3414c40898a8a005400d810480ab0f74610404f80aa265c54f804f11ba022409d81a31e5602a2044c089024601544cb804f11ba1ecc4a387ed024a16cc0868387208229b417b811d02422a9432c830d0b22030c30a4089809e237402a89970346251c0898aa3018a1b2c35c8089023e049a044c1131546031436586b90d9e2a944a3804f11ba01544cb81a3023e0c340838a5301f602240c0411382260cd455241138bf22a7c552805521ed0316328804f11ba01544cb81a306d605dc18f903f029a2a9202ac947061e2a94325804f11ba04c40388a9f171e0154387808f0cfa18bc0a98a52809f0314027902b1349013e4a382c9059a1fb40388aa3153e0314552864b009e251c73d87170da240ac1c3899714da2c2c09b8871023a2a641218668818b251c3d9811305921fb41668071018a2a8a089c30f132e251c0d58a9f0cae11a4418870f05ea0bdc11e8a6d00d6044c06d82f10b3a2a8c1638a5281e306ac078414d926e0e8209bcf791a861c2c35e87ed1c7a36f41378b1714d904c646e82670592396454f412780de0a82083c107004a29b2083c30f132e251c17b8137032216445518e43153d02260bc817d11ba0224047808b15263d8c5368f6d03a23b1c10c8107132e0a6c17b87ed055639c48078aa5066a2a8a083c107061e2a9432582f905560c7a092c0890116023c4018a92823f047408f8a6d153a0bfc1de90c50b6e294a091c159154504860d785e109120a0c363410d8f660b241668071154634bc7b28eb9044a1c72083c7b30fda251c16482cd00e22a8c2d9814c8203056c4d940fd8842011c5bf40ef8d6620cc14c40c38bce179438e87ac81473a7c73e865d10ba0bb43b140a187e2114a049c06d13c2276c0508ef510b220c203cc5f511d901c64878071138a03ec0498bb701462ebc4874071812627ec418871913f6024c07e896500e216cc75182d10012405c03f80790f95024e07e896501de028c03882f913a6024c0938277136a0b44895821900e2228c04480ef0146243c4fd81ad0e161ab412482ee8127243c4e280fb176e028c17c89d30c9603f44b280ef012601c4451908d1eb619ec16882610d6e1bf40cc8b23044225b40618527032a16f4319841713e503f605182fd012627ac487807111461d5c4fd40ef814601c4451890f0352024c4f582f506160bfc4b289d30c96038479a811d0bc2117c2ac8491034e062410c8683176e0b4476385b313ca022c14140a394060c3c4b2890f012627ac4fd8eb102f6274c0128bb68127024c5018071114627ec0d88e190e1a1c5c6f086d101de259445889d301462c2c4fb895305a103be03883af114627ec0d8809314063864387867d121e18bc66689c507ea0fcc18590eb04ee1dfc64c409380e2024c4fd80ef0b1e111c4b2844113ee047c4b280711146195c1e182f50f6e40d2077c0710e3206ea051c0711146280c17e8137023e028c7da86830d7a1c0489789e5014214b47638ef504323e3a038c0ef00e203f418189ea81df03bc4b280fd0a1206ac50189fb1ef2350c3868bb71bc204044fb83bd13a61c6c3bb855906d2126c0d241019ef21c2c38082fd0c9606ac7038f950702387a038c0ef12ca01c44fd8a711d461c645db82f5206a0bf41778dbd0b6609dc7b08ef71406169487740f185fa04942cf83811e3d01c607e89eb13f601c422089f701de259432b85091d4203f44f58599061a0a4c4e98937136a047c38786b90cfa1c5c0d580f1062e040406d829704de09dc4e282c5048a0a9a080c5090bd2041c3ae40f18cae08a43ac407181de25944fd8ea10e2e1b44501817701fa2edc17e870d1bc214240d5844f077a274c38d87771b7615641b4849b00e103be18780f113a6040407e89eb021a06d403e8123167a38c40b580ef0cdd043650185e10c9603f44f585090356110c4fd89f7024210a44f280971c6103c607e80f113d503f64fd85090cae04345db902b12ca3ac474c89d30e1e1c2c6de86ff0e0203f44f9410d8a1206ac8158965021a03846a181d71caa280c083c06b138a2cf468840fd8a1203f432b8eb1020e18744e989f7077a2eda092c1251615028e05182d10c964322004c0090022079c09842bd81362a2a15cc3330b350ac61a9888e855b22ac50c826111950676211834b033a100a154c233053105261668a8c818b40e43fd40c39e2e101c06280c2825f01bc0aa41258292387a083c4270c42049205dc2ff04ee167405d8107006204bc67483c4854305dc17e8f52840b31bc1028c44824f0bfc093428d801223c2142c01f050909fe31485f6832f00240cb41ff859207fa13ec01f02e903b600480ec84eb00bc78642558caa) (ReplayFast.packedGroup 6 0x4c1618a611a862602027c4ef0ade3bb2026c029012200a40fa801509de03cc0288e7d174612ac2d9892b0bb20192014c01503ea00348158719002600a46a189a30c7a026a014cab1147a097c04d4013802a23ec6a18954801b0034027804d13fe021c00989511eda2a2c0e881fe8027003402689ff12a20b240278269002640ac4c18029152d021e006804d13fe013c4a882550d9a1cb40098a3900321502026c00d009e40ac00a804d12c60bf4043809510be040204ac00d205601344b1808702ee1b2439b82fd009e02544a9874513e9025604a8087001a01348158963009e20844e88ed704323b1c07e4095801a40ac0268963010e05dc36386bd009e260c00a903111c627447918219047201ac0aa4087801a01343ed801301de005409585b3010e40c4004810308de1ba40f482790c9e05bc005822f0cda1d1c0bc4087801a40ac02689630026013c00a8b0b0d9a1cb442f80190a790136027902b130609a40268087059223e417e8168810f09a4102856c809b143c02740298a2a074c00cc4cf0121004e815804f001a004c0c18015003209a44b1808702ee1b2c36687410e5a276c0bd85c90a1e03e200cc1831306005400c81d302f6135a00cc98303062e0431185130a2e006451b8ef71dbe29dc10c8ed7133d00660c182011326276a009c18313fe268455782690402142a006c04f2056260c00a800d12a2004c51c87a50a2e02545578217059a0b5a009c00d12a20184009802914b90036027902b001a23e400c8061002625fc014c217041a0afc0ef8023006d006681588f9130600544b98f8d0a2e00644cf821700d2133c4bf82bf03a5006647c82cd0ce1003602780950026085c74d820d098200a40f9804d001a00642f98420809b013c04a80130052056417f820d042e130474d864f04721b7c17a902b130603bc07186470a1e08240ec8a168053085c0088029041a078c332804d0092085c815898300d602cc35580f3025a24ac0b6823b1cbe365c099817080270184332800f841a077c10b84c100c2150c4c480f301c6108c00788150025025610b8e9b041a01a404a818d030a065402486e710f618fc067819f0529025610b80f3041a3a6c27184e9006e0044026809500a605b204ac23d05fe083401b804d03be085c11c80f3137d00de034821701e6083474d84e309d240ac07781f3012a078476f819f0b5a003c006828105220a5411980eb019a15cc2f6844d01aa445a007c0ef05d6193c007803680d3083474d821709d203bc00a85b303c601a2027c0ef002a1f7c556894d01ba085c106804f059a291c55585b303c613a4034c1030dd2079413c864f167a05bc115809f00d1013e00a902b133a0bf410681d1042e03cc4a687df02ee1b2c36786c70d721a2435e802301922aac04b8a591f4a2a9c02781d514e9013e08e84630832013a04bc387012e1ba2064c01502ee1b1c35e82fd129a16fc23d84211b7a032206ec015155a40ac4ce894d130601c416481770d8e1af406e8a35002a40ac4ce88e314ea3c8c10c82dc81bb0054815899d155a253403882c902ee1b1c35e86cb0cfa03c45548abd154e18bc52c83bd019338f404bc8bb14e9024604b8091019217540c940c9812e02440fd821701de005406482a301ba437c2e5852a81bb085c077809103f6025c06e80c9a026057204bc217002a02440fd80710312025c06480ed01c21e842878c6e81c3175407040ed8312085c04881fb012e032400a82a30f1603862d984f508de03b44c340c9802a01c46478c5d0a1e18aa04bc0910a86437c2e5835b0c5a130c3a390a48123085c07781c101222e2401d84cb17461dec6898413044a3a2c0b58747095902460c48111012202540779013042e40ac06480e10b52025a048c0ef0222404c10b902b031202440f781ed00922e9404bc409087a2112048c189022203bc8098091205624ac04b80c9174a102442988448123131423f80ef202600540f58e83009224ac89c8d93191602cc11d4069812201a20b7c7cb026e00da088c0dd031240ac10b8095019203842d480ef002a10f411c85dd00e208642e187cd187214e440087cd125644e440f833d070610945128fe9085637d46f5833b1a750386077892b0d56207c7638133043208cc21e88128193070481581850dae012403d80770c9e1f2c24c80c9019e24b414740dd842e037400a90310cae40ac42680ef00da1fac0008da5022203dc88b83f502dd037600a8217109a40ac31e80ef00da06242df884101c203742ca8495173a05bc22783e1084a069466b8cb706c232aa0d2c6070e72434a0c4c591061e0c340c8830d02fb266c88e417981e61cca087c2bf142103f672c890d02f2278a077c129087a04a429f80fd0e661acc07783f116aa043a077c0fd025214fc39987ad066e085c359892b000a011c89b8365002a01c43098c8b02fa301c077829516aa214417a826f19be217c2878969106a275c13182d91cde31020bec7a10256143c32381b306e503f60948217084603f41f8873d191505ee26884d5034d05e60d58ab482d703fc86f415b853208dc2c080e282b3313c0a9c64f04790536254826c8287152c108900100e104f6668886b193104ee72882b8826f003c0e24131835603ec7a58308824b2644135888a8247001462d8cdd07e20cac09e8cd6824309d4720411f8436)))) (q (q (ReplayFast.packedGroup 6 0xbc01b8a8f00521af43638e71008a08940208012805300ac13587b900da00ec0148817008900a600d806d0f7200ac13580290076007400c802f006e2a3c01980459eca2f1a019c5e1043208cc79182db132209bc019828e807700ac00e801904d600dc54785e1005e01b402282df04323b1c540808b00da1ee4015801d003209ac0178037151e178402281af0c960c7c367803b00250116015826b003a0064017811d13220c2c245403b83020b7c07d82191eca292a014c02b04d601b43dc81af003a00640178037151e178480b812500520114525803b023a192c41f883b03ea004c5e380fb063e340c67580a50d9e02fc7db80df010a0602022c1dd10063d941598a81043203dc0a74041978e05246978eb90e3900ee037802a806f0c3411e830f007500be17c82f7151e0c3c4c8402b80da00ac47188c6805700ac092803711a600bc035804102aa235a020c02f005600ee3dc803b0b2e16441e8403b861a0a640008fac805f00bc81088d6805f00ac092803711522342015c7b900da006c017802b118d00be2d4807f005d00ae18788d705f21784469850f002600dc3dc806d0076000407382eb0c72136401589b080770c3c46b82f90bc20c2c00988d30caa00dc3dc806d16aa0a3c2ba826f0c0209c43a682bf0d7a22f416d82191ec900de0d58012805f088417f80d3032e0262014c26f05ee04748228faa803b0bfc2c6806c803309ac5334013927a09ac43b400f80aa334a006c00d0012003c0098009018e0024009801518ce006406b80708027002405b800919a601ec03e802900ee30f40178cd1003a319c7338013199600dc610828718f202340208b071f9e16fc2128405021a0de401d812d03f6050a01bc555005e030404681bf0081004e0048012805300241eb83dd19963694610401d99a2334c252802f193204f40e7869b0e4e23f4665801d07aa0f742578c20803b129401781cf0d361c9c47e8ccb06fa32fc36c875b08da333423885bf15e6044c09688928033041c80040139cce09cc666400f800a32a2006c0b7001300247f98009061a40ac0c8817d0013003c004823d00f608dc059800d12563db40ef819b09fa0a3a006c00f001208f403b8237016602c4495800d041a03cc260815b016a058c02287aa801b085c004c01d012240ac009800911da00340148653003203cc5c78ef70e1a1ed439b8878803325a44c180150c7a16844ac40098032133c004401981220072004c013003240ac4c18029001a00243da88e3137218ac1b340098026006400e800f0052003444b89b9009e313c2d9800902061ba413c81528033003417e8f790e221cb4815801d130600a4329850f200e188c00c853a803b004c0068141001e00a4815801d12261f640af8e43172a18ac3da870f033219f435c874104ee04c44e4401d802600340a0800f2056005400e87b505fa23b404d82cd172a18f438781990cfa1ae43a082770262256a00ec013001a050481580151c8623b46a189031d46213401b801d00c500de006902b00260162007c2f52056260c007800d0052004c17f80371f3a013202cc9830282390c45488ec801f00dc17a8013001a003c02c8912801f00dc17a8029001a085c267889700ca28fc4ab8061117e003a032c217099e00dc815898305ea003400a8e43023201840fc800e809b018c0268a7f1c8624e2031c90500b3390c0a0404d809a26346a1822d1d4601847fb404d9c8623cc6a181471d4601841318914806f40ac4c182ff05ea00a4006804d00c6350c751826311520164034820d006e245415f8a0680b3003417a804d00c63a8c8158983115200a4131820f1a860bfc00980ef135601642d9800902061ba413c864f131205ba031c04d2056260c17f82f5001a00a400980631f3a2572031c2f500520034815821700d208342678037112e25ac14f88ee809b0bd40148013001a40ac0268969042e0834267803702ad013e3d08830809b0bd4014800d009a013c10b8069041a133c44b8037021e247a01bc21701e6077c76f892d006d013e17a804d05fe003401480130fce1e844eb85b3106a18ac00481030dd209bc13c82d90c9e3bba026c831001900a6009800d20560054038898300520bd417f804d00d2018c0278955053e2982031c14b1061013e00a8d4311522912026c983002a20c405e804d1152005449a8e4314f5013600a89551c862ac2014c013002a01c4627823d016202cc03d8077046e085c10684c10052153c05d856100c6041c148402980260054038820d042e130411e823700ee01ec05980b100d6003432b902b1306262c3b9846910621c346f08029015e02f4030814502361582014c20d042e08dc62780690ba60852009c04f0052003400986572056260c23488310e161af4026404f8052004c815801513162e6477b404d8a8607d400a820b0e320b242d9800911f6255408186e9174a09bc408402984d2003472c8013125614b477b8269001a40ac3e78ea280270034009862720560034009802904d20b2c164874f1d4500a6009800d205600a413482c9009a247c42188ee809b00a400982692056260c0fa800d0a2e2e7c75187a10f9e16cc17f827705de16940484029802609a400680130ca640ac4c184690e2e1b445c04013809a02cc0c2800d002a00a432b902b130607d404884690e1e19f4027846f0416) (q (ReplayFast.packedGroup 6 0xdc00e8f6d00c207ec31a825b031e061c1a48257032a08740388c870f0a026409586b50ca61bac7d3401d80c2000401b8073005e0fdc3d883a7003900be0398049006e00ba024c8e301120004030804900e6164c2b1863502762e14041408980c200042f8808b0996020e29f801c80e70004763822500e603440454073806e0112024c0610f810006039803700c21f5c0578733087a01c40418291053209bc06d8001019607dc33687750ce6088402480bb1fbe02940448231222d02267838088810700dc030843d00e21f5c05782ff061602ec0448983006e01c4454808c80e700dc03f80610fae02bc39987ad062607ec12b825b034201c410c8083032a027405d846f0bc201cc17a830b0112260c0e3887101f6270a039c291026e0a62030c07300c20a1c11b807300c20a1c14580370446088409b828d03161432030c061015a08cc0838298815b01cc2bc803705320c340578ec7006e24ac1018cd10a1e01c2046c26b00a9018601b810705320c3405782f516aa16a4039826f130601fc11c8219011a09a413380610bc20b6c1648226811b260c01b8071011200dc05d887100aa00dc05d812f00e101ce0398107052901ce083808d00e60a44119830b00ee3b1c00080370b7e03d41ea8da5074e186c66981c9187902362c8830d052101ce71582390432405c2d480db006e01cc02880b680e708e411190170b52000406c8072811309ac0324073a13617743358073213613040b081350c3e0fd412e40378cba12140188057056a13940448545006e1744094861f011a012c03e82390446089408490170166000406c8073038500de0188057056a1514083808909ca121432e85d10252187c01b807d049500f6371803c80731cf417a8ea50371007e71580391c5602b400f8e2b0096108c07484c1084201cc05a80110d26042c0f840ad803e343c68d80c109be13940258139048e02b402940c19476346a016c15104ea00b201ac82918de304c6308c7102420df434a8c6718ca1bbc02283cd002a31a422780c121c9003600680348077003401d40bf801a0ab200dc01b018502f6006819c8177003412940b7801a0962029c01b00a502d600682b68167006c3f040b1801a0ac2057c00d11b5029e0068240814b003422e409f801a223204dc00d0425026600687f4812f00345274095801a0452049c00d060102460068888811b006c3f7408b80361d1a043c00d066102160068ef881030034473407f801a039203ec01b0bd901ee00682d080f300344704077801a2cea039c00d036d01b6006889e80d3003444a4065801a220a030c00d1195017e006889880bb0034442405b801a22e202cc00d1165015600688a0809f003445b404d801a229a017c00d0755006e006801a801308f40048c9f193230d46508c5f000a324c0e6837d192a0a7464b4009801200bc64c80570479002664c802f047a3b0c649805b194204b461a800906fa327464b90db1fda0d0c72f813f19363064212833b194500be0228c98802b00540838174802b05d41878015061a047c012804a804300bc010801313b624ec1648c5c8043004c72c804d005e00c43588089004101360178013009e01540068657009a00bc009865d0b66016409c85db0b2a3a8c20d82f91b7a24bc16489ca80b3004c72c40558026003432b804d108600bc37688f505923962027c6b11cb1013646b802f13c206bc0098941049e120c191817f0cfd00be017827d009a2a4400982bd128100be027864b009a00bc00a801300aa01ac02c88e31cb2004c02f4059809e0164026802f0026018417c805c80c3192c026802f003e07d42988013063a367464f8d510d8e124c03986970cc6136c25984b10582017672c8a6480b309f4026802f00260c2c1e3405584fa01340178013202e0f1a027c04d005e005400982fd1616350c367851b11a1013600f85310f7620e2014c029008b00241d74041a1b2029a01ec92b0063152c083803d053200f411e854b002a01046548045048237f402e8030808b00541208e0a806300c400a813901010106715854a807b3334668803d0466059c00a8ff90a96045c002804b09823bb40f890931d8e4274126403d8a96300c1c19089195100ee75188a08073424c00f804b09ca2ccc0514037803e012c3c18e7d0cba1322019c079059200f2017c82d0d6200bc3cf80150026290c1948ff506223a8c035901c805f007c697402b80262112014c01318cd007636d8012803300041284013801a004c1328019005207ec0368d270432088400e843f1c5a061c0c7801b00961b0c185834716a900a6036801304ca00642e58e2d032a006c0258051025212a448384c71d5e321a00ec06d002600642918f4f018a203a00cc01300da00a400c801c805300ac009826500521ac40178107084600cc1338d430da6257a019c5f911361b4c01c402f8bf2004c132854b00521ac40368523125610f4049402b8026099401788d08053004c036865d1d7a01b4009852304ca006c26f84e50c3e041413f801d005202ac019802b005d00ce44d82c910ed00be13389da8057004c132826712be3cb44e54029802601b4291861f0036139426f85ed020a00a420c89bd12562cca014c65d212e112451480571c950076009826513c2099c46b40198a46203c08380248027006c03687b9005606bc135801d0032) (ReplayFast.packedGroup 5 0xdc00a8265003a00e432e80272026005a01cc6bf006500de019838d0a9500ae132802a806b0c2c21e803305ea00d4290880f014100d61328015180e322c29f803519c200040d385c1024500d601d8ea300de258a019c01506b9008e0258129006100667c081e9173602f200ac01500ae19742a680150032139413286350a46028c05c4019856a005600c800518c2006400a80050096130407180230156108c1ea8c3118de0df46358c65010e00d2011cc5d0033001402580150982099400e8107003208fc11982211dd6143200cc265003a148c3ce8015020e001402580230156006415780850529006600a80050062041c132801d0a461e7402581e700320aa416e4023800a012c132801d03ce148c3ce8015020e008c1268c8a804700742de85b90466006414c4015800a012c1328023002600cc00a80028067344c152401584ca008c00e85230f3a3ecc002804b03ce0064837801500d602ac0c18033007210f42ce8dbb00c5009e809802080473ecc83780050096108c00a826500461dec62e80ab007208cc4cd8d9a804709948098021149a000a004c45117f1001e60d80091956009c01b4003991e000c640805117f6008c1c08c8519160164195800680b3000c1fe8c8080a3000c0028c808047000c6408ba71915000e6478c8b0046000c043837d1909008e19b8a4880070cdc5248c1700a2322c6198c8100063244827837d190a321c86c8043004624ac02283910e8605ca001cc331902041c1be8c85190e000c64483d921b2010c36c405180960114643404f809e164428e404f809e16442f180010019013e00087c300190136134808c80930004040403789361372007c00f195100be00084f2803b00741308001006e00bc03d8107046a04b40258e7d1dda440c8334037803a097c173807a803b00dc21e801c806f000401b804f003a00bc03d82cb0152016c02884c1191e038c432403784ce00760268959009200dc03d89b30002007483781a7120223ac71b8e4313520be479289aa803b012401b89b30002069c0348fa90e1e1d0433e81b1005e133c17989a9120223ac7218ac30b8e15f417c801d0aea023c15d89aa809b012401b89b3000223ac6a1404980f600bc05487be805f0004026802f0092047402c806903460c3401b88eb024d0126026830b009100be02682ff005d01661308001009a0c2c186809301350136133825f061a0c2c000805d00b6013c16581770d9e1c4c7bc8058809325641308064806f26e4130804c805f26ac130805e803b1e1c0364001806e01ec00e80010b12164c1698332803b00040308635003a172c0178319011500be01b801d101a))) (q (q (ReplayFast.packedGroup 4 0xc3c03240398022002201bc26704d600c2000c001001100d600f80088053003436d401b8036141403e87dc800f001c0144033800e02fa018c00700e100be0038a328057001c0584027800e31d2011c007013d00860038566803f001c0244019800e01fa00bc0071691005600380788027002471581070022004c68d823d041a00940b28a248027029c6664011800e00ba006c007008900260068007800e002400a8cb504ca21bc00e8007008e00f2004c031000e005441e81291f6600540038031107a04a40088207002a00246224011800e005441e8265006204a462d853f0d5e069c2e08c0d069a339a003c007004600cc008838d04ca2e8c003801f1a26011c1cc81070a423b245999093003200fa008c00700660a1409484c10a42005413280111cfa428400984e51492099439e401184ca00cc003828502520e44260852100223b2440f8067002613947124011800e00cc14281290982148400a82651dda0044009847708d5004e0298782800f001c01386b30a7e0a62003c0330a4215242a5865d004e005400380130042005a003c0330722196c02580370a420054132804310021f348098041003a3b2477a80ab067a0e0c39787b5012228947f4861700de001a013c03304ca0bd401a8037004e087c40f843d005601d40214027806a) (ReplayFast.packedGroup 3 0xac0198b170d821a24015898320f9006e256821700522e8c689877b04f603fa00cc20d0005005e0fa80390879002e0068e5a8007002c00181ab002e00641668034803300c423387170da214645c08831003a025c1828094802f00c4026800880070c34005804f034e0b34001400b80320022002c01305310006254802f000a083400040058952005c0a687b11c52002c7158107052a001401084c1003e0e7c00d87730c3d005e09484a9029a00847158107052a0a6400b801f800a08e200bc10709820b840ed801b002e187a009c01f042e0034009401f801200744718039006e007c00c843d00aa017c72182f7012a)) (q (ReplayFast.packedGroup 2 0x2414c4005842e041c00280078026001a004c003087a214c23040078512001c00b801900360024008800f0012002c1198014801f0064005801b004a128413782ff0616003c633802d03961a6c393806b00ee00740ee88c319a6154c5a08026802b0b74186830b05fe01ac011802b00660e2c00a401d8046) (ReplayFast.packedGroup 1 0xd187a000c004800100260a52001c0130002035c14a4001800e0014000843d0005001e0028001042d00160098005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24303 : (runProg 6 (evenMask 217) (s24303,get4 s24303 0) p24303).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h32 h38 h40 h46 h68 h76 h82 h86 h88 h90 h92 h100 h102 h108 h112 h118
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s24303 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4364,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z979,Z5310,Z979,Z979⟩,⟨Z2182,(R (R Z6723 u4 4) u68 68),Z2182,Z2182⟩,⟨Z3199,(R Z7802 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R Z295 u102 102),(R Z4750 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1271 90),(R Z5765 u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2531 113),(R (R (R Z6819 u4 4) u68 68) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3439⟩,⟨⟨(R u15 Z531 15),(R Z4922 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1532 90),Z6030,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2739 113),(R (R Z6957 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3733⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z5124,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1934 38),(R (R Z6354 u88 88) u92 92),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2988 u26 26),(R (R Z7290 u82 82) u118 118),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4484,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1051 86),(R (R Z5469 u100 100) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R (R Z6741 u4 4) u40 40) u68 68),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z346 79),(R Z4780 u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,(R Z5849 u112 112),Z1345,Z1345⟩,⟨(R u49 Z2549 49),(R (R (R Z6837 u4 4) u68 68) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨(R u15 Z634 15),(R Z4979 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z6075 u40 40),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u127 Z2840 127),(R Z7023 u46 46),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3774⟩,⟨⟨(R u15 Z759 15),(R Z5189 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2028,(R (R Z6478 u46 46) u92 92),Z2028,Z2028⟩,⟨(R u63 Z3024 63),(R (R Z7527 u46 46) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4580 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1130,Z5591,Z1130,Z1130⟩,⟨Z2380,(R (R (R (R Z6760 u4 4) u46 46) u68 68) u82 82),Z2380,Z2380⟩,(R u127 Z3263 127)⟩,⟨⟨(R u1 Z415 1),Z4835,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u32 Z1401 32),(R (R (R Z5963 u4 4) u68 68) u82 82),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2624 113),(R (R Z6857 u4 4) u68 68),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3595⟩,⟨⟨(R Z693 u46 46),(R (R Z5020 u76 76) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6134,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2884 u40 40),Z7149,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5240,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2110,Z6558,Z2110,Z2110⟩,⟨Z3086,(R Z7646 u92 92),Z3086,Z3086⟩,Z4180⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4712 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1190 32),Z5651,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6796 u4 4) u68 68) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3318⟩,⟨⟨Z472,(R Z4898 u112 112),Z472,Z472⟩,⟨Z1478,(R (R Z5995 u4 4) u68 68),Z1478,Z1478⟩,⟨Z2680,(R (R (R Z6880 u4 4) u46 46) u68 68),Z2680,Z2680⟩,Z3656⟩,⟨⟨Z713,Z5066,Z713,Z713⟩,⟨Z1821,(R (R Z6207 u40 40) u82 82),Z1821,Z1821⟩,⟨(R u113 Z2940 113),(R Z7238 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3885⟩,⟨⟨Z950,(R Z5276 u100 100),Z950,Z950⟩,⟨(R u108 Z2163 108),(R Z6658 u46 46),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u63 Z3128 63),(R Z7741 u40 40),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4432 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z988,(R Z5433 u100 100),Z988,Z988⟩,⟨(R Z2214 u44 44),(R (R Z6728 u4 4) u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3209,(R (R Z7819 u40 40) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z308 15),Z4756,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1321 90),(R (R Z5784 u100 100) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2535 113),(R (R (R Z6823 u4 4) u68 68) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3456⟩,⟨⟨(R u79 Z556 79),(R Z4929 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1536,Z6043,Z1536,Z1536⟩,⟨(R Z2750 u118 118),(R (R Z6975 u40 40) u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3756⟩,⟨⟨(R u79 Z745 79),(R Z5134 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z6390 u88 88),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z2995 90),(R Z7355 u40 40),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4500 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R Z5484 u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2319 u46 46),(R (R (R Z6746 u4 4) u68 68) u118 118),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z376 u4 4) u40 40),Z4800,(R (R Z376 u4 4) u40 40),(R (R Z376 u4 4) u40 40)⟩,⟨(R Z1364 u31 31),(R Z5863 u112 112),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u113 Z2570 113),(R (R (R Z6841 u4 4) u40 40) u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3519⟩,⟨⟨(R u79 Z648 79),(R Z4988 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6087 u46 46),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2849 127),(R (R Z7039 u82 82) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3826⟩,⟨⟨(R u15 Z763 15),Z5209,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6494,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3036 63),(R (R Z7544 u88 88) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4640,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1150 u31 31),(R (R Z5613 u100 100) u112 112),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z6765 u4 4) u68 68) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z437 65),(R Z4845 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1411 32),(R (R Z5970 u4 4) u68 68),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2635 113),(R (R Z6862 u4 4) u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3615⟩,⟨⟨(R Z697 u46 46),(R Z5040 u76 76),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1765,(R Z6154 u46 46),Z1765,Z1765⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7168 u46 46) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3866⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z5246,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2116,Z6578,Z2116,Z2116⟩,⟨(R Z3096 u44 44),(R (R Z7660 u40 40) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4196⟩⟩,⟨⟨⟨Z244,Z4728,Z244,Z244⟩,⟨(R u32 Z1200 32),(R Z5671 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R (R Z6800 u4 4) u68 68) u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3345⟩,⟨⟨Z492,Z4902,Z492,Z492⟩,⟨Z1491,(R (R Z6006 u4 4) u68 68),Z1491,Z1491⟩,⟨Z2688,Z6898,Z2688,Z2688⟩,Z3683⟩,⟨⟨Z718,Z5072,Z718,Z718⟩,⟨(R u38 Z1879 38),(R (R Z6226 u82 82) u118 118),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2952 113),(R (R Z7250 u40 40) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3978⟩,⟨⟨Z961,(R Z5294 u112 112),Z961,Z961⟩,⟨Z2167,Z6670,Z2167,Z2167⟩,⟨(R u127 Z3153 127),(R Z7753 u40 40),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4452,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z5442,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u108 Z2223 108),(R (R Z6733 u4 4) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3222,(R Z7850 u46 46),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z328 79),Z4766,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z5788 u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2541,(R (R (R Z6828 u4 4) u68 68) u92 92),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R Z4935 u76 76),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6055 u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2775 u22 22),(R Z6997 u46 46),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3761⟩,⟨⟨(R u79 Z749 79),(R Z5154 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2007,Z6414,Z2007,Z2007⟩,⟨(R u90 Z3004 90),(R (R Z7494 u40 40) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4510,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z5493,Z1075,Z1075⟩,⟨Z2331,(R (R (R (R Z6750 u4 4) u68 68) u82 82) u88 88),Z2331,Z2331⟩,(R u127 Z3252 127)⟩,⟨⟨Z383,Z4807,Z383,Z383⟩,⟨Z1387,Z5872,Z1387,Z1387⟩,⟨(R u49 Z2595 49),(R (R Z6847 u4 4) u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3553⟩,⟨⟨(R u79 Z659 79),(R Z4995 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6102 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2859,(R Z7085 u88 88),Z2859,Z2859⟩,Z3831⟩,⟨⟨(R u15 Z767 15),Z5216,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R Z7612 u40 40),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4132⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4680 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1167,(R Z5634 u112 112),Z1167,Z1167⟩,⟨(R Z2399 u102 102),(R (R Z6783 u4 4) u68 68),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z4864 u100 100) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R (R Z5979 u4 4) u68 68),Z1447,Z1447⟩,⟨Z2664,(R (R (R (R Z6867 u4 4) u40 40) u68 68) u118 118),Z2664,Z2664⟩,Z3619⟩,⟨⟨Z705,(R (R Z5053 u76 76) u112 112),Z705,Z705⟩,⟨Z1786,(R Z6162 u118 118),Z1786,Z1786⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7204 u82 82) u88 88),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,Z3875⟩,⟨⟨Z917,(R Z5254 u112 112),Z917,Z917⟩,⟨Z2134,(R Z6603 u40 40),Z2134,Z2134⟩,⟨(R u108 Z3105 108),(R (R (R Z7671 u40 40) u92 92) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4208⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z4736 u76 76),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R Z1256 u26 26),Z5692,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2518 49),(R (R (R Z6805 u4 4) u68 68) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3397⟩,⟨⟨(R u90 Z504 90),(R Z4908 u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1497,(R (R (R Z6015 u4 4) u46 46) u68 68),Z1497,Z1497⟩,⟨(R Z2697 u100 100),(R Z6909 u82 82),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3699⟩,⟨⟨Z722,Z5095,Z722,Z722⟩,⟨Z1913,Z6310,Z1913,Z1913⟩,⟨(R u113 Z2958 113),(R (R Z7255 u82 82) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4000⟩,⟨⟨Z967,(R Z5299 u112 112),Z967,Z967⟩,⟨(R u108 Z2173 108),(R (R Z6696 u46 46) u118 118),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3164 127),(R (R Z7764 u46 46) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4332 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5451,Z1023,Z1023⟩,⟨(R u108 Z2271 108),(R (R Z6737 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z340 79),Z4772,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5840,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u49 Z2545 49),(R (R (R Z6832 u4 4) u40 40) u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3491⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R Z4959 u76 76),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u32 Z1623 32),Z6063,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u63 Z2824 63),(R Z7016 u40 40),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3765⟩,⟨⟨(R u79 Z754 79),Z5176,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,Z6438,Z2016,Z2016⟩,⟨(R u90 Z3010 90),(R (R (R Z7510 u88 88) u92 92) u118 118),(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4095 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z4576 u100 100) u112 112),Z88,Z88⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z5505 u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2343,(R (R (R Z6755 u4 4) u68 68) u82 82),Z2343,Z2343⟩,(R u127 Z3257 127)⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4812,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R Z1392 u92 92),(R (R Z5958 u4 4) u68 68),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2610 49),(R (R (R Z6852 u4 4) u46 46) u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3575⟩,⟨⟨Z676,(R Z5001 u76 76),Z676,Z676⟩,⟨(R u38 Z1723 38),(R Z6122 u92 92),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2872,(R Z7133 u46 46),Z2872,Z2872⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5221,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2105,Z6547,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R (R Z7639 u46 46) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4152 u100 100)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4696 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1179 u88 88),(R Z5647 u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6790 u4 4) u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨Z455,(R Z4879 u112 112),Z455,Z455⟩,⟨(R Z1468 u31 31),(R (R Z5990 u4 4) u68 68),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2669,(R (R (R Z6872 u4 4) u68 68) u118 118),Z2669,Z2669⟩,Z3641⟩,⟨⟨Z709,Z5058,Z709,Z709⟩,⟨(R Z1812 u100 100),(R (R Z6186 u82 82) u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2926 49),(R (R Z7228 u82 82) u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3880⟩,⟨⟨Z940,(R Z5270 u100 100),Z940,Z940⟩,⟨Z2145,(R Z6631 u40 40),Z2145,Z2145⟩,⟨(R u108 Z3114 108),(R (R Z7684 u46 46) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4236⟩⟩,⟨⟨⟨(R u86 Z281 86),(R Z4743 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 Z1264 90),(R Z5704 u112 112),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z6811 u4 4) u40 40) u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u15 Z513 15),(R (R Z4917 u76 76) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1504 32),(R (R (R Z6023 u4 4) u68 68) u118 118),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2706 49),(R (R Z6947 u88 88) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3706⟩,⟨⟨(R u15 Z728 15),Z5101,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),(R Z6334 u46 46),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2968,(R (R Z7270 u82 82) u118 118),Z2968,Z2968⟩,Z4028⟩,⟨⟨Z972,Z5305,Z972,Z972⟩,⟨(R u108 Z2177 108),(R (R (R Z6714 u4 4) u68 68) u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3177,(R Z7791 u46 46),Z3177,Z3177⟩,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4366,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z981,Z5311,Z981,Z981⟩,⟨Z2187,(R (R (R Z6724 u4 4) u40 40) u68 68),Z2187,Z2187⟩,⟨(R Z3200 u46 46),(R Z7804 u46 46),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z300,Z4751,Z300,Z300⟩,⟨Z1277,(R (R Z5770 u100 100) u112 112),Z1277,Z1277⟩,⟨(R u113 Z2532 113),(R (R (R Z6820 u4 4) u68 68) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3451⟩,⟨⟨(R u79 Z550 79),(R Z4924 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1533 90),Z6031,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2743 113),(R Z6959 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3735⟩,⟨⟨(R u79 Z742 79),Z5125,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1943 38),(R Z6362 u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2989 u26 26),(R (R Z7292 u82 82) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4492,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),(R Z5470 u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R Z6742 u4 4) u68 68),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112)⟩,(R u63 Z3238 63)⟩,⟨⟨Z353,Z4781,Z353,Z353⟩,⟨Z1355,Z5850,Z1355,Z1355⟩,⟨(R u49 Z2550 49),(R (R Z6838 u4 4) u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3500⟩,⟨⟨(R u79 Z645 79),(R (R Z4981 u76 76) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 (R Z1631 u31 31) 32),Z6078,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u127 Z2841 127),(R Z7025 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3794⟩,⟨⟨(R u15 Z760 15),Z5190,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,(R Z6482 u92 92),Z2029,Z2029⟩,⟨(R u63 Z3025 63),(R (R Z7529 u88 88) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R Z113 u4 4),Z4628,(R Z113 u4 4),(R Z113 u4 4)⟩,⟨Z1132,(R Z5594 u112 112),Z1132,Z1132⟩,⟨Z2381,(R (R (R Z6761 u4 4) u68 68) u82 82),Z2381,Z2381⟩,Z3264⟩,⟨⟨(R u1 Z424 1),Z4836,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1402,(R (R (R Z5964 u4 4) u68 68) u82 82),Z1402,Z1402⟩,⟨(R u113 Z2632 113),(R (R (R Z6859 u4 4) u46 46) u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3596⟩,⟨⟨(R Z694 u46 46),(R (R Z5032 u76 76) u112 112),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6143 u40 40),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2885 u40 40),(R Z7155 u40 40),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5243 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2112,(R Z6562 u118 118),Z2112,Z2112⟩,⟨(R Z3092 u44 44),(R (R Z7648 u46 46) u92 92),(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4716 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u32 Z1191 32),Z5652,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z6797 u4 4) u68 68) u88 88),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R Z483 u26 26),(R Z4899 u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1479,(R (R Z5998 u4 4) u68 68),Z1479,Z1479⟩,⟨Z2682,(R (R (R Z6881 u4 4) u68 68) u118 118),Z2682,Z2682⟩,Z3661⟩,⟨⟨Z715,(R Z5069 u112 112),Z715,Z715⟩,⟨(R (R (R Z1843 u4 4) u40 40) u44 44),(R Z6210 u82 82),(R (R (R Z1843 u4 4) u40 40) u44 44),(R (R (R Z1843 u4 4) u40 40) u44 44)⟩,⟨(R u113 Z2943 113),(R Z7239 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3886⟩,⟨⟨Z951,(R Z5288 u112 112),Z951,Z951⟩,⟨(R u108 Z2164 108),(R Z6659 u46 46),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u63 Z3140 63),(R Z7744 u46 46),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4440,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z995 u4 4),Z5436,(R Z995 u4 4),(R Z995 u4 4)⟩,⟨(R u108 Z2217 108),(R (R (R Z6729 u4 4) u68 68) u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3213,(R (R (R Z7828 u40 40) u46 46) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z309 15),(R Z4758 u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1324 90),(R (R Z5785 u100 100) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z6825 u4 4) u46 46) u68 68) u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3458⟩,⟨⟨(R u79 Z557 79),(R Z4930 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6050,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u38 Z2756 38),(R (R Z6978 u46 46) u92 92),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3758⟩,⟨⟨(R u79 Z746 79),Z5135,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2002 u40 40),(R Z6398 u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2998 90),(R Z7370 u40 40),(R u90 Z2998 90),(R u90 Z2998 90)⟩,(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4502,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1059 86),(R Z5490 u112 112),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2326,(R (R Z6747 u4 4) u68 68),Z2326,Z2326⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z377 u40 40),Z4801,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R Z1366 u31 31),(R Z5869 u112 112),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2575 113),(R (R Z6842 u4 4) u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3525⟩,⟨⟨(R u79 Z656 79),(R Z4989 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6094 u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2850 127),(R Z7043 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3827⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5210,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6495,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R (R (R Z7562 u46 46) u88 88) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u31 31),(R Z5614 u100 100),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z6767 u4 4) u68 68) u92 92),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u65 Z440 65),Z4846,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1412 32),(R (R (R Z5974 u4 4) u68 68) u88 88),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2636 113),(R (R (R Z6863 u4 4) u40 40) u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3616⟩,⟨⟨Z702,(R Z5041 u76 76),Z702,Z702⟩,⟨Z1770,(R Z6155 u46 46),Z1770,Z1770⟩,⟨(R (R Z2908 u88 88) u118 118),(R Z7170 u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,Z3868⟩,⟨⟨(R Z887 u22 22),(R Z5248 u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2130,(R Z6594 u118 118),Z2130,Z2130⟩,⟨(R Z3097 u44 44),(R (R Z7663 u46 46) u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4202⟩⟩,⟨⟨⟨Z247,Z4732,Z247,Z247⟩,⟨(R u32 Z1202 32),(R Z5689 u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u49 Z2509 49),(R (R (R (R Z6802 u4 4) u46 46) u68 68) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3378⟩,⟨⟨(R u90 Z495 90),Z4903,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1494,(R (R Z6007 u4 4) u68 68),Z1494,Z1494⟩,⟨Z2691,(R (R Z6905 u82 82) u92 92),Z2691,Z2691⟩,Z3684⟩,⟨⟨Z719,Z5089,Z719,Z719⟩,⟨(R u38 Z1880 38),(R Z6294 u88 88),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2953 113),(R Z7251 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3984⟩,⟨⟨Z964,Z5295,Z964,Z964⟩,⟨Z2168,(R Z6690 u46 46),Z2168,Z2168⟩,⟨(R u127 Z3154 127),Z7756,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4454 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u92 92),(R Z5444 u100 100),(R (R (R Z1020 u68 68) u82 82) u92 92),(R (R (R Z1020 u68 68) u82 82) u92 92)⟩,⟨(R u108 Z2224 108),(R (R (R Z6734 u4 4) u68 68) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3224 u118 118),(R Z7852 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4767,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5820,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2542 49),(R (R Z6829 u4 4) u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3467⟩,⟨⟨(R Z588 u44 44),(R Z4936 u76 76),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6058,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R Z7009 u40 40),Z2806,Z2806⟩,Z3762⟩,⟨⟨(R u79 Z750 79),(R Z5156 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2009,(R Z6423 u40 40),Z2009,Z2009⟩,⟨(R u90 Z3006 90),(R (R Z7502 u88 88) u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z4076 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4560 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),Z5496,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2338,(R (R (R (R Z6752 u4 4) u68 68) u82 82) u92 92),Z2338,Z2338⟩,(R u127 Z3253 127)⟩,⟨⟨Z394,(R Z4809 u112 112),Z394,Z394⟩,⟨(R Z1388 u92 92),Z5879,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2596 49),(R (R Z6848 u4 4) u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3555⟩,⟨⟨(R u79 Z660 79),(R (R Z4998 u76 76) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2860,(R Z7103 u46 46),Z2860,Z2860⟩,Z3832⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5218 u112 112),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2084,Z6539,Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R Z7633 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4140⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4684,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1168,Z5635,Z1168,Z1168⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R Z6784 u4 4) u68 68),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z449 65),(R Z4865 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R (R Z5982 u4 4) u68 68) u92 92),Z1452,Z1452⟩,⟨Z2665,(R (R (R Z6868 u4 4) u40 40) u68 68),Z2665,Z2665⟩,Z3620⟩,⟨⟨Z706,(R Z5054 u76 76),Z706,Z706⟩,⟨Z1788,(R Z6163 u118 118),Z1788,Z1788⟩,⟨Z2912,(R (R Z7205 u82 82) u88 88),Z2912,Z2912⟩,Z3876⟩,⟨⟨Z936,Z5255,Z936,Z936⟩,⟨Z2135,Z6606,Z2135,Z2135⟩,⟨Z3108,(R (R Z7674 u46 46) u92 92),Z3108,Z3108⟩,(R Z4216 u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4738 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1259 u26 26),(R Z5698 u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2524 49),(R (R (R Z6806 u4 4) u68 68) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u90 Z505 90),(R Z4909 u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1499,(R (R Z6018 u4 4) u68 68),Z1499,Z1499⟩,⟨(R Z2698 u100 100),(R (R Z6910 u40 40) u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3701⟩,⟨⟨Z723,(R Z5098 u112 112),Z723,Z723⟩,⟨(R Z1918 u102 102),Z6311,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2961,(R Z7256 u82 82),Z2961,Z2961⟩,Z4002⟩,⟨⟨Z969,Z5300,Z969,Z969⟩,⟨(R u108 Z2174 108),(R Z6698 u46 46),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3165 127),(R Z7766 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4464,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1037,Z5452,Z1037,Z1037⟩,⟨(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R Z6738 u4 4) u68 68),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112),(R (R u108 (R (R Z2290 u76 76) u100 100) 108) u112 112)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z341 79),(R Z4774 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5843 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R (R Z6833 u4 4) u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3493⟩,⟨⟨Z618,(R (R Z4962 u76 76) u112 112),Z618,Z618⟩,⟨(R u32 Z1624 32),Z6066,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u63 Z2826 63),(R (R Z7018 u40 40) u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3767⟩,⟨⟨(R u79 Z755 79),Z5177,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2024,(R Z6442 u118 118),Z2024,Z2024⟩,⟨Z3012,(R (R Z7518 u46 46) u88 88),Z3012,Z3012⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4577 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5506,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2344,(R (R (R Z6756 u4 4) u68 68) u82 82),Z2344,Z2344⟩,(R u127 Z3259 127)⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4826,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨Z1393,(R (R Z5959 u4 4) u68 68),Z1393,Z1393⟩,⟨(R u113 Z2621 113),(R (R (R Z6854 u4 4) u68 68) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3579⟩,⟨⟨Z682,(R (R (R Z5017 u76 76) u100 100) u112 112),Z682,Z682⟩,⟨Z1736,Z6126,Z1736,Z1736⟩,⟨(R Z2880 u40 40),Z7134,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3849⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5235,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2107,(R Z6554 u46 46),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R (R Z7641 u92 92) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4168⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4700,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1180 u88 88),(R Z5648 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z6791 u4 4) u68 68) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨Z459,Z4881,Z459,Z459⟩,⟨(R Z1469 u31 31),(R (R Z5991 u4 4) u68 68),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2670,(R (R Z6873 u4 4) u68 68),Z2670,Z2670⟩,Z3642⟩,⟨⟨Z710,Z5060,Z710,Z710⟩,⟨(R Z1813 u100 100),(R Z6194 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2929 49),(R (R Z7230 u82 82) u92 92),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3881⟩,⟨⟨Z941,(R (R Z5273 u100 100) u112 112),Z941,Z941⟩,⟨Z2146,(R (R Z6639 u40 40) u46 46),Z2146,Z2146⟩,⟨(R Z3119 u92 92),(R Z7693 u46 46),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u86 Z285 86),(R (R Z4747 u76 76) u112 112),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1265 90),Z5705,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2528 113),(R (R Z6812 u4 4) u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨(R u15 Z518 15),(R Z4918 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,(R (R Z6026 u4 4) u68 68),Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z6949 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3710⟩,⟨⟨(R u15 Z731 15),Z5119,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,Z6338,Z1923,Z1923⟩,⟨Z2976,(R (R (R Z7276 u40 40) u82 82) u118 118),Z2976,Z2976⟩,(R Z4034 u112 112)⟩,⟨⟨Z974,(R Z5307 u112 112),Z974,Z974⟩,⟨(R u108 Z2178 108),(R (R (R Z6719 u4 4) u68 68) u92 92),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3186,(R Z7797 u40 40),Z3186,Z3186⟩,(R Z4354 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4368,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5312,Z983,Z983⟩,⟨Z2189,(R (R Z6725 u4 4) u68 68),Z2189,Z2189⟩,⟨(R Z3201 u46 46),(R Z7806 u118 118),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u15 Z302 15),Z4753,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,(R (R Z5779 u100 100) u112 112),Z1287,Z1287⟩,⟨(R u113 Z2533 113),(R (R (R Z6821 u4 4) u68 68) u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3452⟩,⟨⟨(R u79 Z551 79),(R Z4925 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1534 86),(R Z6035 u82 82),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2744 113),(R Z6972 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3739⟩,⟨⟨(R u79 Z743 79),(R Z5128 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6378 u88 88),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R Z2990 u26 26),(R (R Z7313 u40 40) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z4046⟩⟩,⟨⟨⟨Z35,Z4496,Z35,Z35⟩,⟨(R u86 Z1053 86),(R Z5471 u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2295,(R (R (R Z6744 u4 4) u46 46) u68 68),Z2295,Z2295⟩,(R u63 Z3241 63)⟩,⟨⟨Z356,Z4782,Z356,Z356⟩,⟨Z1356,Z5851,Z1356,Z1356⟩,⟨(R u49 Z2551 49),(R (R Z6839 u4 4) u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3510⟩,⟨⟨(R u79 Z646 79),(R Z4984 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1659,Z6079,Z1659,Z1659⟩,⟨(R u127 Z2846 127),(R Z7031 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5191,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2066,(R (R Z6486 u92 92) u118 118),Z2066,Z2066⟩,⟨(R u63 Z3031 63),(R Z7530 u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4634 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1135,Z5595,Z1135,Z1135⟩,⟨Z2384,(R (R (R (R Z6762 u4 4) u68 68) u82 82) u118 118),Z2384,Z2384⟩,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z426 1),Z4837,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R (R Z5966 u4 4) u68 68),Z1403,Z1403⟩,⟨(R u113 Z2633 113),(R (R Z6860 u4 4) u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3613⟩,⟨⟨(R Z695 u46 46),(R (R Z5038 u76 76) u112 112),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1762 u100 100),Z6146,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2891,(R Z7159 u46 46),Z2891,Z2891⟩,Z3863⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5244,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2113,(R Z6563 u118 118),Z2113,Z2113⟩,⟨(R Z3094 u44 44),(R (R Z7650 u92 92) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4720 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1192,(R (R Z5668 u100 100) u112 112),Z1192,Z1192⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R (R Z6798 u4 4) u68 68) u88 88),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3324⟩,⟨⟨(R Z484 u26 26),(R Z4900 u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1482,(R (R Z5999 u4 4) u68 68),Z1482,Z1482⟩,⟨Z2684,(R (R Z6882 u4 4) u68 68),Z2684,Z2684⟩,Z3672⟩,⟨⟨Z716,Z5070,Z716,Z716⟩,⟨Z1871,(R (R Z6219 u46 46) u82 82),Z1871,Z1871⟩,⟨(R u113 Z2946 113),(R (R Z7244 u46 46) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3922⟩,⟨⟨Z952,Z5289,Z952,Z952⟩,⟨(R u108 Z2165 108),(R Z6666 u118 118),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3151 127),(R (R Z7750 u40 40) u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R Z5439 u112 112),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1017 u68 68) u82 82) u88 88) u92 92)⟩,⟨(R u108 Z2218 108),(R (R Z6730 u4 4) u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3215,(R (R Z7832 u40 40) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z317 15),(R Z4764 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1333 90),(R Z5786 u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z6826 u4 4) u68 68) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3460⟩,⟨⟨(R Z562 u76 76),(R (R Z4933 u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6051,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u38 Z2761 38),(R (R Z6980 u92 92) u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3759⟩,⟨⟨(R u79 Z747 79),Z5136,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2004,(R Z6402 u92 92),Z2004,Z2004⟩,⟨(R u90 Z3001 90),(R (R Z7404 u40 40) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4504,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,Z5491,Z1063,Z1063⟩,⟨Z2329,(R (R (R Z6748 u4 4) u68 68) u82 82),Z2329,Z2329⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z378 u4 4) u40 40),(R Z4803 u100 100),(R (R Z378 u4 4) u40 40),(R (R Z378 u4 4) u40 40)⟩,⟨Z1381,(R Z5870 u112 112),Z1381,Z1381⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6844 u4 4) u46 46) u68 68),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3536⟩,⟨⟨(R u79 Z657 79),(R Z4990 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6095 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2852 127),(R (R Z7049 u46 46) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3829⟩,⟨⟨(R u15 Z765 15),(R Z5212 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6507 u40 40),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3045 127),(R (R Z7566 u88 88) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4648,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u31 31),(R Z5615 u100 100),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2397 u112 112),(R (R (R Z6772 u4 4) u40 40) u68 68),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z441 65),Z4847,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1413 32),(R (R (R Z5976 u4 4) u68 68) u88 88),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2645,(R (R (R (R Z6865 u4 4) u40 40) u46 46) u68 68),Z2645,Z2645⟩,Z3617⟩,⟨⟨Z703,(R (R Z5051 u76 76) u112 112),Z703,Z703⟩,⟨Z1774,Z6158,Z1774,Z1774⟩,⟨(R (R Z2909 u88 88) u118 118),Z7171,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3873⟩,⟨⟨(R Z888 u26 26),Z5251,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2131,(R Z6595 u118 118),Z2131,Z2131⟩,⟨Z3099,(R (R Z7665 u92 92) u118 118),Z3099,Z3099⟩,Z4204⟩⟩,⟨⟨⟨(R u38 Z256 38),(R Z4733 u76 76),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R Z1205 u22 22),Z5690,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u49 Z2511 49),(R (R (R Z6803 u4 4) u68 68) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3392⟩,⟨⟨(R u90 Z502 90),(R Z4904 u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1495,(R (R Z6008 u4 4) u68 68),Z1495,Z1495⟩,⟨(R Z2694 u100 100),(R Z6907 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3686⟩,⟨⟨Z720,Z5090,Z720,Z720⟩,⟨Z1897,Z6298,Z1897,Z1897⟩,⟨(R u113 Z2955 113),(R (R Z7253 u46 46) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3992⟩,⟨⟨Z965,Z5296,Z965,Z965⟩,⟨Z2169,(R (R Z6694 u46 46) u118 118),Z2169,Z2169⟩,⟨(R u127 Z3162 127),(R Z7757 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4456 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z5447,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R u108 Z2225 108),(R (R Z6735 u4 4) u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z334 79),Z4769,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5833 u112 112),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u49 Z2543 49),(R (R Z6830 u4 4) u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R Z4954 u76 76),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6059,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),Z7010,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3763⟩,⟨⟨(R u79 Z751 79),(R Z5174 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2010,Z6426,Z2010,Z2010⟩,⟨(R u90 Z3007 90),(R (R Z7504 u88 88) u92 92),(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4568 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z5503 u112 112),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2341,(R (R (R Z6753 u4 4) u68 68) u82 82),Z2341,Z2341⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4810,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R Z1389 u92 92),(R (R Z5954 u4 4) u68 68),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2597 49),(R (R (R Z6849 u4 4) u40 40) u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3560⟩,⟨⟨Z669,(R Z4999 u76 76),Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6114 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2863,(R (R Z7114 u46 46) u92 92),Z2863,Z2863⟩,Z3842⟩,⟨⟨(R u79 Z786 79),Z5219,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2086,(R Z6543 u40 40),Z2086,Z2086⟩,⟨(R u127 Z3056 127),(R Z7635 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4688,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1176 u88 88),Z5636,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6786 u4 4) u40 40) u68 68),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z450 65),(R Z4866 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1464,(R (R (R Z5984 u4 4) u68 68) u92 92),Z1464,Z1464⟩,⟨Z2666,(R (R (R Z6870 u4 4) u46 46) u68 68),Z2666,Z2666⟩,Z3633⟩,⟨⟨Z707,(R Z5055 u76 76),Z707,Z707⟩,⟨Z1791,Z6166,Z1791,Z1791⟩,⟨(R u49 Z2920 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3878⟩,⟨⟨Z938,Z5256,Z938,Z938⟩,⟨Z2136,(R Z6616 u46 46),Z2136,Z2136⟩,⟨(R u108 Z3109 108),(R Z7677 u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩,Z4224⟩⟩,⟨⟨⟨Z275,(R Z4739 u76 76),Z275,Z275⟩,⟨(R Z1260 u26 26),(R Z5702 u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z6808 u4 4) u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R Z507 u76 76),(R (R Z4911 u76 76) u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1500,(R (R Z6019 u4 4) u68 68),Z1500,Z1500⟩,⟨(R Z2699 u100 100),(R Z6914 u82 82),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3703⟩,⟨⟨(R u15 Z726 15),Z5099,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z6314,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2965,(R (R Z7265 u40 40) u82 82),Z2965,Z2965⟩,(R Z4012 u100 100)⟩,⟨⟨Z970,(R Z5303 u112 112),Z970,Z970⟩,⟨(R u108 Z2175 108),(R Z6703 u118 118),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3166 127),Z7767,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4468,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),Z5453,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R Z6739 u4 4) u68 68),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z343 79),Z4777,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1343,Z5844,Z1343,Z1343⟩,⟨(R u49 Z2547 49),(R (R (R Z6835 u4 4) u46 46) u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R Z4963 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z6070,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u127 Z2834 127),(R (R Z7020 u40 40) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3771⟩,⟨⟨(R u79 Z757 79),(R Z5187 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2025,(R Z6454 u92 92),Z2025,Z2025⟩,⟨Z3018,(R (R Z7520 u88 88) u118 118),Z3018,Z3018⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4578 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5507,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2345,(R (R (R (R Z6757 u4 4) u40 40) u68 68) u82 82),Z2345,Z2345⟩,(R u127 Z3260 127)⟩,⟨⟨Z406,(R Z4828 u100 100),Z406,Z406⟩,⟨(R u32 Z1399 32),(R (R Z5960 u4 4) u68 68),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u113 Z2622 113),(R (R Z6855 u4 4) u68 68),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3589⟩,⟨⟨Z688,(R (R Z5018 u76 76) u100 100),Z688,Z688⟩,⟨Z1758,Z6130,Z1758,Z1758⟩,⟨(R Z2882 u40 40),(R Z7141 u46 46),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5237 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2108,(R Z6555 u46 46),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z7644 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4172⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4704,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1181,(R Z5649 u112 112),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R (R Z6794 u4 4) u68 68) u88 88) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨Z460,Z4886,Z460,Z460⟩,⟨(R Z1470 u31 31),(R (R Z5992 u4 4) u68 68),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2671,(R (R (R Z6878 u4 4) u46 46) u68 68),Z2671,Z2671⟩,Z3644⟩,⟨⟨Z711,Z5061,Z711,Z711⟩,⟨(R Z1814 u100 100),(R Z6195 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2930 49),(R (R (R Z7234 u46 46) u82 82) u92 92),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3882⟩,⟨⟨Z948,(R Z5274 u100 100),Z948,Z948⟩,⟨Z2156,(R (R Z6640 u40 40) u46 46),Z2156,Z2156⟩,⟨Z3124,(R Z7705 u40 40),Z3124,Z3124⟩,(R Z4240 u112 112)⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4748 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 Z1267 90),Z5706,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2529 113),(R (R (R Z6814 u4 4) u46 46) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u15 Z519 15),(R Z4919 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u32 Z1516 32),(R (R Z6027 u4 4) u68 68),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2719 49),(R Z6951 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩,⟨⟨(R u15 Z732 15),Z5120,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1930 38),(R Z6342 u118 118),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2977,(R (R Z7287 u46 46) u82 82),Z2977,Z2977⟩,(R Z4036 u112 112)⟩,⟨⟨Z975,(R Z5308 u112 112),Z975,Z975⟩,⟨Z2179,(R (R Z6721 u4 4) u68 68),Z2179,Z2179⟩,⟨Z3195,(R (R Z7799 u40 40) u46 46),Z3195,Z3195⟩,(R Z4356 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4424,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5431,Z985,Z985⟩,⟨(R Z2212 u44 44),(R (R (R Z6727 u4 4) u46 46) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3203 u46 46),(R (R Z7813 u46 46) u118 118),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z305 15),Z4755,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1320 90),(R (R Z5783 u100 100) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2534 113),(R (R (R (R Z6822 u4 4) u40 40) u68 68) u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3454⟩,⟨⟨(R u79 Z555 79),(R (R Z4927 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u86 Z1535 86),Z6042,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2745 113),(R Z6974 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3741⟩,⟨⟨(R u79 Z744 79),Z5131,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1977,(R (R Z6386 u46 46) u88 88),Z1977,Z1977⟩,⟨(R Z2991 u26 26),(R Z7346 u40 40),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4498 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R Z5472 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2318 u46 46),(R (R Z6745 u4 4) u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R (R Z375 u4 4) u40 40),Z4783,(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨(R Z1362 u31 31),(R Z5857 u112 112),(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u113 Z2569 113),(R (R Z6840 u4 4) u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3517⟩,⟨⟨(R u79 Z647 79),(R (R Z4987 u76 76) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6086 u46 46),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2847 127),(R (R Z7032 u46 46) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3823⟩,⟨⟨(R u15 Z762 15),Z5192,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6490 u92 92),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3035 63),(R (R Z7539 u40 40) u88 88),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4636 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1141,Z5596,Z1141,Z1141⟩,⟨Z2393,(R (R (R Z6763 u4 4) u68 68) u82 82),Z2393,Z2393⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z434 65),(R Z4839 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R (R Z5967 u4 4) u68 68),Z1404,Z1404⟩,⟨(R u113 Z2634 113),(R (R (R Z6861 u4 4) u68 68) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3614⟩,⟨⟨(R Z696 u46 46),(R Z5039 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1763 u102 102),Z6147,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2902,(R Z7167 u46 46),Z2902,Z2902⟩,Z3864⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z5245,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2115,Z6566,Z2115,Z2115⟩,⟨(R Z3095 u44 44),(R Z7651 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4724,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1199 32),(R Z5669 u100 100),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z2478 u40 40) u46 46),(R (R (R (R Z6799 u4 4) u40 40) u68 68) u88 88),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3325⟩,⟨⟨(R u90 Z491 90),Z4901,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1490,(R (R (R Z6003 u4 4) u40 40) u68 68),Z1490,Z1490⟩,⟨Z2686,(R (R (R Z6883 u4 4) u68 68) u118 118),Z2686,Z2686⟩,Z3680⟩,⟨⟨Z717,Z5071,Z717,Z717⟩,⟨(R u38 Z1873 38),(R Z6222 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2947 113),(R Z7249 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z3976 u76 76)⟩,⟨⟨Z960,Z5293,Z960,Z960⟩,⟨(R u108 Z2166 108),(R Z6667 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3152 127),(R (R Z7752 u40 40) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4448,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5440,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u108 Z2219 108),(R (R (R Z6731 u4 4) u68 68) u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3219,(R Z7837 u46 46),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z320 15),Z4765,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5787 u100 100),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2540 113),(R (R (R (R Z6827 u4 4) u68 68) u92 92) u118 118),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3463⟩,⟨⟨(R Z586 u4 4),(R Z4934 u76 76),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u86 Z1546 86),(R Z6054 u92 92),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u38 Z2767 38),(R Z6994 u40 40),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3760⟩,⟨⟨(R u79 Z748 79),(R (R Z5153 u100 100) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2006,Z6410,Z2006,Z2006⟩,⟨Z3003,(R Z7437 u40 40),Z3003,Z3003⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4508,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,Z5492,Z1065,Z1065⟩,⟨Z2330,(R (R (R Z6749 u4 4) u68 68) u82 82),Z2330,Z2330⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z379 u4 4) u40 40),Z4806,(R (R Z379 u4 4) u40 40),(R (R Z379 u4 4) u40 40)⟩,⟨Z1382,(R Z5871 u112 112),Z1382,Z1382⟩,⟨Z2594,(R (R (R Z6846 u4 4) u68 68) u118 118),Z2594,Z2594⟩,Z3547⟩,⟨⟨(R u79 Z658 79),(R (R Z4992 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2855,(R Z7050 u82 82),Z2855,Z2855⟩,Z3830⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5215,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),(R Z6518 u46 46),(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3049 127),(R Z7581 u40 40),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4130⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4662,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1155 u31 31),(R Z5628 u112 112),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6776 u4 4) u68 68),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z446 65),Z4848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R (R Z5978 u4 4) u68 68),Z1414,Z1414⟩,⟨Z2647,(R (R (R Z6866 u4 4) u40 40) u68 68),Z2647,Z2647⟩,Z3618⟩,⟨⟨Z704,(R (R Z5052 u76 76) u112 112),Z704,Z704⟩,⟨Z1785,Z6160,Z1785,Z1785⟩,⟨(R Z2910 u88 88),(R Z7193 u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3874⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5253,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2133,Z6598,Z2133,Z2133⟩,⟨(R u108 Z3100 108),(R (R (R Z7669 u40 40) u46 46) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4206⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4734 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1235,Z5691,Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R (R (R (R Z6804 u4 4) u68 68) u88 88) u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3395⟩,⟨⟨Z503,(R Z4906 u76 76),Z503,Z503⟩,⟨Z1496,(R (R (R Z6014 u4 4) u46 46) u68 68),Z1496,Z1496⟩,⟨(R Z2696 u100 100),(R Z6908 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3697⟩,⟨⟨Z721,(R Z5092 u100 100),Z721,Z721⟩,⟨Z1911,(R Z6302 u92 92),Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z7254 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3998⟩,⟨⟨Z966,Z5297,Z966,Z966⟩,⟨Z2171,(R (R Z6695 u46 46) u118 118),Z2171,Z2171⟩,⟨(R u127 Z3163 127),(R Z7763 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R Z5450 u112 112),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u92 92)⟩,⟨Z2241,(R (R (R Z6736 u4 4) u68 68) u92 92),Z2241,Z2241⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z335 79),Z4771,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5834 u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2544 49),(R (R Z6831 u4 4) u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3489⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4956 u76 76) u100 100),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u32 Z1617 32),Z6062,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u63 Z2815 63),(R Z7012 u46 46),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3764⟩,⟨⟨(R u79 Z752 79),Z5175,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2015,(R Z6434 u46 46),Z2015,Z2015⟩,⟨(R u90 Z3009 90),(R (R (R Z7508 u46 46) u88 88) u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4572 u100 100),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z5504 u112 112),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2342,(R (R (R Z6754 u4 4) u68 68) u82 82),Z2342,Z2342⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4811,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R Z1390 u92 92),(R (R Z5955 u4 4) u68 68),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2598 49),(R (R Z6850 u4 4) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3572⟩,⟨⟨Z671,(R Z5000 u76 76),Z671,Z671⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2870,(R Z7124 u46 46),Z2870,Z2870⟩,Z3847⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5220,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2104,Z6546,Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R (R Z7636 u40 40) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4692,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1177 u88 88),Z5637,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6789 u4 4) u46 46) u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u65 Z452 65),(R Z4867 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1465,(R (R Z5986 u4 4) u68 68),Z1465,Z1465⟩,⟨Z2667,(R (R Z6871 u4 4) u68 68),Z2667,Z2667⟩,Z3639⟩,⟨⟨Z708,(R Z5056 u76 76),Z708,Z708⟩,⟨Z1809,(R (R Z6178 u82 82) u88 88),Z1809,Z1809⟩,⟨(R u49 Z2921 49),(R (R Z7227 u82 82) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3879⟩,⟨⟨Z939,Z5257,Z939,Z939⟩,⟨Z2144,(R Z6623 u118 118),Z2144,Z2144⟩,⟨(R u108 Z3111 108),(R (R (R Z7683 u46 46) u92 92) u118 118),(R u108 Z3111 108),(R u108 Z3111 108)⟩,Z4232⟩⟩,⟨⟨⟨(R u86 Z276 86),(R (R Z4741 u76 76) u100 100),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1262 90),(R Z5703 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2526 113),(R (R Z6810 u4 4) u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨Z512,(R Z4914 u76 76),Z512,Z512⟩,⟨(R u32 Z1503 32),(R (R (R Z6022 u4 4) u68 68) u118 118),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2700,(R (R Z6915 u82 82) u118 118),Z2700,Z2700⟩,Z3704⟩,⟨⟨(R u15 Z727 15),Z5100,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),Z6326,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2966,(R (R Z7268 u46 46) u82 82),Z2966,Z2966⟩,Z4020⟩,⟨⟨Z971,Z5304,Z971,Z971⟩,⟨(R u108 Z2176 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3175,(R Z7768 u118 118),Z3175,Z3175⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4476 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),(R Z5466 u100 100),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6740 u4 4) u68 68),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z344 79),Z4778,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,(R Z5847 u112 112),Z1344,Z1344⟩,⟨(R u49 Z2548 49),(R (R Z6836 u4 4) u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R Z4965 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6071,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u127 Z2837 127),(R Z7021 u40 40),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3773⟩,⟨⟨Z758,(R Z5188 u112 112),Z758,Z758⟩,⟨Z2027,(R Z6470 u92 92),Z2027,Z2027⟩,⟨(R u63 Z3023 63),(R Z7523 u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4579 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1129,Z5508,Z1129,Z1129⟩,⟨Z2347,(R (R (R Z6758 u4 4) u68 68) u82 82),Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨(R u1 Z414 1),(R Z4834 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u32 Z1400 32),(R (R (R Z5962 u4 4) u68 68) u82 82),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2623 113),(R (R (R Z6856 u4 4) u40 40) u68 68),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3591⟩,⟨⟨Z692,(R (R Z5019 u76 76) u100 100),Z692,Z692⟩,⟨(R (R Z1759 u100 100) u102 102),Z6131,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R Z2883 u40 40),(R Z7148 u46 46),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5239,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2109,(R Z6556 u46 46),Z2109,Z2109⟩,⟨Z3071,(R (R Z7645 u40 40) u92 92),Z3071,Z3071⟩,(R Z4176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4710 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1187 32),Z5650,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6795 u4 4) u68 68) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3317⟩,⟨⟨Z470,Z4891,Z470,Z470⟩,⟨(R Z1471 u31 31),(R (R Z5994 u4 4) u68 68),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2678,(R (R (R (R Z6879 u4 4) u46 46) u68 68) u118 118),Z2678,Z2678⟩,Z3647⟩,⟨⟨Z712,(R Z5063 u100 100),Z712,Z712⟩,⟨(R Z1815 u100 100),(R Z6198 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2932 49),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3884⟩,⟨⟨Z949,(R Z5275 u100 100),Z949,Z949⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z6647 u40 40) u118 118),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u63 Z3127 63),(R Z7708 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4242⟩⟩,⟨⟨⟨(R u86 Z290 86),(R Z4749 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u90 Z1268 90),Z5707,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z6818 u4 4) u68 68) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3437⟩,⟨⟨(R u15 Z530 15),(R Z4920 u76 76),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z6028 u4 4) u68 68),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2738 113),(R (R Z6955 u46 46) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3719⟩,⟨⟨(R u15 Z735 15),(R Z5123 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1931 38),(R Z6350 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2987 u26 26),(R (R (R Z7288 u46 46) u82 82) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z4038⟩,⟨⟨Z977,(R Z5309 u112 112),Z977,Z977⟩,⟨Z2180,(R (R Z6722 u4 4) u68 68),Z2180,Z2180⟩,⟨(R Z3198 u46 46),(R (R Z7801 u40 40) u118 118),(R Z3198 u46 46),(R Z3198 u46 46)⟩,Z4360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24303 ok24303)
