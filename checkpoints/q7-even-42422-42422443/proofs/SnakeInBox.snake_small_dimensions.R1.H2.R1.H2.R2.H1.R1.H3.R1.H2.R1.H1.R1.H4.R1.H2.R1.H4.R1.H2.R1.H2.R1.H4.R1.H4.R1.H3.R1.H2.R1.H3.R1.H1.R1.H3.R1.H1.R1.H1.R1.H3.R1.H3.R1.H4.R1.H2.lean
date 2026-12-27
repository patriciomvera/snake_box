import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s26439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878287698908119056) (lf 57349) (lf 57349)) (node (lf 352291) (lf 131949449314328) (lf 352291) (lf 352291)) (node (lf 15906414733) (lf 666607518017028104) (lf 15906414733) (lf 15906414733)) (node (lf 138554908754148) (lf 1062926485121433612) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 900799099506311300) (lf 1080971125167358006) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 837769598330101906) (lf 900815591039369262) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 119311441748167) (lf 107758515421220) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056415) (lf 1098997066267262996) (lf 2056415) (lf 2056415))) (node (node (lf 5570256915) (lf 819734300642705424) (lf 5570256915) (lf 5570256915)) (node (lf 8120639513) (lf 1080963973643927606) (lf 8120639513) (lf 8120639513)) (node (lf 106994141370981130044981282) (lf 1062958370959122502) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 118759201669170) (lf 3326245) (lf 3326245))) (node (node (lf 12550627467) (lf 1008885489422041104) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 1135017065582329928) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1639371844329750628) (lf 1098953083654012936) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375445) (lf 118760544010310) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 107215269134360) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 7084387479601361141788) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 74773166686216) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121131065) (lf 801722100888141844) (lf 8121131065) (lf 8121131065))) (node (node (lf 1155085) (lf 963877535526600768) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 1080959576134516782) (lf 33538930286629) (lf 33538930286629)) (node (lf 123159866687688) (lf 134155384815652) (lf 123159866687688) (lf 123159866687688)) (node (lf 17249050865) (lf 891813885987192868) (lf 17249050865) (lf 17249050865))) (node (node (lf 29139004497941) (lf 8855139796094808195088) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001260044443) (lf 8265105217603160948794) (lf 138001260044443) (lf 138001260044443)) (node (lf 827429) (lf 14967046224) (lf 827429) (lf 827429)) (node (lf 3424567) (lf 8707746009480191049784) (lf 3424567) (lf 3424567))) (node (node (lf 10805813397) (lf 1080959575597105176) (lf 10805813397) (lf 10805813397)) (node (lf 127008023060679) (lf 113257751412814) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927759) (lf 7231952413996934955016) (lf 7449927759) (lf 7449927759)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 107212853379100) (lf 9463472261) (lf 9463472261)) (node (lf 1360121175480811534) (lf 8265042150715703230492) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 12396716473473078771784) (lf 891789698409218060) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16846119099) (lf 801722102901522452) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 963883583041880142) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296319124) (lf 9298023803242437673012) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1843419) (lf 122607895019576) (lf 1843419) (lf 1843419)) (node (lf 3326211) (lf 1062957271447273508) (lf 3326211) (lf 3326211))) (node (node (lf 810733704834072708) (lf 7084387473004291375120) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11658900736126696767540) (lf 8855365002464456196160) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2023655) (lf 1099008066416705644) (lf 2023655) (lf 2023655)) (node (lf 3178821) (lf 945863679390810172) (lf 3178821) (lf 3178821))) (node (node (lf 1319063) (lf 900825483422728216) (lf 1319063) (lf 1319063)) (node (lf 5436416009) (lf 1008923970718318676) (lf 5436416009) (lf 5436416009)) (node (lf 16175194349) (lf 7305793433487435923464) (lf 16175194349) (lf 16175194349)) (lf 3309933))) (node (node (node (lf 13355835527) (lf 1135014320159031342) (lf 13355835527) (lf 13355835527)) (node (lf 1581201) (lf 8855446047466539712540) (lf 1581201) (lf 1581201)) (node (lf 1089990970954113218) (lf 1004411578487455764) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1056891) (lf 7305793440084505690132) (lf 1056891) (lf 1056891))) (node (node (lf 44531361882121) (lf 1008923977362178134) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 963869284357554228) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 1004411581708681284) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 1098993765584617508) (lf 3424537) (lf 3424537))) (node (node (lf 84626873552489231146975240) (lf 900799098364952592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12953526433) (lf 9298167925027583557696) (lf 12953526433) (lf 12953526433)) (node (lf 7315742763) (lf 7453151213295266594824) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 909834882237677636) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 1008919572671741976) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519691862294538) (lf 9298167937122211463254) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 9002956938666584981512) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 878307490117713936) (lf 548869) (lf 548869)) (node (lf 15503646895) (lf 7379481341585722294300) (lf 15503646895) (lf 15503646895)) (node (lf 44535523139655) (lf 860285394489851912) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135041812513980596) (lf 972878683977482252) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1138699) (lf 900827140340645946) (lf 1138699) (lf 1138699)) (node (lf 1089973376620322962) (lf 963865983540953134) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441649815) (lf 111057050353700) (lf 119311441649815) (lf 119311441649815)) (node (lf 1958079) (lf 93463857414180) (lf 1958079) (lf 1958079))) (node (node (lf 12013707411) (lf 79170474541072) (lf 12013707411) (lf 12013707411)) (node (lf 105565532897460) (lf 8855446061760190873654) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 111057050402890) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 9002893911361545863218) (lf 3162411) (lf 3162411))) (node (node (lf 1286173) (lf 783712100156669976) (lf 1286173) (lf 1286173)) (node (lf 13490495621) (lf 8855419050058031251528) (lf 13490495621) (lf 13490495621)) (node (lf 16980484331) (lf 765686708812726280) (lf 16980484331) (lf 16980484331)) (node (lf 3408215) (lf 1098989367538090058) (lf 3408215) (lf 3408215)))) (node (node (node (lf 873778601320824964) (lf 117660831105048) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 10994736881380117200906) (lf 837755300651417628) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998018190) (lf 122610043125768) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389615707) (lf 81369229459476) (lf 8389615707) (lf 8389615707))) (node (node (lf 1206980094371930116) (lf 105561169854499) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64325255864357) (lf 8855256909476329340980) (lf 64325255864357) (lf 64325255864357)) (node (lf 50033349713947) (lf 122610043404330) (lf 50033349713947) (lf 50033349713947)) (node (lf 17248952513) (lf 1062950674377408548) (lf 17248952513) (lf 17248952513))) (node (node (lf 46732801187861) (lf 8855220860888101011472) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998013082) (lf 9298239979323086733370) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564549) (lf 118761349439570) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 8707755016679445807160) (lf 3391803) (lf 3391803))) (node (node (lf 270363) (lf 1008905279020367896) (lf 270363) (lf 270363)) (node (lf 8486466154191170060422) (lf 8855401038958056620110) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 7748461248061741924360) (lf 16175194343) (lf 16175194343)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 1080971123422527516) (lf 13221601413) (lf 13221601413)) (node (lf 1433771) (lf 8043708243428550230044) (lf 1433771) (lf 1433771)) (node (lf 12396716473473078722576) (lf 1004418175020449804) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 14020102025499227619436) (lf 7231952420594004721684) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 9731956871) (lf 1080977173353726030) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 8265042163909842763828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794205) (lf 122610043519032) (lf 1794205) (lf 1794205)) (node (lf 3244301) (lf 1062958370958917668) (lf 3244301) (lf 3244301))) (node (node (lf 3691192343) (lf 864770298930003984) (lf 3691192343) (lf 3691192343)) (node (lf 516151) (lf 1080969471202066496) (lf 516151) (lf 516151)) (node (lf 843849) (lf 6789032397843495747592) (lf 843849) (lf 843849)) (node (lf 3293509) (lf 118760812396604) (lf 3293509) (lf 3293509))) (node (node (lf 1269911) (lf 1008911876090232856) (lf 1269911) (lf 1269911)) (node (lf 119310502109321) (lf 119854821228628) (lf 119310502109321) (lf 119310502109321)) (node (lf 7852679251) (lf 9002893888271801679880) (lf 7852679251) (lf 7852679251)) (lf 3482023))) (node (node (node (lf 1122313) (lf 1008913530995081268) (lf 1122313) (lf 1122313)) (node (lf 131954281660560) (lf 1134992876326813724) (lf 131954281660560) (lf 131954281660560)) (node (lf 8929206034056095482002) (lf 122605479264276) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1007727) (lf 972885281584218132) (lf 1007727) (lf 1007727))) (node (node (lf 10035389081661512728588) (lf 1008926176385433690) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825655833) (lf 1008905280631341108) (lf 3825655833) (lf 3825655833)) (node (lf 1585337444088922192) (lf 945863680263340100) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3473693) (lf 7231952432688632627242) (lf 3473693) (lf 3473693))) (node (node (lf 10330428900450345598984) (lf 8265069165716397735952) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1597507) (lf 927851480038883400) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 8707529810309797806088) (lf 16040960235) (lf 16040960235)) (node (lf 3490127) (lf 945863679390908484) (lf 3490127) (lf 3490127))) (node (node (lf 6509830169) (lf 123151745450008) (lf 6509830169) (lf 6509830169)) (node (lf 13893197963) (lf 9298167939321234718810) (lf 13893197963) (lf 13893197963)) (node (lf 68727329415253) (lf 6789068428839538032652) (lf 68727329415253) (lf 68727329415253)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 981891930814890000) (lf 286739) (lf 286739)) (node (lf 15436464262) (lf 6862999529118679597084) (lf 15436464262) (lf 15436464262)) (node (lf 61028197556295) (lf 882780300131205128) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147447) (lf 7748515293456293724172) (lf 8121147447) (lf 8121147447))) (node (node (lf 5033517067) (lf 981891933633462330) (lf 5033517067) (lf 5033517067)) (node (lf 31339638579221) (lf 95665565368366) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 14965932068) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8658067553) (lf 97860561813540) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013756563) (lf 6641530507245635469328) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8265006138411358617658) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 122610043666506) (lf 1990891) (lf 1990891)) (node (lf 3359023) (lf 882806686598266936) (lf 3359023) (lf 3359023))) (node (node (lf 10478020867438799962132) (lf 900805692213133336) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630151028807) (lf 1008916275747618888) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974509) (lf 7231925392399170682888) (lf 1974509) (lf 1974509)) (node (lf 3359067) (lf 118761349333072) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 138551552344088) (lf 2483101701) (lf 2483101701)) (node (lf 15772115115) (lf 864776895999770652) (lf 15772115115) (lf 15772115115)) (node (lf 44535523123217) (lf 1098953083654496264) (lf 44535523123217) (lf 44535523123217)) (node (lf 16980599027) (lf 1098959680723779604) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537279629) (lf 927851487487967304) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299797) (lf 837768494790950964) (lf 64325524299797) (lf 64325524299797)) (node (lf 12765696389844702937114) (lf 1004410480989077554) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3187075) (lf 111055640952868) (lf 3187075) (lf 3187075))) (node (node (lf 83418980840616371454885892) (lf 7379508356586416799760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064504349) (lf 8043681241621995257920) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906676933) (lf 1098993765584617535) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 1098979471933440056) (lf 3350935) (lf 3350935))) (node (node (lf 221207) (lf 864791188308672536) (lf 221207) (lf 221207)) (node (lf 4899528773) (lf 9298140911126400680014) (lf 4899528773) (lf 4899528773)) (node (lf 16040943791) (lf 882780298319200264) (lf 16040943791) (lf 16040943791)) (lf 3260771))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 1958063) (lf 1008892084881096732) (lf 1958063) (lf 1958063)) (node (lf 63228026216531) (lf 1098955282677751820) (lf 63228026216531) (lf 63228026216531)) (node (lf 139105067245805) (lf 972878684514353172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745222791) (lf 119859854393428) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 8265069185507607035956) (lf 135802102669491) (lf 135802102669491)) (node (lf 2072733) (lf 111057050353724) (lf 2072733) (lf 2072733)) (node (lf 3440913) (lf 1062960569982205988) (lf 3440913) (lf 3440913))) (node (node (lf 5838921751) (lf 8855301925681393827856) (lf 5838921751) (lf 5838921751)) (node (lf 1564855) (lf 8265105220901695832128) (lf 1564855) (lf 1564855)) (node (lf 991345) (lf 972854494452875272) (lf 991345) (lf 991345)) (node (lf 3227975) (lf 129756868476988) (lf 3227975) (lf 3227975))) (node (node (lf 1237135) (lf 927851479636181016) (lf 1237135) (lf 1237135)) (node (lf 972888033719779464) (lf 1135039055815114836) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846332147) (lf 972888579313844232) (lf 16846332147) (lf 16846332147)) (lf 3309941))) (node (node (node (lf 40133852274697) (lf 1135014320561684532) (lf 40133852274697) (lf 40133852274697)) (node (lf 92487031301390908245950482) (lf 8855256906177794457646) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 1062972117538930708) (lf 64327135043605) (lf 64327135043605)) (node (lf 115457138689183988937637950) (lf 7748542319452104507412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940489) (lf 1080987068958376032) (lf 9731940489) (lf 9731940489)) (node (lf 35737953542169) (lf 1135006070466347060) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450596896) (lf 1062957271447494724) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3408159) (lf 882798990822244394) (lf 3408159) (lf 3408159))) (node (node (lf 6107144219) (lf 981863889644453904) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 8855365006862502707272) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 74770817515528) (lf 16040943787) (lf 16040943787)) (node (lf 3260753) (lf 972892981386952772) (lf 3260753) (lf 3260753))) (node (node (lf 10805813393) (lf 1008923970718318616) (lf 10805813393) (lf 10805813393)) (node (lf 1663173) (lf 1080987063925211232) (lf 1663173) (lf 1663173)) (node (lf 66528306045013) (lf 9002677717688710758412) (lf 66528306045013) (lf 66528306045013)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 107212852920344) (lf 1204357) (lf 1204357)) (node (lf 466981) (lf 8264952078723155656732) (lf 466981) (lf 466981)) (node (lf 100949364644900102929432590) (lf 909832137216704520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880247) (lf 9002902897670079692812) (lf 16577880247) (lf 16577880247))) (node (node (lf 11476885643) (lf 1135014320964337722) (lf 11476885643) (lf 11476885643)) (node (lf 64325524299827) (lf 8265123225404600696878) (lf 64325524299827) (lf 64325524299827)) (node (lf 123159866687688) (lf 14967046180) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658034753) (lf 1062947375842476068) (lf 8658034753) (lf 8658034753))) (node (node (lf 1220629) (lf 7600761199080276983824) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 8855337977568157040698) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1099000918181838922) (lf 1876069) (lf 1876069)) (node (lf 3277107) (lf 7305793459875714990136) (lf 3277107) (lf 3277107))) (node (node (lf 86322065875085) (lf 1134992876326060056) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1135017065582624840) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 972875385174114312) (lf 1957999) (lf 1957999)) (lf 3539291))) (node (node (node (lf 4630618117) (lf 878307490923020316) (lf 4630618117) (lf 4630618117)) (node (lf 15906201741) (lf 9298023790048298139676) (lf 15906201741) (lf 15906201741)) (node (lf 62128917192777) (lf 76972189581324) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315739) (lf 6789203541226405904404) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286285) (lf 1008916280780783688) (lf 1286285) (lf 1286285)) (node (lf 134702322573461) (lf 864790090139303988) (lf 134702322573461) (lf 134702322573461)) (node (lf 16846119115) (lf 122610043469874) (lf 16846119115) (lf 16846119115)) (node (lf 3252619) (lf 134148203708452) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 8855247882485865283600) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723839311925) (lf 9298059838636526469184) (lf 68723839311925) (lf 68723839311925)) (node (lf 843847) (lf 129757339123820) (lf 843847) (lf 843847)) (node (lf 3473729) (lf 1098997068683182136) (lf 3473729) (lf 3473729))) (node (node (lf 188431) (lf 864793387331960856) (lf 188431) (lf 188431)) (node (lf 4899528713) (lf 1080977168320561230) (lf 4899528713) (lf 4899528713)) (node (lf 8855513644349823500462) (lf 945830694041911304) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 963877534318641198) (lf 10134560903) (lf 10134560903)) (node (lf 1581231) (lf 8043744272225569259548) (lf 1581231) (lf 1581231)) (node (lf 102158438020456222074355730) (lf 1004400583371014164) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249050869) (lf 81369229656084) (lf 17249050869) (lf 17249050869))) (node (node (lf 1187857) (lf 131954482479188) (lf 1187857) (lf 1187857)) (node (lf 12282388631) (lf 1080962874132299828) (lf 12282388631) (lf 12282388631)) (node (lf 778331) (lf 122609640030268) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 129749620490276) (lf 3277077) (lf 3277077))) (node (node (lf 14429642887) (lf 900799095949033488) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 8855419045659984740416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 6567707497755597504520) (lf 1925227) (lf 1925227)) (node (lf 3195211) (lf 7748524331441874059332) (lf 3195211) (lf 3195211))) (node (node (lf 1826959) (lf 1080973869248479256) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 981902374564741206) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577880243) (lf 1062924286098538504) (lf 16577880243) (lf 16577880243)) (lf 3424633))) (node (node (node (lf 110510650499207) (lf 107214598209590) (lf 110510650499207) (lf 110510650499207)) (node (lf 133602945179827) (lf 7600959373956556062766) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 122607492284452) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105567) (lf 1098959680724140052) (lf 2105567) (lf 2105567))) (node (node (lf 1204243) (lf 1135039060579942512) (lf 1204243) (lf 1204243)) (node (lf 66524279119897) (lf 8265042165009354391606) (lf 66524279119897) (lf 66524279119897)) (node (lf 876645) (lf 108858027147334) (lf 876645) (lf 876645)) (node (lf 3178789) (lf 972878686527619122) (lf 3178789) (lf 3178789))) (node (node (lf 12550643867) (lf 963849493148254224) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 981894675970031688) (lf 1728707) (lf 1728707)) (node (lf 9224444023324234301610) (lf 74772159692808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227987) (lf 9003074065242245660740) (lf 3227987) (lf 3227987))) (node (node (lf 15100813457) (lf 119854821228568) (lf 15100813457) (lf 15100813457)) (node (lf 1663117) (lf 107764958093380) (lf 1663117) (lf 1663117)) (node (lf 112434528969722038816768052) (lf 909804095509135372) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539327))))) (node (node (node (node (node (lf 90117) (lf 878297594512916496) (lf 90117) (lf 90117)) (node (lf 417827) (lf 1135039055815114776) (lf 417827) (lf 417827)) (node (lf 1941645) (lf 1004384089891045384) (lf 1941645) (lf 1941645)) (node (lf 1135041812513980596) (lf 801717703512834060) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 109960357789828) (lf 107214598504502) (lf 109960357789828) (lf 109960357789828)) (node (lf 1089973376620331187) (lf 927837186387722286) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 135804250415315) (lf 122608700391460) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023663) (lf 9003074038853966594068) (lf 2023663) (lf 2023663))) (node (node (lf 5570453523) (lf 864770297587499024) (lf 5570453523) (lf 5570453523)) (node (lf 106115288719541) (lf 8043744286519220420662) (lf 106115288719541) (lf 106115288719541)) (node (lf 1892581) (lf 1098987168514752575) (lf 1892581) (lf 1892581)) (node (lf 3375401) (lf 1098976173398392882) (lf 3375401) (lf 3375401))) (node (node (lf 14698111115) (lf 9298167898639304491024) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 8265105225299742343240) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1639378441600868458) (lf 6789167505832317108232) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3424597) (lf 1098987168514834502) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204363) (lf 109964249595928) (lf 1204363) (lf 1204363)) (node (lf 10994520702000933650442) (lf 7379535384781250838556) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1071978770998051014) (lf 122604673957896) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13872528070710259515448) (lf 828743699055018004) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1206973497100812292) (lf 981891934036115520) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 33538930286613) (lf 9298239972726016966702) (lf 33538930286613) (lf 33538930286613)) (node (lf 15034163400) (lf 1004410480452206634) (lf 15034163400) (lf 15034163400)) (node (lf 17249050849) (lf 101160438923300) (lf 17249050849) (lf 17249050849))) (node (node (lf 46731190542357) (lf 702640714760290320) (lf 46731190542357) (lf 46731190542357)) (node (lf 855786745484361882) (lf 8265123232001670463546) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852630117) (lf 129749620613200) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 9002893914660080746552) (lf 3506487) (lf 3506487))) (node (node (lf 10805813389) (lf 95665565057048) (lf 10805813389) (lf 10805813389)) (node (lf 127008023109831) (lf 1135020364117213262) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449927727) (lf 7305739390291907379208) (lf 7449927727) (lf 7449927727)) (lf 3473761))) (node (node (node (lf 10000343173) (lf 963877533110681628) (lf 10000343173) (lf 10000343173)) (node (lf 1360147564766552106) (lf 8855337961075482624028) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 12396644407632502259728) (lf 909804096918732812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298289549712696230074) (lf 972875385979420692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301739535) (lf 981897981551394894) (lf 5301739535) (lf 5301739535)) (node (lf 134152566751380) (lf 7600959377255090946100) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980386011) (lf 1004413779926663224) (lf 16980386011) (lf 16980386011)) (node (lf 3211529) (lf 1098986069003108388) (lf 3211529) (lf 3211529))) (node (node (lf 98966516703364) (lf 9297996761853464100880) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658900734477227950108) (lf 927847084408291392) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892551) (lf 5460866824533992112136) (lf 1892551) (lf 1892551)) (node (lf 3195205) (lf 118760409694268) (lf 3195205) (lf 3195205))) (node (node (lf 1319055) (lf 927847081589604376) (lf 1319055) (lf 1319055)) (node (lf 119310502125765) (lf 1080981565829988436) (lf 119310502125765) (lf 119310502125765)) (node (lf 17248952557) (lf 882780299124572168) (lf 17248952557) (lf 17248952557)) (lf 3342701))) (node (node (node (lf 1237127) (lf 900827139937992756) (lf 1237127) (lf 1237127)) (node (lf 1974465) (lf 9298167905236374257692) (lf 1974465) (lf 1974465)) (node (lf 981902380672499858) (lf 909808494965243924) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056887) (lf 7453367392674450538516) (lf 1056887) (lf 1056887))) (node (node (lf 10035172900632860393480) (lf 1080981571400237142) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 8265123228703135580212) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 909834883244310596) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 129756868476964) (lf 3490073) (lf 3490073))) (node (node (lf 10330320810210796666888) (lf 9298059812248247402512) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 17248559289) (lf 1080969471739166784) (lf 17248559289) (lf 17248559289)) (node (lf 7449960523) (lf 666607517010395144) (lf 7449960523) (lf 7449960523)) (node (lf 3359055) (lf 7748542345840383574084) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 1080977167783411736) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233317385788735498) (lf 1135024762164019286) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007157) (lf 1062968268442927112) (lf 2007157) (lf 2007157)) (lf 3219847)))) (node (node (node (node (lf 90119) (lf 927848735286345744) (lf 90119) (lf 90119)) (node (lf 15503646855) (lf 783712102706954268) (lf 15503646855) (lf 15503646855)) (node (lf 61028331806795) (lf 105012487749640) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554908639412) (lf 882782497342455820) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1812045835) (lf 927848738104918074) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 981880382318870574) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 122609103093796) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445859000902036996286) (lf 945849385739436068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161191059) (lf 1008885487810838544) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 1080963974181027894) (lf 12416630964) (lf 12416630964)) (node (lf 1925351) (lf 945866978798223434) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 945853783786258482) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 810733698323546136) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 981894677983346760) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941739) (lf 972870987127537672) (lf 1941739) (lf 1941739)) (node (lf 3424599) (lf 972892981789605962) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 119859854393368) (lf 1089541) (lf 1089541)) (node (lf 12550791339) (lf 9297996768450533867548) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 1062954524547579912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389615675) (lf 945837291111481364) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246859) (lf 105561169879104) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 7084387492795500675124) (lf 64325255864341) (lf 64325255864341)) (node (lf 12765696389844703002698) (lf 1062942977796333610) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17248821441) (lf 1098979471933243428) (lf 17248821441) (lf 17248821441))) (node (node (lf 83417800140907063963435012) (lf 783705508053106704) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35738222026805) (lf 1135009369001230394) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852564517) (lf 122610043732050) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 972888582535069752) (lf 3506491) (lf 3506491))) (node (node (lf 270359) (lf 1080962874132037656) (lf 270359) (lf 270359)) (node (lf 8486466157489704943750) (lf 8265123242996786741326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 972878683709046792) (lf 16175194319) (lf 16175194319)) (lf 3162467))) (node (node (node (lf 13221666949) (lf 107212853674012) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 8265069172313467502620) (lf 11745452175) (lf 11745452175)) (node (lf 1728595) (lf 118756651819020) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419772) (lf 7453313349478921994260) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892722831) (lf 113262784872526) (lf 13892722831) (lf 13892722831)) (node (lf 11437512784544570728470) (lf 8855337974269622157364) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 2072801) (lf 1099000916973879352) (lf 2072801) (lf 2072801)) (node (lf 3293453) (lf 1098987168514752548) (lf 3293453) (lf 3293453))) (node (node (lf 5838675991) (lf 7896071233846752313360) (lf 5838675991) (lf 5838675991)) (node (lf 516143) (lf 105561170018368) (lf 516143) (lf 516143)) (node (lf 8121098341) (lf 630578718649188360) (lf 8121098341) (lf 8121098341)) (node (lf 3342661) (lf 14496170044) (lf 3342661) (lf 3342661))) (node (node (lf 1269903) (lf 1080969471201902616) (lf 1269903) (lf 1269903)) (node (lf 118760746303684) (lf 1080987063388209236) (lf 118760746303684) (lf 118760746303684)) (node (lf 7852679219) (lf 891787498379329544) (lf 7852679219) (lf 7852679219)) (lf 3506545))) (node (node (node (lf 1140924423) (lf 1080962874132037667) (lf 1140924423) (lf 1140924423)) (node (lf 1466419) (lf 7084360467899201519662) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 1004418175557320724) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007711) (lf 9002893894868871446548) (lf 1007711) (lf 1007711))) (node (node (lf 10035389081661512728584) (lf 1080983770423492698) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8120639543) (lf 9298167918430513791028) (lf 8120639543) (lf 8120639543)) (node (lf 1585320401457250336) (lf 1004418178778546244) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490077) (lf 7453313361573549899818) (lf 3490077) (lf 3490077))) (node (node (lf 10330428900450345582600) (lf 8855364976076177129488) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 565315) (lf 7896134315027861192776) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 9002677715489687502856) (lf 16846266603) (lf 16846266603)) (node (lf 3178833) (lf 118760409792580) (lf 3178833) (lf 3178833))) (node (node (lf 4362346513) (lf 131948912214040) (lf 4362346513) (lf 4362346513)) (node (lf 14698504331) (lf 1080983765390327898) (lf 14698504331) (lf 14698504331)) (node (lf 68727597867109) (lf 666609714691473420) (lf 68727597867109) (lf 68727597867109)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913528579162128) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15436529798) (lf 7084360458003596869660) (lf 15436529798) (lf 15436529798)) (node (lf 61028197556239) (lf 1004410478170505224) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986798647) (lf 972885281047347212) (lf 7986798647) (lf 7986798647))) (node (node (lf 11476770955) (lf 1008913531397734458) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 1135002771931168814) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061472918) (lf 115455096930340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067521) (lf 97861903990820) (lf 8658067521) (lf 8658067521))) (node (node (lf 14161240211) (lf 6862891436130552741904) (lf 14161240211) (lf 14161240211)) (node (lf 33539064487979) (lf 8855301948771138011194) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1062960569982378058) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 101160438956088) (lf 3506479) (lf 3506479))) (node (node (lf 10478020867438799962124) (lf 1008892084880637976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 9298167929425630068808) (lf 56630687948871) (lf 56630687948871)) (node (lf 16980484325) (lf 7453286321284087955464) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 1098993765584617552) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 878297595318222876) (lf 4630585349) (lf 4630585349)) (node (lf 1053944579064422538) (lf 8265006121918684200988) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 62128917192783) (lf 1099000913752653832) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980599019) (lf 6789167512429386874900) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 109964249694280) (lf 1187981) (lf 1187981)) (node (lf 64324987297813) (lf 9297996781644673400884) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569931) (lf 1004413779524010034) (lf 14698569931) (lf 14698569931)) (node (lf 3195139) (lf 5369200676) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840616371656237060) (lf 7600869285471334072336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570860085) (lf 8265042170506912530496) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443547845) (lf 1098993765584724050) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 972892980581646392) (lf 3375425) (lf 3375425))) (node (node (lf 221199) (lf 981884780365135896) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 8855446074954330406990) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 891787497708158984) (lf 16040911055) (lf 16040911055)) (lf 3309923))) (node (node (node (lf 4764852231) (lf 927848737299611694) (lf 4764852231) (lf 4764852231)) (node (lf 11745452175) (lf 1080949679992766492) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 1099000914021089292) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599029) (lf 8707691946493453205524) (lf 16980599029) (lf 16980599029))) (node (node (lf 13892706439) (lf 123158389325908) (lf 13892706439) (lf 13892706439)) (node (lf 12416639127) (lf 8855364995867386429492) (lf 12416639127) (lf 12416639127)) (node (lf 138553499271324) (lf 122609103093820) (lf 138553499271324) (lf 138553499271324)) (node (lf 3457297) (lf 1098989367538040868) (lf 3457297) (lf 3457297))) (node (node (lf 12282159251) (lf 864770301345923088) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 8855401031261475225664) (lf 1564847) (lf 1564847)) (node (lf 925769) (lf 8707493781512778776584) (lf 925769) (lf 925769)) (node (lf 3260743) (lf 134154915053628) (lf 3260743) (lf 3260743))) (node (node (lf 1564823) (lf 109956800512024) (lf 1564823) (lf 1564823)) (node (lf 118760746303624) (lf 138546787582036) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662547) (lf 8707773004689676255240) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 4899086345) (lf 878304194132918326) (lf 4899086345) (lf 4899086345)) (node (lf 92487031319405306755432466) (lf 7379562416274619760686) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1531287650685304900) (lf 1098959680724262932) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105595) (lf 972888580119150612) (lf 2105595) (lf 2105595))) (node (node (lf 10805715085) (lf 123158389522528) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023605) (lf 864791192066850870) (lf 66524816023605) (lf 66524816023605)) (node (lf 17248821465) (lf 1098986069003329604) (lf 17248821465) (lf 17248821465)) (node (lf 3440927) (lf 972885283060613162) (lf 3440927) (lf 3440927))) (node (node (lf 6107389979) (lf 1080943082922999824) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 927851482454802504) (lf 1614019) (lf 1614019)) (node (lf 16846250187) (lf 882780298319003656) (lf 16846250187) (lf 16846250187)) (node (lf 3293521) (lf 9002956971651933814852) (lf 3293521) (lf 3293521))) (node (node (lf 12953329821) (lf 117655797940248) (lf 12953329821) (lf 12953329821)) (node (lf 15906463941) (lf 9298240000213807661152) (lf 15906463941) (lf 15906463941)) (node (lf 66528305913909) (lf 801717702841630732) (lf 66528305913909) (lf 66528305913909)) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 107214061027352) (lf 1597573) (lf 1597573)) (node (lf 303113) (lf 8855247889082935050268) (lf 303113) (lf 303113)) (node (lf 131405532717255) (lf 909801897895477256) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577781975) (lf 9002920912068589207564) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624369291) (lf 900827140743299136) (lf 13624369291) (lf 13624369291)) (node (lf 29140480991253) (lf 981880384332185646) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866687688) (lf 129749620613156) (lf 123159866687688) (lf 123159866687688)) (node (lf 8657969249) (lf 1098976173398310948) (lf 8657969249) (lf 8657969249))) (node (node (lf 46730922074131) (lf 702640712344371216) (lf 46730922074131) (lf 46730922074131)) (node (lf 102816351084699) (lf 9298059835337991585850) (lf 102816351084699) (lf 102816351084699)) (node (lf 893029) (lf 115455096930384) (lf 893029) (lf 893029)) (node (lf 3309875) (lf 882806687403638840) (lf 3309875) (lf 3309875))) (node (node (lf 10537361557) (lf 810743593928343576) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821732469624815622) (lf 981897974504915022) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584211023) (lf 8707664918298619166728) (lf 7584211023) (lf 7584211023)) (lf 3318163))) (node (node (node (lf 2483200005) (lf 900805692213452828) (lf 2483200005) (lf 2483200005)) (node (lf 1941645) (lf 7600959364060951412764) (lf 1941645) (lf 1941645)) (node (lf 53331750363153) (lf 122604942032908) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315707) (lf 801722101559345172) (lf 16846315707) (lf 16846315707))) (node (node (lf 1171471) (lf 109964249989192) (lf 1171471) (lf 1171471)) (node (lf 134702591025301) (lf 8265006135112823734324) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698504347) (lf 1062947375842844722) (lf 14698504347) (lf 14698504347)) (node (lf 3285391) (lf 107757508788260) (lf 3285391) (lf 3285391))) (node (node (lf 85771907383428) (lf 810727105817378832) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723839311901) (lf 927847081992372288) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 134154915053663) (lf 16040911047) (lf 16040911047)) (node (lf 3506497) (lf 9003074058645175894072) (lf 3506497) (lf 3506497))) (node (node (lf 778263) (lf 1008908577555300376) (lf 778263) (lf 778263)) (node (lf 5436416069) (lf 9298239990318203011150) (lf 5436416069) (lf 5436416069)) (node (lf 1974385) (lf 118756383096840) (lf 1974385) (lf 1974385)) (lf 3178861))) (node (node (node (lf 1122439) (lf 1008913530592428078) (lf 1122439) (lf 1122439)) (node (lf 1433745) (lf 8265105201110486532124) (lf 1433745) (lf 1433745)) (node (lf 133605361377491) (lf 122605479100436) (lf 133605361377491) (lf 133605361377491)) (node (lf 17249050861) (lf 118757188403220) (lf 17249050861) (lf 17249050861))) (node (node (lf 9346855575561) (lf 13087211604) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388723) (lf 98964100251700) (lf 16577388723) (lf 16577388723)) (node (lf 778327) (lf 14967046204) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 134148203872292) (lf 3293461) (lf 3293461))) (node (node (lf 14429905047) (lf 8043681215233716191248) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 981890279936835648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 6789068426640514777096) (lf 7449976939) (lf 7449976939)) (node (lf 3244363) (lf 972886384317087812) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627507527822) (lf 109959216431128) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694914) (lf 9298140915524447191126) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846315731) (lf 1098953083654373384) (lf 16846315731) (lf 16846315731)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 963877534855512118) (lf 110510650499205) (lf 110510650499205)) (node (lf 133603213615283) (lf 900815588623450158) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003799) (lf 105015708942372) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105535) (lf 972892978165727252) (lf 2105535) (lf 2105535))) (node (node (lf 1543675923) (lf 138551552344184) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 8855337975369133785142) (lf 4362543129) (lf 4362543129)) (node (lf 876647) (lf 122608834707526) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 9002839868166017318962) (lf 3227941) (lf 3227941))) (node (node (lf 14698127515) (lf 8265123208911926280208) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1008916274136907848) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 945830694041714696) (lf 1941613) (lf 1941613)) (node (lf 3277139) (lf 909835981749305414) (lf 3277139) (lf 3277139))) (node (node (lf 15101075617) (lf 1080987063388209176) (lf 15101075617) (lf 15101075617)) (node (lf 15906463885) (lf 860264503768612872) (lf 15906463885) (lf 15906463885)) (node (lf 112434676543674628493180980) (lf 76971182948364) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 13086916643))))) (node (node (node (node (node (lf 155653) (lf 878301992559493136) (lf 155653) (lf 155653)) (node (lf 10773348927598900822020) (lf 138546787581976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 129755929673868) (lf 74773166325768) (lf 129755929673868) (lf 129755929673868)) (node (lf 138554908754100) (lf 7231952416195958210572) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 109960827576454) (lf 1135014320695902262) (lf 109960827576454) (lf 109960827576454)) (node (lf 1089971177462849682) (lf 8855364992568851546158) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311441748119) (lf 108858027065380) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023615) (lf 828755793682972708) (lf 2023615) (lf 2023615))) (node (node (lf 10134659219) (lf 900799095143333904) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897460) (lf 8265123229802647207990) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 1098987168514957382) (lf 1925349) (lf 1925349)) (node (lf 3424553) (lf 882803388868755506) (lf 3424553) (lf 3424553))) (node (node (lf 14698373275) (lf 1080943083460100112) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 8855401035659521736776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441399517284) (lf 765686707470549000) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3539285) (lf 9002956972751445442630) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597579) (lf 113262784528408) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 8264979100320919928860) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 999912930287337614) (lf 1004418174752014344) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2056315) (lf 81367887282196) (lf 2056315) (lf 2056315))) (node (node (lf 1206980094371930122) (lf 1008913531800387648) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64325524332597) (lf 1135002771931463726) (lf 64325524332597) (lf 64325524332597)) (node (lf 1794139) (lf 93464864358442) (lf 1794139) (lf 1794139)) (node (lf 17249050817) (lf 945857082320945188) (lf 17249050817) (lf 17249050817))) (node (node (lf 46730922074117) (lf 9297861653864642740240) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126004372998078634) (lf 9298167921729048674362) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693637) (lf 134148203995216) (lf 7315693637) (lf 7315693637)) (node (lf 3522871) (lf 891813886658396216) (lf 3522871) (lf 3522871))) (node (node (lf 10537312397) (lf 864790088797028376) (lf 10537312397) (lf 10537312397)) (node (lf 7896134315035445444742) (lf 8043744299713359953998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 7453313342881852227592) (lf 7449731119) (lf 7449731119)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 981891931620196380) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 900805695434719260) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12396716465226540187664) (lf 76972189941772) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 5301985295) (lf 1008919579315667022) (lf 5301985295) (lf 5301985295)) (node (lf 134152768102548) (lf 900818887158333492) (lf 134152768102548) (lf 134152768102548)) (node (lf 15101288605) (lf 101161445752888) (lf 15101288605) (lf 15101288605)) (node (lf 3326217) (lf 108857020432420) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 7379562399781945344016) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 9298086860234290741312) (lf 532543) (lf 532543)) (node (lf 925799) (lf 630578717038575624) (lf 925799) (lf 925799)) (node (lf 3227973) (lf 1098986069003108412) (lf 3227973) (lf 3227973))) (node (node (lf 1564833) (lf 105558753935384) (lf 1564833) (lf 1564833)) (node (lf 110514274869385) (lf 1008926169741606996) (lf 110514274869385) (lf 110514274869385)) (node (lf 140753663541484) (lf 7748515291257270468616) (lf 140753663541484) (lf 140753663541484)) (lf 3285391))) (node (node (node (lf 13355901063) (lf 107214463991860) (lf 13355901063) (lf 13355901063)) (node (lf 1974417) (lf 1080949680529866780) (lf 1974417) (lf 1974417)) (node (lf 1089988771729391762) (lf 1004413777510744084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056863) (lf 882786896194338836) (lf 1056863) (lf 1056863))) (node (node (lf 82209907356971112272592904) (lf 117660831383638) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362543159) (lf 981883682867068980) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 1004413780731969604) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 134154915053604) (lf 3522841) (lf 3522841))) (node (node (lf 10330428900450345598996) (lf 7896134284241535614992) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 17248559265) (lf 9298239982621621616704) (lf 17248559265) (lf 17248559265)) (node (lf 7449960491) (lf 7748299118475156291592) (lf 7449960491) (lf 7449960491)) (node (lf 3408207) (lf 972888583340376132) (lf 3408207) (lf 3408207))) (node (node (lf 2214797329) (lf 113257751363608) (lf 2214797329) (lf 2214797329)) (node (lf 14698537163) (lf 8855446081551400173658) (lf 14698537163) (lf 14698537163)) (node (lf 68727597867123) (lf 1098997065461956616) (lf 68727597867123) (lf 68727597867123)) (lf 3375485)))) (node (node (node (node (lf 155655) (lf 107212048072720) (lf 155655) (lf 155655)) (node (lf 12215238790) (lf 8855220867485170778140) (lf 12215238790) (lf 12215238790)) (node (lf 61028331806791) (lf 122604673794056) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023543) (lf 1098955282677465100) (lf 2023543) (lf 2023543))) (node (node (lf 2885787659) (lf 107214866645050) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286643) (lf 1008901980485746734) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571270) (lf 5369225252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8658067577) (lf 118758664650788) (lf 8658067577) (lf 8658067577))) (node (node (lf 12013723795) (lf 1080943082922508304) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 7379562422871689527354) (lf 12886417590) (lf 12886417590)) (node (lf 1990887) (lf 1004418179181199434) (lf 1990887) (lf 1990887)) (node (lf 3309867) (lf 1098976173398556722) (lf 3309867) (lf 3309867))) (node (node (lf 33537050976269) (lf 837755296490422296) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 9298140907827865796680) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 6789203534629336137736) (lf 16980517101) (lf 16980517101)) (node (lf 3490135) (lf 9002956974950468698186) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 123158389325848) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 7379562406379015110684) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412361) (lf 1062924286098661384) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255332443) (lf 118757188206612) (lf 8255332443) (lf 8255332443))) (node (node (lf 1155211) (lf 107215269593152) (lf 1155211) (lf 1155211)) (node (lf 33538661720085) (lf 7379535397975390371892) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765570287405265141786) (lf 1099000916034355242) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1157563658807279808) (lf 107756703416356) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 83418980732527781374738436) (lf 6715425569931664982032) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 7600959383852160712768) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 1062964968028889170) (lf 6778560549) (lf 6778560549)) (node (lf 3244349) (lf 118759604486200) (lf 3244349) (lf 3244349))) (node (node (lf 270351) (lf 98964099989528) (lf 270351) (lf 270351)) (node (lf 1646665) (lf 8855419053356566134862) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 8707691939896383438856) (lf 16175194287) (lf 16175194287)) (lf 3195235))) (node (node (node (lf 882786900221427845) (lf 1135014318951071772) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 8855364982673246896156) (lf 16040452267) (lf 16040452267)) (node (lf 50033618231379) (lf 122610043158540) (lf 50033618231379) (lf 50033618231379)) (node (lf 14020102025499227619388) (lf 828743700665794580) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 11745222795) (lf 1135020368882270286) (lf 11745222795) (lf 11745222795)) (node (lf 12416639155) (lf 900818889574252596) (lf 12416639155) (lf 12416639155)) (node (lf 1843357) (lf 107758515421244) (lf 1843357) (lf 1843357)) (node (lf 3326221) (lf 111056043720740) (lf 3326221) (lf 3326221))) (node (node (lf 5838659603) (lf 8043645186436697161744) (lf 5838659603) (lf 5838659603)) (node (lf 1581247) (lf 1135012667535818816) (lf 1581247) (lf 1581247)) (node (lf 991333) (lf 7231754255613330292744) (lf 991333) (lf 991333)) (node (lf 3162439) (lf 134148203872316) (lf 3162439) (lf 3162439))) (node (node (lf 1564827) (lf 105561169854488) (lf 1564827) (lf 1564827)) (node (lf 972888033719779464) (lf 1135030259721961556) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7718199347) (lf 972886380290555912) (lf 7718199347) (lf 7718199347)) (lf 3539313))) (node (node (node (lf 1677795335) (lf 1080962874132160564) (lf 1677795335) (lf 1677795335)) (node (lf 92484965266054652776169490) (lf 810743598491795502) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 46734814781461) (lf 118757188689940) (lf 46734814781461) (lf 46734814781461)) (node (lf 974959) (lf 7748524305053594992660) (lf 974959) (lf 974959))) (node (node (lf 10035389081661512712200) (lf 119859854639194) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 66524279136281) (lf 1080962874669400116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1585337444088922144) (lf 118760409915460) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3522845) (lf 828755795293700138) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 927820696129224720) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 8043708267617806041160) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 801715503818375176) (lf 15906726059) (lf 15906726059)) (node (lf 3211601) (lf 1062957271447371844) (lf 3211601) (lf 3211601))) (node (node (lf 6509830161) (lf 8053751832) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 9298239996915272777818) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 7231790286609372577804) (lf 68727597867093) (lf 68727597867093)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 107212048367632) (lf 1106053) (lf 1106053)) (node (lf 126456052433030) (lf 7379508363183486566428) (lf 126456052433030) (lf 126456052433030)) (node (lf 100948774286038799349235726) (lf 891817738707189768) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7986667575) (lf 9002893890470824935436) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624254603) (lf 1080971125435793466) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 8855401021365870575662) (lf 33538661834789) (lf 33538661834789)) (node (lf 9076798001593970114710) (lf 122609640030244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658034801) (lf 945853783786012708) (lf 8658034801) (lf 8658034801))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 67624059232299) (lf 864793391090106426) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990851) (lf 1098989367538040895) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 118759604322360) (lf 3162419) (lf 3162419))) (node (node (lf 10478020865789331144716) (lf 1080949679992307736) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217821735768226848834) (lf 1080973869785677896) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1941733) (lf 801715505831755784) (lf 1941733) (lf 1941733)) (node (lf 3440987) (lf 134154915053648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 878300893853155356) (lf 1409392645) (lf 1409392645)) (node (lf 1400973) (lf 8855301932278463594524) (lf 1400973) (lf 1400973)) (node (lf 53331750412305) (lf 666609717040283660) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980599003) (lf 765693304540315668) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537246853) (lf 963880284506996808) (lf 10537246853) (lf 10537246853)) (node (lf 101716973740181) (lf 7379562419573154644020) (lf 101716973740181) (lf 101716973740181)) (node (lf 16846119123) (lf 97862910869554) (lf 16846119123) (lf 16846119123)) (node (lf 3219847) (lf 14496006180) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 810727103401459728) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723570860061) (lf 8855337980866691924032) (lf 68723570860061) (lf 68723570860061)) (node (lf 134156258156740) (lf 1099000918718709842) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408193) (lf 9002956965054864048184) (lf 3408193) (lf 3408193))) (node (node (lf 516123) (lf 1080963973643681816) (lf 516123) (lf 516123)) (node (lf 5436416071) (lf 1008919574282502222) (lf 5436416071) (lf 5436416071)) (node (lf 16040911023) (lf 909801896486076424) (lf 16040911023) (lf 16040911023)) (lf 3342691))) (node (node (node (lf 4764917767) (lf 95663149137955) (lf 4764917767) (lf 4764917767)) (node (lf 16040452267) (lf 85769960718364) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 122605478903828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980599021) (lf 9002839851673342902292) (lf 16980599021) (lf 16980599021))) (node (node (lf 13892968591) (lf 131948912214051) (lf 13892968591) (lf 13892968591)) (node (lf 16577405111) (lf 927840487338524724) (lf 16577405111) (lf 16577405111)) (node (lf 1826911) (lf 6375997500) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 115454224498724) (lf 3490065) (lf 3490065))) (node (node (lf 14429642899) (lf 9298023783451228373008) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 963875881427320896) (lf 1581121) (lf 1581121)) (node (lf 991305) (lf 9002641686692668473352) (lf 991305) (lf 991305)) (node (lf 3293511) (lf 1099008059235991612) (lf 3293511) (lf 3293511))) (node (node (lf 1826967) (lf 981894675969933336) (lf 1826967) (lf 1826967)) (node (lf 118760746287240) (lf 8265123247394833252438) (lf 118760746287240) (lf 118760746287240)) (node (lf 16443662515) (lf 945830694042075144) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 4899151881) (lf 878307492667850806) (lf 4899151881) (lf 4899151881)) (node (lf 102816619602099) (lf 864786791604420654) (lf 102816619602099) (lf 102816619602099)) (node (lf 1531287650685304852) (lf 1099000914557960212) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105591) (lf 9002920916466635718676) (lf 2105591) (lf 2105591))) (node (node (lf 10805715081) (lf 1135030264486920288) (lf 10805715081) (lf 10805715081)) (node (lf 3825639449) (lf 7600959378354602573878) (lf 3825639449) (lf 3825639449)) (node (lf 15101272225) (lf 1099000917779185732) (lf 15101272225) (lf 15101272225)) (node (lf 3490079) (lf 9002956957358282653738) (lf 3490079) (lf 3490079))) (node (node (lf 10537361555) (lf 79172890951696) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 9298086864632337252424) (lf 1630403) (lf 1630403)) (node (lf 16846250155) (lf 891787497707962376) (lf 16846250155) (lf 16846250155)) (node (lf 3342673) (lf 1062968272469459012) (lf 3342673) (lf 3342673))) (node (node (lf 15100813469) (lf 1008926169741606936) (lf 15100813469) (lf 15100813469)) (node (lf 13624713357) (lf 1135039055815180400) (lf 13624713357) (lf 13624713357)) (node (lf 68727329169461) (lf 828739301008506892) (lf 68727329169461) (lf 68727329169461)) (lf 3441023)))) (node (node (node (node (lf 1138823) (lf 107214597963800) (lf 1138823) (lf 1138823)) (node (lf 466953) (lf 810733702887145500) (lf 466953) (lf 466953)) (node (lf 113813078204559) (lf 1004413776705437704) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781943) (lf 118756651696140) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624500363) (lf 927848738507571264) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412517) (lf 8855446057362144362542) (lf 64324987412517) (lf 64324987412517)) (node (lf 15034163414) (lf 129757338239012) (lf 15034163414) (lf 15034163414)) (node (lf 8657969217) (lf 101159096746020) (lf 8657969217) (lf 8657969217))) (node (node (lf 29139004465171) (lf 7895909104260166680592) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109995) (lf 1008908577555513402) (lf 138001260109995) (lf 138001260109995)) (node (lf 958565) (lf 122609640030288) (lf 958565) (lf 958565)) (node (lf 3326259) (lf 7748515317645549535288) (lf 3326259) (lf 3326259))) (node (node (lf 10537361549) (lf 900815587817930776) (lf 10537361549) (lf 10537361549)) (node (lf 118211393167559) (lf 1008919572671791182) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 9002812823478508863496) (lf 7584210991) (lf 7584210991)) (lf 3375457))) (node (node (node (lf 4630683653) (lf 900827138327379996) (lf 4630683653) (lf 4630683653)) (node (lf 15839084684) (lf 900805693018800156) (lf 15839084684) (lf 15839084684)) (node (lf 62127843385361) (lf 765688908842614796) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250203) (lf 7231925398996240449556) (lf 16846250203) (lf 16846250203))) (node (node (lf 1140973579) (lf 1135017070347386952) (lf 1140973579) (lf 1140973579)) (node (lf 101167217918100) (lf 8855301945472603127860) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407855771) (lf 1062972119552196658) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293443) (lf 945863679390810148) (lf 3293443) (lf 3293443))) (node (node (lf 98966516703378) (lf 9297969740255699828752) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570810909) (lf 8043708263219759530048) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958119) (lf 134155385634932) (lf 1958119) (lf 1958119)) (node (lf 3522881) (lf 891820483057057852) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 102262634922008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535120437257) (lf 1135020364117508174) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584194641) (lf 1062924286098374664) (lf 7584194641) (lf 7584194641)) (lf 3195245))) (node (node (node (lf 13355786375) (lf 1080971124630487086) (lf 13355786375) (lf 13355786375)) (node (lf 1974447) (lf 8265123215508996046876) (lf 1974447) (lf 1974447)) (node (lf 120410953375891) (lf 882786897200971796) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549869) (lf 1062930883168141332) (lf 16980549869) (lf 16980549869))) (node (node (lf 44531361898509) (lf 138551552344148) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925142) (lf 1135006070466052148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 134155384815676) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 118761349333028) (lf 3326229) (lf 3326229))) (node (node (lf 13745439023113) (lf 8265042144118633463824) (lf 13745439023113) (lf 13745439023113)) (node (lf 11806492703664705601568) (lf 8855446067257749012544) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255283307) (lf 666607515668217864) (lf 8255283307) (lf 8255283307)) (node (lf 3260747) (lf 8707755023276515573828) (lf 3260747) (lf 3260747))) (node (node (lf 2214830105) (lf 1135017065582231576) (lf 2214830105) (lf 2214830105)) (node (lf 12175256455500754599946) (lf 8855446079352376918102) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315699) (lf 972892977360420872) (lf 16846315699) (lf 16846315699)) (lf 3506553))) (node (node (node (lf 79174032212100) (lf 981891933365026870) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816619585683) (lf 8265042160611307880494) (lf 102816619585683) (lf 102816619585683)) (node (lf 12618104422856248672278) (lf 4228349988) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056439) (lf 9002956945263654748180) (lf 2056439) (lf 2056439))) (node (node (lf 3422724115) (lf 702640708586242064) (lf 3422724115) (lf 3422724115)) (node (lf 8120705081) (lf 8265069186607118663734) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 118760544133190) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 882803388063383602) (lf 3260709) (lf 3260709))) (node (node (lf 12550627475) (lf 981863891657768976) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910847266882) (lf 1080973869248577608) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788193594314408036) (lf 118756382900232) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293523) (lf 9002920943954426413126) (lf 3293523) (lf 3293523))) (node (node (lf 1008911880453062800) (lf 123153356161048) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1941701) (lf 630578720997998600) (lf 1941701) (lf 1941701)) (node (lf 139104664576181) (lf 945832893064970252) (lf 139104664576181) (lf 139104664576181)) (lf 138551552344099))))) (node (node (node (node (node (lf 286725) (lf 878304191582781456) (lf 286725) (lf 286725)) (node (lf 12282355847) (lf 6641611578635998052380) (lf 12282355847) (lf 12282355847)) (node (lf 1695823) (lf 122604673597448) (lf 1695823) (lf 1695823)) (node (lf 134706416615604) (lf 828739302619283468) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 109960827576452) (lf 878307492936286266) (lf 109960827576452) (lf 109960827576452)) (node (lf 1089973376486105234) (lf 927837188803641390) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804250415303) (lf 122608834625572) (lf 135804250415303) (lf 135804250415303)) (node (lf 1958111) (lf 93462515236900) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 8855419040162426601526) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990885) (lf 1099000917913403462) (lf 1990885) (lf 1990885)) (node (lf 3457321) (lf 972885283597484082) (lf 3457321) (lf 3457321))) (node (node (lf 8043618171440365453450) (lf 1134986279257047056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576645) (lf 8265123239698251857992) (lf 15369576645) (lf 15369576645)) (node (lf 1639378441600868452) (lf 7231889363602151653384) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359063) (lf 945866977925791818) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597587) (lf 13086916632) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 8855274910680699322396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998050958) (lf 118756383383560) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615723) (lf 882786895388770324) (lf 8389615723) (lf 8389615723))) (node (node (lf 1206980094170578948) (lf 1080971125838446656) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 31339638464533) (lf 8264961099116549947444) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626072694859) (lf 118758665084970) (lf 67626072694859) (lf 67626072694859)) (node (lf 17248952545) (lf 118759604289572) (lf 17248952545) (lf 17248952545))) (node (node (lf 46732801155093) (lf 783705505637187600) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078618) (lf 1080966173204283450) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693605) (lf 134155384815696) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 972886383511781432) (lf 3359035) (lf 3359035))) (node (node (lf 720662262378037388) (lf 900818886352863256) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486430125394151096454) (lf 8265105228598277226574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 828737103596027912) (lf 16175194347) (lf 16175194347)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 1008913529384468508) (lf 10000375941) (lf 10000375941)) (node (lf 1360147564766552078) (lf 9298059818845317169180) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 12396716473473078771728) (lf 945832893937762316) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727329366077) (lf 828743699323617300) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9731956875) (lf 1080977167783411747) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 8043681235024925491252) (lf 1499191) (lf 1499191)) (node (lf 2072795) (lf 118760075100216) (lf 2072795) (lf 2072795)) (node (lf 3178765) (lf 118760543928356) (lf 3178765) (lf 3178765))) (node (node (lf 1677910023) (lf 7600923328666862616592) (lf 1677910023) (lf 1677910023)) (node (lf 516155) (lf 981890277923520576) (lf 516155) (lf 516155)) (node (lf 991335) (lf 6567671468958578475016) (lf 991335) (lf 991335)) (node (lf 3260741) (lf 108857020432444) (lf 3260741) (lf 3260741))) (node (node (lf 1826977) (lf 981890277923356696) (lf 1826977) (lf 1826977)) (node (lf 119310502125705) (lf 1080983764853276756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1990771) (lf 972885280778911752) (lf 1990771) (lf 1990771)) (lf 3457393))) (node (node (node (lf 1630343) (lf 963877534721294388) (lf 1630343) (lf 1630343)) (node (lf 16174817425) (lf 9298239962830412316700) (lf 16174817425) (lf 16174817425)) (node (lf 1089990970752647314) (lf 81370236452884) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1007735) (lf 7748515297854340235284) (lf 1007735) (lf 1007735))) (node (node (lf 10035389073414974177288) (lf 1135024766928781398) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023607) (lf 8855446060660679245876) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 107758515519556) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 1099008059235991588) (lf 3391773) (lf 3391773))) (node (node (lf 10330428896601853558792) (lf 8043708236831480463376) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1153027620231119008) (lf 1135012667536113728) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7181262891) (lf 972858892499451912) (lf 7181262891) (lf 7181262891)) (node (lf 3457359) (lf 9002920942854914785348) (lf 3457359) (lf 3457359))) (node (node (lf 4362346521) (lf 119852807913496) (lf 4362346521) (lf 4362346521)) (node (lf 15772278987) (lf 1008926171352268890) (lf 15772278987) (lf 15772278987)) (node (lf 66528306159701) (lf 666609713080860684) (lf 66528306159701) (lf 66528306159701)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 963877532305375248) (lf 155659) (lf 155659)) (node (lf 15436529838) (lf 783712105122873372) (lf 15436529838) (lf 15436529838)) (node (lf 44535523106831) (lf 882810539452432392) (lf 44535523106831) (lf 44535523106831)) (node (lf 8121147479) (lf 882782498147827724) (lf 8121147479) (lf 8121147479))) (node (node (lf 5033271307) (lf 963877535123947578) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579237) (lf 1080959575597416494) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191327264458147414166) (lf 6375997476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8658067569) (lf 828760191729549348) (lf 8658067569) (lf 8658067569))) (node (node (lf 14161207443) (lf 79172890460176) (lf 14161207443) (lf 14161207443)) (node (lf 12886417588) (lf 7600923351756606799930) (lf 12886417588) (lf 12886417588)) (node (lf 1892547) (lf 118760812568650) (lf 1892547) (lf 1892547)) (node (lf 3326251) (lf 1098997068280528946) (lf 3326251) (lf 3326251))) (node (node (lf 10477894764999764770828) (lf 864776894657298456) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 47834058006599) (lf 8855446071655795523656) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980517101) (lf 801715504489578504) (lf 16980517101) (lf 16980517101)) (node (lf 3539287) (lf 1098997069891141706) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1409359877) (lf 13087211544) (lf 1409359877) (lf 1409359877)) (node (lf 12550758539) (lf 7600923335263932383260) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434569) (lf 1062972116733624328) (lf 62127843434569) (lf 62127843434569)) (node (lf 8255135803) (lf 1062930883167944724) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537279629) (lf 1135014321366990912) (lf 10537279629) (lf 10537279629)) (node (lf 64325524299813) (lf 8855274923874838855732) (lf 64325524299813) (lf 64325524299813)) (node (lf 12765696389844703002650) (lf 122607492366386) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162371) (lf 108856349261860) (lf 3162371) (lf 3162371))) (node (node (lf 83418980840616371656237074) (lf 7084360451406527102992) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 68723839311931) (lf 900825484228100160) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 1062972121699680338) (lf 16443613413) (lf 16443613413)) (node (lf 3277117) (lf 1062950674377605176) (lf 3277117) (lf 3277117))) (node (node (lf 778273) (lf 1135006070465789976) (lf 778273) (lf 778273)) (node (lf 44535120453701) (lf 981897976518230094) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943823) (lf 9002839845076273135624) (lf 16040943823) (lf 16040943823)) (lf 3228003))) (node (node (node (lf 1105927) (lf 878301994572759086) (lf 1105927) (lf 1105927)) (node (lf 1433743) (lf 927827293198991388) (lf 1433743) (lf 1433743)) (node (lf 63228026200147) (lf 1062926485121916940) (lf 63228026200147) (lf 63228026200147)) (node (lf 14020102025499227553852) (lf 7748461254658811691028) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 13892706443) (lf 117660831105108) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 9298059832039456702516) (lf 101717107957911) (lf 101717107957911)) (node (lf 16980385949) (lf 122608700391484) (lf 16980385949) (lf 16980385949)) (node (lf 3375377) (lf 118760812396580) (lf 3375377) (lf 3375377))) (node (node (lf 5838659591) (lf 8265006115321614434320) (lf 5838659591) (lf 5838659591)) (node (lf 1564859) (lf 8043744292016778559552) (lf 1564859) (lf 1564859)) (node (lf 8121098313) (lf 630578719991365640) (lf 8121098313) (lf 8121098313)) (node (lf 3211591) (lf 1098993765584617532) (lf 3211591) (lf 3211591))) (node (node (lf 1826971) (lf 1135012667535654936) (lf 1826971) (lf 1826971)) (node (lf 110514207752328) (lf 131949449314388) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577896691) (lf 909801896888844296) (lf 16577896691) (lf 16577896691)) (lf 3277173))) (node (node (node (lf 1677860873) (lf 107214464286772) (lf 1677860873) (lf 1677860873)) (node (lf 92487031319406406334308386) (lf 9297969756748374245422) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135158293) (lf 1062930883168428052) (lf 64327135158293) (lf 64327135158293)) (node (lf 974943) (lf 9002902902068126203924) (lf 974943) (lf 974943))) (node (node (lf 9731956873) (lf 1135026965952036954) (lf 9731956873) (lf 9731956873)) (node (lf 4362543157) (lf 9298239976024551850036) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450596896) (lf 122610043617348) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359007) (lf 972878685990748202) (lf 3359007) (lf 3359007))) (node (node (lf 3959660571) (lf 9298086833846011674640) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 8265069196502723313736) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 828737101985251336) (lf 16040943819) (lf 16040943819)) (node (lf 3244369) (lf 1098986069003206724) (lf 3244369) (lf 3244369))) (node (node (lf 6510092321) (lf 981902372551442456) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 1135026961187274842) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867061) (lf 7748299120674179547148) (lf 68727597867061) (lf 68727597867061)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1135014318145765392) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 810733700471226396) (lf 3825508361) (lf 3825508361)) (node (lf 100949364644900102929465358) (lf 891787499385962504) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880279) (lf 891789697402585100) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 107214866939962) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 963865985822670894) (lf 33538661834773) (lf 33538661834773)) (node (lf 123709622509769) (lf 14496292900) (lf 123709622509769) (lf 123709622509769)) (node (lf 8658034785) (lf 118759201587236) (lf 8658034785) (lf 8658034785))) (node (node (lf 7748434236364146507923) (lf 7379400270195359711248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 9298023806540972556346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1089999768121016514) (lf 1098989367538212938) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3227955) (lf 1098979471933276216) (lf 3227955) (lf 3227955))) (node (node (lf 10478020867438799912972) (lf 85769960259608) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98530627489893313900199942) (lf 9298239987019668127816) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2072813) (lf 7748434226463977652232) (lf 2072813) (lf 2072813)) (node (lf 3490139) (lf 1098997070428012626) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 878301993364799516) (lf 2483134469) (lf 2483134469)) (node (lf 1941675) (lf 864776898415689756) (lf 1941675) (lf 1941675)) (node (lf 62127843434513) (lf 1004384090159480844) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980598971) (lf 9002776801278559600660) (lf 16980598971) (lf 16980598971))) (node (node (lf 1155205) (lf 981894683016511560) (lf 1155205) (lf 1155205)) (node (lf 134702591025331) (lf 7600923348458071916596) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698569883) (lf 118759201955890) (lf 14698569883) (lf 14698569883)) (node (lf 3227907) (lf 129749620326436) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626117) (lf 8264952072126085890064) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738221977629) (lf 900825486644019264) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 129756868477023) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1062968271664152632) (lf 3440961) (lf 3440961))) (node (node (lf 778267) (lf 100063611633688) (lf 778267) (lf 778267)) (node (lf 44535120453641) (lf 9298167932724164952142) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040714415) (lf 74772159889416) (lf 16040714415) (lf 16040714415)) (lf 3211625))) (node (node (node (lf 9597689991) (lf 107214061338670) (lf 9597689991) (lf 9597689991)) (node (lf 16040452239) (lf 1134992876326518812) (lf 16040452239) (lf 16040452239)) (node (lf 102158438002440724053245970) (lf 1004396185324437524) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141304224719085) (lf 882786895388966932) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7600842263877932630150) (lf 131948912214083) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 1008905279020630068) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 14965932092) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 14496170020) (lf 3522833) (lf 3522833))) (node (node (lf 12282159239) (lf 7600959357463881646096) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 8265123235300205346880) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13282196226605658701896) (lf 666607514057605128) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3162443) (lf 891820483728162884) (lf 3162443) (lf 3162443))) (node (node (lf 1564815) (lf 1008916274136809496) (lf 1564815) (lf 1564815)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 118756383260680) (lf 16577880275) (lf 16577880275)) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 927848737836482614) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617462112403) (lf 864786794020339758) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 122606955348004) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 945837291111841812) (lf 2105583) (lf 2105583))) (node (node (lf 720655664502898824) (lf 131954482544752) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120639541) (lf 8043681236124437119030) (lf 8120639541) (lf 8120639541)) (node (lf 1153045214564909216) (lf 909835982755938374) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 828760191998033970) (lf 3522847) (lf 3522847))) (node (node (lf 10537361547) (lf 1134986279256752144) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 963880277192114248) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 909801896485879816) (lf 15772246187) (lf 15772246187)) (node (lf 3162451) (lf 1098997069488488516) (lf 3162451) (lf 3162451))) (node (node (lf 12953329809) (lf 1080983764853276696) (lf 12953329809) (lf 12953329809)) (node (lf 1941707) (lf 14965792804) (lf 1941707) (lf 1941707)) (node (lf 112434676557187077582389300) (lf 76969840771084) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 107214866432024) (lf 1204359) (lf 1204359)) (node (lf 162731479302152) (lf 9297969746852769595420) (lf 162731479302152) (lf 162731479302152)) (node (lf 131405532717199) (lf 105012487913480) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577650871) (lf 9002956940865608237068) (lf 16577650871) (lf 16577650871))) (node (node (lf 7453250302387237781643) (lf 107215269298240) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1008901982096457774) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564376776) (lf 134148203995172) (lf 14564376776) (lf 14564376776)) (node (lf 8657838145) (lf 882806686598234148) (lf 8657838145) (lf 8657838145))) (node (node (lf 15944596496389) (lf 8264843985735028801552) (lf 15944596496389) (lf 15944596496389)) (node (lf 138001260109979) (lf 1080966172667183162) (lf 138001260109979) (lf 138001260109979)) (node (lf 827461) (lf 14496292944) (lf 827461) (lf 827461)) (node (lf 3359031) (lf 972885284000137272) (lf 3359031) (lf 3359031))) (node (node (lf 88521223348365) (lf 95663149137944) (lf 88521223348365) (lf 88521223348365)) (node (lf 113812943986823) (lf 1080977167783460942) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449960527) (lf 828737102253850632) (lf 7449960527) (lf 7449960527)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 927848736091652124) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8043681221830785957916) (lf 1433647) (lf 1433647)) (node (lf 62128917192721) (lf 882782499154460684) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846250171) (lf 7453286327881157722132) (lf 16846250171) (lf 16846250171))) (node (node (lf 1140973575) (lf 113262784577614) (lf 1140973575) (lf 1140973575)) (node (lf 134152768102578) (lf 864790092555223092) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 1099000916571226162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3318163) (lf 118760409694244) (lf 3318163) (lf 3318163))) (node (node (lf 98966046916740) (lf 819734305072136208) (lf 98966046916740) (lf 98966046916740)) (node (lf 11658630518499585720348) (lf 8265069192104676802624) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16577781959) (lf 1099008059235991647) (lf 16577781959) (lf 16577781959)) (node (lf 3547567) (lf 107757508788284) (lf 3547567) (lf 3547567))) (node (node (lf 1319067) (lf 1135009369000722456) (lf 1319067) (lf 1319067)) (node (lf 4899512329) (lf 981902372551442516) (lf 4899512329) (lf 4899512329)) (node (lf 13577380161132323242064) (lf 1098953083654209544) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3244397))) (node (node (node (lf 1171591) (lf 107214061633582) (lf 1171591) (lf 1171591)) (node (lf 16174669969) (lf 8855419025868775440412) (lf 16174669969) (lf 16174669969)) (node (lf 133605092909203) (lf 1004410478975811604) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153060609606975724) (lf 1098959680723976212) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 18143082815497) (lf 981902379597906006) (lf 18143082815497) (lf 18143082815497)) (node (lf 1515577) (lf 8855401024664405458996) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 891820484734795844) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 1062964968028782628) (lf 3375385) (lf 3375385))) (node (node (lf 18143619751945) (lf 8855337954478412857360) (lf 18143619751945) (lf 18143619751945)) (node (lf 11806492703664705568800) (lf 1008911877701107776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795)) (node (lf 3293515) (lf 9002902928456405270596) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 981897974504865816) (lf 2214830097) (lf 2214830097)) (node (lf 12175328513094792527882) (lf 1008923972329013334) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 8707809033486695284744) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 900799099506311300) (lf 1008913531129298998) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 133603213631667) (lf 8855337970971087274030) (lf 133603213631667) (lf 133603213631667)) (node (lf 12618104422856248573974) (lf 14965768228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056431) (lf 1062968269248233492) (lf 2056431) (lf 2056431))) (node (node (lf 5570207763) (lf 810727101253746704) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 8855364996966898057270) (lf 66524816023577) (lf 66524816023577)) (node (lf 942147) (lf 122610043633734) (lf 942147) (lf 942147)) (node (lf 3309861) (lf 97861904072754) (lf 3309861) (lf 3309861))) (node (node (lf 14698111123) (lf 8855446040869469945872) (lf 14698111123) (lf 14698111123)) (node (lf 11953868501719538221060) (lf 109959216529480) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788193594314408036) (lf 1062924286098178056) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 945864778902536262) (lf 3342675) (lf 3342675))) (node (node (lf 303139) (lf 1135030259721961496) (lf 303139) (lf 303139)) (node (lf 1613965) (lf 1004379691844468744) (lf 1613965) (lf 1613965)) (node (lf 139104664461493) (lf 118756651335692) (lf 139104664461493) (lf 139104664461493)) (lf 107212047581200))))))
set_option maxRecDepth 524288 in
private def p26439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150429e868a84e3080c138505186f2042c232504f8c6e0c9a1b3c6a506cd41361bc8464a097010c0414f5f9ebe3d9c2048f6ea09303041234329869e0ca2823c68d0bde1932822c5b50b62145a1bfc36b06fd410e100808d045141061df83b91eb540fe347864c9f8b0dbc2b38fc5207140f601c9036a0770d3c2e885d5064940e61008091045140de29283848e931e6c3a446db8f361b6a81ac74b0dbb1cc436e50338a1614343214faf8a863eba818c129032140be1a686ab03f60d9a816c69306b513be26b869b087e13ba815c36b0a4a0e02814c5230c8e161227bc6ab09ed409e04882268e2b1f8438a44f789be07ec27b5025819603da811c11508d10b261a482c88d8700cc1c080770d861d0a7f4c3451fd140860198380a03f019c80ec2510421406e1668faea0231ccc388c7f10e2107160e281d701ed402e3cf86e78fd21b9a318c6330c62145a7fdc56f0b713fe61a683669fe705c42584ff18b3a091a213c4e501aa109a7f6c4d703de3fa42778feb8e761e963d387a49fd307bc1af4fd18692167412381b905953f363178173062d3cce2ef811505093be62e786069ddf14047fd85849ca30264287850b046605f401446c38fc61b0a704cea71ff23ce23dfc4091e591c2680286fa8d7f1e1c3f886de8127024c358cdab09ff086c7534205805a038405140939f9a3ce477c82051e3e14c47538f370e123be41028f1f0a623cdc7e68f390126172479984ff09fa022401185190a12141c2338f2d094a16f41f08fbf0b0108167e68f39012613fc27e8ef9004614643588f2b012a1afc7048f2d077608141be8f370d731d142de86b90f7e16023abc74d0e811ac677c8fcd1e72024c2e48f3309fe13f404480230a3214242838ff11fd21d04358875707c2129423346bf8a12141c2358ff281273fac79b85311e3e0dac75381ff1df20224011801d1f9a3ce428c85090a0633247f88fe90e821ac43ab87ab040a382404a80931e563bbc2b3850107c20f7c25284070a723c9c1d585090a0e140c10984671fc1081628c8fcd1e723be42988f1f1fe23fa43a486bf0dfe1d1435c86c91d4e402c0ff80890046005c0538fe3040a06247e88e509fd73a9c2bd8ef91f9a14640ff85351fda0dbc2af8feb078a3cb479385bd0a721604800c5011ff71eec3f087aa9fd7157c7f54fed9f9a3be479c87099e56025470480371fda1c2435886f91ff53fb677c8f2b013a3bbc2b081ff011200742818227047e084277ccfcd1e72016c7538ef920223c7c8008e51007614c479b81ff0a32140c7f682111dde08fc2b082050df21ac4384822701220fc4795500180b6140c6638cc90422093c800501983fe00dc10250178b7a404e2af85809df31424159829d1ca23be4021810900514046753803f06d607fc7e68f392022010c7288fe70e921afc37f8fe2a0233a9c01f805b1f9a3ce428c8509005240443a486bf0dfe00fc0ff82051fc60a748098e50a02b0abc102501382123be2808c36b1fce0e14728846b02163cca807c5610b0140363238582a01714c4753803f1e3d40261c08585200f1d14802c7d30f7d400e1578fff8c8e17ea7e6cfff1f9a3a9c2998f1f007e07fc28c8503198e3324102821b1b56016c108824f200239441568f14a00314240218029020a03d403e4fed8a063fb27e6cea70a663c7c01f836b0a323f347f883809f9b3a9c2978f37011200740ff85030e821ac43848211049208fc7e68eee9fff1bfc35f87491d4e14cc78f803f06d614641c085331ffb3fc478f46bb8d761f3c2fd4ffb83fe14641028ff9855e3c527fbc61f02b60b727fac1ff04093fce79984b308cd3fc61dd8f2c9fdf1d5c3f087409fdb09241084feb8a623cdc28c850301120dbc79685bd1fd616047df83de9fd7009400e840708120e9c7934fe986d63f9c7288023002e0e0401c8e09034a04ea7f3c529007a11c41c24fe588de03fc0984fe38a560acc1024fe18c3e056c24847dd83c606f427686ef0fe21e7236cc1310dfa1f1436c41438eae1f84363413d8dc61e9c3ee40878286006409e4085810e0054042458789be13da2c1c58709f2160a7efc10502713f762af85849fb7145c2dc85d10d15001e00380051fb50416083810503b5109e2db84269f5b0ae47d64fcb8012000c7e54fdb8b9609c27ecc4e5084d1d563cd87549f7b3ef43844fd78fc21d5a3a6c6b10e993f56084813e9fa71f843844fd1851605027e7c74f0eb13f362b082268ef71aec3bd4001801200043dbc53907311ad635a87b68e331aec38c474f8d6a1d3a7e5c55f07bd3f263ad87d30ef13f1e1b9838a9f8b0f7c7e1c75f0e193f062c28fbf8eae3ef63f087ba9f7704240a0475f8d7e1d7a385c7170fa61c2a7dcc10b02813ede0768fb58f461b4e3e486d29f6705540ac80289f63055c0a980289f5f019c109460b89c20f94213435d868a0d72302c60b0a0e18127d6c1091f5717541424fa58cf219dc1ba837708553e8e1d883bf1b990c2616683089f433e8c7d08fa51d720a3c7814fa98cf619cc11783289f473e8c152828d05423a6a7d3c67b0ce605e41934fa585260aa47484fa19f423e8e7d18299055e3a3a7d1ceab052a3bea7d0ce9d1dee0a7478b4f9f80be018c0ed4f9d808e05027cdcf9b1f3a00b40188de69f3b3e6c6ab80371a853e6e0178035007635127ccc1ef06b5) (q (ReplayFast.packedGroup 6 0x1c9c37387cf06320c5c0c881930c9e19344d8808d0ac2172c07e85810f763f4c38a87ab044e09c430985a30f6143c637081648de31b9c37850ef8c9e1bb637687eca1db05cc3178318a1d705cc25850e980b60842873c5ad0b8943960a58168a1c71a4c1ae50e189822b9456d81710c5212bc0c8846f0c99437e2cd8416a1bb01cc07550db8a860ea286cc1cb01ed435e31484b0a1ab086c6ec50d3873a1092868c1230321433e1ce84290d06124a866c1630dca1e62865c1e10d3a0d72864c06f1359431e36a873aa18b1a7c1ae8feb09e1430e36980ea8f9b1cf43e650c185f60d5a85fc6e30e7542f60b886292177113425747cb8f4a1f2a36bc6d70f3142e6131855315d942de3b186cea16b098404250b38b4a091a374c6d30dd142c63bd8746a15f18a425750ad8f9e1fba855c7cf0f3d425e27790939f6a03aa842c1f50b0d420e3a486f48e1f1c3c37b507f880a0f9426950498f621e7202bc05700b2076a7dbc43f1f6e13ba81bc1bd0f6940b62d58428a04f098449d50218a52424a804c5ab0b89400e1ce84929fe718a43d34fed818603aa7f1c69121513f1608a85df050d3e6600a801f028126c632685230c9d095e1a982568fbb135c3ee47f986d640223fbc60f21051b0e1b586c2895b136425644ed8d2e13b23fac52b20051fce1a28fec8fe30d3c84b47e989c242123f3c4d920fd1f8e0488fc48fc30d2c82442e593620b923edc34520591f4e1b590368f930dac81047b78ace409a3d3c4d91fe51e6e1b687b68f2f00ec7f1426d840609b21afc34506bd09161a58244844b08041124229840208a2113c201044d0f8e1b783e2872b0db41ca439b86da0e6a165c3490595091e1a5824684830d2c12043df86de0f7a121c34b0485088e100822284e7080c139426f840609ba39fc3451f310d6e1a2835a86b30d141ac4357868a0d5a1c0c36b07010df61b5837c870b0dac1c2445786e2115a1cbc36d072d0e661b6839888a70dc4229445986e2116222ac37108a912c626c84b0882f137420b44ab89b212aa379c73f0de51cf639f873c8e4b1cfc39246e58e7e1b9236bc73f0dad06f63d381bc8dd71e9c37547698f4e1da2398c7a70f2d1b563d386d48dc71e9c37140138e62004a380c7310e011b3639886cc8d8b1cc4362471d8e621c7235ec79b0d791dce3cd87728d971e6c365477d8f361df23e3c7c90f8d1d9e3e487668e0f1f2438347838fb61e0a3c5c7db0f151f3e3f487e68f271fa43c947298fd21ca23d8c7f10f611b063f886c08f231fc43c847878fe21e1a3b1c7f10ec51c9e3f887268e3f1fc438f47c58f8a1f3a397c7c50e5d1dbe3e9876e8eb71f4c3ad472d8fa61cb2364c7d30d911db63f1876c8f571f843d546af8fc21aba3bbc7e10eed19c63fc86708fdf1fcc33847b58fee19c23d9c7f50ce11ec63f786708a031ec428047af8f5e14023d6c7ad0a011eae3d585008def1ed428046f58f6614020dec6f503791bce37b81bc8ddf1bcc0de46c18dde06f2009c6c100251af635e80128d6f1adc00946b38d66004a357c6af002540560ff852320290c5e1a3831686330d1c18c44af89b212ba23ec4db08f911fe26d847e882b137420a441989ba10621eec36f07b90f861b783e087b70dbc1ed50a989ae13b2274c4d709d113ae26b84eaa11b07bc846507d869e41f21c5c37307150d9e1a68366a09f0d3c827506186f2418280dc543203513be0f684eea14f1a7c7f450398ace40e2811c5df20453f9e1b58fe6a14b149c80c4fcd868e3f32215c4e508550fbe1bb83ee884b1394212442389ca108a214c4e5085111861bc8460864b0d3c1924323869e0c8a234c37908d1118e1bc846287530dd41d4449589c61252249c4e309251246271849085bb0d4416e43ab86ea0eaa1d3c375074d0e961ba83a488cf0de4233448d89c61232247c4e3091d428e2d5860a897f138425f40d186ea034282ac37920a93f862718fe09fef0d447fb50a182ca427e3d086e18fb61b8284ec5bd1d45407e2a1901e8de31bc40de509b807a0e0a84cc50d0c051c163ed87048f1b1e9c3c647218fb61c8284bc22b064542560bc81a6a12717e41c190918e921f421e8c05b00ce0f4212bc68b04ae076a068c0670a860eaa066c0d1019a00a21c1c36b0705423e28780210421423626b869f09d93ea60c08fa8a117119424e8e7aa1130cb48344e7b9cf611bc2358e689cf739ec2388f7088cb0de4232508783c20cb40b78190a10b060c06381daa1071a5c26d907f089a1e443c987f10fd21e743c484ed035611f2840c69720ee078c3d481910ddb1cfc376506983de41a283fc1730c5e1134257507d8c6e0c92278c4d709e10e2e022838aa0f716a42d38516a0f31e843ecc7db0fb141de26b81e309d926c618082eb05fa26c283ac05b20e7010c03e49b78e2a1d02232c5df08c90b964db82e4a0e305dc05581a6a0df1a842c7865e9a6b31d469a846d19e93d3e72f8f4f08da3d12232c11508c941b6417806f102941ae4ed806f12c141a626b869f09da3fac1ae44ad82e21134256506786ee15dc28b506593fa01bc4c050638a1e00841094327869e0c9a579c05b00f91c3e398870e936f0bec1748af285cb26dc17289cca0c3042c233505f8036008403e505d808604ec82dc01f00f9416627184df0939415e02d8212a0ab13842718460a0a7) (ReplayFast.packedGroup 6 0x456c607519b8e820e028ccd15b1829465e2bb809d04651e363c687b4a32b15843d5519386a20d3417251918ace0f7a8c7c4dd018a06f2359c74f0d6546361a883530a86019c10a518b878a0e2a8afc38522be1d2a8c4c6f90dfe1bec7eb86cb200a0f7c05184370b010e5629c8394a30f16f42c051858902460e02e83a8a30302442b383e0a2ff023c102517d811e029a2fbc6fd0f8a17da8bdc5d30c0145e608a85df051145de802857ea2eb000c00282290e1609ca8b9c6ff0d96028a8b8d0a50df64014293858095670cb4559516fa242029a8b6c08d014d410e2b09042a2d71b2437d5169834a3e7250fc65d0c0928465098a11065e287a8b3c3b90a720e6e028839aa2cb14cc1c55051890241428b1c3c9071545862e585f8a2bf1c047fa515d8ba641828adc35106a6456602d820ca2af16742df515586721f6a8a9c3470c561ec27f4c1c303963fa25b7d15322aa2dbc21b895ca2ab10fc2198956a2a7257c5b88435171d454650a8acf066a2ab222fc45f092917662ee85d8a29f18ac3274f39839212fa20bc0c5082d03263488f38818f031c0648028a29b431c1af514b82de18ac18b514983f2161a8a3c1ed087613c28a2c14b0c1e11f2570c33515c11c9639287a897733ec4014827705b92dce5dc843908662dca8a1c439085a29328a0c433148544fe17681490c220b2a89ec15b092944ee0f48168a207183c31147858226043c0ed47818d2e07a4881447588ea1e043c287910dca12bc0d88162a2730d3c0bc81daa26f05e41944bb9972a10b45dc496d92da2fc44c28435177125b64b6843f086e2ed24b6c981086625b289ac5b701aa10a2578c15115e1449e025813e8e531ca439a510da21a26045da843117214436886896d085a2582886c43b086a2dca87fc179209d43be399835ea19305c48184fb59f6a03a2845c1ed21fe03aa813c6ef0dc20582391c52f0c051b8e0b486e30e454096021807e8ecf1d9c3d14fe98172069a7d4c15b09253ce685490ab0c992a1e06180c1150d2bc630a82c895db05fc0ed4ae98dda064a570c16f0c5643bc0c94adb8dc21bba56ac6ed0c992b360b884ae957f00e41c08ab1814626b6366874a927702bc812486f808604fa3cad0f906bd12c63ca84cd09a22ba457884b10d2226b40f490a90f521cf47f4910c8963409c3ca84cd15d212c449d843f086a2bb456a85ab15c2164443785c48c7f18fc118832890df12c42668ae9087e2bb42688af1157e0cbc55880b90b2210d456a85ab08762b343028adb1f4e3ea443781c303423f6421489ad061e0fc41ce82fb2116127479c486f957e0cbc5588179069e139443781a7021244cc8649126a267010c02b8028a24f0c3c89386471afe08646d651279b0208646d74ae18f2a12c42668ae9127610fc57050278f2a1334574902720d22afa813c795099a2ba48138ae0a1e3015c03e5027896210fc81350b9a15642a23cac79521e12876370873706bd1e563ca8abf0d3a42e42658ae9143a1e5455f81e121521ea439e8fe9a24e3fa2878caed04ca42e449d84b109962ba421f8aed0d4243c285ccaf122662ba450e8795157e078487187350f9e42e439d5133943a1e5455f81e121c644c639d87a5211944be1cf8424a24b078c091912520ed1e561308a1d0f2a24ea878c4b1086a2b542d58ae58b1a17123cac79515c3098c576479583be12c421f843d15d22b3481784f70996130416f849715e22b9456d89ad15c2048c85e814b21e21e5288fc0430cd3041409f44b18962098455f8669099a12c41308adb157e28744d6830f010e0bec0918e4ca22314142888606a21b098455f50e1873a0f2a536c123031d12c625884d114d919a6574869f0cd129b657884b114da438455f86930cd1438613182590962447c536c4cd15d11f8e0f286d780de03aa258c93b143a077c36b8abf21c22bc425880a10fc62bb412e8a6d22221b4c3d1910d0d3e13c2896c35d218b064c375873a8fc71b5c87084b1225a2bc450e910d1276077c050893b07f213bc21387a315aa1b4c06180e88963438457886d7157e24ec50e81df0b2e132c57490c5065a2ac4258822b047919a689387f28963438457886d7157e287449d81df09962ba4862832d0d3e29b406084f1098e1e7457287110f2205c43f082410cd216943f184b0a25b16ec13450e18dae2afc50e893b03be438c39d87a5221e2ba439a87cf21731bac39886930676438236bc26304b22bb453686d715e242e4886c4cb15d142e688e893a8daf24ec12c8a6d0182098c5768a1d03be42e48868acd221e2ba427b8497135a130456d8ae100de2b9485e86d701d544ae8808382a25301a41e7431982de0c620bac17502ee00a218cc3350631449e17d89ac8ecb1e4c3b25125a13e05aa891c5330c0d448636687c2a23f2bb449d8a6d223b4434277511b8c2e1a2a20bc5a5082d17662ec868a848b169412251198072029a88bc05d00fd445637c8ff4a22705bc1968192a1c70cec87150b7a16e03a22d1c3350b45444606080e8a21f1a44278510d8f3a1c442ce87e0863318ac18c510b8a663f1a884c693220f0d7432791058f9e1cd2881c4f1213e05a2880c7010e9543fe7da84f0a1fb08b42bc50fb86b643e685f8168a1ef031420c50f58c8212fa879c12302c9184e0a8847e8b4718ac0b783470d22078c26b879d0f3e))) (q (q (ReplayFast.packedGroup 6 0xca490d80010d0247c428d86870cf232442e2901718ee30943dd87c11fae1d245fd8c030812321c641458588a20ca4340921b0abe023c000851b23e2028434386791982231c66786450e5a16143e086cb23ae32442e2840501c210246128c87a40a321a667c45106521a0428d80012436023c2af8cc1118e137c27084d30312029c36687c3202e3242660c4df09c21bfc37d86cb1981231e05088c70809332e021905b027d231e34090a50516146c00081ff2436157c047836f0a66021c0c484d1014e231c30486c70f86171c2c085450f55330680280a70b0a32ce0c491fc98ef023c28d901722420812612c51b09be138c60e8c251846023c2af85bd202e1eec3e08fd70d962fec1f091d7086a2f2c2268bdc800300dc6458037005a00e43408c830002301a5d6c51f18051a0682c8d38800348146438c91076a0002194c45107fa0ca45d686810a3e320a5d6c03919051a0622883290d021d2c3668c7707fa47c411b8bac98ef137c270865d09a60624053808f19151a0619483fd1806320a194c32907fa47c426f84e10a4200dc340865d09a60624463874b180633946588ccf011e0a54053916b19a5300e1c086c9877e0ec41dd8cfb18461b2469048c7806e1b3438080a719a6023c10c8cb28d0300dc29083fd0d02346467a808f118e1d2c36680a301b2086c83a8c328d0300dc290832907fa1a04463874b0e02334c15792128d0314840ff832907fa33946758ce119620dbc2e6829d19a61be43d58567046e328a194c3fd0d02073c8fd81090e4608dc1948bad03fe148401b8c030df21bfc3a488c719ca33d46758ce119460dbc2e485670f55300e6698c0304320a2c8f18cca9807334c10c828b055e0a041668cc0975b138c2728c83194232546458c7706d6147c01c85c908d60e1410085670e821eac29c80d1190d1c8e2ea82b90e45231e1c09211118d2dc60f7869f22620d7a463ccef1a7a34ac235838488a331940478c0308a2317c28f803907620e043a08fd718d210245fd83df18e2159c11b8c5688a30dbc90f86870cf2138c27084e518d210241da83fd18e2171428d855f0b7a2fec5b888c7175a2ea43ac8fd70ebe0e1c35a87bb0dea2e7c2ab857d0b8e11442f3864520aa180473e4c0398c2139427180d0874b138c27283ad077e0e9402e8c02a43f138c2728539243b03446304965881203844b2521b89be138c24e8d10a4331b7c0b446c989c61394364508b886a030c8454ce189c6139429c80d119c133fe27184e501a233fa90bc043242b016c0414d0789c613940688d06a4270a74657521189be138c1d684a0a41f166c219920d8d3613ac3e5c7cb0b7d334e29090189987175408482b9050d32ce6698295198632cc905c2cd1f592e0e5c184331709482626f84e30792126a4b2c4e309c213944b2844d12cd481e0c48086a40b138c272805d078a0e92901c4e109ca480604e857707dd47fe2ea8286a3fb191426951fb89c613848f551f9803a0fba122c0c504891b261e391e8825b40d409646b78d921ada8fbd1050c9947d61e58082a3e7416462651f189c613848f651ef8ba641528f6c10b08c547ae1bc9022a3d301741d251e78c82061419451e586760cd44dc51078d2618a48834c198a4a306286dc06721b5450e26b85ed09da41e43115141a286450451d50d9837e43628c4c08f0abe46228f1c2cd0501478634185c4a3bf40048c346d9855a063436c8ff4a3bb07fc3cb51db8a1608428ecc0e10151475e04780a2a3ab086c71851d382f612fa5fdc08f17f5474629c83b900a20e625fdc55f07bd1f4629c83b917f51b6e1588c0f031a1f4436d8fe4a39f0b3410951cd8c6e197a8e5c2cd050947262e480ff03fe1e5c37c877708ae11dc24f51c78cfa19d489ec5ff0cbd3f0630f913c8e5b023c2af8fc107bd0d0e7fa83430e5a1bea6a6c037006235328e2c22f03020c8a8e1c103052a09cc8dc8ff4a383174c2599060a37f00fc2968384a37b0cd42fd51bb8a5a00fc7fa51b98e2a1be28dbd0e30d821cca896c1e1225946768c787b48e4719743915199801e09ca8afc52d007e457a8c6c5610b091c7639e87de8def09cc38e86f6a2eb1a647ffc6230fbe1cf41af4fcb8d320d7a63dc5050a22180260fcc1f0f821612615c7d1183f1d247f34c19870a401c2c04c158baa0adc1414c0f88de17247ff4c0b808203c403f4c0986a60d3413441c5838a31ec10d915b23423022384c7090b012fee02891b8838b2fec0e284010d1219ec2e28353069a45d20e2d1b722b607141a9834d0b2209a23c7c6f30f1e45125fdcbfb233a086c63d4bfb98f6086c5fd8c7b0a42303c7fa82951815303e63d8521231a1bfc3a4919907012fee63d803f006e00c48dd919d0802456c63d8031006e00fc8c68c0f17f630546158fcb07ea307c0008c18a377456c5fd51b988120e628bac0b304d13f3e18991749f970ee41da8c1e800310247e58fcf000146de8ad86890cf60d4c1a681c50b8a09a28dac353069a071413447558ba641323a9c7550de91aee35d8752a3670efc3e451b182120a228d7c14b220646b609e8164a35714bc32e860098f70d441a682e5061a31ea8d4d1a30f71469e2598460a34b005400f813e9817456c60551a1869e0d441a991a10419468e3a48380a343007c144850d041d46661d883bf2331467e04680a2a33b) (ReplayFast.packedGroup 6 0x47664e582f916c5470e18089caa37b018c10950fb83ce43ea02cc059092946ce033821096832d042168b5ca297018c8a551a38e3a0d6a8cdcb41086a2d728cac5f3024e3a02630c5ef18c13e8e7d18dc6a31f005c00e8082a30f18440a49036a2d71a5c0f484f0a2873a7c8a18d6ea2970b4c109514387663a82898c02f1ae5444e1c7847ea1c704241424feba11a3fac39f40a98c5e4122052c0a900060292841d0831fcd426e2f782f31e2d415e12a85b8a0ab07c40d3503d80ba0e9a811c0fd04e51ae607e86b8a02f007c1444c7786e231da808c5cd23851fe629287f886af07ac1ab4ff18a4e405a607c2b1181d3f7634691428db7148c36d4fb7805a47627dac51b230d30be0f68c2e8cf3147c33c4fad80720e127d4c5251fb9390e28d90169b970d2c8c744ed89ae13b26e0c34b1fe1349e2968d269a9b00fc6a6445f8c2e117a69ec335229534d60f090e29a57078c887436b86d640f23dbc2010f6d1cfe34f873e9a4f00fc1c04d1d8a3e46ca68cc08d0ac2089a686c3e9019e109267dc0430a660f147e34cf580ba0f1c8254b6f8c3e3ea24b5c5d5056e181a164c6110591259e4b38b8712b610d45b6496992d22dba4b3c967087610c45d5496792f610b44b342e980ea0ba489d496992d625a4218843d176525a64b58969085e25fa2b7c56f07dd25ae21d8439085a25aa675c4c908cd339629d83a699c301840ed4cd7967e10c45994cb99972390c14a8e2c99730ab414b8e9686af0d5c80887e0995b32e41dc8cb9195a0ed46e14cb9997232b46e04cb9877e0f047ab4cb187620eec7624cad87760ec46e54ca38bb20a1a272c4e50196076a64ec1e702c920a64148516992307840f581e711f92f7e26b84db17bd320e4cb812714a931ae6358c83157204844e24c838252048c4d24c6b931e284c0938a3098af35f46cc82951b7531262d78516985f030421f8fb509dd1fce34f87f28833030c21b859b083130a62ea860095db1384576493b83e224ea612c1f31ff1308e0f68435221d064e0f18192983b07848894c138d2e440a603cd19240632b235cc5cb04e119e61d8909a88d3316482c84690d72313400085010d0e19e427283f107fa344469c85c51a4210242de8b9e8d730ffc234d05918b20db462f8cfb07f6147c234800104721ae48f88c07189a326469c8d2b197207fc01f85cd18261eac8cd4c138ab2157c7db8d10980f416423482391f5a0b3464c821919911b6615b828488d32ffc82c8c59071a138c27086d90ba611a400c805b23e91b6682c8d2b01fe2ffc1fd803d0a02147c82c8965189a326436c8cda97ff41646149059043632624b2c04118d51e5e5cf8bcb086a25ca280c50123de137c271879708da127469547978f2e0fea280c9650a4207fc3cb8c5906da317c27184e109ca2ffc67a82b308de33ac1bc902308c6415465880f90046007c28685c70a220fbc672821b1826415c163821104e21c6428082490ace328a5ffc965007614843cb811918b2138c2708471076234d41bc902308c6415465f80f9003e14342e3829b17fe09c4163821297ff468c38d49658f2e259426f84e307f611c4693496592ca47bc82c8d2a92cb1e5c2368c828f2f1e5c283853320aa2594650846f1929259662c87970a0e4154299853107fe0fc45ff846f12c91e5e62c879722c60ff41ff83f1193214846888c4d1a42335c69c4bff8a4231246868d1d19ae34ba4b2cd1918a633846a0479798b207640e384e507fe0fc44b291ef07fa315c07b8797043630ec6458c9d1a7a32423cbc1191f36301c5ff8c1d186630bc61181ff0a4246243cb496582323e6c1f886870cf225945ff83fd0b8a3094617496587e207640e3821b1876322c64a80f712ca324269ec0e1081216f44b54d27893a34f267fc3ad1f8d33be1d6808298e311bc2fc4c6b80b615f2634c3c918cb011490a4c5f8a72316682c8cfe98af1a1c33c85c4986f45dc3a247af834a021a3d6c2b5021245a235cc403000247ca2bec0f100f90fee82c8cee8473000461b8c550afa08e463843a5859a0a0a11cc521074a100462f803f07021d047eb83fb18ca138c27286b909fa08e462b809118d20f7c204921c874b0e942008c5e8d730fec632836f0a4207fc90f87410f56159c11c8c568afb000461b857d07f231922bec001186e15f41d287ae8afb31540ff86b90a42000461b8c691a4e487c63a8c5906de1eb435a85bd0aae15f43d746b9800230dc35c83a518d614cc62f46b99a4e1ae27dbc4e109ca02541f74d278abe1584632920318ad31ae1d683a518be01247e346b998aa000461b86b90f5f0ffc62f46b98a4200fc63486b9070115f63d786f5200a1d242be85ed06f9316627184e10b92172c63591eb18b1341e29c8eee99f70ec46774cd983da3eda660c2010a36465263bc1030b9a1bda630c5f317a13036166820c874b0e941d88c608d031d2c366919e8273062409c40018002480c3408c03814208f2463c28b010d1a061fb80008b0b0abc6694451866246f2194c9ad014d00062c2845106521a0490d855f011e0dbc000851b23e2330446390a50516300c63b8ce1202a303466c4ce18a36349c6838cd7a02e333e20487bb190f3f5c5fd4c0d83fe172480a8c0c98ef157c28d85450b021f0436591d701b2332a606c51b23be335a601c21b1866405460648c788a2)) (q (ReplayFast.packedGroup 6 0x2f3a57cc5550aa628023e6c7cd15f146460489190a25746ec296803f22554bce103830c9e6b3cd41864e4f9c9239542358e4ea20346ec8808d26a5c70b1497182bea03b0b1479ac2cd05853c7629e82109bc314f480e4d659aca11c42368f349acb3c8c2378f1c9abf37846af8d6508d635aa6f0d2f308e211b46f052f39b9211bc6e252f188da3b82977c49509394bb602392ae9d8717242fd4ebd9d7a389c2378ec2a5d711340918e76a5d304ec1614dd79bae086c76b52259e360efc6d34d87a44a361c1dd8d88a44b0f0491252e7a5ce36c41dd8db6a5cf0f041df8f3e9ff7106c7fd5021807a11c481052c78bbe4b1a972c03b1abd4b866de821b1d6d4a8e1968892a3df17fc29a4b25964a47ba3b3c767082d4a4e1769270a3df4a8c9494b4196822ccc9708b3496832d0421c91eea57b1a741af527da57a0bfc93e4af98d3a16fa57acaf915f610cc57a52e3821204ea970c43316594b7e1f28424a5bb07040e880f6a5970dd41b983cc964b4a8c0f381e113252896592832f06762892592cb25065a298a822c0b308091bb6315816f0dd92b363148acc8ddb1bb43274b738b6a2dcc2fe92ca96e719fc33b865f02d617f48224b2b96e62fc45da842f172128a6595832f067628a2595ca69065a2caa8f1c53b23c54b6e4898954a56b1a24343857104664ad404b81da819317b406452d9926610b449852d7886a2cb2497c955067a24ba96acfc51f8104f60a5813d2205250634690a89227244c48a833512814b4e1ce8494a5a317f41614a3986620ccc51c4913865e0cec48945b9a4ea16e430352cf855a39e2966c1e703ba245277bce471dee0a6c74e52cb8ad24b262c98516a52b1f3c32446e98cfe4a542c7816b20f5039637480e4a58f045423342f1a58e0bc44a982f912050bc617882f3121d4b1e258892f05fe23fa944c27525120c9a49fc93f0b0d4b16020807e927b24f419c833b122124f6492833712793f6e2b88fdaa58719fc33b865e92df10b44b74cd799ae253a960c2790bc14afe09a81a6a46f19fc3419236a57b49f4173881c93a34af44e889d6a57b10e421789e0a5770cc458652b984ea471295bc22f013d4ad604c929ea2ef07a48bb52b38d320d6a935c37524d52c465198b11066a2d82786cf0d052a3b6a958ceb31dfe0a747a652af821604ea956c32f14454aae24083cea55314ec1d55291873a1272935c37724d62c4e0658424957b4a4455e8b13066228d2953c6970d322d72952c67f064e4a7a7c0cf8107820ed46e64f819bae0ee47c052a383de078c0f4898ea5433d0c1df8dbaa53f15c4119529d9bae0efc7b551d9a3b22af22dcc5030b714a6e14b8efaa5332d9451a833516254a5e78b8e47053e3bda94ac5fd20dd490e927924294570cac19b833914554a4e4e481dd146549ee34c869d172916e628285b8a18b2bbc19d8a1aa1370ce484d4a6f83c20cdc862927a940f281c19d8a6ea5234a4450d832d155d4a4619b832b144d49ae287926a907b226c41e833710c54a3e00a801701ad4a364c9812913514a2e13a904f2513072416e5287877e3542942c02302754a0e176927ea5030bfc9395277a4ee1b7a054c4d7015241da805c1710fb9064e8058192a4ff1a340ee81230bda49c2879c1dd21e542b631490ac93a310cc4e850818246420293ec82105da21d293dc1e1066e0d6a93cc45b0bc113c60f6843509e11c760f0833b0fb61c7492c527782e21b0293ac50d0a2216e2496c1dd125a0d6a939c12303ce0cec3ed892d8e6e1cec37086eb125949c60a48611235949be17884b0a4db05bc6e5415785ba055c108526b8a2616e2934c20318ed40c60b783312061427e84f90a8a4cf07a47ee5265824646b2931c17924c309d4193525f83ba42a43d0879f0dc21b9c496c92d02c949763f2864ca4b7136c85e86290fdf1e4c3f74c498b66312213dc27b064d496634685ed0c45495e09184eb213e058a92ac6890d0e041409d5253824e17cc8d65251808e04ea927c37906ea1232926c3790bbe145a925c37b0809492613c82dca48f0ac4772524583d2048c8509076a4873ecc2495241865e18ac91fc5ed0c9948f606b81daa42b124c90a848ca4772e645c085f3159d48e67b583b11f0148de25f81c909290ba60a482e88d7f1afc89d5235824e048c50352338c5205c4918c64d0ddb1bb40c8514f8bea12c285cd0b9229d487e3ec87cf0bde487a917c15b0fd148b62268f928d6f1adc05351ada35a188a915c023003e035a914d0a109d5489e13a8ff6a44b0efc778522382a211f2910d2232442286a911c12102462b62910c12714a5402e80590a8a43f192c333862299070484641521d8d7e05a290dc33b1fd548560aa8466a42709d4827521182920b22902c38f08ff183c23f51fd8d3613c28fac14902c9410634d84e8835706ac36f4fa3a0823e8a8f8cd79077e3aea8f7c42f167d478e1ce85b895b72b6c0b2413d827a05a28efc18502fa119a8bbc697227b05a409e8622a1f745dc37d493f8382124a0d5c71f059506a60f0833b0fb5065e3c98734832b06540d4819682d719fc33b913c82cf05ac0d58166925b06c40c8490195a624e421a8ae685c71a6487d42e185c224b447f82e3120124b617682f912590b8649f84b105c2243a4dac9b509622aa417689aa936b477c17c82e31369477e58582e11401) (ReplayFast.packedGroup 6 0x110c627804907ea3f1c68983c31a020e543a8875b188d110e0088d3722c630b41e084dd09ae0384221876b1fae327c1f88d12988f0f8c6394c3d867644225fecd0517f930e6070844289cb0f5c6284003847614742a484dd09b230d41c087c91fce0df4001846b07ba311c3ac84e50e9e0e5261ac7411fae0f8c11b8c3c8a9300e464f8fef070114c611d8531188514d698883808a63147401c83810e961c04644858519a1146662384e5986a31045fe850d18960f1c8c244619886342c9768c6287c7137426c80910ace0f8a087c4dd09b2136c26b8bd5073a2eaa03fc05d17f24614240850d23d21184826817f0032043c03f849b03f21392008c2470a6a14c461c8011076a0f046808c2d00ba01146774011875a14641da83c107e2324c0088c1b191233dc68791c919ea318a008c5c906e2136426d855f072e1d743af877b08b200442a486f49927140c64990b1222e0e5c7eb87bb1fe1445e60d8d0f230a33da858cd0b20a34cac1cb4c93980a321464b9185192540f626e84d7072e110465dc76d0eb130e6123853507fe30e23b7c3950ea21dbc2204c9b803e04ea61ccc39070e412a61cc53109ba135c65d8c9b187216f4220876b1fae327c1f88c88997714c42818cbb189e16f426e84d909ae4144220876b0e9a3f5c1ca8397043631046218bfd207a49ac1f28b8717121a9c2e25051a0a2086c5fe50518792312a65dc5310a321ee426e84d719761be437f874d0ee60e542218d0101b203846168045078a445a65dc5190f7214c428c901905160acc14e8c6f20a232ea3dcc4dd09ae16f422087750eda1dcc38087bd0f7242942c0858309f617bc2ab505180963eea825c4d909ae13242668b869f6b0ad40434d3f87f2338a666d00d199934ee00b807c9a671cb42fa90a49a2f137426b85bd0881341610d8c3899ff1d443a6875b0e820f74001838099e713045e045358b2a14d2655c49709ed327e26e84d919fd30d66238c35188241446254c73846a32aa628cc4f07f2344a229c4d909b617242294c31a5fe04ea3e9c05d1815025604a80288ee3412c62e43db89b2136c23585c90fa642c42294247848e30c410d8c9e872f137426c855f07b5091e3b882470ed61d341cb8c5119e601141ca8d05078a020a1cac4dd09b60e52123c77109ae13742208c5119e601142de8d3f048e0f2469d4b7789022dda628c77109ba135c63987410e863f5c3b6844118a216f469f4c5189ba13641fb84031a2e314467fc08f07b931ce67f8c730ee200f4643c51f07011dc63b883bb19e51dc63b883c118611dc63b883ff18a1111e22380d9222d1dc667f8c73075a01141238d3f09ba136426d8fc70a060ed42de8d051a7601748c184811a6603fc3b8877b08b213f47da83f10f76321c68b477189ba135c3b8844701b2020222ac4d909b603fc22a4cffa64633cc9948d17265e1dac26e84d7266234fc2de932d19fe1102998d32319e64ca468b932f0ed6137426c84db09ae14c42008cff18a2110c04780e107ba30c43ac918b0e9e0e54682532f89ba13647eb83db07ba157c0478d3f0802314267fd32319e6012c67f532da652345c9918cf309ba13642988d3f0abe0f6c995cfd70f76390a994d32307e233ca993c6a720114c8e64f9323043630c2991d3230086327c26e84d71a4e1d043a1874d0eda110c06c807d072f137426d804f00ba0e5c682531389ba135c98953258b9a1162991c3af1a7633d468242718b9a09c21f0c55f07c104be062812ea64310fc21b8ad08e1f0804387531d80ce4c727cfcf9f04294c7e4d3806f12614c762a183a6a63701d403988fea633186c249523ba476453c56285ef16fd4c5e0378990a62b4c5446e88fb0be621c298ad14f11b617bc432514f8bda453a2ebc5db0bae1a2a989cd2708824c463b78744a61f17442e7868aa1bb18a432450b383d610c486e40cd826a04dc0664cc9818a42ca663ccc9198e076a85fc2fb217d4b262c492c8a0070e7480181d10851050e8eb814317f542fe037913b217e429a986c14b0c1e1a641af87370dc21e2c3ec8c9d228a11bc311447f829611fa985c66306bd4c261ce91348a7f0cec89644178a7e1a2a123c5311f8d04be2d28417025e091a983c5ed15dd4c065bf855116f94afe0e181cb015e415495f8137018d2c4633f86730b8904ce08c82c2825f1da43894005826600140974b0f86ea4c02517ca2f161e0cd45a24a67865e299a512ca251621095612a9040a60b11c4895505797262ccc19d8a40981f148c60746db806a1b6a2b8c57120ad4bb60d292eca59b079496652a78d2a4a9a924c619249148461769210a1ef169487b51b38a8646ca22fc15508bd472623791c88def080c37b405980ba0162981c2fb05fa27b2980c53b0a2d1a063408380a5ff006400f8082a5fb016c6f0529fa53e08f297dc8e311d6113446c52f1873a2dba92ac04324a90e2e298838aa4d714ec20d903ca083016c78e4e1188de3842715ce2b25e238c2715c46b08e238aa3e5c03d007e38a20b5c26502d51a1e17e89fc8cbf1a6c3e5904082d7165c0b5867f0cee197c2fe80b304b649ac3434fdb8a7a083a343c6890d0e19dc3418c490a7a3f6c11e470f8ace1c3c3db47cd8f9a4af283ec27520f94be67e0849ca0af14f482b4eeb8abe1584775522983c6048c91452f793a2276297ac5550aa6)))) (q (q (ReplayFast.packedGroup 6 0x16cc58282ed08b916ce2f18fc1258e3fdc16f845c87c7178c29983cf00d20f8c4fa441d89b2135c123802b01960edc4bd8003087a2f942d5841d091714bc2e2441d83ae135400184d909ae032c4bd843d17ca16ac9878ae50c010ede001841d076e14cc1f884cb22f62ff21dbc41d0056070c2c38497048e032c24583b70b660ebc0428c168b67021460843b7877a0edc66f448b8006178c33784d9035e06ec33289d512b61d3c22ec06f2279107601581c30b0e125c12380d30196075c00184d508421074243930f0d1646ac32986010a6616cc20292c50ef1107e33e848b1835091e12383e508460e7401584c70982075c26a8003261e18042518758848f1a0c01581d10842125422e80030ba60de420f80d3019e46ac2638601005214cc05b8404805700ac123839d25bd0f8e180913c848f0f8c12384a28ef30eec1e08c108b5f0f0489e43a395aa4342123c4c100570e8c1f1800309b21de40158fd9084a16bc2d58375073a091c51f89b317162fac587843d0a5e41144be4a3f8a66145a4d9c9b30b6713642d949b389b20eec1e0854f182227dc27a84cd24aa297c0918c5c848f16ac2d7800309b2135c5c38be5161e10f4299852f208a25ea015c77907c6000c2f1866f09b206bc0dd866509ae0ddc0158497073a2a645f389f508524b1c6248533079e01a4123913c8057000c3bc83a318021364616802b171616ce4ea85b30e9f0b7c17f874f166116ce26c8b8b0006178c33781af0376199451f43a38b660e8c214402b8056106c1dd83b519bd00ae4d983e30852121c26a83510d1615cc6168779000613d401591ab0ca6190c19083f9047926ce1f18c2d09ea0f8c214848709aa0eec5fc868b0ae612243bc800309b200ac8d586530b8a33c432185bd22720c7c4fb8beb14be2c1c5f689b324fd30fe0cd813a985b128c1f1477987c6000c2f1866f09b2199426b85d31532135c33281bb035e136433780030ef213546168c3f038a4c3a61fc4d90b56154c5f549b3860226ca616c4d70cca06ec0d784d90cde000c2aa877893670b7c7fb82eb13652a6624b839d13ea2f9c89a902d1f822a645f28b0505da188c3ea87110e3e3f423bcc5d50bc62e1c4ea8b8b0ef228fe8d68123099a28fa3bcc2df05da3fdc57b460b89b2136c6718ce9187e040c22c8fc9193d0f8e00184dd09b2136c3058c2d0d0616dc62585c70baa174c6028491083607246878d29196e040c22c87790eb60f8c1ee8ca701124a92625c683249e16bc0019215073a312c2998b0e989716ac00184d9189214bc69b8c470b7a2e22616c60b0006136426a84d71fb210a40e9839d074630046238b87210a132c6164c47877633b2616c4f709b227545988a3f171a4a045c54c0186ee14cc600460b985a182a0e9d30f0ba6173c0e98490985b30b41f28c46985b000c61685d30d06493c6244c4780061d662998c4719da0eec3ac8397191216f498947598eb21db468b4c47800614bc69b4c2d8d0630b46024c438cee19d48014c418a1a0e8c61c417f82fe00a261ccc49084610a41f681d12632145a61acced077a309a616c67f08363ce42484c1b8396107425f4c05891e12340e88683085114c62988b7898030f9c28b4bfd884610943418b7783a212523dcd18921491dce0c290f48ee3136426b8bc48edf136c26b8bc08e9f07ec7fc463d88463f6424083a30396146425f4639a46e108a298c971087a2f1a28cc6390c7a145a272c0cb085111860258fc6848f0b7c03fc2ed1fee2c12015c489083a076a008c0172509000e0088247000601fc0158c3f20a234fa015c011048e000c03f851d00561ee46404447849246ca015c01108c2091c001807f00563202221c25b236500ae03f83c1182201741d6877100fe0f04608802b075a16f426e84d723ba1bfc3b98446805701fc2de804318ba477437d90051999004623084430006091c28e80110786462c1ff8fc707e200ac0258bfd09ca0f0460d8c01180a46248ee44e58b7a147481e87b9191111862218247000601fc0088461076a0f0466f9163182d11862218247000601fc28e801109ca337c23087b91909139600185bd09ba135c3b74461a2c60ffc5fe44438006110c23085bd09ba135c220876b0e9a30d467e4461876a33f2221c247000601fc67680110886462c61344438436325a03fc5bd0a3a0eec68b903d0ed61db43a68743186a3f9c1be902b0f9211ac01c851907f21182001c2470a3a110c0018cf1077634dc298847108d631bc696874f090234041ca874d00fe1d046898381007213923a7c10b08c612cc97684048a63147467883bb1a6e136c26b837d0e821d343bb8c3508a63404696848119e6136426d8bbe800708ec001407f89ba136467f4003988e110c12383f716ee01fc12383bb0006091c1dd853080ff30fc6718c9f0eb21d3c3b68c2d182230d466f83c700ba01fc674846f0ee12dde22183f7188e091c5bb8c3f19c6327c3ae87590ef61d3c3b68453185a33a4608807f19be30d61da839496ef0fdc62382470a3a0eec1be87410e9a1ddc1ca845318822ddc61a8c4296ef0eec1be87430eda1d047eb84db0a9230e468583c716ed3106620854919ed01fe1e3807e988f110c123823b07ee14746768c4b1a1e0eec2a4444387fa110a61ccc2d193e306a616c4dd09ae0f0461c44439a6e00448b18c2d0782) (q (ReplayFast.packedGroup 6 0xbcc3ed8737243e1cd2065c6630cc2113423e84af0f261e2203fd27702c900ae1a985b50d15000e26e80cb00561364001807f09b62e9424b8b6d0aaa2eba001c07f09ee00ac00185e30cd6137426c81b7035e19940658b3d03062ec45cd84cd1492091c4ef4183899601fa065c4c100ff135c26e802b00fe292c065800282ff060c0bf409580820252065c4d709ba178c33781af037619945ce8bb513c2048c18091ac80ff00ac26e84d909ae13245d5402b800606dc33284d7005601fc06583a3076e310c0e985330a5e122c20186a10d522ccc20e84c9080a290482b80a1225910761f2807e88070e8c0e9848b019600ac1db8c4309ae2e3c20e800283a700ac0e9840300050ede0e9802b00060edc201c6590c010f8e3508600876f032c26d84d70056000c29785330cca06bc0db866b00fe178c1f284c90cb2101452d8be1014226cc5ee86a90a7e2d421d1c0cb00fe00ac33b867307ca108c20184810939075e251849d073a075a065c4c100ff00ac03f86a303a6000c30084f3005601fc35583b70196136426d848b07461aac62189d505fe2cc203fc4d709b2032c1db807f05fa2d5a03fc4d709b200ac06583b700fe16bc5c3407f89b2135c26d8bd505be19dc33a839d03ae27d4963807e876f032c0e9802b0006178c33784d9035e06ec33284db09ae0edc5ea841f170e0e7431183e30fbe180439e835f0d4a2d5a20fc3b70056136426b84d5083e2fa435085bd17c9107e065854b0fbe1cf43ea871f076e00ac33984d9035e06ec26b85af16ae107c95945af8056136426b86a917ca10f4130897a89ab032c2a583b70056000c2f1866b09b206bc0dd866509ae13542a78be489ab1a843548be909aa2d5a2a5c0030bc619bc332862289ab19cc3ea87d70fbe1c7c3e7873d0c96107e8aa833b065e2b8c52e8b231f4e498c13582c916090ede06584db00561a9c26c83b70aa22f5a1dbc02b0d4e13641db841f1712125c621441f876e00ac35186a70196074c00186010006178c33784d9035e06ec33285330ef201a489e89f6876f00ac35586a30196074c00185e30cde13640d781bb0cca0edc24b86230c021f7c299873d083e271c598913d00d21de220fc1af0cca0d7a1dbc003076e107629785bd1a6d0ede01586a303a6180400140cb819610740e9802b0006136435183b718862e2c2458600876f13cc01541d38056074c279802b03a61aac20f84d5076d14c6326910525650ede26d84d917b22d3c1db80030bc619bc0d786651ffd135601581d30d461a9c20f80030ba619dc33a81d7073a12447f081d11fb213541f88c4689ab000c2f1866f0cd613643328b8b17122e3457b89d505da188c3eb85bd2529074e20f80030ba61454283802b0cf619dc33a84d909b6135c5ea81d7073a2e1c0e98491039207040e8815513ea3f641f4853109b2135426b8bc51a52309c8c5913319da11b4636453189b2135c0348071186a25ec1fa92dc83a7135c20f84d9005619d433b80030ba6136c5ea81d303ad107e01586730cee000c2e983e50807108c60d8fd883af2ddc21441d3873a128a015c00309ae00ac0e9840303ae17442e9841f17fa0e743b88c1b1fb216ac5bd85531795107e0e9802b09b2135c1f28bc487db048456b41d7880614c41f681d7083e31241f2863c883f135c0e9802b000614c4297900917960f94001852f0a66178c33581b7035e135c26484c7080a29445e680a112b60cd458e823523cd075e20181d30056000c26b81d70a66122c8708b7a83af100c29883ed09aa075a1f6c37906ee0dd431c41d79892310461c85190a2e0fb47ec81d7083e1a2a298c1d300561dc2245c0030a66311a201c1d300561dba0e9c54b0056000c26c84d50c1603640e984970982132c29885af069a122a0e9c5870382070c86781d3005613642608b7883a7130430583ad01b200ac00184d909aa14c42d584cb03a6100a305c02b09b21fb48a4860a8fdb00ac26c849709822de42aa8bc88b5f13645e4849716f2279c00185e30cde06bc0dd8665168e0bfc2d7460b898225c22a5c02b09b2136c2608bbe876f136426d83a3969e0bfc4f7402b8056132c1d1402b874613341d1802b0a960e8c2608003076e18141d1802b09b2136c5ed860b169e27bc9418b030ddb0c0c817460ba50227ba2a5c4d909b6130452c448b8b564c3c201c48b0c010e8e01584db09ae1fb45f084d917aa0edc00185e30cd606bc33283a30af646ac32485c70ba2174c3f2872713e2296c1f283fd080612fc3b981cb1642428c19a8ae10dda34f45ee860b08da342c2a5854f0a9127c626c84d709b613245ea43a38056136c26b87ed17c213645ea80030bc619ac0db81af074614cc8048bdd13670f94264840514b602844ad8335164216ce0c2877308ca16ca4adcae9207d0e8e00187ed0056136c26b8be109b22f542f1866b036e06bc33286010ba60f94264877314b62c8419a83a313e11fb626c84d709b600ac2638bd48eb3296c09189f08e9f06142d9c641064d11763f6873d06b90ede0158bdf0056136426d84c117b1091e19d83a28197136426d8bd88057000c26c84d50056070c0eb80cb048e0edc20e8587092e2e2c4be843d17d616ac98791ab0b89107626c84d717cd0ede26b84d90056091c1db841d170e0e74065897b0006178c33784d9035e06ec33284d713ea) (ReplayFast.packedGroup 6 0xa2c88087be9047009c00d813a8f7f0dd476383771d9e3b5c20487950f7e03640598dff0072023c05186c70d9a3f5c3a58a3f07bd1efe82f84788f2b0dcc75f828b08f21e5437c87bf1fea00dc70980f120bd1efe1b985211d7d1e561b983771eca423c7e9823f0f6e0924779447986e60dd47d190630f7e11e410c8d7c88f30dd46e692cb06f23f0445a8ddd08f220f46d5830301d2208c45d81e70d321e523dfd2cb06ea0de47e088b5107a08743df830301d2208c45d81e7261a22ca3dfd2cb043a0dd41bb8f2b1e4e423c06a87bf116120f6965885110c620f496582f5104520f675a883d10eb16dc847483d90c60d5419c8b71107a22f426788b890a3086c96588630a2a009c428828518ad21466be88511b564b2c43182cd18ad21461bc8ddd2596218c28a802706ea0a3c6cc8285050e3f0418888b51112113445948398a4a1f22410c59d0b36232c06a885e8de30dcc1bb83791eca11ac7c5465f8a4a160480387c88c9f0dcc1bc8e7b1eee3a042368f96885722147e088e681d3193c45284d701d210ac45785b710a20d2c1b9837710122274062888709a220e40f189710cbe101445080a110ea227c37888208cbf197c3ce864f114a20840a58887085622bc26388a32152032c44f465f81d2202444385b710a22274062864f114a135c1a5865f0d81221e21588af098e228c0b884d1107120261ba83771625197e0a588208c9f10ac26588ae81d316dc134842b115e0dcc1bb858d080a202421588af0996229445384d11072077c2db88510182028407486d30f4613b4456442b8856197c2bd8887114a0dcc1bb88a71012193c20248a7887e10d44538a6d113910ae443842b1149193e32780af107110ae5da869109ae10ac2db885106962d5c59487b496af2db4456465f910e2294348864f1072197c5ab88ac8cbf197c44388a50d221fac594c7a509d1197e32f88a7110e2294327883906e60ddc536889d086a20244bdc0b10b22101232fc887114a2ca44bd85b710a2167432f497b86ea0ddc219897a965316dc428859d101207b421f920c910f193c26688388c9f10ac2db885106960dcc1bb88ad16da1a345da8bc5114a221c19a8bc90f621f9459481df101241142bd864e965316dc428834b115a2db4346842b176a2f144528bc90ce2221c0b78bb10de62f1445288751142221c19a88ad0982228c594889e9793136426088a2910f221c0ee8820910f10ac1bc8377110e1dcc4518171115a1a345b685b710a20d2c5da84d90ce22ec437988751142496c44f487586ea0de47e0887502922082215c37706f218ac2154bc5976a22b43468b6d0b6e21441a5837706f2135c0f190a90f3a1e943da915308552ed62db885106ea0ddc2cc85a5084622725d8c5b710a20dd41bb80c1018a25ec4044a6d86ea0ddc5a8497b962622722dbc25b0b6d25c62bd858d241e229a45bc97b12e120ae16a8212903f20ac3b9881e91130ddc1bc88890ee622da378c6f114d92ebe1ba83790292052c5d2c87f1f822382402c8051f82203a5cec1bf1ff12e368b587fe97171c8489f469b971623cc34d88f697171a5434b88f0970f07cc1b345b784b216da5bbc8371f82210a3b2d0df0eca1e9a5b6c37506f2184430788751f8222825abc4c91146227c2f690dc8b6f09742db489b825217d491845b7914e0dcc1ba905f0aa60f3c44d40d58b6e0352215c8870c521dcc45140d586ea0ddc06a842a96a316ac2114b4f86ea0de40a4814b119d2d1e1358275242221e2467c8791f82233a59ec2af1d2d2ca631490bd0d1a17b43c8925c8e4b07a44a0872524212ace19d87d694571f5c5158ab281930cbc0644b239e623b6c1508f4c8cb7196c15789708cb7196c71882991c41196e14b82b11d35195632d86550d152c861fb8fd88303060495b4b1d898e0fba58bc09b07dd15ae2168ae68ad315a42b5868a961f0524176913a960f0aa41508f52960b16542c58516960748844ca812913552bde5298b491796486c5e84a6785760c3a513c4b309a5122e213848a8c2b4a6430a8a2706762ca230ac32d14cd184e30a814b243a184a574c5d308cd2b8e290851f0a363b02570c6211dc92b5e19e8b1695ab187c1854ab18d4a473254cc0390701297e61482bc94bb00f41c04a5b847e46ca4e2c771138908a61899199045128fe27c8380944310d44f14a1d8296487423f46bf8602052c35f847e942316ac95449f789664b1a4fac39d09c9122e24580d093e30c9c8cb49ed8bae119a4eac5330c11271e2e989b38966119a4bdc29d055e0acc71d497192e20a6c1568f0292e3397c14a8e4492b7030c26e87370e761b8436a81bd02c305840c580e28fdb431c07347df865a432a3edd2d51fed1f5e5088a2b1472288231dc4e3223506b6127821081db43fc193863b0c11039e07381ad01d91f561a481490de51ee63498171225909ee31d827a8ef3140c84c477193da1dbe131855113d519be17e90a689ab149c26a466b9aca393a331c2f5060212c2330d2c71f81192e22691448c7b059c31cc1e7143909c608182708c174b1c8ae82be8b6b00e48154535807214d422445af85fa470a2a5ca0105f62d8a26ac0370f71122e7f08fae883f46cc5b7441d82ea069a201c035031a029a1dbc1e703d6242a1d1d12122d9091e100808d0d5d074e00e8d3a836f2ac43e441838d26))) (q (q (ReplayFast.packedGroup 6 0x63c054858d02e60c441b98377080a219426880a102721a64452912c815316340c7837306ee02a42688841174a1e7c37384050142307409c40a989a2063c3fb869714da18bc26c834706ea0de405488b1107e210c7e088370f8e16dc41985a50f621e7427681e9103102a605490890b6d02a60c787f714da024425481e3031e1a5c0b9862f09b20d1c05482670d3502a60c78ba50f52078c0b984d90152214c42c80c30faa206a054c18f0d2e0d1c1ba83790182402c0a287ff10ee1694054860d25dd1ffe5d287a903c61a5c0b984d9068e18443ea80a90b4a209234dc80b1006201406285a5230e1ffa327c18f06ea0ddc1bc869b0c9e236447888eb0fee238c7e08881104620842db885d0b4a2ff4464482185ce3fac196882090470dd41bc87f711c63f044408611068e02a4410c4d11091205622692228f8f0b9c5b846918c1e1844467464f8aa2063a2dfc62f09b20d1c0c7837506ee0de440687f7101e201430885bf0f621e745c6843317fa202a2dfc59b0b3a202c06a88028953422407444158b36169442e419386ea0de43078611114d063e20a88f306e60ddc0c788f70d36193c3d187c703261a4442f85bf102a30bc25491568b7f064c32787a30f8e063c47b8821082a1a6c41185be8d231054327818f0d3623dc41081930f461f1c2df841511e6063c47b864f0f461b4c3d4873d032616dc06a88cb0d222054411c57b10451a460f792bd018608740754193831e23dc20a88f3087e064a327c41511e6063c34d88f709de13a40c9c81508662024465418f882a23cc1b9837706f2063c3b984c7112e23ec34884c91096078c19a816f2172064c254c57b0c9d063e47684a909a2063a411c37306ee41120c7c18f10951d8e2048822831f105447981e314da232c0c7908d09d603a421a82671029063e0b8841511e6078c46d879f0dce1d8c2c6837306ee063c327c0a1080912a620a88f311b623b453688cb0a2a14241bc860111f6134c3278815095210d4472844d093a3e42327c37306ee25ea2f4c37306f23da42388f9289530dd41bc8fc1110618a420a88f311b629b44658815086a308c3d0879d0dc21e4425484af036220bc3278f93082a23cc53688cb102a10d446d85e90bea128c1b98379075a39dc8108f68905f1054479881503da0464417906d02c512a653688cb082a23cc611879f0f9e1ea421a81ed018618a434888db09ae0dcc1bb8863034a10142bd864908d63d8441784a90fa9218e53688cb11b60dcc1ba837710c611bc2368f5e90c7236c1b9853f9cf211ac73244158a2a142426584c10c0223b420a853f11c9105620a84cd109629b446588db004e0dcc00d8377105e04ec091864f0f36125c45d882310c639942048e6290c711ac1d78e7890470dcc1ba8e6f08d6398229fc415099a212c46d8a6d1196113429f87630f370dd41bb83791ce239dc2048e6c8a7f133441144158a7e03a413084148a7f218c0f084cb11f60cec20a84c111da18a41b98377208a15ec884441590c6130447684cb11f618a41b98377102a077c20a84050af614fc61e80e88ec7048c417453f86aa21d220ac863098223b40b884cb11f628ac050853f10e90b26409889d09b2228c38f86c10f360b240b9826b21fe224a1c7c79d0ec61e843c59205071e06e420a4ba58d2e41da3cdc8471146204c0b8889d0d811aee28e86bb0f352dde0ee81e5100122d61ba83790c1e22d25b6c5150a12144c287837506f2183c30888291f8220725abc27505792ca613380e8956703a43548c24947f0dd41bc860f0c222e92515c68f0d1a23da46fc4db09b2237a4b8c2ff0351227606180c11139207e1bb8379103d0b061818275058121de1ba837910ee3f04460480586ea0de440248bd86ea0de40a58149085522e634b837506f2188c60988b58c2210aa42cc37506f2213c7e0885891630dd41bc860f0c222dda457c5a5233922b61ba8379235e49c4453c8df1f8221f23dcc33b0f712296951884684e7173413948a3868a0d2c2db885a9143088411e489f8b36167444ec8c501aa216a444c5212021221e061880c90cb13444234863899a212a428c8e304ce203a41ec59d119106460f0817103211efe31486930c991e56133923c8ebf073c345470b8b6e215a139c103062609cc38590388acf0eec91c4195854246ea072c19503be0392048c091075a11e4010801b010513e615782ad1d0104e613180e8814f2acc515409181221e541b980a71e86349c3a587450e02401409c83771e920dcc7a185150a1218243228fa90b2e3d4209cc02700363d4c8ee813f1cb5029e0488795014e13e41578295055a04e46938745200a159c15682af0a2a009c284801b028218247404567804e006c1bb864502823a04739865d1f5239fa27cc515004e142400d88650282181c32743df8d22402a09cc37300363c1c7dd8e68814f02443ca8515004e142400d80a709a22194304813f0c9d029e15782ad0a2a009c284801b09a2182409f8e8081231e540488e8d0ace3ad41ba8ec706ee3b3c1b98ebf004e006c3af8dff011e0f7c20180a7027238b21efc6c70d9a3f5c3a5838109f2023c1ef475f812208d4746456786e63afc01c82351bfd02461bb8ecf0f2a145401380910e1a40e418882871d2e0c4c75a409186ee3b3c2b3809106ea3b1c3af83df87be102476b47958f2a) (ReplayFast.packedGroup 6 0x1ec43088a3f086a10cc846880501d2099c4288fc111010cce19984c906660b9c0c7837306ea0de433885ed11de133447a86911eb21024466880914da205c21f88f88d2317b4237844d062a239a338c5150a1218041b983791ee60ccc1bb83751ebe193c226818f099a16fe2df8a6d0cc916fe0c785bf0ccb233443b88c502e620922dfc37506ee0de44048bfd101e16fc470464f86ea0ddc1bc88c3099a20245368bfd11d220442dfc43f25f50cce28a85090c02063c013837300360de41998f730bda213409d88310246399a199c5150a121804012837306ea0ddc1bc83331ebe16fc26987731116224c324c80914da1896403843f112916fe1b985150a121804199837706ea3d7c012818f004e006c26084e90c4a1134422813b0b7e207a312c3730a2a009c28485130a1e006c421813b105216fe0918e6a89d30dd41bb837908ee2ff443b88cd107e4a0c412433385ce14542848601004a063c013801b06ea0ddc1bc85ed08de22643b988ef089a239c5fe88cd02761d8a173c5150a121804012818f004e0dcc00d837706f20b9c7b18f670bda11bc44c8e630ee623bc22688e702760c561ba83791f82221426688f510620d740f488bd05da4282173c2e709920b9c26685150a1218041bb831505ce0de47c6846d1cea06941ba8f7d1a2a3e3c1b984050af6000c0c7837506ee0de424e8fc117fa0ccc34685bf147e23a427488c48b7f063c34685bf103a21f40f490dd215613b22dfc18f0d1a000c012861102e6209440f84e9881a42b486e41738c2205ca199c8f51062221434b81e925250c56173818f06ea0de42f686f1099a23d4418849d1f820d744428b8b0f410b9e013801b06ee0de4173846b08e204ec73842e78a2a1424300802700360ddc1bc8f8d08da04ec73a41938d2e13a20a0c37306ee0de47b0846b1f0d04e61bb8f88819318dc83740a986ea0de44478fc110e5009606484cd031e0c543468025108222c405480e9065e206417f81e723464962054c027003604ec1aa85b70042143c10a80251032145428480a90c02210409c818f06e60de418183010cd504e618a818f004a21042f685150a1202a4300802706e6006c1bc8141106a0ccc7a740c9827200940c78315108e210406485b7106603a4131826110924474400417385da499a09cc18f062a1a343158347097e04e425488d310f2135c173858d0b6e03a445f88570b4a1ed43d290a903d21dba09cc4c9012212fc0c783150d1a0d1c1ba83790c4a135c06485b701d204e43068611032612544278173028a2db40f490a90f3a098c3608881018209842df41398272135c2f6868d0c560d1c1b983770f621f94324857b082b02e42024139819216dc1ba837706f204e45fe8415107a214a09cc139019318ac0f780c885cf0cbc1738fea8c4b0c540c785ed097e18ac28a8509015218041a38375147e23a443f84d902e6189486b864f11e229b446286650822102c7c146658d1a18ac1a387b30f621f643f2925924820b7c559464f947e1a3444f87b30fb24964176882c8c4b28fc346862b068e1e4439887e50f6a490444f80e904c623c22c6c0d5101229b442b880d11b213bc2ce9048897f0dd41bc8fc1012312740484315804a02a40c7837506f2237442683151f82239c26688f50fee13244774315815200944268315089f133447a431581522214012884d062a063c45a88dd068e0dd41bb84d70d2e12fc477817306ba1e743c887b121d612bc2cc844f08462332227c44f0ac60d743d087d90ffa0da41b983750b4a166c2d0841110c223e42db82e7117216442f8846b1dde3d7225fc0a9004a1324426435d89da07a4418431586ee0de4312862f23a623ba012c0210a1e16342db82150c9e02a42c685b710c203a40c7802511ea078c34b88dd21521e743d4873d06ba18941bb83790c5e23bc25f81cb037e1e7c373903110e21c441818665062a3fe47d282451199199632780a9031e237401288f502de4204418458d831e02a4327802511ea078c34b90a90f521cf419682fd0e7d0d760f1869709ae22d41a387b10b1a21842db832d06b916362d2859d0197233453688f8804b063c1a380a90c9e23740b781890622009c012837506f2137c338858d0cca1a5434c88f90b6e03a4536886103f6233426080c5030e23bc06588e71f82221441882ed117a07740918ada81970d340108025019605143ca46718c5e1304477458d831e0d1c054864f11ba22d41ba837706f219c446680d514da130443088f917fa237c477859d0b1a239a338c18f0152193c46e88b50d2223e426088ef0ce20974430467189ba05bc1a3837506f2169406286710f6a1cc43f388e71f82221441881dd0fa91a4626e818f068e02a432788dd116a0dd41bc859b0ce21ed43728731098223bc3f388e71f82221441882ed117a43ca327c64f104e193c254818f0d1a18ac0b7834703ba2d3c34888570d3622fc3e38809018220323e3c37506ee0de43ee88d309822ff421188df0b3240da34dc4dd115d1a465a781dd031e03542db88bf12e2137439d81bd04b6221a337c8bf10122032327c335031e062428a850901521804013837300360de42f6813b1e9d02a626380a88b1b1fbc3f344f183ce4af2254c18f06ea0de434840a98996193c054826511d2063c09c8697102229b446184f10f521cf433740a98c9e)) (q (ReplayFast.packedGroup 6 0x404010850f028216dc10a4141820203940c785ed01961454284860106aa49f41868f30820305041ba83791f8204020a0c37506f23f04072818f0bda04e406585150a1218040128377112623843b9922d11d104e609c84e7097d04e60c780cb01ca05040c987a10fb2009409c814d10e504e60c780cb01ca05040c987a10fb204e40a6c61105d6496209cc37906ee1dcc0c780cb0282064c3cf87cf02721a5c1b9887d0c524374326857b029a16dc19d8415106d0536010850f0429050609c818f019603941bc8377004a22643b988ef03261e843ec88b90a2a1424300837505d622147e0922d11cd04e60c7869709ce035426e80e5019600941b9837506ee0de42f685f30be2179c98a8899116a1dcc47781930f421e943c5814107b204e44428349102a239c0a6846b094e3d5c20887b4829b0de41bb802511321dcc07280cb0a2a1424300818f0bd20c54269413986f20ddc44c877311de0da41ba8fc104ea239c2268f7f08fa3c2c1c9814d0ded035609c80e5019614542848601004a063c1b9837706f203547b78f931f2a11b429f81650d1a097c44588c50ee6064c46184d30f3e06943e784050af6437212fc37506ee0de45fe849c82cb0dd41bb8379113223343b98bfd11de113447340d582720394065818f06ea0ddc2f685f10282233447a80d5101229b42118861102e23e42cc8c2f03da1cb4906413981ca063c08084cd09d1040607280cb004a063c013801b06ee0de408085ed1132239c4188773099a23bc09d92eb1099040607280cb0a2a1424300802706e6006c1bc8f6f1f2611b429f84cd02750396012818f06ee0de4254888d11ba1dcc34688d109b218a413380e5117e29b42c688d911a6153c09c40e591ba0de41bb8025111a1dcc46884d90202039409cc8b302ca0b02072c13901960ddc1ba80e507623dea072c1390196063c46e837906ee0094446877311a204043fd85150a1218041b483d905ce17ac2f283b1099a2104199859b0b42169420988d90f560b8c42b825f0e8216dc40683851f5a0cec01980e48667099c1bc8377004a22343b988d10c5213640c7868d09521ed43d887690e6643dc42b85b712e2209a173c37507623e0a09cc0cb031e2374346837906ee0094446877311a218a4080826709b212a428a85090c020dcc1ba813907b23d5c20887b30e421334420816511660e444138f5f06e60de40658f6911ba009444687fb031e17bc2f5931518ee2d1c782413986e60ddc7b0410186ee032c1b982e71ec20b9c065818f11ba0de41bb8025111a1dcc46888d303261e743c890d70c5212ac08084d90d1a12a413387b10b42167c3fd8369027217ac2f287ab0dea1d043be837d071e115a09cc0cb0a2a1424300813885cf234c0c780cb11ba0de41bb8025111a1dcc468819309b21a343ce86290952099c3d885a10b3e1454284860106ea10441738f83031e1fec1b485eb0bca1eac3a0855506f90b9e1b983751ead0b8e2f585e52105099e1a2834b0e15032e012818f06ee0de400180cb0952223446e87730d1a2344314826711a60b9c45f82e309a50b9e06a858d0696215a171c37706e610d4219880d12f62362160c4cd1081099e06588dd00060dd41bb84cd108205944598267117e29b458988d9087a2032133c00302ca22cc1bc8377004a22343b988d10c52063c34684a9085e10c446c880d04be215c1a585a50f621ccc69a8b2882cb0de41bb8025111a1dcc46881710c52063c34684a906e60dd44138b4f03ba059445f826710ae16dc19d82ff22520b8a133c34b115d05960ee8b4f06ea0ddc06a842510ae02ec1a587c6819714542848601031e0b9c199816506ba099c236842b0982102c20484e905821a5434680ca858300940c7837506ee0b04461881f16262ddc18088ac8583009c00d813b0a2a14243008025031e144c287837506ee1134473888f1182210c4148b1325024a0c5bb80e910f648cc160833d10cd102e236802700360dd4205442b8666099c236835d02ca0b9c28a85090c020094013801b06ea0ddc1bc84d30ee6224c324888b0812102e09d8e6e84cf0d740b282e70a2a1424300802506ea0ddc1bc8f850812099c26987731126222c5368b130c49099e0c7826706660dd41ae85150a1218041bc8f8505ce10240b284e906f2009c00d813b1cfa00f40c7868d06ea3e141d784091a6200941b98377098210ac314840b095e1e443f290dd0af640ac20287411fae464411a8ef488572114091881e88171a34001837506ee05c4314883f103222c44218423228a16643c6426786ea0d7428a85090c020de47c282e708120594012818f06ee2264426877311de05c4133435d82ca063c2f6884d06f20ddc01288990ee623bc0b8833308e211ac013801b04ce04ec3cd4267909a000c1ba837709d2233447380d516261094430881701760d2c0ef8831117a1e3a0b2c333031e133413385ed08d611c447a8831116a0dd41bc81e9117a13b43d086e10f16059423e82ed0855099e26682e70a2a1424300818f06ea0ddc1bc82671f2e3e14204849d08ee2ff433242678992133419982e70a2a1424300818f08da099c327844d0b7d099e266837306ea0ddc2048d031cde0694202857b04ce23a4219859111d5099e2058003094e113413388b511ea1a5c824835c84cf000c1ba83790d1a43743f587e50f4a) (ReplayFast.packedGroup 6 0x188c712402584ea00922b6d0670ada1012031c06300be076a2efc4331215045608a85df239519be019866e8d370c6c0ed468b853e1ae209fc023027d19e604c81da8cd307cc84a466585664c12032c1db02ea1382000c00100c9195600090f08c97000432544178002105a2b4c0010ad1193e00089ec8bb3000432a45d7800219a2015c0010055167e000911e8afb0004651450f8002175a280c001261d138e0008f9e89c300047ef44df80021762234c0010f091106000850e80af000402b42578002095a1fdc00120a50416000810487bf000434541db8002076a1eec68d247d063e0f0832d031d071e17e8b70826301042be4053a09e1802006c50d21d10006006800123e625945ff400d801a0fdc1eb84e107f600f45d68745200a147c23480531a82301c02ac5bd201d014e2808c59001a0fdc90183fb007a2eb43a290050a3e416426f80530aa234e48078ca880a700341fb84e107f600f45d687430d6a147c62f84e3038e155c2cf85bd0b961992006c69b0cf22fdc27083fb007a2eb43a1876d0e8e1f143a08fd70e9a147c62f84e3038e31642348501081232841cc864f0016003402a8053204217ec1ee81310aa20f7c220469b991619e628083fb038e457a271c6c907f5138682c8d2089bf0fec235851f0cf21d2c3a386dd0f8a0fec238803d038e137c2708fe519663b0a1fdc3fb07fa1a6c1fd83ff07e2138c64c46c397ba10bc5d3469b87f648245ff4691a14a00dc8b9467184ca24c2271c1c71a72344462684d51a410c1607086c28473092411e41d985fa28a20eac5c91981073e286860682cb168c0b241c788d2071c6508cdd055a08e465f8c7502120a2c000916918a5071e0e78239195e071c16681cf18fe0acc62d8239195e04240e3828b050a0c142868259041d073e15784df09c6127464c41c78ce207640ea81c7039e4164663423985161a4414b8295047200043d78c3a8d23416466d467188d20a2c3728671021221bc34d82a9042e30ca338c6710d2232fa372c6e519420aac62a46e5854e0aa463a469b99420a9463f4691855231e2338c293051e32821bfc2f505de2702098c03d026240d41bf466f81c206da327c5c90b96193c64a466589c6138465e91eb1a5d193e8fd8c788c9b291c9568a2c829b47944c6832f131d0096181814d25120b7433980248c97010487845bfa3ce0a220aac5bf02aa123a324c9b117f63efc80946318d8e45b2032c06519c118960c2864124c1188e75c829f1d2117e606980288463163411891c7095117ce05a80ab095517c62e991df209d17ae0b890af032e06a22f4d1b3084e4c722f3c43f03da425a2dfc48d16de185c14245b784ba465a2d0c7530731167e2948c2b0bf1105e29d84168037006c582458d80364b222a7c01b16e5025600d80948a33006c28c417f803605fa20ec01b083905d600d81748a7f006c95f40cd8036033228bc01b0dd1145600d8c48818f006c063451380362ee2287c01b2265142600d907a89d3006c31844bf80363ec2255c01b1f6500a600d80288953006c28b44a787762a6223cc5250d850d6e1ad8404889f07343af442b893a0f4a20ac33b0f7d029e1aa80a6876f030c85941ef83de0eda001c00318cd104e0018ce68823000c610440b800633121ecc003191d0e4e0018c448723000c691438f800634221bec0031a350de60018d2486ef000c67c43758006347a1b9c1dd24ad0da60ee894086bb0cac51c435b89920fba199c06f01c50c56131830c85f3000c65242e7800632d2171c73906bd0b260018cd4858315ec60142678aa212c212fc6a115c908560789163080907de0f592bc837f13041f7419380de059a0c7c35b0e761bac843416583c625020a6c67d0cea2e7419341418902436a096c03d01fe04b41c14081808a020209cc69323ee0d62080c335158103960728339066e295a072cadd0676285a06ac3b1077236c2065d0d9034d02a6294838281230ee478c40278762368a012c1c11ff100861a28171236d006e0728379004a024406a81e9031e1a5c065802706e6006c1ba80210276210445884ed0f421c843ec86231cf612747e0913f106d00862688020804b063c06a8697012200840128101111a41dc26387a111221e2c09c924505da192c0544139812200940a4814b01510406080818f01220bfc5b880d482030de41bb8773031e035434b80910b6e0394080826711a22d3c42b900b018203143374101831e035434b809101960dcc1ba912500d211e4074c3cf094503960488301031d035604880cb004200940c788d31126228c5d784c711d2035440981e5113a039407486a5020201fc16f82ed05f23fe443f8869037e484a080c0cb10ca0082072c0cb01aa204c44e809103ca008426388e9004a224c31b8baf031e28fc45188d30d320bfc929886900fe211c931887f059243ba03fc4d900fd03560658021098e23a426c8091175e228c469818f10121344462884703ba048c0b880d505fe2b6c062825b10b503560658021098e23a4268884702e20244469812303ba202446284d9175e228c2db80e910b61a940fb80c51ff20b7c56d40918a2a1424289850f06ea0de404888291f82418a048c4770196024203fc12300fd032e26580218042040442680d501ca032c28a85090c02009c1b9801b106204ec091853f0f35040609c844f0043))))) (q (q (q (ReplayFast.packedGroup 6 0x66c32a4181830200a2237cedd1c5a11bc772465b8cb60c3a47cc2491ca243a232dc8f900f601e407a80ef0cb600a404c883503b5209e4138e9291f71a6431e48f981e208f411b807b00f203d407780f111f21074082802902ea0fdc04f48f980f603bc07a830f0cb60c3409d901c91ef28442e2465b820a043416146238cb6188a47acf071ee23d941398ef291e7110c47988f100ba01f4020823d049209a2138cefd04e23d02479c443078e0174839830f061a150c80e801b0ba60fdc2454657945228da328c6570ca218ea3e3c58d0d5a1f1c00d458da5a216322b7c5910ade1012478c25d2365227e0e4889e9103177c21f8a208917122c8d948738cc21272086c10d11011a267f083c71f8112f625e887285073eac2ea811182220434344828291df12c42aa8551159504864e98ac5024228f2476d2750a0123ae97b89d113c610b44fd48e98a2a1392473c4b308c5239626588b321d101fe0a5807e91c724049908933086624da470c1f12129237e14c82af1d2523760b381e9213d223e1bf888f1569095e1569100805700ac8a5825691b70bfc93748d9a20e2de22efc90d0bbe241a469c425084644d40e181d1256923462aa855316c518ee1a8863a919f05ac2ec48cda3660f2a12ac7e704aa0f7a2b6c50b0a0a14442b648cb893a23267fb89f71f81152e2d7854a90ef05e443b48c39186465a462c611029245da2f0c6830cfe178428a48c38e9e4802385d14114821c2c53048c186762c3245fcf4322023ad245ec5530aaa299245dca4d124210d453048b99ed6440476b48b78a2a10a2340c0390d0122d613a881e9167130427988b1a0660fea457d1011c5522b62a88975086e2e82453c01920b522963db8fc32301228e1579100913f07040d3466f877a19ba02ac51b00a90c161de8304825b11b4096402183c2008244ec1e7261916fe2ea85be83c7078c7f146d98baa1b62144c5dd0511226e0f2895a80ff077403f489983ba49920dbc033036d008626c8020912f0cf444d48958ac2197a076c17901d91c3e1b7870e9127109c8d948918602254a443cff704124932383c2ad055e39520dfc1bf08090b8e38382e287df0fbc2024885910a221c19c833b1431223e17d89a6911b12fc16e488b85fa0bec4f246878d0e0bec1808b5e910f2aec19e8a32910b298c5b0833715d5220e5a6833d146114c63468530910304440ed487fa3ae4484809487d9726275c5bd8b3324e6290243dccb91cb63ad414d8f0082030404555435d86ba2b5a43cc32d163521de04c823290eb285455a833b159d21ce234864e8c37186c1ef487183ce060e19c818290d316b47ed486780c60842432c6471bb503de0bd80f68ad346cc1e741cd801a119a07bc1cd089e05e42b440b183e202c407b48639b760f047a548619ae244046d848499092217e10c821d1ae10d6634c835890bb37141388d9090b7086c6d54859808630c242bd0fb1fe9214e10783fb838a0fea428d1b31f8115be2e290090add20a641489c105fa276a427c3b91af121360fc80f69097072404f84be85130c7c08882889093367c10d8e9c8fb71f6c24e48478a3e46a42ab4845820a04ea421c5010c01159e91c8567076a3d6a420c66310820bbc17b89cc908312c418082fd13491a261a781da8cf719ec34485c4907f489441bc3c1106d20f633a91e0906f0eec6d0483585a60c32419c10524a120c61458604905f140c286860087df12ec1f7482d878235d2415c30105f628da414c30105f62cda413c5cb1db51026204844597f632ec22246878d0e2722412cac920d22ad234dc3510d35208e10e8d7c8d37056c34d8ff6904305344cc47c78a02137c161476f8f8e1dbc1548e78903f200416e481d8982480240dd235131204a44cd43b39e4236b41d98f288c873c6c3108f6e8ad315a432148198a1e41321f4c3e91fb1205e9108b0313d52056031820c89c70fec271463b90020f7a0aacf3302a9186e31d861b0951204e4d482ed154d20460f48902901f386470a83b31aa9203628c9278901711b42388e1e901311a482648079bda37c42358dee900b289c2024417882e0e9a401cda707723c92400c61d0c3212a23ffc6950d2e2e3a3fed22116061dc23cfc79f1c151fee04b80d68fef3c543108f528f5f1fdc3d78db68fef1fdc3d7c3b5078236ca06ac0d50f5e3cf23fbc3b91e8d1fbe9438e128d730f3c24483d4815337ac7058e0d1c061ae423889b701511f9e2a0882a8fbb071426f82db0ad212a23eaccd7085a251a0d1d1f107760f046b9419d834606740ed47c78ede38a23dacf35061d1ebe1df8db28f573c5c1598e468f3f0efc6a547638ec63d323cdc2ab1d711e5608480288f1f1e3c3ca88ff025223f23cac123024e24423c7c909126a048448d478d8a42146c70047859bf63a2401a919e8efb026c0ed476988721da23b7c2a705563b6a3b4c42d15fd1d9e96c89368ec70acc72c475f85663d4a3a9c4df05091d0e217842d17e51c2e2178a4a8ad71c2c3a1842f0ad51d0e3858ad308722b422b9c57307dd12f625e844e8e7f4b5c4a2472d8e5a2edc21889828e5b10ec4b74321864208ca31ac635030d1a46047869082ff05fc1f5809e8e172b2c561843315911bde0be80288deb1d9c69546f182a6045a374c43b0fe51b9e06380f68dcb479c96346c99b7e03847a64623916e) (q (ReplayFast.packedGroup 6 0x7342bd880d0b2e0fdc16f85f7099a22bc2c745f785be17dc457c5e9195917de51e8b2f0b1e2e042c681e10982236229fcd7701c237e2255c94912ee0cec48d40b18a7e02c204fc09f095514ae29585f71fe9212e4e68a050676265a2e1c879038a212c14581cd046e0b7c186901d059a0b5416988b90b860fdc26085e916de32b48f688bf04e2440443ec21b1b8d170e43e828b126628c42e188be90fb068445745c389a621f48f38b710b8617b459c48b9838a233c2ec88b184a209a2457c19b019a076a425c59710f2073411b88af10963cd2457c8af058640743728d5f0436241a457c30d0946127c47c84f3115e3f041fb85e8915f07142ed810b0982193c128886c90f320340e683d48c773ebc80f863a901b203442582c3039a21e2425c237047606840cd8137061a0d4406681db07ee212a066c53f019a09a243cd01b079d20362cb830d203a0c340e682b511f221e413483cf101a125c1fb842704120eaa406c49d101a134a43cc1cd04b615a22eec5dd226d0c7e0ed831f100920362ca84870742203400d47cd886e1f32436c8b1042121ae6fb80e11d65201e43c8b388e5f274c03789588c373e8c45c44638cea118a2edd1e7258e0c9419185db23bd09ce8d08272897b23e410640f7841e20541068fdb0a8209cc28680f7002a007c97444638cfa1a0c30d4341a366083c40a8fdb0a8207240e584bd09290a2614492c682cb2b9c50d886d15de2abc4358164867f0b345154289a3ce3f12139c20f102a0a241fd41cd839a08b412c800d235509c676e8e8d1d9e09cc74b41cd845a073427b81cd045a288424b8261142e1bb466582c7114e0eb412c83550476130423188e5059a0c4431184b1146622bc480880719a61be437e87150e5e09c419f8341031a17b47354a338aa22b62518cee522023dda46fc8df1e1928ae5158a3105322cf2518cf0f052a3b92515cf531e020a7475a491f9176247c21b8a4a945319f434186850c3504460888284896b3ebc89a41cd839a288222dc303045907361168261142e229c12c8363119a162c2ca849d039a1a2422d84b5003614f431d4a21a16a08b2372c6e522f1285e490822c94272a442a88a8e942314bc2cb917a93fb15444fe492184b245623b1c76312423b6c1588e2893db0bf44cb498d90e63fda445c88b16860c044c649c39386160231ac20f07f618dc0e2820f041a20541fd801d003e18d2405c55f0e11201e403880b1c223852497ca41086a28ea37acabb1582284c55b86f514d50a4e49782ab052638ea497ce5f05223c0a33cc885087624ba04bc1d9136d024604b8678804f02441df802693c7413433546bb8b921aea4e8cb7512c610d45c949cf83da3f8a49ec5610e1124be49e892f122921d62e08874812302446d049c58ac2306239fc73f1665270e80383808a2f1a8428b49bf83a2212a4dbc435145d26a614c82b11c7126966d0821b1d3d266e833823c8e13149c3848ff493334c0c4e28301169522464cc82fb1121266648182fd121d263644589c2851f0a3c15482931ad90a3e6ce828f1b01260e15f91b105890e0e2928c3707052086293900e829b053441089cf065a26fa2e1ca290b85061e00f818692f70fec43349758d4e439a41ac8351c1125c6354900892df14cc8bd45a3843637d20f1c5a303c5256e75391011e3d24d607e826c92674a741e083bb1b8d1ac635888238432208a3eec2090fb9061e00e818700c523e600a8c9a91e727642a889da8917122c1e9489391260342476cda704363a8a441c2af1e25106620c80c3216d123e7f08faf091a123c2a091bc906b2c1c75a82a51dc91eae3d58e9c900b043414346a38a2a108a32dc61511f215442e14657a57a0d7c9538bf08b87195c58a833516cd07360e6868881cb03944418ab88b83170459c833d1459163e2c78b7a845b08b41a8830c8ae70a6c77e44b982b63f040ed84b708cd107e20284b90ae5095659b8551166908b62e1822d22ca0c3c2e1830d045a021412d80f1231e107c32d823d21d2142c417823300b61a8c31b82548cb7021412d852f0cb614bc0068600883f0c3c2e182b714ce0c34116808504b603c420f823d100a17fc0b590450cb2194c2bb863a900b41148cb88c307ca2384269441f8b860c3c186822d010a14bc20f865b82d624d220fc5c30a5e08b40428265061a128c12d841f0c021ab428688ed23060fdc58945c3845a485c3da45c186720cdc523458f96e22cba2c6cb2f17020cec51e43e386b62012116c22d04ca196c479858f0b1a08dc186825d1622016c1f1849d0d4e09521f1c6890ba643a41fd850307c5163e32d822d04ca163c11e804115e5163e297858f0b82170c421481d903a1012116c22d12b601e403d883491f324cc30a483581ea03bc41a88f903b5256e11680f112b608f23e3c7c71ea1256e32d830d045a096c29780791bc243a4285850d0ca218024a0ceff053639623e3c5bd1e9508b64798965045a163648583ca845b0f2432d88f304d20c3c15b8a67061a44d40e987c70b1a08dc11681be926b1624328458d847a14bc13482510412163427988429267154451447c784920c3c15b8a67061a08f412882090f8d196e32d830e92430abc96747638ec63aca483ce2b1d79196e32d89070619242e0228af2920f41d480e45178b1e145c2e24901915e3af247fc0430342) (ReplayFast.packedGroup 6 0x12162428808889f480419140c7818e17da190c5bd1dc5045e43a904f0f2e22c419b8116813302642278575064122f645e8a450aa2290a476d2f5260119863308ff691c3019c01448dd8b7a2af2468cdd904363b62467c53308c1073e28181ce917714cc4b548b1a57628b244ec523183d15ce2b98eac885f2c242178afc84ab234412a4101915a3a4c0808eb28ea7471405341ef83de1d4a408c1ef102207944a745318cce14c2408c1ef0ea627220aacb6f02a9167e1ce86a289e7167c8cd843f09e51d4e0f688108bf317e43a948839922263a43cc3c30849210e346813c8ff707ac8a680e28def0c8c8e286f684a7094c3fd405980b220362c888b08fbb35743dbc21b1c49173e0a6806f11bd0ca61948a98813f297c162405987fa16442cb809f0a5e1edc11b860122f630a42e7903b057a1f7412c902f110612742b4804300b201f23eec52f18520af43ee84cd20ba196c42447dd84d20d4c29786ad04a2210a3edc8ed043a08646bc409f8b22027a3dbc5910b2e181404f479b80964b8a083c107187d168617f889c81a7034c89744b580be233a057c0af11c10fa61b685a0813f027c1fe804d07d20eb441a84b112b6198c48843e991060b12072c39f07d1027e072809f11620b1415f84b520ba0f3c2a1879b1f5d027e266809e873f0e7c45f479b84f2006a339c69711b9064e1808192896b0e24971409f896a09648d9809e896b165c35688b10b2a027c07282bf04d21f747d7409f813e039445882c5057e042409d905d07120f3a1a6c8bb123e10fc45d87b7123d059610d8d4e813f22c404f40cd869a0d8c12c8340813f039404f82c504b20d341fe88ff0ad1027e072849d07ee22c405c82c5034208dc13480cd06a6027a072c3fd01ca03dc072804d075a12d412c816509622444331879b11c6021c0268c250cee15a44538cf5008622fa0b2c0e5010e01347d084b504b208dc0728c2502ca19cc89b91b30fb512d611b80e5009a16542cb826910f2021c356826910820eb440686650f3612d447148798b2e1ab411b804d0b2a3e84043880d82ca1f7612887dc82cb04240b2479b9d46440478d46659fee12720b2d0e30bba0a02072c04d0b2e0eb411b870702ca40bc42084cd01ca3a748808f1082cb013438384b1046e0eb43cd82591222198c332804d0962244433185690aa2456449c81e50b2e2bbc57383c700d2238c2588879101a05941b491e70f42263437090e515bd21e68208878922315444d5479b809a0eb442082690cca1e6c471490186723c5a47ac9bf05b91eae7d783ce82af143430c81568f374c2424e47078e0e176c3d5879b1c491eae15282a31c611c1e3d587071d560ac471148e58cea28a2194c03906511fde3fb8b23054a0aa4759488387960f5402e90728fef2c8c4418ea28cd73a748958f108bb70a9c15082a91cbd039605380e50bb619aa149c293252d1d7e7d091c5014e1fdc258407f8696030403f46659c9a3cc475186651e3513e63af84f9248e38b246fd2db1226250c196892491630ff4026475f9cb61d7c75a433f91620cfc565408180b6020233cc67910e9193621391b30c99236648b8a43086e28ea467c253041923068e5850d239d22fe06784289173395c1598f44916322c449c843b15cd22c621e8439126d17e61a7828087d300a406783e88b3f17e44a845878b3e069a04ac0cf012a10921aec1c30b0d02a605483bb06b922be8cb88d28bf317e44a7406180c2035a456c941055a0a5472048799fd22c8235fc06f0d7d203650c8911087e286a403c4cd10e91fbe4d68d1c8faf00cc01e8d568f9b44046fb40b58bee23e2055c0ab016a00a23cbcaad156a0cb450a46ff859a188a326c4250846034c78e431f859e0b4418f844f03b518ee326880711820c4419a864c86bb0f046e44101852e38a2053c1010fae029c1ae45f9886610fc4a345df972e2e4c2198b748a0336dc10d8eb28203029c08087d687a30f4410644f3886e2cfa138c5df13c210dc4fd40cf819e17e20e6c05f0851045e1958a2281533dbc1df8dda809b02a40e68237009a165c2978605051645ec4b5893307ee22fc138910111e9013605486ff0c0a20bc02682590606083a026c63b01521bfc0e6823b0a5e25ac302917b0576180427991b50a02128c02684f511624b7486c81170dcd18ee0e680a90dfe0f3c29786010ba2162c3cb863a8f6f10cc48c479786c613ce27986ac8dff1974054445184c20c3a19fc931087e2b22058c8df256102a605480b1061502a622880b101520cfc47740a9816202a4364c259061d17de0d0819b03b502a6228849f08a20b1c05881cd046e08ec0ad861f0d9217dc1308597099a021c0548289a36632b2054d23b015246cc24a40a99f36176c14486231262454405446c98946114622882590bef02c418745d9855a0abc73540a98d9202a209fc017027d170e51984b081ef133404340b181620d341b0836304b20c0c1078fdb01ee15042ec458f86c60d841a68341093d11460e68568844722b43cb409f833604dc04f81da8163073411b823b0af6170c2c783f710f202c414582df04d208fc2138223165e2df45b4895903d6166c3e64223a5421fbc0d18d871a9a14848af8ff5011a1be437f86fd1fa61b2c3e287b7044e088c8b68f6709fa1142058c1cd016221e41fb85970b8615ec2fb458f8b86))) (q (q (ReplayFast.packedGroup 6 0x6b20f7c81109ce07ba129c05f04a50f8e0df83e28ad7429c32b409580820252289c52513850e7e00a839e89e3132c45944bf95922b0c2b584350ce112e63c98780895b012c7dc442f8d2a1a3c5cc442d83ba077c0f08902876b10b41da882c885b213c7624351876a0f046d142e9895a177a07ac065085a03d4077825b25fe0ba41a8931d001a12e2174c06504ca09845a088eb05f6079c03484bf05d210bc0a490f904ca195a174c2fb214e1da439b86e105d112fe032826504c22d0447582fb03ce01a425f87370dc222c40b444df85161de2216c42d00ca098413288eb16820bfc595442d80ca099421688eb00d209845a081e721ca1b8439b90a700d2099403288eb085a09845a081e721ca1b8439b84f100d2099403288eb085a09845a084df03ce439437087370dbe1e1c0a58bb32616444a26fc06504ca09845a0806911d6079c21690e50dc21cdc25fc4f1214e2e3a216c8090d8610e421644ad8e862eec21c8bb6884300c401d8d6287e70fcc34b869916650fce5c8869f166d0ee6599843f16690d4e290851f1d7508be35388f6809b39e4718804d043635aa026c04d1d060ee473583bb0a4a38c401f8371220208642b08e551c6e016c12486ff041901360268153045d01367188d6b009a085c72a404d87720d4c02643b9a3aa35ac6348e8086a70d4c8ea8d6a86a738c410c8e55069f098c11642dd85160c3a117ce310432288472a42158772353a0cfc767086210ec56841998576128c04384cf0c0906067f7883882ff16c4319417d82fa03c40bf417d8302021402c823d033e06640be864a830308d40bfc19b034205fc2ec806525fe463c0e2844082ff099404281d311fe0d4c1a7805909a208f463d823282fb19ec604415380ca0162088c42107950436809808f22dd031e6d7829d1b1901964888064818b137c088409b852a440203dc5612002403a03cc56106e101960be80f100f203d46f080ef04b643a42a0850d0a16140c8ac826122b6026c03d83ad018e08f406286f71fee207c4468153021a019448c8181042a278c0bf42158a16140c328877883033bdc49b86510ea505fe3358597014d043603d807901de03d4078915b04b64564874850d018e03140be854102fd031608680c5030220120bfc23d07e623d2063c17d01e208f403d825b21d2150403c91590a26008c8ad8597018d05f607a825b21d245648ad80ef00f201ec72881db05b205f415e84ad108905f607a80f104b6456403d80ef22b601e48748e5103b612fc04e8237080a03d412d915900f603bc8ad807921d239440ed84bf05b209841e4817f09a205f20bfc779113e1d7a0bec0f504b6456403d80ef22b601e48748e5103b612fc04e822f046e140c130809b04ca085478a8f2d11ba3cda062c10d05b21df4014409b84c20b7c07a80ef00f201ec8c982e5108205f404d817f06020314445825b14ee43a48d98cc90a821c4c28980230de22d540a582dd146e1344063c82f018d0b760ee926c82ff09942a5809b02eb15444e6409b80f601e407780f501e22104172919305be0bf417d809b132e05d40ed84bf05b212b416e817f13f112b612484d121d220bc15f42dd894a01ec07a80ef00f20bf417d809b132e09940be831104b6134443684cd0d59031607780791bc2110c214409b85fa0bec03d807901de03d416f919305ca09942a5884102fa1ca44f984db0d3a0d1c3ef873b0e661cc404d8029097e144c576860d0c3a27e4874862f0f62166c4f2842707ae1e9a04dc2650a9601ec03c80ef01ea03c40be87df0e761cc4399832d03c205bc17e82fb05be464c17288410e5227cc26d869d06220d1c04d89f90fd205140de817f0492111c04e88d313460314445409b8e4e136c1a382e50c5e3f34876826b0442026c4df83d7095a266204dc2e523260b7c0ed82dd0136183432687b10b36222a394c61f1fee056c289826b03b61fa40b6817513f2265c317832d0fbe1ca418b46f1a45e19820bec84105ca464c4008275131a00a4082846902fa1bc24c6c84125720b92400c80105f60c0458a4801937a0bf44dc467da38e200233ac27902ad031e15f82c525c60b6406342d58cfa19d41fd82d48bf319d416885f8929f1724638448d887612324a1c25b00b1246e0a581dd1236048c866448d8d2e01cc849914688c7118c246494180b6302a2c3c0590109138674d84e104323bea270ce9b0436367402d8a21075a08b474d826120e601f4311804522023c22032c06509c207242c3493f8a4a0ef44e147ed9442244402c41f78fda07da49bc293124b26a494d8e54913f04fc83846338c6643f22f9c4910be6227a48fc0cf21a524660f8807b00f21072049c30f01251b6e6b18d4f1bb61b6c6ec45d9981223fa1d5c5d90755121635085c48127210424e8092863f12140ed4111863e04421b8c5bd0776270a0eac37103a90d7648c835c923705c485d47b384ca02123c9c7a30372430a3c4c2fb06bd0d7624b839d18860d7421441b58c1e18a422691450f121e2c3c987b3036a42ba48cc39d0cee1a0c24b893e92272e3c5b88b349223098411642d585aa083a3f3c0630fcd22e62a98bf49163052457a480997062daa09ac135026e031a3cbc991067627021d5c8b91d59032e0f880ca874f0e9c24b83aa885b10b45d4453b8a763fea1dcc3b91c2d15d624e92ab0945) (ReplayFast.packedGroup 6 0xc01a81a709ba0fc41fe838f07220dbc0478c9f0ec21b34380837922ca0f6420881ff214a45f40a1811d00d6004a1bcc00309ba135c1bc838514960634164438587e2069c2998385073a108c5fe85d30a290e1600184db09ae1d645e0437989b2136c260837906ba2efc52c812313dd0de626e84d914922e6c09189de821f069c29984dd09b2136c26b904b07e21324266838917562f54087891f08be167a14fc393034e0a7c2098cfb0b850a7e1bb8413072a1d443ad8c9f0d1106be3ad8396834f06bc1bc8393034e0a7c1be8385082611c49768002870b06bc1ff8392853f11ac14f41a7835e0e4c0d3829f87fe104a0d3c379034e0e4429181af07260f6401f83850e823f5c1cb83f9071d06ee3a391bf07b106be1bc81a7072206ec1be837507b20a7c20981af0006042c1f6838f13ee239c1738481053a0ddc1d8910087db148c26e84b707d90a7e1f88453071d06be0dd837d06ea148c05084d909b60dec7f384710a521d043a384b313ee1d3438a87c5177e0b9c240829f0d1645841bb81af13cd114e26e8bfb0ec21c0436681bb06fa00dc8ee90a522fa12b400141bb8376104c229868987e20e3a229c4dd17f61d743bd8453096e0f622e1c41107b7086c1ec41bb80720f6a0d7c2ed035e06ec26d913f22ce1b8a256c28b031212b225bcbfb0ec21c042918d3285af0b5c815431f896e0c7a294c393071e104c294847107db327c7f78fac85af1d5c1ca41a786f208ec1c983d90592161437c8fd7193e0fdc1c7410787620e52053c983014d038e81782688043284c39481a7142616ec0838a9101a6249c0f5869905ae2a34353899f06be01bc39b873b0dc21b548728a8906ba125c54190850186282c07184cb09822a4c545833b00410b5e5b881a794261ca417e8a90820f29ec2aa8a9081a7096c1328a12812b27a41f68a5080ff2b646308bce801b08b40068303124100361168261045a0d8404283c705ae02541e4805906c6402489a88a7020e1abc0d380570616034c006849d00fe132c30285511182188c258407f893a44d416f87fd0982132c302804d00fe453c501400d914e003404240d3845a0d841b18085078e0f2402c82d7012a1abc08381a70616402489a88a701a60036344800d13661012069c771093a132c2e186050d3a154406946af85ae02141e381cb25fa10a203fc6af0962320c02685f517c629a44c38aa500fe2fba357c5512442034c983804c8d3b2f4c52a8c83067a0202069d22118c2013204ac8a7010a02541fc80d285af259416b42d3899618120e2c1c505a519560e2884488c707142314135838a04d2062c1c50189193e0e288328c63071443340b5838a02d21a0c1c5068117de0e285f6833b07140ce4603838a25ea2ebc1c51031061e0e28186882f071420b44e3838a138a2e4c1c51029018e0e280628003071400045a5838a193a2bec1c50bad11a60e2857c87df07142344057838a015a082c1c502090f7e0e283de83b707140ed42d7845a09640e282d70cfe08b41b083ef00ae074c042805901ae076c18582cf064e4a7a16bc08500b208f40e2822d06c20fbc32a81d3010a0f242d281db038a01641b1830b05ae107c1ef45a584964a3a220c05904790fbe04283c900b2074c1f784050aee08f2083c1c5008608b41b085a525fe463c08384408b4b07140218065020e1a721a8c35110050c7e0e2831e8b0f161c3ea873e8b0f1cfc21d8cd68a1f2f1c5e88b490f72294a23dc2b91f75115e0e292750a1d02460e28091046510567cc8f1c86d746cc78e84e4868707148d280d70bad0ac60ee91f484fb0d841874247848e18c200cc01904fa2232146c2b10c8e0daa0f0c2ad00760d0a0c8c295203102063ee80811cae01140c88af28103020472e8e5903c237ac2538745200a015471a874b0e0216f43db8d5d00b63894852858304320a2c12486451c8e08448ac85030a1a0b34301862283c3020472e8e590b7a0eec2928e251a4e1d14802900f046a38d20c8ce250322086c6ae41919c4a244410c8e4681031f740c88e571c4a0864723891100b202020c8ce591c4a148411d8deb046e38d404683bb157e03642c3414f85420a341518e208177053c17d819106aa02cc0f080bb109a2dc444241e1829e079c13290c5257a096c50387330e2237020c8c35504ca4314032855310e9053e4d7833b1315008669a87350f9e1cec39886eb0e661a4c0f0834509b2441c31481911fe62b3420a89b1006a0dbc04790130b9203fc43f87bb1fae1ddc5fd84570186008423d814f0f621abc2d288548e872cbc2188b3a8e53098c53a471395c23a9a37fc235016e1bda378d123079d18e631c8c9c885b10b49668882894f147c25340fd81fa04aa361c5610a2516b6329865907f5055e28485ad02ae21a2356c4810ea905f60be8858884b016c90b806520e5033e06784248d3b08b41b0865482bf1d04815415d82be057481b4685a5861212201c55f011e40a489084028cf701bc4eb46719eea191c7bb465783e6069a1b5c36b09fa2272328c3ad144101f6032807c8bf74c5c48b436b8a4617ec848836a8843191c2918561231a1eec114cfd30e2a172c11442279f7a089a169c2d3102900be2108e29005e35e2325c7c50fe918ce16686d88c5f149c7fa45f98a4a404a2efc6850fcd176630c92c08b631a0c2fc41ad80be)) (q (ReplayFast.packedGroup 6 0x2ba400786cd098e0b341f088490baa2ba467584c10ad6053488c825904c609844c48995185e23f21f0c5d504ea33ac4c543af95d216fc12483bb041d095e0c0815f007a1b7409580f9000a11b438082570db246ec1d74257859a095c1d7cd7b043a3a9212bc21b043236a208ac2b70229060636e803d025603e40af818106f6271c0be89650809060601e86dd0256003c002846d0e021b348dd91191bfa060411a8e8a830305f476f856106e23b520afc03d0dba04ac00780050e0204641bd818102be46ec483415fa58e12942e18465090211c40be8257007a46ec76589f71da60f8476d8fd7075e057a0c0c7010dba00142e1803d0256003c23684710d9a46ec6c08ee103020874755418188ca120416686e5046a08dc0c08ee68b8711c48dd8ee483034b1c252837b2232355440789f71c3606041f045a593da263a062c3610189047e08f89b110fd167e3288cac8b130eb465680850acf32b40788cad02fa159c1d6918f25fa139412d90e90a1606fa2b3c3ad0946159a13fc51104fe08ca2b5c99313760cd44ff40598ab2016212bcee704ae08645108f3a84af10940268065075a3b9c4858f5504ae3de22acc06508860ff41e7454990820e4a229c109224d0e0e2b083828527204c258403180620a4a21ac43508a5061e0c3815c8a5f206c01041979a6a065c7f94373887e0dcc0dc85e685370a6c6c7452991722e62291c2e5061a0e4a28ec24f236514666b3821b1c5913b6881907909d910861b6851d1a0d0a6614c8420889f2c5c227402b8bbe00aa151c2ed118907160e481c480630a8c4924023807e00c200cc023003105fe2c4817e873f007c1cf45158576021c284c4d10c0901ee100807a86e3147c1b840cd86c2033227fc3550ad500ae015860289bb00cc49f4135826a415226dc06520e9136610c8e2889af0f94326417d82a602141328a2102fa109438382c511dd05f63f6815302fa1974297809e896f211c75644b3a05e1272256d09d1d5108c6945907d0c3a186411844a795f223ca241d31b263d015e02b807c88f705e413a87f088d708fc87442ab85560aa471742f3a3b2236c4d582f31401117e0f581e5139511761c383ca81eb139407a44598a661754284441d802e007409f841c88af3c742e2445589420e4a229c45708cd10d691583ee88271a4c22e87be882346cc7ed842888170f4c37886050ba6132c97c440185860c3a1fdc423019e04242f0409f813e1812022c04500f90fde02283ed80b601f2183c263060d0d361a6812304e10f6e1f386a287b319648bd429181023bdc15382911d210eee2d6882e80fb01f404142e784b208cc2204121810e01e417381208763128c1c943a3810e31ac03c4397810e01e2152c605229e0132151c2a5054601321c9c4ff1b563c541d18393072e020c0228ffd07610e8e78a84ff1b560e8c1d68af307633a9c27f8dab008a010c4ad82ad00f10e8e27f80851b550e5e27f805b1b550e562bd88a087273a9c032885a84e3220413840c7818e35ba1c8c03f0fad0e3e01e803b22610e2e9108385810e02021bec109056a449a142cddb04363b6a140c2810bba0a12083c1070f310de615682af00990ca602c806507a6250c8d942f9a26a22ba11dc3a3201d01e672683291ab601e4724804500b60df4041407980f2394c17c8d5b046e08ec71983851bd101e62de80791c660de411a8de880f3388c01f852d06f237a411d80791ca50e16711808d0a5a19ba1bcc0390776129c3a2900506f20be472980551c66391c80685131c86160c02685591c96191404e824922b243a41198b570ef10df61bc804500ca2bca1bccd5b0653086c71142f986520be47244329847637a411b8e33011a388c01b85211c8e0de41948c8722021d0419883f71fa640e472543798776393217cc1530715043e087921885971f8433682ca85cf0b9c17c899086ef10d444541618ca619641ef411d80de077439b873b0dc21b540b0811c83570c043088b0f029206aa1bacccf1c850be60918129134d0b9e091812714290b5e02585d508f60ae426889d4859338b42388ee4853f248c4c385eb12f900c601892e4837b16942eb84830a320f7a0cfc19f097d06ee96385f0836b24bc48b415d87f60842001c00302b906be00181b4834f000c81341958006454a0a1c0030ddd047600181bc821f000c360410780061bca081c0030f61004e3ca888c80070f6c208801300ba04c4001401386ee004c20983b1020e1d343a08102820f004c08384128207004c2098d2707b1004e009811d034d004e00183ad072a10041fa8751072206bc1c740038726004c0ca8391034e050c001803902060b9c08482b90c0a191416b8377021e1fe42b0844705f1043e1df886f0821040e1c981950722069c0098525037603e4081837d138e0e3c087854883770e4c0ca8391034e050c00182c9002614941ec819101361be40878777037647041be41bb89b2136c992419583760df40a182c9034e000c39182e70026136426d81030b9a11643bf8701143e0aec205819507b1050e1ba829f07220b5c1bb81a702860df400985d306f612048d3840485af0e4c009803907620b5a14fc14306fa06ee50881a68287004c23684550ef606ea009c1a700260eb4209811da2ca170a087c38f07b213745fd8fd70f76149c2a9901280270a7c1c98413021e) (ReplayFast.packedGroup 6 0x84428685ad0c0108a60d487db045200ea03ec56100f903ce13882cd1fb6203417485c501e609a2138c2cd06c20d8c1394229901a085e1ff823c83530fdc01dcebb00763bc40d4821b0432370c78d824922b2111c212800d08b60b341e588ad11dd06a675d81a90436370a0d4cebb04c608641168f1a80773aec01d8f6d101a086478d407d8b963f3c114911480770ac46e18395007602e40d4403b80760ac46e1403b9cca09c410b8ebb0076149c79f82ad1fea1be47e990431c1e1584112823f0519017602e807c851b0034466894084e30bac78d42179d76149c18882c105da09c410b828d1ed20b147e2428d9d763dbc73291dd0dfa1f1478d82a90519085e1518e0f008e09c478d8ebb042e0fb46e1427185820a8c70787ad05da3dbc16083111d7639948ee83170df21c5413843179d76477437e87c522f23da46078f3e85db0b0418885d505d63c6c15b83a485d7086475d42c19e0a0c4c79f42b184363aea151c22105810a36321894e84e30b1c166868b1e0909ae238828c8463152c3438439105107d66d781b184363aaa0d4c04311f201f20d3c6db1ba9065600e801700f9049e9468123024e28620a8cd571a86358426a8d68828b381c0c68f12826735b46cd8d4709aa364a08fc03b127904762938856821f0e3c713410384e20c044b6407f875a1eca036c4f50301013603f806d15b2051408f8973179e0bdc4f5804d102e01bc2618673179501fe0368ad9179e0bdc0d8807f0d4a05145298bc702e2047c4b981df13d6205c0cb806f101a0c2c1c58331163e18dc5588259222206ec010834b0182069c0a58bc315aa3f041ef91e30aaa2df203fc14514a601b456c8bd1067a0e2c4f5406d821e04745e18151179e0bac308834900da2f44346828b023e25cc0a28a5303be23544f5806f0c2601fc87285390a9a2c7c36f871f0f0e1e44578847d04d649a43a78627178e040c2b18ff2823b27ac099811f023a2d240ca84f68267047c08e8b4912e601bc087806d17a22f3c0a28a53179604cc2f182a2832b125c476410f80da2f445e7814514a6047c4b988d5160227ac08e8b490606009458f833502de18ac03f8bc31fee09ac18b872b0f4a0da48178bca80ff05bc1a3830100de1a340ef860f0296439450e813d021e1b7c2aa85470a9a179405f80c30e4e06541f48565063101b65e7811f12e627ac08e806f169201b458084cb03562f2a036c30300d901360a2807f0c0a021c40b804c828b23b44f5811f046206a45e5811f12e607940a2902f04b201bc16f8021018203ac36886e102d207d40a486ed160107d608f897303ca06a45e586ab00de051412c8021018203ac36886e1205e0b7c0fa816721ca04645e184c5092e0d7456a84350be508c608e8b48836308c45a441a9823e25cc0f2814504622d242688bd1221e1e8c36982590042030436b4145823e05140d48b48828b047c4b9814516fa10ec2668bca828b09642688bd1023e25cc0108145179632ac4f58bc3179e07940a5868d060240bc03790e5027a1b7c03f87110e3e0c0c1658b00828b13445e8811f09ce088c2648bc713d6047c4b9806f03da273c3d0879d0dc21e445e78301161e05a48728b01028a06c45e1861f25a6112c85741e3871a1afa099c28b13d62f3c46a88d71796078c1b48b1f0f4200943708b010e4a0bb4158826b026508c608f81a8832f021c40b8078823f09844f58b4903ce047c5e884cb17961a7c2688a5320ee1ea439e8788823f08c45e3862916921a4c32289eb03ce0364208835f0e6a1f3c1998a530a1e0cec0cb9107023e24b2199cb49099a2dc45e5423196920f8426484c709822bda0d4c9eb023b25cc08e8bcb217e0bec4b9811d075e07ac0378bcb214e1cec36a83b706aa11b208ec2fb06aa1334529823106660474369873903510cce17d897303d60d5408e8693067606a439a87cf066613045e381970c521924883433385f606a40378345113605140a4814b16022f0c30f8332846325cc23f818906aa132c118447f80de0bec5e5869f0ff606e485f411d92e601bc5a482fb17a207ac1a284cb17960ebc853873b0daa0edc3f980dd023a11b60a58bc3261209a21dbc973173e088c7f64333876e2df424b8491089617ac2608bc68463130428741dd81820cca036c4a500da12345a4406d86aa27ac268823114a62c7c19684810e6e1cec399878b0fb21c445a4832d00420774236828b0c8a09a40b58bcf05f61a6447683ad00ca367c036856b1786052c23f91452206372c35d456b93ea33245cf448d894a00844f584d114a60774130902f06ce25cc5e581c1018201bc5e783010d2e12341c9908b16fa12cc5cf861f1fee4b4c26392c6894b129412c8b48894b08c458f89eb05f608fc069897309a2294c4f5828b065a01bc6cf808507ee0eb4335448193d6079c860446d82da05bc9098b1e88232d241f0c2fb13d50ebe5e586e916f907fe0ff82031d250ba61668272854b36ec10d8eb484af086c766418186c207f20afcb410e160cec174414d8c8a0a92095c0870f1e01e207ec72f00ea01cc484403d841a017c208400fa3663ebc86d88871fc1001636e8005007a03f4007846d0256365c10d8e9482571b74002803d025603e423880fd001e13843808ae9029a1ab41bd84c101d105368dd8e96801f1b7401e812b01f2057c0c08257075e)))) (q (q (ReplayFast.packedGroup 6 0x1b3428d80a11d660f3c435881d06e20814182840d081e3edc3ff85350aba022c001925e81ab00e41bd80a101de08f41108447049236cc06a85390b6a144c43088470e8a1574145900508a2160c8238db7079e1f944af8a7f0e22037412040ef80720dec97385b50a2621843a284fb0ac215742ad9005108e36142c185ef208e111c12481390fca0f3c1318711048629ca06dc80d109102c66df8dbd1b1e352c6da829d09a900f601e80b104c6152201ec7b301060f1c12e80db16a2232c01e40db84ca1ecc2c881d3079202e408e8440816309942c8842504ba25940e982bd21d2456411e850b04ea08ca054c5911079020e353859125fa171203fc6a700fb1644804406382da021402d8083002e25040778de104b6110c214821101ea142c0be81be805f02e47dd400584ba001401780050152259408b896500fe00140c885bb00a6018c03e803f03f502a64b2805306f6001428091b3055a1624880407f846a0014017c0a900a50016017816500fe35e40c8859101623acc06d8e29031a014c13583bf14ba062c76d874b0fb601bc0968005022a3b5206dc0531d661644017807f1af2064405885bb077e1f243a29005201a160c3ed8edb0c8a036a08ac115020100be0178053075a0dec65887d3034500be0178d7902321094714411980a604640c882351d1215842dd87cb0a2500be0cc8069005e064411a8e890ac216ec2898052833301f40c882351d1215842dd865f007506462c88ed900a602a42c8896521a902a603f825d06f602a43ed81172366167c88082ad0a0102a603f87db04520dec03f816503220eb44998199015106462968591050a435490585b50e961c04280819104363652114c37b00fe097414488a30a0101fe1a7807e81631484058407f80fe09740b282290b2220f458885bb00a600e428f83810e8a40141178ed91d46144c2fc858309f63b3432288470b6e18848ac90e91db64a243bc422f8b22440414587f725fa43a42428778845316442dd8165045200e4029422980a6147c1c08745200a08a48078ed904323cba114ce8904323bb20fdc5612366162428941c59056169204dd01501361bf427e864a82cb37ec0b28e1c82df16b4874416d801602120b2c1650432003470340d3898200ae01584cb172d00ae5c4802b099a290a015cb9504c2257c0ef802b02da2b2c37689d904b22bec53f8349029244fc06080d282db077c314868d112e013204cc1c50132076a015c1fb0d5605b40b7817116322e24320802b205d087609f8342842b03040618a78840312741c941b79fee12820a7c977170210c45d141458e5a27420a1c291029e01e415682971d1d04be15f88cf057904762b6835a81e344d401e40d38e42050a04dc647023902261648ebe8017080401d809b077e03c41a980b304b6085406c821b043a37ec76c84430b6a062c0db86811d8a1d040058089011e3a2429c874d08f23b341cc839b0aee101c097814b037e29f491480d281e3026c03480a3901a1f6a04dc05301360dec10a80d901e2463c510825b04c243a41a984250886456428580a30b1229743a586cd028a223c1bf8b57220208cc3c2414594ba1d2c36680d91c0e0514052409b9af20dec6db82610fb6110c2c4809b220236541458308842b080412d91b300ca0f3a100c37b00a507fe2998087222204fc0768232837b0b3c141412788aa128486d8fa3111d02560438079024e02520d4c59323dd069e705879f0f99062e3f780a4820f086c70040ff863e119a07dc497045d037e971808681b70aec30240b18a363b62029c053007601f6212807c815f28840328cca80fb140406d837d01b6145414280b1101a037c6bc8dd91b2a1484057807d1b1102be1428d950b9620340578dd91af202c411a8d4f0b0a00dc37d852b200a15442c140df850a086c413880d1db2191c74981ff05323a242238ec50842157c1f88ecc81b710943ed40af9bb221946db405380760fdc02940a389b201e2029c7db00a600ec05782491d1235e44068ed91c5200bc11f83ff1bf634647e987bb0e1a1b2c04682010a36323480780a322da151406f806b01b6062c1f88ecd06de229438786bd0c5a03ec07f8107095d02be0178053022e092411f80ae822f086c6b140af80c6203486a85610a4e02bc10d8ddb022e3fd437c8fd30a02089418983111b2a0b3460a4117855a36da057d1dd0df640142b090290a01018e10d8d8880a700ec0d48229015e1f6c22380630a6614041e988bb0202045c10a81a7232e27c42e88052834f08d42998447101a19340d385bb04d215c418683bb035a0844426801f25f20f640de42158fb602bc0318117101a111c11a88bb020214040e590d904d216ec81688c3034f00bc0d38dd91af2202c6e741a784ae086c7148ed91bf6146c0c6810c822f111c16a836106c6045c04c8fdb0606102a08bc5c90c620c0c0e740638fb60b5422380af022e0d841b181c507a6098c0d3806303b6098478e825307e2108a0d3c1cb013215c41f88878822f1ed43ed40af8fb62034280844704e6140c28285070a6606b4108820f046a1d8c80e8015003a007c166828d046602bc1348b11064e203424191df034d02be06c80af21b221344688117064e413c1da82150cfe02ec34888bf0de909ce3ed8fc7002a3034080827305860a346068400851b098c4774273802a) (q (ReplayFast.packedGroup 6 0x248a065c003122d02ee00189848167000c49440958006252a046c00312a5022e001891c810b000c4aa407b800625f2031c94d000702cc001405587864be200cc00704360372001c01904c2000c187403f808e037a00cc01904c200fc1d683b104c200fc1d6801901e900fe0598055011a00fa02ac25b00aa006413282211082018c0458b25010e0e8c0cb8079257a14bc399859d0e22090a031c03f010a015442085590032018c04a807b0745018e302806304b6436400c8fa1072612744248ff70b9207c405d83a2812b018c0f880cb113e114c08e408d8ab208f2045c0631275021604280551081021626880550746134400c807b96e2025202ac0b3000500fe4148019076100be068931d07420e9a00cc0b300c621340d681f904b643642e48443005e15a41e9854103f2018c1c484f100321b9a017c06304c2110c001884106a21334090400980c60212003cd711b6e001c00482371b7a08d46a5844701b100260048db71b6216f42bd80070432212411a808b1a95001e6db8d85000e36c4973803f01b636f42de86c2800f001c004c0db1b79001e6c28db70b7a001c424851501aa047c04040078a4236146db85bd0ac216043dd87bd0d6a36fc004807b0a7236cc38a884900aa3ebc80d8d4b058e363c0178007127901ee6db85bd0aae07541d688630f5e05046dc40098a4215842c087c30e02477404086211b3e0df40468d8f127a172c2a3800900f503e601f8370805f01246df828b053a0acc6c7802f0101002e1b0800a81df203411e809984920b54134830306c20d8c25a8fdb013103666d9837507e236d206ac3f7011a36fc28a88bb05360202046c28b07ee0acc14e808108a6363a02ad1b3088e08fc6c2808d0ac2089c02a40d3a02e0832032c06f00c9027e1ff809f00bb164497e84848083010402e83ca813f027c058c25d0ad1027e265809f01620ffc03385888163027c350859107fe01f458884170b11027e26880a10d420994263807d000a145c4b381b5097e098c0b8858710520fcc537409d8a2e0c3a047c5910d09019625c916a80a32284122402d83ca2702015cb9500a22cd434c802d148600ac02689d91052048c2d081970c722e140a48afb244e063c58c405180a22e5418089d880a3034c01583b0805b2e544ec8301172a013401589d909a22e5c2f68393093e128c8178b3503ce45d40168611065e0ce457d8b19244e2b2a016c04d0bda27641ac81e722ea1cd433387cf07b900ae0168b9709960b7c4898b9513b22e3c01582610606257c57d806f035500b64ec802b05be00b45c781e91fc61e8448986e104c20c0c4af8b9515f601bc587402d85be2764266804d148649cc0698b34805727640158b35005a290c0288aca805700b45218065094613140154065805a290c56589d900ca2cd4028c08f00a22e5a047c2df099e244a028c1e7009a17d419c906900a22e3a032c065009a2b2c4ec802d1486098404791a5204a13445cb85f504c2257c0378de4811f01348ca8b9480cb00b42848a4280a313142678b8908262e5a016cacb005a0cdc59a805101a6128a028cacb005a0cdc59a826112be0134094818900a23ed44ec90b500de359a028cacb005a481c65c402d809a2b2c09481890709005e1f88da480170c0c2e4400380c64b7486c81350516096c0328017101a08f4221802d0006140c28281ad041e0844166801d04660c9c33f8429083d000e0318443101a0b7c47483cf047a099422182610016000c40e84050ada057c04e8b1c8007159c005806304ca218497081a70b7a086c0018eac805b005c12d8443101a08f40328261013e0c3403190d905aa203496e8135058e0b3407787b511f20044230804b255e08441b583ad07a6142c46192f90466139c188806325ba436409a804b027603e4957800b005a035410d80b0805b002c03180d9020e045c016821b1d923b4474c836d00a2023c3e882030d65045e0058063051635fc6ef8133006e2222083c1071aa50366005828b0b7a002c06c84490ed61db438a87bd04da403427040ef8c0205ac0b0409f802e018c12d826125ba436409a85030a66084447c87b4802f018c96e90d904b6027c281850b01de08f408b81f90a7a110c2728261026a002c1328849002e083400a83bb25c5005e2858503103e09d4119801725c616b45128615086628bc0ec8b70822f024445a85c881df027c031825b04c24b7486c81350ab208dc221853d07fa1624424859709ca002c031826501de18ec0fc832304ea1722077c15f1091027e032801b00c6096c96e90d9026a027c107821111f22d5a05ac79b0589027e11e825b013e1414077409f80c6096c1078443035a0844358801500c6213496e90d9026a02d4971849d013e0456263866080cb018c86c827b0a22143412d8065101a08f4077c233003a0842032c50d04b619d4107406381de019403140f58016099411840ef80ca319206eceb501ab03541ff8df681ab0fdc6b880a101ba035475b40dd81ba0fc475840dd9d660fdc6b885bd0782028443584091d5e0f0c98e84070889035611b823d101a01a4424408b86f6028406a83bf1a3a22543a0874d04363a1c22382491d5e459c8e88477080e000c20283cf1186098c24f82cd0a45000e01c837b1a3a1d2c10d83bf1d5e14e425b87410e9a474420391670c1e014444a8e8718fa) (ReplayFast.packedGroup 6 0x28b44c88a45147a28ec41d8a090d323f2c31e87fb0e6e1ccc01a811b0dc21c440b48245028e091a028c26310521a9c0da8599046e1334265805104ca01bc3cb89c106ae2672028c263099a08c40048237099601442c6800680a320a402889c113ba276c38e85ed067614c2028c12302ce01445cc9273166d014637087370dbe1c4400985911f962cb40288a72814f004c2c885bb1bc635446e88d7d0abe45c204fc0130b4501fe05f80ea8093098c0868392802725940094033899a1a9c2608186805f279421880da8027098c05c81af002608d402482cd005e0ffc1ea8933064a027c31d82a4805f029c3538013046e08d4266807f035e0ffc04f85910b7600bc07983cf0b120c94131863b000e086c06e8e8700661b0c75b40a787fe23c40744049862a004a013c21b000d004e01380490026098c05480b9015a029c35381b505ca210444684590169029e01383f5000a004c131809b0c9a04a412b409b807a0432013c01304c623c401383cf1051009e478858880270ffc00988f1046a026c47880271092004c131825d013e20bc302820f16ae15a405c863a8027097404f8047002620bc302820f04220ae400e80a91119004e131825d046a004c10880b911f1004e424809f0a1a14f42a08013041602e405391e7013e134c35381b48027011c10680ad0025026e0fa8079013611c44d2409b8046005c2c885bb0e0e04cc04d8eab22863a7c7428e9d0c8e0e0a04dc5bb02a63c8c04d8f1082a744ac1de800482673c8475483b3225504a617e822e821b07c41bb868681f31a1c21d81f0818f04cc811815080770ae4332402d802e00b400481531d3e148479089651c0a101401d8ee904923c448cb90e922b2109418885030a1a2d5c03c818d03c2191432386091e4500ee74f8037007616f42908821047624f43dd8fd320860cc4788403991ca490a016c01718d20e4a00bcda7005a36841fe8dad07fe352428d85bd007201e401a8007031a043400b4039800e00b46d0803907e2369416b8d8d07fe35241fe8dad1ade0a5426a4039805a36841ff8039005a368402580f905163f5406340f99ade35240168da107fa36b426a8016807301e46d7802d1b4200e400b8d49005a36841fe8dad0806001a01cc02d07fe3682016c02d1ade0a2c880837b107d00b601c8dad0b2e00b201cc37b007236841fc8da71ade08d477580f8807300e42de8da6807335246d08d6f0072360c22380070252160c80686451b5e009c4189100825336843e08749004e349a01cc0390a4a08ec4e2893d03120a2c0948396826f0c0c7fb827702b6187c0f98137035a076c0bb817b11c221cc9214285873a0c0c464864c83271b840c942838da21b3c3908711059504060cb810084f71a5c276426b8e9e113a017c067005d028e28280a2846f16444ba41eb8b22439a0d3c1a7258506d62c885c4835f164458841a784d6003a0c1c00f20fd031e14780c682b30bfc47d411f8e86047a06bc68d035d028e28883da8037097406b400f801e0164251400f8b2a162c11b8183001e056c0ac85970426150c231882f0145003e02c8183001e4c6424986170035003e406858b0b2a003a051c5970dca028a0c1c05909360024406882308a905b64da81a7087e0a4a051c80d057e00b602c817d014600b413584a3041100b6302802d0b2205b41fe880d001220da0b6c2f3087a06d2016c02d0af62b14597816d027603d4438813882db2e040f5818316fd00b62c8857b005a05b45678205156a07ac2608ac7100e441a016c80d247600b4414827b12022e62016d23b0b2200ac217857b167205041dc802d09822cc486e87eb0dd613342e090c9145909ee2c88551005504ae0da812a84e70b6c271426b901a40ba104c0590012203435841d78412063a078cfaf01e1037606e8eac82630f1c89a40b184f618fc25440458b2200f447883cf032a259412e90e922b2142c1f18fc0807b16ac1cf81d7007a0114135403d84e616ac1cf80b1007a04c42c893270b56121483f427383ae16444b8826d845a09ae47883d283af075c1e183f116a1075e2c88971264e20f42d58485093a075c1ce857516a208b401e8a2684d344047fa91b910b909964ee806f0275025e512809703cd098635090e708ad043e18182590419008e1c88023021d03be14a8e3c8007000c0774099800602620a2c0030289096e001834c829f000c0a7421d80060872081c00302050186001806080db000c036418180060602095c0030255095e001910c84a7000c17340e38006038a121c003053d09060018440833f000c0cf40fd800603f2118c003085908be00185868453000c2fd41ef800607ba113c0030b9d088e00184f28443000c129420580060cfa101c00311b107f6001867883f7000c25541f9800641aa0f8c0031121079e00188de83b3000c47141d58006229a0e9c003044506d600182f08357000c94741a780060b820d1c003192106660018cca832f000c4b441918006419206bc00301ad063e00182688317000c0fe4171800624320b6c003126105ae001894682cb000c4c0415f800625620a0c003128904ee00189628273000c48241358006255a096c00312b904860018978823f000c4a4411d800625fa08cc00312a1045e001893881eb000c4b040df800624aa06dc003121d0366001898681ab000c48a40d18006))) (q (q (ReplayFast.packedGroup 6 0x131c32e823d240244d40b7410187e216241e7802b09a20fe426384cb0ca6196432e823d24020be489a81bb020203e4095816109461f1c19082ad082a1462095d1350d0610a40e581c304e6413a080c3cf020104a6243849c820304042518c04820312646eb400180020402093c00103ad0486000816c80070004001409980020262015c0010055047e000825a82070004081404d8002013208ec0010a510466000845e81c7000407141178002205a086c00124f5042e00085b8820f000445e40fd8002095207dc001044503e6000820481eb000429d40f38002080a078c001094d03a600084fe81c3000432d40dd8002076206cc00103a5033e00085ae8197000430a40c980024a9a063c001032d02fe00081708177000450d40b580022aa2059c001164d02c600089a08153000454240a7800227ea052c0011529027e000811c813b000408c409b8002045a04bc0011469024600089aa811f000456f408b80022d8a042c00115cd020e0008b5c80fb00045ac407b80022a8203bc0010175017600080b280ab0004577405180022a72027c001141901260008a70808b00045f8403d80022c2a01bc001139500d60008b5280670004532402f80022d92016c00115450076000818e803713a42bc84a8803300042a54013819e042c1fd4005852a1382000c0050002098c04e4005805e000412f80050d4207ac2b48387002611640ab4013811e0002002c05d0003098c01781af006e001400086a7046e06d42d485a70026020c2b4837b070e12a400d802d013e006407081c9038204ac058803280370b9433a8840803300bc00086a7036a16a42d38013046e020c2b48387095206bc01b800501c204ac9248852802700bc00086a7036a169c01e80130b2208b400c83d5037e0f3c00e80fa803300bc000830d061e1a9c0da85a70b5206bc01b8389070e12a413c80190bb24abc1614019805e0004187830d0d4e06d42d485a7070e12a413c85c7058e0a2c116823709ce06bc01b8005007a004c2c8917b14ce21440288f9b0982006c0368457030e013c1888019008a00d402480c70e361c6436586fd00ee06348be80551ba501de0098591020e18bc6a24049800a004c2c885bb01c2041c3c68049126a1c5c38c90050dfa404c02ac62f0a7d0126009821b1be500d60098001098200bc1168f9b061e0c3413c85c705160b7c2738037000a0eb42c885bb03f6112401a876b0eea1c5436280c700ee048c06a85a1011501160178005075a004c2c885bb02a2011407084490ed61dd438a86cd04de45fc71f40458026086c6f3401b891600ba000c03703161644009802f0092101426984bb008a08b41e7800107aa0fac01e849d0d72006c0ed4045809200bc02a804504010156017809b000901260178387006e134c1f8805522f61dcc0244055806e134c02a91e70091015601b802f09a60fc41c480490b661dcc0c2802f006e00f40c592af049208843da869b0b91012600c802f006e001401e8097144a079c5b889b680330fdc00c403784ba01241318523099a00bc24e8477006e0f0c1bd8055000a00f4131810d005a01240c483ad013e038405286c70e9a083c29b839b04363a82024c02f00aa1334002803d009201540178037099a0f0c24e84c90cc10156131802f006e1334116807d061e145c1f8896f061a015403d407d861e00dc017807d07861334009803d061a127497c815b0482132496382c3044217da03ec26d005d01ee017896f091500de01785910026101401e84c9240208f2017c07b006e00bc1d8407b84c620a401780f90009010e2518822806f0c54021802f0026164401b840504ba01ec15b81af0a2e08f402889f118f621dc0c1407b8b22004c01b8405008600bc11e856d0b6e09d431280c904d6134c7d3807c806f0fc40218037005e128c002845b060617a43268f8104ae08bc0e3867b025900de021845b005e128c163828b002616442dd80a71aa235f46f1807b006e24f413a85b71b1501ee00985910b76029c6a88d7d1bc6366485280370e1224f437c84fd1b161c5413783110b6d01c62ed82ab1dcd0146009859100f5010e0388043000a00bc02883f10c9a067c7d0862304fa012c12e821c80a3004c2c8840500a201ee12e88c304790146028802f00fa1aa418781b70a9101c630280130b221a841308015003a131c885856e80870014028802f059a010c0388257033e4c7417b8605098e198422a40718b56097c302404391e201c40178005033e01f4354864d07ce16ac258808f00a20b640098591226a10a40e1823d0086024484a81fd0aaa2092038c08f00a20b34002802f0e0e23c4131804304ae08bc84d81448087004c2c8823d04ba042402882cd005e16ac26b8d0d117e09fc021804b20c2049c251848e80a300240288005060e00bc0788869036a097c42486a9028a0ce41174051800a00bc078819e805f1a9c03e802e806b0484046807b089a090a017c005099a00d401780510aaa0342028c4310aaa293a017c03504c6002400284cb005e03f408f814f0676001a017c051086200bc0388123010a2ef40ac8b44810b02142aa8b42810b222c939405180a200be2aa802e80a3048c02880d9010a01d40ac405183e249cc2aa808c806b098c26684cb006a03d40af81410272032c940813a806b098c11b84cd00a2085441482310452) (ReplayFast.packedGroup 6 0x435c54d403f953632ac314891b152d00e606f802d805a1544030402d8aa200b402e80b100a201240f683010d2e422c09980a9007e06540068039014a427c8724039873a0f2c051845d071200e201fc0b100a2017401f80a503c610aa01fc01d06c60d841a0830300c900b600e84cb00fa00fc02a82f7005a17bc2a8805d0162079409e80a519560126019802a805b132c2a8802c807f00748178303099a132c2a880b1005a013c01f804880fb1a54346802c80cb0074032902f00ea01f48d98605039e127408a820e80fb01541c982f505ee268a03ac055106a004c04d4065803a01948d9806d00260f4a036c27106c2015443d8623039e0b4c185849d0c6206b442881130ba603fa032c05503aa066400684f910f616c4302816101ea042a030c05d00de02c2022c373004100fe941802080770cec2658102804b109401283ff008a0f3c0d29251007601b428e8104807700940d2842507fe01141e7801300ee00fc01d8fae804b004412080448023018403280130492007422380110c1612cc7e084bc8023092400e8013002200940c2864110a60d942e440118492019400888f923b608ca032c075003a019402240758026068403084cd093a13240cd860b00ea09642e440759f82150c09b40618006004a022c4a3008a127c27a801300c21bb40664061901a007412780dd00c6193a022c425205e00cc4148017005600f62a881f8802703dc0098087007a17dc244849c807b128c04381a5027e003c009929100c2092c11e4013810e011436480450a2a00f400e81f300ea012c10e83f1070e004a03bc03701c501160228075807a00341e74073846a02ac103828080cb092405c8240808b00f402c83ff08a608f406d824903fd00f604384cd094500ce02280330aaa01cc1d680190aa603c412c902f00f601dc37682df03ca00f40a4828303ba028400140338aaa01cc1d680090032132c00e802f00ca0bec00b830d0aa60474003833b065e00cc23d80b280e701141d68019099604741d68009000e015419e84cd020d01961d680f08033155400c404580e601d404240198032154c05f804500f601dc060807303da03ac36987a309d5006605f8553008a096401780190fe500de032803680d708644d2406587fe125c00683cf07f2224a031c0b901b9013602680190aa620a2026c0b9003a00de02c8238806b492c029402f80c600bc5af8551006900be01a8551005e00d401b81e923fa1e8c36987a10dc222a4455808d169601ac03787e301ce06e405e837300fa058a01bc175006b018c0458083005e02740f680cf00ca00da017c095005e025c031808b0192020c04e8035006e01bc892804c806b025400c402f80c6025404580fb01fa00640318083009a02740f684d1005e3f8c3d087d9011e01fc01a4095812a10fc08d409580c615445af407fa612007203ec12500fd018e07e8063013a00dc03781190982132c026802f00fa18a404581010bda125c29184cd1fc2025c225812308e9018e2a8808d0aa2273403184c10aa201bc5ad80c3022e1544314809480c7018c1ae80d680c7018c061c5511695018e0618497022e018c06a80d78aa22d5206ac55109822d6c4e6862900de025648d84cd146d018e0618497022e1a3c0b58095011a02140f8859b0c1e17b40a580d71132018c26280d48237154404640c38652133408b855109822d6c0468b43146e18a40ef84370186014c3b2837b07ae10140508419071a25941e64117899615445b34101813a00bc0458119009a17b404e8019006e00bc01a806f108503e63da82c481bb08e400e40c586c6031206dc2bf1f42015205fc101008a10ec03b40bb854e020205ac2bd02860152000c0c7263a000430d409b8e0e0b1402a4091804a0152042c0bf0aa2036a02ac08500aa132c04882670259024625885510099023e3079258810b133402a407f82361ada02ac055096101ae035807e80ab1544026808f016a02440a484b102760484042869702e6491402a84d10175023e258809b010a024404780bb022e2e940c987a0811f0214258804d0276037407c809b03da050426880550bda3f8c7ee827b0f4218340478783073a4bc40ad8495001a112c2ba837b08e50506331809082770214258809b012207b4331806482730034004412d810e04b2042c267010904ce06c80168263005c06c8008825b045c0a68054811307440de407184b20c32018c0d9001a0ca40988031011204cc09680710b7a0132099c0d90ede04b2018c37b00a60f14006813101b20ca4096828b006201c40aa85bd009a1194237412d801a04c4389812c8263086406c412d858a12c206cc393001b016c4b2817d01b208e400e820d12ca06541e4817d083e016c202800d078e09640ae86ab119503660be83c912ca10940068405078e04c400e902f01b210a40e18fe906ce060a06cd02f0cee30940c18067034d024e04980d8825301bc04f411d8206155408e411f847e0072081c02b0aa22e62080c43d0872059207ac64d00cf0fe432e80670bfa17fc2d6899a8127040c08f807880cf44440e784c70202024c07a816100ce0ea430f821280cf019c08040f5883647e467240938cba024c1fc823881270fc404983d50202132c07a812902c104ae2de8d7e812705bc1fc84c70996197411e825924020934984816101263be2080c10107f2)) (q (ReplayFast.packedGroup 6 0xc0028007170e002c418800c8017001c00281f320e2000c5c38021013602d42ea800b012231ec05c82528017006c0bc8022800f001c001800f0062002c23585ad09bd003e002802114b60f3c0068003001614cc05a85d500590036001809a8017003400280210016024400e400d800a008452d83cf000a000c817837b001a003c358400d86f600140108003205e00640088015003e0394006400f893a00a4006c09300a5002e0ca846b12ca142c129400780420012001c0590005001602c8001001a00142688831004d001602c800d0002002c02c800d000200bc08f80071092003c1958017000a0cdc19c80130a3615841128fd30f7615fc2a880d100de265a006c00d00a900b61458606801f09240074029850a0152013c28b00e9008e11f80d2803b08fc8ac401b847e172200cc23f1fb500160028ea8802700147424011847e0832006c01d001a0924016400d803a00bc1248011009a0032008c001002201dc00e8249005e005c0098005002e09047428ea9095a0ffc2b084dd1349004e3f981910aa204a4053400d838a0b9417d82fd001a217a008c0010d610036196884b20fa26f2005c0d9000f0bbc01740018066000c01580010996128c003400180160004145800d0026181400d400d80020a2c0058605002228aa003c005000d000e001800d0032009c020401980460d8c1b080010516000c0578027047a00a400c828b015e003443d402983aa06541b183610516188c2d8830b059e00e41438469049a09fa013c0010516000c057800d09f214cc4b5887a804708b4001401983aa02247d582d1007247fa001c0010516006400980230016000c0088623039e06b48a5819c8047000400c800b00060a2c009865702ee19a400886232222094a00cc0030172006200dc28b0022188a00cc3d50016000c000828b06c2107400c91110a6625ac076825280330d8414580110c46012c2be851d07a5000e000828b0006004c005825900d90046138824f04a20312001c001118e000a005c2dd0001000e000828b06160b3443d400180aa000409c800b000600cc0158259001e167418182df1f5e043c7ed802300be1c0c214871119921f8409a400380aa000409c800b0606000c1ff87aa8007000c02a400b8016018c01782df034600cc011810d05c5002e031801d000200dc0c08239049e193c00e8001006e0c34093805504720ffc12880990f6a002c033801a8017001416f802f03de03a439b8705043e0c34166801d0472028400880190015008e002802b007a087a008c01100de3fac0c88551013d00467f589fd014d001e1908ed680030154000805b021e08b2000c0550132000402a823d0172001c47c810e80170014013802e800f0074127800100aa08f402380b9056a001c37b801101c2132c0c586548003015404c805500160adc10b802304b20c0c27b83d1041a3f6c8d981cd0001008e02a800b00460042013c22703ce032c09581f6804708f405c801d056e0c3400c805701c1006600386fe8023001475a400b80aa0b0c005823f009d002e007825901f10016002880d00a1001e979801c800b002c1d68011000a0124145910107fe0112002c00b075a00141458027002202dc05c80ad006a001c12c824f061a0b1c10380290032062c01b83d480332b8c00c8035020a0fbc011821b04d1001e013800b006a15a2002c055000a1454003402787fe004601f823d006a1ac400c80110169002e00c800b016a036c46780610091002e02e8065051602e400c80350066009c880803b06c20d8c12c830307fe002c8d98fdb0c6a072c081842900d213dc00082bb0ce101a6181858e80770a2c0199101004e02e400c8035005e0074186803b040e1bfc31d84cb094621f201dc3f500a6109c079803b018d019602e80550172021c003405d803200fc032828b025e01740224065807e0122028c0350432086c00b403f847a026402a8007002600d400c821b18ad001e10d8006800b0014013401b8bfa06a400d4007803200d400382ad052a3562002c019055e001200cc0190baa00fc0284019807e0064229803f00aa0de40134051a246006201fc03f07fe006201fc003007e096400c80510baa14cc03284d10c01019615c91b3003214cc2ea902f006a30a41b387db038622dc0494051806a014404d403f803a00641fe8238804f00d40134019807e0194038801880cb0b3401fc01904b2018401f8109002608240328cc3045608f40398f9c80cb0154017803505de005c42482af03610186022828b00bb00cc88040578a9e0584033817f0cf9006600c804f84e2007200cc019009300d4024803e803300748178019009d014601286b0809f0a2c88080448093004c358403f806a015401f8079055a2122022c03500d500fe15080ba806b00d4004896500d208640988099048100d602a8035007e0fdc0cc83aa807f0fdc0cc8069007e0864098403f806a01540ea8633007e0ab42b9403f81de020201cc13900120c7418d83df03b6044412681ab00ad00d61bd8035088e002409c83ca806b0024016c9650481008612c800f807200b44d1806f001e2a7c01684cb154a00740198a81099a1304507803f0041003e01689a30072003c55284d1141e01bc016804500f5003e273800f007200b403d843f134601bc2778cd90bce1e7405081b3150e1e4401a83d707ca) (ReplayFast.packedGroup 1 0x18009000200cc0028829205e010a002c02b007a04c2000c80d0001000e00284db000a009400186b0800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26439 : (runProg 6 (evenMask 217) (s26439,get4 s26439 0) p26439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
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
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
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
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h83 h84 h86 h88 h94 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s26439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3980,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5054 u76 76) u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1969 102),Z5959,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6915 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4460,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1282 u81 81),(R Z5471 u124 124),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2217,(R Z6195 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3255 127),(R Z7166 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4738 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u20 Z1414 20),(R Z5635 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2524 49),Z6595,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R (R Z7583 u44 44) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z658 79),(R Z4899 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1735 u38 38),(R Z5773 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6763 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3707,(R (R Z7777 u44 44) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4080 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5127,Z1023,Z1023⟩,⟨Z2022,(R Z6003 u104 104),Z2022,Z2022⟩,⟨(R u52 Z3086 52),(R Z7040 u82 82),(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨Z247,Z4532,Z247,Z247⟩,⟨Z1299,(R Z5506 u124 124),Z1299,Z1299⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6232 u82 82),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3292 127),(R Z7229 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z471,Z4765,Z471,Z471⟩,⟨Z1493,Z5694,Z1493,Z1493⟩,⟨(R u52 (R u49 Z2545 49) 52),(R (R Z6636 u44 44) u104 104),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3575,Z7650,Z3575,Z3575⟩⟩,⟨⟨(R u110 Z710 110),(R Z4963 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1799,(R (R Z5821 u106 106) u124 124),Z1799,Z1799⟩,⟨(R u63 Z2823 63),Z6819,(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4164 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1150 u19 19) u24 24),Z5153,(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨(R Z2051 u38 38),Z6067,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u127 Z3166 127),(R Z7100 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4628,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1337 u94 94),Z5541,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u110 (R u102 Z2376 102) 110),(R Z6452 u94 94),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨Z3327,(R Z7255 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R Z510 u106 106),Z4838,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1522 u22 22),Z5729,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 (R u83 Z2635 83) 113),Z6712,(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3632,(R Z7691 u94 94),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z743 79),(R Z5002 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u52 Z1837 52),(R Z5839 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u88 Z2889 88),Z6839,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4368,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5187,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2130 u106 106),Z6136,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3232 63),Z7128,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z366,Z4680,Z366,Z366⟩,⟨Z1397,(R Z5575 u124 124),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6536,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,(R Z7282 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z586,(R Z4866 u124 124),Z586,Z586⟩,⟨(R u88 Z1649 88),Z5749,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2707 49),Z6740,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,(R Z7741 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),(R Z5032 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1896 u38 38),Z5859,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,Z6873,Z2961,Z2961⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u83 Z961 83),Z5092,(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z1978,Z5978,Z1978,Z1978⟩,⟨(R Z3016 u106 106),(R Z6977 u44 44),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z194,Z4476,Z194,Z194⟩,⟨(R Z1287 u81 81),(R Z5488 u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2224,(R Z6203 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3261 127),(R (R Z7195 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4744 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1443 u76 76) u124 124),Z5647,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2528 113),(R Z6603 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,Z7596,Z3517,Z3517⟩⟩,⟨⟨Z671,(R Z4906 u76 76),Z671,Z671⟩,⟨(R u102 Z1751 102),Z5780,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u86 Z2788 86),(R Z6786 u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3718,(R Z7802 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4100 u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1048 u22 22),(R Z5136 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2028 u104 104),(R Z6012 u44 44),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4545 u124 124),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1303,Z5518,Z1303,Z1303⟩,⟨Z2313,(R Z6332 u44 44),Z2313,Z2313⟩,⟨(R u127 Z3299 127),(R Z7236 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z478,Z4810,Z478,Z478⟩,⟨(R Z1497 u94 94),Z5706,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2549 49),(R Z6655 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3591,Z7658,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z726 15),(R Z4975 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1815,Z5825,Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6823,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u83 Z1156 83) 88),Z5167,(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨(R Z2056 u38 38),Z6080,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z3198 u46 46),Z7108,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z331 79),Z4640,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5547,Z1364,Z1364⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z6476 u44 44),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3375,(R Z7263 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z518 15),(R Z4852 u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5735 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z6719,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3639,(R (R Z7707 u44 44) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u79 Z747 79),(R Z5008 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1859,(R (R Z5845 u106 106) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2920 49),Z6847,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4408,Z141,Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5192 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2135,(R Z6144 u104 104),Z2135,Z2135⟩,⟨(R u63 Z3238 63),(R Z7132 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4696,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u20 Z1402 20),(R Z5582 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2475 u44 44) u46 46),Z6547,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3455,Z7424,Z3455,Z3455⟩⟩,⟨⟨(R Z590 u44 44),Z4879,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1659,(R Z5761 u106 106),Z1659,Z1659⟩,⟨(R u113 Z2727 113),Z6746,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3686,(R Z7748 u104 104),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z5038 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u102 Z1901 102),Z5865,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2971,Z6889,Z2971,Z2971⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4032,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u83 (R Z966 u81 81) 83) u84 84),Z5103,(R (R u83 (R Z966 u81 81) 83) u84 84),(R (R u83 (R Z966 u81 81) 83) u84 84)⟩,⟨Z1989,Z5991,Z1989,Z1989⟩,⟨(R u63 Z3025 63),Z6995,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4496,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1291,(R (R Z5492 u106 106) u124 124),Z1291,Z1291⟩,⟨Z2238,(R (R Z6208 u82 82) u104 104),Z2238,Z2238⟩,⟨(R u63 Z3267 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4754,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1447,Z5659,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z6612 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3536,(R Z7633 u94 94),Z3536,Z3536⟩⟩,⟨⟨(R Z694 u46 46),(R Z4911 u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1771,(R Z5784 u124 124),Z1771,Z1771⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6808,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3733,(R (R Z7818 u44 44) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4120 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1058 86),(R Z5141 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2037,Z6027,Z2037,Z2037⟩,⟨(R u127 Z3151 127),(R Z7052 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4560,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1307,(R Z5530 u124 124),Z1307,Z1307⟩,⟨(R Z2319 u46 46),Z6412,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3318,(R (R Z7240 u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z484,Z4816,Z484,Z484⟩,⟨Z1506,Z5712,Z1506,Z1506⟩,⟨(R u113 Z2573 113),Z6669,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3613,(R Z7672 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z731 15),(R Z4980 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u52 Z1821 52),Z5831,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u127 Z2847 127),(R Z6829 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4328,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u83 Z1162 83) 88),(R Z5174 u106 106),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨Z2095,Z6099,Z2095,Z2095⟩,⟨Z3208,(R Z7113 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z343 79),(R Z4656 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z5562,Z1371,Z1371⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6503 u94 94),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3394,(R Z7270 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z531 15),Z4856,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5739,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z6726 u44 44),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3645,(R (R Z7725 u44 44) u94 94),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z751 79),(R Z5013 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1868 u116 116),(R Z5851 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2943 113),(R Z6858 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩⟩,⟨⟨⟨Z159,Z4420,Z159,Z159⟩,⟨Z1259,Z5440,Z1259,Z1259⟩,⟨Z2156,Z6164,Z2156,Z2156⟩,⟨(R u63 Z3247 63),Z7146,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4712,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1406,(R Z5586 u124 124),Z1406,Z1406⟩,⟨(R Z2479 u44 44),Z6563,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3462,(R Z7446 u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z622 15),(R Z4884 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5765,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2739 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3692,(R Z7754 u44 44),Z3692,Z3692⟩⟩,⟨⟨(R u79 Z786 79),(R Z5043 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z5869 u124 124),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2979,Z6900,Z2979,Z2979⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4052 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z985 20) 52),Z5111,(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u127 Z3057 127),Z7008,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4512,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1295,Z5499,Z1295,Z1295⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6216 u44 44) u82 82),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u63 Z3271 63),(R Z7225 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z459,Z4760,Z459,Z459⟩,⟨Z1471,Z5669,Z1471,Z1471⟩,⟨Z2541,Z6628,Z2541,Z2541⟩,⟨Z3559,Z7643,Z3559,Z3559⟩⟩,⟨⟨Z702,(R Z4920 u76 76),Z702,Z702⟩,⟨Z1788,(R Z5788 u124 124),Z1788,Z1788⟩,⟨Z2806,(R Z6813 u44 44),Z2806,Z2806⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4148,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1112 86),Z5147,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2047,(R Z6035 u82 82),Z2047,Z2047⟩,⟨(R u127 Z3162 127),Z7095,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4576,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1324,(R Z5535 u106 106),Z1324,Z1324⟩,⟨(R u110 Z2329 110),(R Z6432 u44 44),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3322,(R (R Z7247 u82 82) u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z506 u76 76),Z4823,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1513,Z5716,Z1513,Z1513⟩,⟨(R u52 (R u49 Z2597 49) 52),(R Z6684 u44 44),(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3617,(R Z7681 u44 44),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z735 15),(R Z4991 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u52 Z1828 52),(R Z5835 u124 124),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2855,(R Z6833 u94 94),Z2855,Z2855⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4348,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5178,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2109,Z6120,Z2109,Z2109⟩,⟨(R u110 Z3215 110),(R (R Z7121 u94 94) u104 104),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z353,(R Z4664 u106 106),Z353,Z353⟩,⟨(R u83 Z1381 83),(R Z5569 u106 106),(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6512 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R (R Z7276 u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z556 79),(R Z4861 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),Z5744,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,Z6735,Z2700,Z2700⟩,⟨Z3663,Z7735,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z755 79),(R Z5018 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,(R Z5855 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2953 113),(R Z6867 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3860⟩⟩,⟨⟨⟨Z174,(R Z4444 u106 106),Z174,Z174⟩,⟨Z1265,Z5465,Z1265,Z1265⟩,⟨Z2204,(R Z6184 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3251 127),(R Z7157 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z406,Z4728,Z406,Z406⟩,⟨Z1410,Z5613,Z1410,Z1410⟩,⟨(R u49 Z2510 49),(R Z6575 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3488,(R Z7573 u44 44),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z647 79),(R Z4892 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2750,(R (R Z6757 u82 82) u104 104),Z2750,Z2750⟩,⟨Z3701,Z7768,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5049 u76 76) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),Z5915,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2989,(R Z6909 u82 82),Z2989,Z2989⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3992,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5960,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨(R Z3013 u124 124),(R Z6960 u94 94),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4464 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1283 u81 81),(R Z5481 u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2218,(R Z6196 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3257 127),Z7172,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4740 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1421,Z5638,Z1421,Z1421⟩,⟨(R u113 Z2525 113),Z6597,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3508,(R Z7587 u94 94),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z659 79),Z4900,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1736,Z5775,Z1736,Z1736⟩,⟨(R (R Z2777 u22 22) u38 38),Z6781,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3710,(R Z7781 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4084 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u22 22),Z5128,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2024 u104 104),(R Z6004 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3094 u44 44),(R Z7041 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4536,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1300,Z5507,Z1300,Z1300⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6312,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3293 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z472,(R Z4766 u124 124),Z472,Z472⟩,⟨(R Z1494 u94 94),Z5698,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2546 49),(R Z6647 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,Z7651,Z3578,Z3578⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4964 u76 76) u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1808,(R Z5822 u106 106),Z1808,Z1808⟩,⟨(R u63 Z2824 63),Z6820,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4168,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1151 u19 19) u24 24),Z5154,(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨(R Z2052 u38 38),Z6071,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3175,(R Z7102 u44 44),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z309 15),Z4632,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5543,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u110 Z2377 110),Z6464,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3352,(R Z7256 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4848,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1525 u22 22),(R Z5730 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 (R u83 Z2636 83) 113),Z6713,(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3633,(R (R Z7692 u44 44) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z744 79),(R Z5004 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1846,(R Z5840 u106 106),Z1846,Z1846⟩,⟨(R u88 Z2900 88),(R Z6841 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3817⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z4384,(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5189,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2131 u106 106),Z6139,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3233 63),Z7129,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4684,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,Z5577,Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6539,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,(R (R Z7285 u44 44) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R Z587 u44 44),Z4867,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u88 Z1650 88),(R Z5750 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2712 49),(R Z6741 u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3680,Z7742,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R Z5033 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1897,(R Z5862 u124 124),Z1897,Z1897⟩,⟨Z2965,(R Z6876 u44 44),Z2965,Z2965⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4020,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 Z963 83),(R Z5095 u106 106),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z1980,(R Z5986 u94 94),Z1980,Z1980⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6982 u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z199 1),Z4484,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1288,(R Z5489 u106 106),Z1288,Z1288⟩,⟨Z2229,(R Z6204 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3263 127),(R Z7196 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4747 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5650 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2530 113),Z6607,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3521,(R Z7612 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z676,(R Z4907 u76 76),Z676,Z676⟩,⟨(R Z1762 u106 106),(R Z5781 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6788 u44 44),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3719,(R Z7803 u44 44),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,(R Z4104 u76 76),Z35,Z35⟩,⟨(R u86 Z1051 86),Z5137,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z6022,Z2029,Z2029⟩,⟨(R u63 Z3128 63),(R Z7047 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4547 u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1304,Z5521,Z1304,Z1304⟩,⟨(R Z2316 u46 46),Z6343,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3300 127),(R Z7237 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z480,(R Z4811 u124 124),Z480,Z480⟩,⟨Z1501,(R Z5707 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2550 49),(R Z6656 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3595,(R Z7662 u44 44),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z727 15),(R Z4976 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1817,Z5828,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6824 u44 44),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4184 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z5168,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2083,(R Z6083 u44 44),Z2083,Z2083⟩,⟨Z3199,Z7110,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z335 79),(R Z4644 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1366 u19 19),Z5548,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6492,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨Z3378,(R Z7264 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z519 15),Z4853,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5736 u106 106) u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 Z2658 52),(R Z6720 u94 94),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3641,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u79 Z748 79),(R Z5009 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5847 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2921 49),(R Z6849 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4409,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1235,Z5420,Z1235,Z1235⟩,⟨Z2144,Z6148,Z2144,Z2144⟩,⟨(R u63 Z3239 63),Z7136,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z378 u24 24),Z4700,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u20 Z1403 20),Z5583,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6548,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3456,Z7426,Z3456,Z3456⟩⟩,⟨⟨(R Z591 u44 44),Z4880,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5762,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),Z6747,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3689,(R (R Z7749 u44 44) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5039 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),(R Z5866 u124 124),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2976,(R Z6890 u94 94),Z2976,Z2976⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4036,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u83 (R Z967 u81 81) 83) u84 84),Z5104,(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R u83 (R Z967 u81 81) 83) u84 84)⟩,⟨Z1993,Z5992,Z1993,Z1993⟩,⟨(R u63 Z3036 63),(R Z6996 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4500,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R Z5493 u106 106),Z1292,Z1292⟩,⟨Z2240,(R Z6211 u82 82),Z2240,Z2240⟩,⟨(R u63 Z3268 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4756,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1452,Z5660,Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6623,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R (R Z7636 u94 94) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R Z695 u46 46),(R Z4917 u76 76),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1782,Z5785,Z1782,Z1782⟩,⟨(R u86 Z2797 86),Z6810,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3735,(R Z7822 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1075 u81 81),Z5144,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2038,Z6028,Z2038,Z2038⟩,⟨(R u127 Z3152 127),Z7070,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),(R Z4564 u106 106),(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1308,Z5531,Z1308,Z1308⟩,⟨(R u110 Z2326 110),Z6420,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3319,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z485,Z4818,Z485,Z485⟩,⟨Z1507,Z5713,Z1507,Z1507⟩,⟨(R u113 Z2575 113),Z6671,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3614,(R Z7673 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z732 15),(R Z4986 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,Z5832,Z1822,Z1822⟩,⟨(R u127 Z2849 127),(R Z6830 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4340,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u83 Z1167 83),(R Z5175 u106 106),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨Z2104,Z6100,Z2104,Z2104⟩,⟨(R u110 Z3209 110),Z7116,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4660 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u83 Z1375 83),Z5563,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z6504 u94 94),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3395,(R Z7271 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z550 79),(R Z4857 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5740,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u20 Z2666 20) 52),Z6729,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3647,(R (R Z7726 u44 44) u94 94),Z3647,Z3647⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5014 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5852 u106 106) u124 124),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2946 113),Z6861,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4424,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1260,Z5454,Z1260,Z1260⟩,⟨(R (R Z2157 u44 44) u46 46),Z6167,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 Z3248 127),(R Z7147 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4716 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1407,(R Z5606 u124 124),Z1407,Z1407⟩,⟨(R u110 Z2492 110),Z6567,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3463,(R Z7448 u44 44),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z634 15),(R Z4886 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5766 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2743 113),(R Z6754 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3694,Z7758,Z3694,Z3694⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5045 u76 76) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1956 102),Z5870,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2981,(R Z6904 u82 82),Z2981,Z2981⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4064 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z5112,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2015,Z5999,Z2015,Z2015⟩,⟨(R u127 Z3061 127),Z7015,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4516,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1296,(R Z5501 u124 124),Z1296,Z1296⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6227 u82 82),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3272 63),(R Z7226 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z463,(R Z4761 u106 106),Z463,Z463⟩,⟨Z1490,Z5671,Z1490,Z1490⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6631 u104 104),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3560,(R Z7645 u104 104),Z3560,Z3560⟩⟩,⟨⟨(R u110 Z704 110),(R Z4952 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1789,(R Z5818 u106 106),Z1789,Z1789⟩,⟨(R u63 Z2814 63),Z6816,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4151,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5149,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2048,(R Z6036 u82 82),Z2048,Z2048⟩,⟨(R u127 Z3163 127),(R Z7096 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z300,(R Z4584 u124 124),Z300,Z300⟩,⟨Z1330,Z5538,Z1330,Z1330⟩,⟨(R u110 Z2330 110),Z6443,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3324,(R (R Z7250 u82 82) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4824 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1516,(R Z5725 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2632 113),(R Z6687 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3618,Z7687,Z3618,Z3618⟩⟩,⟨⟨(R u15 Z737 15),(R Z4998 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u52 Z1830 52),Z5836,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2859,(R (R Z6834 u44 44) u94 94),Z2859,Z2859⟩,Z3810⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4356,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5179,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2121,(R Z6128 u94 94),Z2121,Z2121⟩,⟨(R u110 Z3217 110),(R (R Z7123 u44 44) u94 94),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z354,(R (R Z4668 u106 106) u124 124),Z354,Z354⟩,⟨(R u83 Z1382 83),(R (R Z5570 u106 106) u124 124),(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6516 u44 44) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R (R Z7277 u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z557 79),Z4863,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,(R Z5745 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2701 49),Z6736,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3665,(R Z7736 u44 44),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5019 u76 76) u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1892 u38 38),Z5856,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6868 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3861⟩⟩,⟨⟨⟨Z180,Z4448,Z180,Z180⟩,⟨Z1268,(R Z5466 u106 106),Z1268,Z1268⟩,⟨Z2205,(R Z6186 u82 82),Z2205,Z2205⟩,⟨(R u127 Z3252 127),(R Z7158 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4732 u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1411 20),Z5614,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2514 49),(R Z6576 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7577,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z648 79),Z4894,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,(R Z5770 u106 106),Z1712,Z1712⟩,⟨Z2753,(R Z6758 u82 82),Z2753,Z2753⟩,⟨Z3703,(R Z7769 u104 104),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z794 79),(R Z5051 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),Z5954,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2990,(R (R Z6910 u82 82) u104 104),Z2990,Z2990⟩,(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z889 u22 22),(R (R Z5056 u76 76) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5963 u82 82),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6972,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4468,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1285 u81 81),Z5485,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2219,(R Z6199 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3259 127),(R Z7190 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4741 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5643,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z6599,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3510,(R Z7590 u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z660 79),(R Z4901 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1737 u38 38),Z5776,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6782 u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3715,Z7786,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4092 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),Z5134,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2025 u104 104),Z6008,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3124,(R (R Z7042 u82 82) u94 94),Z3124,Z3124⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4540,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1301,(R Z5508 u124 124),Z1301,Z1301⟩,⟨Z2295,(R Z6323 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3294 127),(R Z7232 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z474,Z4767,Z474,Z474⟩,⟨(R Z1495 u94 94),Z5704,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2547 49),(R Z6651 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3579,(R Z7653 u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u110 Z715 110),(R Z4968 u76 76),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1813,Z5823,Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z6821,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4172,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R Z5155 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2053 u38 38),(R Z6075 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3177,Z7106,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z320 15),Z4636,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5544 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u110 Z2378 110),(R Z6467 u104 104),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3359,(R (R Z7258 u82 82) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z512,Z4849,Z512,Z512⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5731,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u20 Z2654 20) 52),(R Z6714 u82 82),(R u52 (R u20 Z2654 20) 52),(R u52 (R u20 Z2654 20) 52)⟩,⟨Z3635,(R Z7696 u94 94),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5005 u76 76) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1848,(R Z5843 u106 106),Z1848,Z1848⟩,⟨(R (R Z2906 u104 104) u116 116),Z6842,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4396 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5190 u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2133 u106 106),Z6140,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3235 63),(R Z7130 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z375,(R Z4688 u124 124),Z375,Z375⟩,⟨(R u20 Z1399 20),(R Z5579 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6540,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,(R (R Z7286 u44 44) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z588 u44 44),Z4877,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u88 Z1652 88),Z5751,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2713 49),Z6742,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3682,(R Z7743 u44 44),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5034 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1899 102),Z5863,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2966,(R Z6877 u44 44),Z2966,Z2966⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4024 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u83 (R Z964 u81 81) 83) u84 84),Z5099,(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R u83 (R Z964 u81 81) 83) u84 84)⟩,⟨Z1983,(R Z5988 u94 94),Z1983,Z1983⟩,⟨Z3018,(R Z6991 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z200 1),(R Z4488 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1289,(R Z5490 u106 106),Z1289,Z1289⟩,⟨Z2236,(R (R Z6205 u82 82) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3265 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4748 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5653,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2531 113),Z6608,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3524,(R Z7617 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z688,(R Z4909 u76 76),Z688,Z688⟩,⟨Z1765,Z5782,Z1765,Z1765⟩,⟨(R u102 Z2793 102),Z6806,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3722,Z7807,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4108 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),Z5138,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2035,Z6023,Z2035,Z2035⟩,⟨(R u63 Z3136 63),(R (R Z7048 u44 44) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4548 u124 124),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1305,Z5522,Z1305,Z1305⟩,⟨(R Z2317 u46 46),Z6348,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3316 u124 124),(R (R Z7238 u82 82) u94 94),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z481,Z4813,Z481,Z481⟩,⟨Z1503,Z5709,Z1503,Z1503⟩,⟨(R u49 Z2551 49),Z6667,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3601,(R (R Z7668 u44 44) u104 104),Z3601,Z3601⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4977 u76 76) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨(R u127 Z2841 127),Z6827,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3767⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4188,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),Z5169,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2084,(R Z6084 u44 44),Z2084,Z2084⟩,⟨(R Z3200 u46 46),(R Z7111 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z340 79),Z4648,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u83 Z1369 83),(R Z5549 u124 124),(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6495 u94 94),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3380,(R (R Z7265 u82 82) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z525 15),Z4854,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5737 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u20 Z2662 20) 52),Z6721,(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,⟨Z3642,(R (R Z7717 u94 94) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5010 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1866 u104 104),(R Z5849 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6851 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4411,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1256,(R Z5429 u124 124),Z1256,Z1256⟩,⟨Z2145,(R Z6151 u44 44),Z2145,Z2145⟩,⟨(R u63 Z3241 63),Z7139,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4704 u124 124),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1404,(R Z5584 u124 124),Z1404,Z1404⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6551 u44 44),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3458,(R Z7427 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z4881 u124 124),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5763,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6751 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3690,(R Z7752 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,Z5867,Z1911,Z1911⟩,⟨Z2977,Z6891,Z2977,Z2977⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4044 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u83 (R Z969 u81 81) 83),Z5105,(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z1999,Z5994,Z1999,Z1999⟩,⟨(R u63 Z3037 63),Z7000,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4504,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,Z5496,Z1293,Z1293⟩,⟨Z2241,(R Z6212 u82 82),Z2241,Z2241⟩,⟨(R u63 Z3269 63),(R Z7221 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1456,(R Z5661 u124 124),Z1456,Z1456⟩,⟨(R u113 Z2537 113),Z6625,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R (R Z7638 u44 44) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R Z696 u46 46),(R Z4918 u76 76),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1786,(R Z5786 u124 124),Z1786,Z1786⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6811 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3737,(R (R Z7826 u44 44) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4136,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5145,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2039,Z6031,Z2039,Z2039⟩,⟨(R u127 Z3153 127),(R Z7071 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4568,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1317,Z5532,Z1317,Z1317⟩,⟨(R u110 Z2327 110),(R Z6423 u104 104),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3320,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z491,(R Z4819 u106 106),Z491,Z491⟩,⟨Z1510,Z5714,Z1510,Z1510⟩,⟨(R (R Z2593 u82 82) u116 116),Z6672,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3615,Z7677,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z733 15),(R Z4988 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u52 Z1824 52),(R Z5833 u124 124),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u127 Z2850 127),(R Z6831 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4341 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u83 Z1168 83),(R (R Z5176 u106 106) u124 124),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨Z2105,(R Z6104 u82 82),Z2105,Z2105⟩,⟨(R u110 Z3211 110),Z7117,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4661 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u83 Z1376 83),(R Z5564 u124 124),(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2401,(R (R Z6507 u94 94) u104 104),Z2401,Z2401⟩,⟨Z3397,(R (R Z7272 u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z551 79),Z4858,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,(R Z5741 u124 124),Z1606,Z1606⟩,⟨(R u52 (R u20 Z2667 20) 52),Z6730,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3649,(R Z7732 u94 94),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z753 79),(R Z5016 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5853,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),(R Z6863 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4428,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1262,(R Z5457 u106 106),Z1262,Z1262⟩,⟨(R (R Z2159 u44 44) u46 46),Z6168,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3249 127),Z7151,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4720,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u20 Z1408 20),Z5609,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u110 Z2493 110),Z6568,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3465,Z7478,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4887 u106 106) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5767,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2744 113),(R Z6755 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3696,(R Z7761 u44 44),Z3696,Z3696⟩⟩,⟨⟨(R u79 Z788 79),(R Z5047 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1957 102),(R Z5872 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2984,(R Z6905 u82 82),Z2984,Z2984⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4072 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z990 20) 52),(R Z5113 u124 124),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z2016,Z6000,Z2016,Z2016⟩,⟨(R u127 Z3062 127),(R (R Z7017 u44 44) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4524,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1297,Z5503,Z1297,Z1297⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6228 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3273 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z465,Z4762,Z465,Z465⟩,⟨Z1491,(R Z5689 u106 106),Z1491,Z1491⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6632 u104 104),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3561,Z7646,Z3561,Z3561⟩⟩,⟨⟨(R u110 Z706 110),(R Z4956 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1796,(R Z5819 u106 106),Z1796,Z1796⟩,⟨(R u63 Z2815 63),Z6817,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4152,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5150 u106 106),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2049,Z6043,Z2049,Z2049⟩,⟨(R u127 Z3164 127),Z7097,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4588,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5539,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2340,Z6444,Z2340,Z2340⟩,⟨Z3325,(R Z7251 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4825,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1519,Z5727,Z1519,Z1519⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6688 u44 44),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3619,(R Z7688 u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5000 u76 76) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1831,(R Z5837 u124 124),Z1831,Z1831⟩,⟨(R u52 Z2871 52),(R Z6837 u94 94),(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4360,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5183,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2122,Z6131,Z2122,Z2122⟩,⟨(R u110 Z3220 110),(R Z7126 u94 94),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z357,(R Z4672 u106 106),Z357,Z357⟩,⟨Z1390,(R Z5571 u106 106),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6532 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,(R (R Z7278 u44 44) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z567,Z4864,Z567,Z567⟩,⟨(R Z1630 u24 24),Z5747,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2705 49),(R Z6737 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3666,Z7739,Z3666,Z3666⟩⟩,⟨⟨(R u15 Z759 15),(R Z5020 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1893 u38 38),Z5857,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2956 113),(R Z6869 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4452,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1273,Z5469,Z1273,Z1273⟩,⟨(R Z2212 u44 44),(R (R Z6189 u82 82) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3253 127),Z7162,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4733 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1412 20),Z5628,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2518 49),(R Z6583 u44 44),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3493,(R Z7578 u94 94),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z656 79),(R Z4896 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1733 u38 38),(R Z5771 u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2774 u38 38),(R (R Z6759 u44 44) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3704,Z7775,Z3704,Z3704⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5052 u76 76) u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5955,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2998,(R Z6911 u82 82),Z2998,Z2998⟩,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4004,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u83 Z960 83),Z5088,(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1977,(R Z5964 u82 82),Z1977,Z1977⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6975 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4472,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1286 u81 81),(R Z5486 u124 124),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2223,(R Z6200 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3260 127),(R (R Z7191 u82 82) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5644,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6600,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3512,(R Z7592 u44 44),Z3512,Z3512⟩⟩,⟨⟨Z669,(R Z4903 u124 124),Z669,Z669⟩,⟨(R u102 Z1750 102),Z5779,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6783,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3716,(R Z7797 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4096 u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z5135,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6011 u44 44),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3126 63),(R Z7043 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4544,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1302,Z5517,Z1302,Z1302⟩,⟨Z2312,(R Z6331 u44 44),Z2312,Z2312⟩,⟨(R u127 Z3298 127),(R (R Z7233 u44 44) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z475,(R Z4806 u106 106),Z475,Z475⟩,⟨(R Z1496 u94 94),(R Z5705 u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2548 49),(R Z6652 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3589,(R Z7655 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z718 u94 94),(R Z4969 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1814,Z5824,Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6822 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4176,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1154 u19 19) u24 24),Z5156,(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨(R Z2054 u38 38),Z6079,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3195,(R Z7107 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z328 79),Z4637,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,Z5546,Z1341,Z1341⟩,⟨(R u110 (R u102 Z2382 102) 110),(R Z6474 u44 44),(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3372,(R (R Z7260 u44 44) u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z517 15),Z4851,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u20 Z2656 20) 52),Z6718,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3637,(R (R Z7698 u94 94) u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z746 79),(R Z5007 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1853,(R Z5844 u106 106),Z1853,Z1853⟩,⟨Z2912,(R Z6843 u44 44),Z2912,Z2912⟩,Z3829⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4400,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R u88 Z1228 88),Z5191,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2134 u106 106),(R Z6143 u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3237 63),Z7131,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4692,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1401,Z5581,Z1401,Z1401⟩,⟨Z2454,(R Z6543 u104 104),Z2454,Z2454⟩,⟨Z3452,(R Z7292 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R Z589 u44 44),Z4878,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1655 u94 94),(R Z5752 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2719 49),(R Z6743 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3684,Z7747,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5037 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1900 102),(R Z5864 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2968,(R Z6884 u82 82),Z2968,Z2968⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4028,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u83 (R Z965 u81 81) 83) u84 84),(R Z5100 u124 124),(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R u83 (R Z965 u81 81) 83) u84 84)⟩,⟨Z1984,Z5990,Z1984,Z1984⟩,⟨(R u63 Z3024 63),(R Z6994 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4492,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1290,(R Z5491 u106 106),Z1290,Z1290⟩,⟨Z2237,(R (R Z6207 u82 82) u104 104),Z2237,Z2237⟩,⟨(R u63 Z3266 63),(R Z7215 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4749 u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5655,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2532 113),(R Z6611 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3525,(R Z7626 u44 44),Z3525,Z3525⟩⟩,⟨⟨(R Z693 u46 46),(R Z4910 u76 76),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1770,Z5783,Z1770,Z1770⟩,⟨(R u86 Z2794 86),(R Z6807 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3724,(R Z7811 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4116 u76 76) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),Z5140,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2036,Z6024,Z2036,Z2036⟩,⟨(R u63 Z3140 63),(R Z7051 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4552,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1306,Z5529,Z1306,Z1306⟩,⟨(R Z2318 u46 46),(R Z6408 u94 94),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3317,(R (R Z7239 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z482,Z4815,Z482,Z482⟩,⟨Z1504,(R Z5710 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z6668,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3602,(R Z7671 u104 104),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z730 15),(R Z4978 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1819,(R Z5830 u124 124),Z1819,Z1819⟩,⟨(R u127 Z2846 127),Z6828,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3769⟩⟩,⟨⟨⟨Z88,Z4320,Z88,Z88⟩,⟨(R u88 (R u83 Z1161 83) 88),(R Z5170 u124 124),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2089,Z6095,Z2089,Z2089⟩,⟨(R Z3201 u46 46),Z7112,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4652 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z5550,Z1370,Z1370⟩,⟨(R u110 Z2390 110),(R Z6496 u94 94),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3392,(R (R Z7267 u44 44) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z530 15),Z4855,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5738,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u52 Z2664 52),(R Z6724 u104 104),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3644,(R Z7722 u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z750 79),(R Z5011 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5850 u106 106) u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2940 113),(R Z6856 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4416 u124 124),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1257,Z5430,Z1257,Z1257⟩,⟨Z2146,Z6163,Z2146,Z2146⟩,⟨(R u63 Z3242 63),Z7144,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4708,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u20 Z1405 20),Z5585,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2478 u46 46),(R Z6552 u44 44),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3460,(R Z7429 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z621 15),Z4882,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5764,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6752 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3691,(R Z7753 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u15 Z768 15),(R Z5042 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R Z5868 u124 124),Z1923,Z1923⟩,⟨Z2978,Z6895,Z2978,Z2978⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4048,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),(R Z5108 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2001,Z5995,Z2001,Z2001⟩,⟨(R u127 Z3056 127),(R Z7002 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4508 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,(R Z5497 u124 124),Z1294,Z1294⟩,⟨Z2273,(R (R Z6215 u44 44) u82 82),Z2273,Z2273⟩,⟨(R u63 Z3270 63),(R (R Z7222 u44 44) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z455,Z4758,Z455,Z455⟩,⟨Z1470,Z5662,Z1470,Z1470⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6627,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3557,(R Z7642 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4919 u76 76) u124 124),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1787,Z5787,Z1787,Z1787⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6812,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3739,(R Z7836 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4140,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5146 u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2040,Z6032,Z2040,Z2040⟩,⟨(R u127 Z3154 127),Z7081,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4572,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1318,Z5534,Z1318,Z1318⟩,⟨(R u110 Z2328 110),(R Z6431 u44 44),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3321,(R (R Z7246 u82 82) u94 94),Z3321,Z3321⟩⟩,⟨⟨Z502,Z4822,Z502,Z502⟩,⟨Z1512,(R Z5715 u124 124),Z1512,Z1512⟩,⟨Z2594,(R Z6683 u44 44),Z2594,Z2594⟩,⟨Z3616,(R Z7680 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4989 u76 76) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1825,Z5834,Z1825,Z1825⟩,⟨(R u127 Z2852 127),(R (R Z6832 u94 94) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4344 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u83 Z1174 83),(R Z5177 u106 106),(R u83 Z1174 83),(R u83 Z1174 83)⟩,⟨Z2107,Z6112,Z2107,Z2107⟩,⟨Z3214,(R Z7118 u94 94),Z3214,Z3214⟩⟩,⟨⟨Z349,(R Z4663 u106 106),Z349,Z349⟩,⟨Z1377,(R Z5568 u106 106),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6508 u94 94) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z555 79),Z4860,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),Z5743,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 Z2668 52),(R Z6731 u82 82),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3661,(R Z7734 u104 104),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z754 79),(R Z5017 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R (R Z6864 u44 44) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3859⟩⟩,⟨⟨⟨Z163,Z4440,Z163,Z163⟩,⟨Z1264,(R Z5462 u124 124),Z1264,Z1264⟩,⟨Z2189,(R Z6176 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3250 127),(R Z7152 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4724 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u20 Z1409 20),Z5612,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2505 u104 104),Z6571,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R Z7567 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z646 79),(R Z4888 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6756 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3697,(R Z7762 u44 44),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z792 79),(R Z5048 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R Z5886 u82 82),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2987,(R (R Z6906 u82 82) u94 94),Z2987,Z2987⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4076 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 (R Z991 u19 19) 20) u24 24),Z5114,(R (R u20 (R Z991 u19 19) 20) u24 24),(R (R u20 (R Z991 u19 19) 20) u24 24)⟩,⟨Z2019,(R Z6002 u104 104),Z2019,Z2019⟩,⟨(R u127 Z3063 127),Z7026,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z244,(R Z4528 u106 106),Z244,Z244⟩,⟨Z1298,(R Z5504 u124 124),Z1298,Z1298⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6231 u82 82),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u63 Z3274 63),(R Z7228 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z470,Z4764,Z470,Z470⟩,⟨Z1492,(R Z5690 u106 106),Z1492,Z1492⟩,⟨(R u52 (R u49 Z2544 49) 52),(R (R Z6635 u44 44) u104 104),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3572,(R Z7647 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z708,(R (R Z4959 u76 76) u106 106),Z708,Z708⟩,⟨Z1798,(R Z5820 u106 106),Z1798,Z1798⟩,⟨(R u63 Z2820 63),(R Z6818 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,Z5152,Z1129,Z1129⟩,⟨Z2050,Z6063,Z2050,Z2050⟩,⟨(R u127 Z3165 127),Z7099,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4624 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5540 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3326,(R (R Z7252 u44 44) u82 82),Z3326,Z3326⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4836 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1521 u22 22),Z5728,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2634 113),Z6711,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3620,(R (R Z7690 u94 94) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z742 79),(R Z5001 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u52 Z1834 52),(R Z5838 u106 106),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2883 u24 24),(R Z6838 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3813⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),(R Z4364 u124 124),(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨(R u88 Z1218 88),Z5184,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2125,Z6132,Z2125,Z2125⟩,⟨(R Z3225 u94 94),(R Z7127 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z364,Z4676,Z364,Z364⟩,⟨Z1394,Z5574,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6535,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,(R Z7281 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z576,Z4865,Z576,Z576⟩,⟨(R Z1631 u24 24),(R Z5748 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),Z6738,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3668,Z7740,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),(R Z5031 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1894 u38 38),(R Z5858 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),Z6872,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4456,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1274,Z5470,Z1274,Z1274⟩,⟨(R Z2214 u44 44),(R (R Z6192 u82 82) u94 94),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7165 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4737 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,Z5629,Z1413,Z1413⟩,⟨(R u49 Z2521 49),(R Z6584 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3495,(R (R Z7581 u94 94) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z657 79),Z4898,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1734 u38 38),(R (R Z5772 u106 106) u124 124),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2775 u22 22),(R Z6762 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R Z7776 u104 104),Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z5956,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z3009,(R (R Z6912 u44 44) u82 82),Z3009,Z3009⟩,(R Z3976 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26439 ok26439)
