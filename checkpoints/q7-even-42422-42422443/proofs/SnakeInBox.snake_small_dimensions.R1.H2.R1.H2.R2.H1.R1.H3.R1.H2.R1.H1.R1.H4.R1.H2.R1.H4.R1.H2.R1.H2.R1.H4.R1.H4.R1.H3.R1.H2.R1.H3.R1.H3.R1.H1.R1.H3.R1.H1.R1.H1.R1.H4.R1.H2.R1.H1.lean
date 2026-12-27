import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s30817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 57349) (lf 57349)) (node (lf 11142328850567594819598) (lf 981897974504865816) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 12818939916) (lf 1695823) (lf 1695823)) (node (lf 8121131093) (lf 7231970447087142141994) (lf 8121131093) (lf 8121131093))) (node (node (lf 42333143965709) (lf 918834390481076278) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136281) (lf 9298140883638609985564) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116164807) (lf 134155384815724) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 111057923014730) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 7379400270195359711248) (lf 14429642899) (lf 14429642899)) (node (lf 11806208975238779568160) (lf 7527136373262611120182) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8389369941) (lf 118756651761676) (lf 8389369941) (lf 8389369941)) (lf 3162371)) (node (node (lf 1826967) (lf 9150666003643397701648) (lf 1826967) (lf 1826967)) (node (lf 57730333745221) (lf 9298086864632337252424) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196222757368004680) (lf 11946229810) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195205))) (node (node (node (lf 1335443) (lf 981874338628845584) (lf 1335443) (lf 1335443)) (node (lf 1974465) (lf 819740897712635932) (lf 1974465) (lf 1974465)) (node (lf 925775) (lf 14966816828) (lf 925775) (lf 925775)) (node (lf 7986667575) (lf 882806689014251576) (lf 7986667575) (lf 7986667575))) (node (node (lf 918820095555379338) (lf 927847087293972544) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 103916399583387) (lf 963875879145439276) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426882073) (lf 14496235528) (lf 66526426882073) (lf 66526426882073)) (lf 141304224719069)) (node (node (lf 6107389979) (lf 1116971880478507024) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 1135007169977679926) (lf 1614019) (lf 1614019)) (node (lf 1827035) (lf 828739304498331660) (lf 1827035) (lf 1827035)) (lf 3244301)) (node (node (lf 12953329809) (lf 113254932512792) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385855918146) (lf 8043708269816829296716) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 115461338054716) (lf 68727060930605) (lf 68727060930605)) (lf 3342667))) (node (node (node (lf 4764803079) (lf 131952334995480) (lf 4764803079) (lf 4764803079)) (node (lf 7852204083) (lf 9297996768450533867548) (lf 7852204083) (lf 7852204083)) (node (lf 133605361377491) (lf 1564780) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943320) (lf 8117477222917199183932) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 7600842263877932630150) (lf 1080976071694614604) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 113255335444524) (lf 8389107771) (lf 8389107771)) (node (lf 136354006221000) (lf 891820483057057800) (lf 136354006221000) (lf 136354006221000)) (lf 2105591)) (node (node (lf 103914386186381) (lf 7600923328666862616592) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026930679425286276) (lf 900825484228100160) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925351) (lf 76973062553612) (lf 1925351) (lf 1925351)) (lf 3162411)) (node (node (lf 15503646887) (lf 1080963973643681816) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 963883575726997582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 13288439878) (lf 16175194319) (lf 16175194319)) (lf 3490145))) (node (node (node (lf 2885804043) (lf 105564055535660) (lf 2885804043) (lf 2885804043)) (node (lf 101717107859607) (lf 7896125283639350624284) (lf 101717107859607) (lf 101717107859607)) (node (lf 7852466261) (lf 1004421477313478724) (lf 7852466261) (lf 7852466261)) (node (lf 1153058410315055288) (lf 9002956971651933814852) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013756563) (lf 79167790186512) (lf 12013756563) (lf 12013756563)) (node (lf 139100906021021) (lf 864786791604420654) (lf 139100906021021) (lf 139100906021021)) (node (lf 8191345281055680184474) (lf 118754235842568) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067569)) (node (node (lf 221207) (lf 8043699229632225706000) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 1135012667535818816) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16376438980) (lf 103365502009386) (lf 16376438980) (lf 16376438980)) (lf 3522871)) (node (node (lf 1053937981793255562) (lf 927851479636181016) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755149) (lf 9150666042126304673878) (lf 6241755149) (lf 6241755149)) (node (lf 7852679219) (lf 14764834908) (lf 7852679219) (lf 7852679219)) (lf 3260781)))) (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 11745419407) (lf 117653516222488) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 122604942622732) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 909820590465564714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 81000834017446539126980612) (lf 864793393975787578) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 66524816023577) (lf 900815587817930796) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191327264458147414166) (lf 990868890009567240) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329366109) (lf 990907373722501202) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 8855139796094808195088) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806492703664705568800) (lf 9150449851752004452406) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8389369885) (lf 134149814779916) (lf 8389369885) (lf 8389369885)) (lf 3293443)) (node (node (lf 2214830105) (lf 819740897712504856) (lf 2214830105) (lf 2214830105)) (node (lf 5973286921) (lf 1117002666804412488) (lf 5973286921) (lf 5973286921)) (node (lf 7315742795) (lf 107764488110136) (lf 7315742795) (lf 7315742795)) (lf 3342661))) (node (node (node (lf 872488965) (lf 1134996725959720976) (lf 872488965) (lf 872488965)) (node (lf 3959873587) (lf 918820090991181852) (lf 3959873587) (lf 3959873587)) (node (lf 925773) (lf 13289119814) (lf 925773) (lf 925773)) (node (lf 16712130743) (lf 909828287046959160) (lf 16712130743) (lf 16712130743))) (node (node (lf 3154255887) (lf 1116998271643877440) (lf 3154255887) (lf 3154255887)) (node (lf 138001260044443) (lf 918844280247222316) (lf 138001260044443) (lf 138001260044443)) (node (lf 66526426865737) (lf 16375513096) (lf 66526426865737) (lf 66526426865737)) (lf 1153060609606975708)) (node (node (lf 14698127515) (lf 7600842263873569800208) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 9298023806540972556346) (lf 1613893) (lf 1613893)) (node (lf 1056857) (lf 8117450174931155845132) (lf 1056857) (lf 1056857)) (lf 3277077)) (node (node (lf 417827) (lf 136347495268376) (lf 417827) (lf 417827)) (node (lf 129206509478091) (lf 963882476215369804) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016824881924623630630988) (lf 12617351228) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3227987))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 499769) (lf 864776895999770652) (lf 499769) (lf 499769)) (node (lf 981902380672499858) (lf 909832139498405930) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955257345633878072) (lf 9002983988851651575868) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 2214731785) (lf 119857706909780) (lf 2214731785) (lf 2214731785)) (node (lf 4362575917) (lf 117653516222508) (lf 4362575917) (lf 4362575917)) (node (lf 67626206978131) (lf 107759387836424) (lf 67626206978131) (lf 67626206978131)) (lf 2056439)) (node (node (lf 121506840682637) (lf 9298023783451228373008) (lf 121506840682637) (lf 121506840682637)) (node (lf 56629748359175) (lf 7600977398250670227520) (lf 56629748359175) (lf 56629748359175)) (node (lf 1925283) (lf 103365233573926) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 1507494) (lf 102260219002904) (lf 1507494) (lf 1507494)) (node (lf 7315497035) (lf 1135020364117213262) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 13556875338) (lf 16040911055) (lf 16040911055)) (lf 3195235))) (node (node (node (lf 10403029131) (lf 10939433004) (lf 10403029131) (lf 10403029131)) (node (lf 135801968320663) (lf 9298077833243826683932) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852433477) (lf 1004418178912763974) (lf 7852433477) (lf 7852433477)) (node (lf 8389615675) (lf 9002983993249698086980) (lf 8389615675) (lf 8389615675))) (node (node (lf 204819) (lf 864770297587499024) (lf 204819) (lf 204819)) (node (lf 1135012671898730652) (lf 8855355985369596788782) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1810525) (lf 7248609288) (lf 1810525) (lf 1810525)) (lf 1056889)) (node (node (lf 10551816850932691550222) (lf 927820693713305616) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4899528773) (lf 9298239982621621616704) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 118758665027626) (lf 7047274567) (lf 7047274567)) (lf 3473723)) (node (node (lf 59927477723179) (lf 1080973869248479256) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551661581) (lf 9298276037806919712880) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 16375513196) (lf 16846332147) (lf 16846332147)) (lf 3277173)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 131403384971431) (lf 138546787287064) (lf 131403384971431) (lf 131403384971431)) (node (lf 999912930287337614) (lf 12819185706) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136355885498596) (lf 7969840217733447778360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 112709673787531) (lf 102265520816186) (lf 112709673787531) (lf 112709673787531)) (node (lf 16711688377) (lf 900822184887795756) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 11408850952) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672658419804) (lf 990910672525819992) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3825410057) (lf 837748699420786704) (lf 3825410057) (lf 3825410057)) (node (lf 17248559293) (lf 9150485880549023481910) (lf 17248559293) (lf 17248559293)) (node (lf 121510733389981) (lf 747674511205515276) (lf 121510733389981) (lf 121510733389981)) (lf 3178761)) (node (node (lf 2214797329) (lf 85767544340504) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303684) (lf 9298122893429356281928) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943787) (lf 118759604551736) (lf 16040943787) (lf 16040943787)) (lf 3260743))) (node (node (node (lf 4630618117) (lf 95668450738200) (lf 4630618117) (lf 4630618117)) (node (lf 133603213598867) (lf 981870486713892892) (lf 133603213598867) (lf 133603213598867)) (node (lf 598033) (lf 14966997074) (lf 598033) (lf 598033)) (node (lf 16577781943) (lf 9003002001051137835064) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956871) (lf 109962102210632) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150619963546) (lf 1080973869248479276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 945857082320945160) (lf 5973286937) (lf 5973286937)) (lf 1139548161054572732)) (node (node (lf 14698111115) (lf 7084369458605781860368) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 9150503897146556252218) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 7969903243938975268876) (lf 876647) (lf 876647)) (lf 3391773)) (node (node (lf 1368103) (lf 1116988373152940056) (lf 1368103) (lf 1368103)) (node (lf 129207314800843) (lf 1135019264605585484) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623227781164) (lf 120959433146436) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3490135))) (node (node (node (lf 9739988966106397196292) (lf 927831143905607708) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1387172460931514418) (lf 7527172387765978988572) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 51133264076883) (lf 122607492759602) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956283609) (lf 891820485338775620) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 87970662170764) (lf 1080983768276009050) (lf 87970662170764) (lf 87970662170764)) (node (lf 68723839311917) (lf 138546787287084) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733439179) (lf 108858631045128) (lf 121510733439179) (lf 121510733439179)) (lf 2023663)) (node (node (lf 990879889489084556) (lf 7896107262643771342864) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007486189767) (lf 9298077853035035983936) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 115459861659686) (lf 1876069) (lf 1876069)) (lf 3408175)) (node (node (lf 90068884532266470469812234) (lf 918839882200645656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 42336231399437) (lf 9298239990318203011150) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974385) (lf 14093713490) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 13624270987) (lf 136350381572140) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 9150512887853136592924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617969311018801217558) (lf 122609103372362) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599003) (lf 107759388131396) (lf 16980599003) (lf 16980599003))) (node (node (lf 696345) (lf 79170474541072) (lf 696345) (lf 696345)) (node (lf 516155) (lf 963865983540953134) (lf 516155) (lf 516155)) (node (lf 6241869853) (lf 93467883945996) (lf 6241869853) (lf 6241869853)) (lf 1056833)) (node (node (lf 1564833) (lf 9298086833846011674640) (lf 1564833) (lf 1564833)) (node (lf 5973286983) (lf 8043699260418551283784) (lf 5973286983) (lf 5973286983)) (node (lf 16040911015) (lf 134151828045866) (lf 16040911015) (lf 16040911015)) (lf 3375425)) (node (node (lf 1351139265865949226) (lf 112155823800344) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 121509793849485) (lf 122608163454984) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 9002893904764476096550) (lf 16577880243) (lf 16577880243)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 864780748316999696) (lf 1204359) (lf 1204359)) (node (lf 1433745) (lf 1135026961187029016) (lf 1433745) (lf 1433745)) (node (lf 647245) (lf 12348547128) (lf 647245) (lf 647245)) (node (lf 8121147507) (lf 9002857885863061717048) (lf 8121147507) (lf 8121147507))) (node (node (lf 112710479126669) (lf 1116994973108994106) (lf 112710479126669) (lf 112710479126669)) (node (lf 94905178124558541550600218) (lf 900825483422728236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973401673) (lf 13153894408) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 134148204101736) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054252200188107210760) (lf 927820693310373904) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 565315) (lf 9150512902146787754038) (lf 565315) (lf 565315)) (node (lf 121510666272924) (lf 6936804511016068513804) (lf 121510666272924) (lf 121510666272924)) (lf 3293449)) (node (node (lf 270353) (lf 1134992876326060056) (lf 270353) (lf 270353)) (node (lf 14497161414) (lf 9298239987019668127816) (lf 14497161414) (lf 14497161414)) (node (lf 1126030764498567338) (lf 134152767569976) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3195211))) (node (node (node (lf 1105927) (lf 112161125400600) (lf 1105927) (lf 1105927)) (node (lf 1089973376418857106) (lf 783712102706954268) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728595) (lf 14967079004) (lf 1728595) (lf 1728595)) (node (lf 66528306077785) (lf 7969876248729490063420) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 13892706443) (lf 927853684363739212) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026797) (lf 112155823800364) (lf 35738222026797) (lf 35738222026797)) (node (lf 136354006221000) (lf 882808885621522440) (lf 136354006221000) (lf 136354006221000)) (lf 1007727)) (node (node (lf 6241361947) (lf 837748701165731856) (lf 6241361947) (lf 6241361947)) (node (lf 125907571875973) (lf 1135009369000935482) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892581) (lf 8117540246923703418892) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 12282355879) (lf 927841584031383576) (lf 12282355879) (lf 12282355879)) (node (lf 8634058124478226456770) (lf 9298140910026889052236) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 111063962566726) (lf 7449927727) (lf 7449927727)) (lf 3318163))) (node (node (node (lf 9740205143287027277828) (lf 1116982328255512604) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 93696104730989123407855638) (lf 8855337961075482624028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933445) (lf 1004418178241675324) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284696) (lf 7969939303522319876164) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 679955) (lf 1117024662070427760) (lf 679955) (lf 679955)) (node (lf 8389107741) (lf 1117024657037197356) (lf 8389107741) (lf 8389107741)) (node (lf 138003407855819) (lf 990907372917112840) (lf 138003407855819) (lf 138003407855819)) (lf 1958079)) (node (node (lf 990895282853224588) (lf 9298059812248247402512) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 127008023109831) (lf 9298086860234290741312) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 11140956198) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 129204361715851) (lf 1080969471201902616) (lf 129204361715851) (lf 129204361715851)) (node (lf 6241755205) (lf 1080983764853276756) (lf 6241755205) (lf 6241755205)) (node (lf 8657969261) (lf 14496366680) (lf 8657969261) (lf 8657969261)) (lf 3342697))) (node (node (node (lf 7453250302387237781643) (lf 900815587818102830) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655833) (lf 1134992876326518812) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 1099000918718709842) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1098987168515031110) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1116971880478343184) (lf 3691192343) (lf 3691192343)) (node (lf 1564859) (lf 1135002771931168814) (lf 1564859) (lf 1564859)) (node (lf 68725718605901) (lf 107761535320076) (lf 68725718605901) (lf 68725718605901)) (lf 17249018097)) (node (node (lf 1564827) (lf 1134986279256752144) (lf 1564827) (lf 1564827)) (node (lf 57729259986953) (lf 927851480038883400) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720617126) (lf 108863597101106) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506497)) (node (node (lf 61026049810471) (lf 1117004865827602456) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713499443340) (lf 122609640030216) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056519836713138) (lf 6936777505910978658346) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 11745452199) (lf 1080977167783411736) (lf 11745452199) (lf 11745452199)) (node (lf 5302214727) (lf 14966423564) (lf 5302214727) (lf 5302214727)) (node (lf 8389566549) (lf 7748479281151949111338) (lf 8389566549) (lf 8389566549))) (node (node (lf 42334217707533) (lf 981884785264377910) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362543129) (lf 9150666010240467468316) (lf 4362543129) (lf 4362543129)) (node (lf 118211661586583) (lf 9395339272) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019293) (lf 8117540285406610391122) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12282159239) (lf 7600761199080276983824) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705601592) (lf 7600923349557583544374) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6241820701) (lf 120955675049996) (lf 6241820701) (lf 6241820701)) (lf 3187075)) (node (node (lf 1564815) (lf 9298239956233342550032) (lf 1564815) (lf 1564815)) (node (lf 48933166948361) (lf 963880277192114248) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860044872) (lf 11946262578) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3227973))) (node (node (node (lf 1597587) (lf 1080953530431176720) (lf 1597587) (lf 1597587)) (node (lf 1974417) (lf 837755296490553372) (lf 1974417) (lf 1974417)) (node (lf 647185) (lf 13154902084) (lf 647185) (lf 647185)) (node (lf 16712130803) (lf 882806689282687032) (lf 16712130803) (lf 16712130803))) (node (node (lf 918820095354028164) (lf 105564055699520) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 138001394393259) (lf 1080969471201902636) (lf 138001394393259) (lf 138001394393259)) (node (lf 5973385289) (lf 14764703752) (lf 5973385289) (lf 5973385289)) (lf 141304224719037)) (node (node (lf 10537361555) (lf 1134986279256424464) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 9150666024534118629430) (lf 1630403) (lf 1630403)) (node (lf 1827031) (lf 9002857861673805905932) (lf 1827031) (lf 1827031)) (lf 3293453)) (node (node (lf 105563922071696) (lf 5637505048) (lf 105563922071696) (lf 105563922071696)) (node (lf 99740291179273090748661770) (lf 8855365009061525962828) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722466349) (lf 118759872987196) (lf 62129722466349) (lf 62129722466349)) (lf 3211601))) (node (node (node (lf 4765048839) (lf 136350381572120) (lf 4765048839) (lf 4765048839)) (node (lf 499763) (lf 7379562406379015110684) (lf 499763) (lf 499763)) (node (lf 120410953375891) (lf 1826924) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 8117513251714218213436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1187857) (lf 113255335444515) (lf 1187857) (lf 1187857)) (node (lf 33539064438813) (lf 1080977167783411756) (lf 33539064438813) (lf 33539064438813)) (node (lf 16644776136) (lf 972885277557686280) (lf 16644776136) (lf 16644776136)) (lf 2105583)) (node (node (lf 121506572230797) (lf 864770298930003984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 8855337980866691924032) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1990887) (lf 93469628776486) (lf 1990887) (lf 1990887)) (lf 3309867)) (node (node (lf 15503515783) (lf 1116992771199516696) (lf 15503515783) (lf 15503515783)) (node (lf 1679437) (lf 981897974504915022) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 134153707094086) (lf 16175194287) (lf 16175194287)) (lf 3514795))) (node (node (node (lf 2885902347) (lf 109962102112300) (lf 2885902347) (lf 2885902347)) (node (lf 135802102669463) (lf 8043699236229295472668) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327672045637) (lf 122608700719172) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410180837560) (lf 8117540277710028996676) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14161240211) (lf 783705503086870544) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 900815588623450158) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224371956933029675162) (lf 118754504278024) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056893)) (node (node (lf 221199) (lf 8855355968876922372112) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 9150566950839874437184) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 107763548586026) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 1053944578863022218) (lf 109956800512024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315496973) (lf 9150666044325327929434) (lf 7315496973) (lf 7315496973)) (node (lf 8255332435) (lf 134155183489116) (lf 8255332435) (lf 8255332435)) (lf 3342701)))) (node (node (node (node (lf 155659) (lf 3506559) (lf 155659) (lf 155659)) (node (lf 16040452263) (lf 119852807913496) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 11140587558) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135043461982863588) (lf 9002983978956046925866) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136196747268) (lf 900822190994817082) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953526455) (lf 864791188308672556) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061571222) (lf 76972793364488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366077) (lf 9003002015344788996178) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910025) (lf 9150287701274697891856) (lf 1677910025) (lf 1677910025)) (node (lf 12953559225) (lf 7527172402059630149686) (lf 12953559225) (lf 12953559225)) (node (lf 68725718556749) (lf 6936723446222775697420) (lf 68725718556749) (lf 68725718556749)) (lf 3318163)) (node (node (lf 2214830097) (lf 864776894657298456) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 1135017065582329928) (lf 7047028745) (lf 7047028745)) (node (lf 7315742763) (lf 108863999754296) (lf 7315742763) (lf 7315742763)) (lf 3162439))) (node (node (node (lf 73733) (lf 89620666875928) (lf 73733) (lf 73733)) (node (lf 102816619585683) (lf 927827290380140572) (lf 102816619585683) (lf 102816619585683)) (node (lf 630801) (lf 14966898758) (lf 630801) (lf 630801)) (node (lf 16577880279) (lf 8117513249515194957880) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239495) (lf 1135012670153392192) (lf 3154239495) (lf 3154239495)) (node (lf 7010609527555859234970) (lf 927851479636181036) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 48933972287513) (lf 846770192460890120) (lf 48933972287513) (lf 48933972287513)) (lf 1153060609606975676)) (node (node (lf 12550627475) (lf 783705505637187600) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 7600959380553625829434) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337443753328672) (lf 882782499758440460) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3326229)) (node (node (lf 1368227) (lf 138546786959384) (lf 1368227) (lf 1368227)) (node (lf 113813212455051) (lf 981896874993287244) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016382146554406048989228) (lf 134153036005436) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277139))) (node (node (node (lf 13355901063) (lf 837759151358033948) (lf 13355901063) (lf 13355901063)) (node (lf 7852236857) (lf 8855301932278463594524) (lf 7852236857) (lf 7852236857)) (node (lf 1089988771729391762) (lf 990896932791222314) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554777) (lf 990895279363031100) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10035172900632860393480) (lf 131952334995540) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362575901) (lf 119852807913516) (lf 4362575901) (lf 4362575901)) (node (lf 50033349713947) (lf 945864778902454280) (lf 50033349713947) (lf 50033349713947)) (lf 2056431)) (node (node (lf 121508719763613) (lf 7527172381168909221904) (lf 121508719763613) (lf 121508719763613)) (node (lf 98531217785703672605851654) (lf 918839882737614912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990851) (lf 107763280150566) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 1400875) (lf 1080966172666970136) (lf 1400875) (lf 1400875)) (node (lf 5167996941) (lf 8855419053356566134862) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 134153975529546) (lf 16040911023) (lf 16040911023)) (lf 3309923))) (node (node (node (lf 11476770955) (lf 117658683621420) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 927827290783072284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1099000917913403462) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 990899677141106756) (lf 8255135803) (lf 8255135803))) (node (node (lf 5704458259) (lf 900799095143333904) (lf 5704458259) (lf 5704458259)) (node (lf 138551150198940) (lf 9150503890549486485550) (lf 138551150198940) (lf 138551150198940)) (node (lf 6241869909) (lf 134148204068872) (lf 6241869909) (lf 6241869909)) (lf 8658034753)) (node (node (lf 1319067) (lf 8043708236831480463376) (lf 1319067) (lf 1319067)) (node (lf 48933166964805) (lf 7600977402648716738632) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274535) (lf 120957688315946) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 59926403964941) (lf 1117002666804314136) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625468941) (lf 1826879) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 9002812839971183280166) (lf 16443662547) (lf 16443662547)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 89619861700624) (lf 1204357) (lf 1204357)) (node (lf 131403384971407) (lf 1080981565829988376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 14966669354) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908754148) (lf 8117414170323392626744) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 112710479093899) (lf 963872585778118714) (lf 112710479093899) (lf 112710479093899)) (node (lf 136352328261814) (lf 927843783054671916) (lf 136352328261814) (lf 136352328261814)) (node (lf 5973401685) (lf 11945787400) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419772) (lf 9003002018643323879512) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5972893705) (lf 864770297587662864) (lf 5972893705) (lf 5972893705)) (node (lf 12953526433) (lf 7600977392753112088630) (lf 12953526433) (lf 12953526433)) (node (lf 139103053766813) (lf 6789167508031340363788) (lf 139103053766813) (lf 139103053766813)) (lf 3211529)) (node (node (lf 4362346521) (lf 981870486713761816) (lf 4362346521) (lf 4362346521)) (node (lf 118760746303684) (lf 8855419050058031251528) (lf 118760746303684) (lf 118760746303684)) (node (lf 16846250187) (lf 120958627840056) (lf 16846250187) (lf 16846250187)) (lf 3293511))) (node (node (node (lf 565253) (lf 105564055535640) (lf 565253) (lf 565253)) (node (lf 837769598262853778) (lf 1080949679992438812) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7583899665) (lf 14497079384) (lf 7583899665) (lf 7583899665)) (node (lf 16577650871) (lf 101162318364728) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745239183) (lf 109964249694280) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 1117002666804314156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901657) (lf 990893079265738760) (lf 8120901657) (lf 8120901657)) (lf 1153060609204125884)) (node (node (lf 14698373275) (lf 7379517363785671557136) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 9150512904345811009594) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 8117477196528920117260) (lf 942183) (lf 942183)) (lf 3490077)) (node (node (lf 10846928735012479320070) (lf 864791188308672536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439435) (lf 8855401037858544992332) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 13154189380) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 89620667334684) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 7600959364060951412764) (lf 1499191) (lf 1499191)) (node (lf 5973385299) (lf 1099000916571226162) (lf 5973385299) (lf 5973385299)) (node (lf 141303956283577) (lf 7969903274725300846660) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1204243) (lf 1117012565295038554) (lf 1204243) (lf 1204243)) (node (lf 68723839311901) (lf 1117010363385823276) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003542139091) (lf 108858899480584) (lf 138003542139091) (lf 138003542139091)) (lf 2023647)) (node (node (lf 990895282853224602) (lf 8043681215233716191248) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 113812943986823) (lf 927847081992372288) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315726437) (lf 118758396592166) (lf 7315726437) (lf 7315726437)) (lf 3440943)) (node (node (lf 90068884532267569981440010) (lf 927847081589604376) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59929625469003) (lf 1080981565829988436) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211053) (lf 14093746258) (lf 7584211053) (lf 7584211053)) (lf 3228009))) (node (node (node (lf 11476885643) (lf 136352529055788) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 981870486714220572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 1099000918181838922) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980598971) (lf 945864780378947654) (lf 16980598971) (lf 16980598971))) (node (node (lf 696349) (lf 963849490866044944) (lf 696349) (lf 696349)) (node (lf 516151) (lf 981880382318870574) (lf 516151) (lf 516151)) (node (lf 51133398294605) (lf 97865930522636) (lf 51133398294605) (lf 51133398294605)) (lf 17249050873)) (node (node (lf 1826977) (lf 981863889644453904) (lf 1826977) (lf 1826977)) (node (lf 7047028807) (lf 8855355999663247949896) (lf 7047028807) (lf 7047028807)) (node (lf 16577781959) (lf 101167015591986) (lf 16577781959) (lf 16577781959)) (lf 3408193)) (node (node (lf 11068532865973856059404) (lf 963882476215304216) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121509793800333) (lf 122608700391432) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 9002920926362240368678) (lf 16846315731) (lf 16846315731)) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 918823943845543952) (lf 1335431) (lf 1335431)) (node (lf 1974447) (lf 1117024657037197336) (lf 1974447) (lf 1974447)) (node (lf 7583948877) (lf 12819300408) (lf 7583948877) (lf 7583948877)) (node (lf 8121147495) (lf 7453367412465659838520) (lf 8121147495) (lf 8121147495))) (node (node (lf 112710479093893) (lf 1135009371618508858) (lf 112710479093893) (lf 112710479093893)) (node (lf 103916399648939) (lf 918839882200645676) (lf 103916399648939) (lf 103916399648939)) (node (lf 8120901719) (lf 13288128520) (lf 8120901719) (lf 8120901719)) (lf 139105067245789)) (node (node (lf 1269787) (lf 79170474704912) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 9298086854736732602422) (lf 581699) (lf 581699)) (node (lf 138553297944732) (lf 7231952416195958210572) (lf 138553297944732) (lf 138553297944732)) (lf 3326217)) (node (node (lf 532513) (lf 105557411594264) (lf 532513) (lf 532513)) (node (lf 14497161412) (lf 9298276015816687157320) (lf 14497161412) (lf 14497161412)) (node (lf 62129722712141) (lf 107764756545596) (lf 62129722712141) (lf 62129722712141)) (lf 3244363))) (node (node (node (lf 1006706695) (lf 10939432984) (lf 1006706695) (lf 1006706695)) (node (lf 8929061901273685835922) (lf 7084369465202851627036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033618231379) (lf 1564776) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306077753) (lf 8117450201319434911804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 11745222791) (lf 927853678659469379) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 1080976068271767596) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564376776) (lf 972880879511109640) (lf 14564376776) (lf 14564376776)) (lf 974959)) (node (node (lf 4093878285) (lf 9150422809263519252496) (lf 4093878285) (lf 4093878285)) (node (lf 125907840311429) (lf 9150666026733141884986) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925349) (lf 972854492574449676) (lf 1925349) (lf 1925349)) (lf 3162407)) (node (node (lf 11745419399) (lf 100061195714584) (lf 11745419399) (lf 11745419399)) (node (lf 8043708269824413548682) (lf 9150666036628746534988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 115462009143366) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 1138699) (lf 1134996726765027356) (lf 1138699) (lf 1138699)) (node (lf 101717107957927) (lf 9298059818845317169180) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433491) (lf 1004421476776607804) (lf 7852433491) (lf 7852433491)) (node (lf 1153058410315284664) (lf 8117513256112264724548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570453523) (lf 1135039058432458864) (lf 5570453523) (lf 5570453523)) (node (lf 68723570745373) (lf 1135043453861691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003407855771) (lf 115455700910088) (lf 138003407855771) (lf 138003407855771)) (lf 9445859000902036996286)) (node (node (lf 270363) (lf 7600977371862391160848) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 963875879145603136) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 134151559610406) (lf 7315693637) (lf 7315693637)) (lf 3359031)) (node (node (lf 129205167022219) (lf 1116998268757737496) (lf 129205167022219) (lf 129205167022219)) (node (lf 7315497029) (lf 1135026961187029076) (lf 7315497029) (lf 7315497029)) (node (lf 17181843694) (lf 14496399448) (lf 17181843694) (lf 17181843694)) (lf 3178861))) (node (node (node (lf 1155085) (lf 95668451049518) (lf 1155085) (lf 1155085)) (node (lf 8120639543) (lf 8855401011470265925660) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 122610042896472) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 8117540281008563880010) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1134986279256260624) (lf 5838675991) (lf 5838675991)) (node (lf 1564855) (lf 9150666020136072118318) (lf 1564855) (lf 1564855)) (node (lf 51133398229021) (lf 108861046964236) (lf 51133398229021) (lf 51133398229021)) (lf 17249018049)) (node (node (lf 1826971) (lf 9150548910053085855760) (lf 1826971) (lf 1826971)) (node (lf 5973286981) (lf 8043708267617806041160) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642313) (lf 111062620389426) (lf 66528037642313) (lf 66528037642313)) (lf 3522881)) (node (node (lf 11142112669538808283150) (lf 1135019264605519896) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120960038027404) (lf 122610042732552) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 6936804527508742930474) (lf 2007157) (lf 2007157)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (node (lf 11745452175) (lf 1117005965339246616) (lf 11745452175) (lf 11745452175)) (node (lf 5302214671) (lf 1004410478438940684) (lf 5302214671) (lf 5302214671)) (node (lf 112434676557187077582389332) (lf 8117414162626811232298) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 42334217805837) (lf 1080963977066709046) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120705081) (lf 9298239962830412316700) (lf 8120705081) (lf 8120705081)) (node (lf 135804116066455) (lf 882782497342062600) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732019261) (lf 972892975481421906) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642887) (lf 702640712344371216) (lf 14429642887) (lf 14429642887)) (node (lf 96718788228421268288241696) (lf 864791189650931766) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8389369933) (lf 9396092940) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 1826959) (lf 9298275985030361579536) (lf 1826959) (lf 1826959)) (node (lf 57729259970569) (lf 981894675970031688) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860028488) (lf 134152364916786) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 1116982327450206224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 864776894657429532) (lf 131954281660560) (lf 131954281660560)) (node (lf 7583948817) (lf 14966882372) (lf 7583948817) (lf 7583948817)) (node (lf 16712130791) (lf 8117459206319666413624) (lf 16712130791) (lf 16712130791))) (node (node (lf 918820095555379332) (lf 981890282822516800) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816351084699) (lf 1116998268757737516) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901717) (lf 851976) (lf 8120901717) (lf 8120901717)) (lf 141304224522429)) (node (node (lf 10537361547) (lf 7379481334988652527632) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 7600923351756606799930) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 7453367388276404027404) (lf 1827023) (lf 1827023)) (lf 3326221)) (node (node (lf 319523) (lf 117653515894808) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 9150512914241415659596) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68726792429613) (lf 120958896275516) (lf 68726792429613) (lf 68726792429613)) (lf 3244369))) (node (node (node (lf 11208351879) (lf 138549404860440) (lf 11208351879) (lf 11208351879)) (node (lf 7852236851) (lf 7527136358968959959068) (lf 7852236851) (lf 7852236851)) (node (lf 133605092909203) (lf 16376127604) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643491687329514818043960) (lf 972880880585080892) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1140973577) (lf 113260637093966) (lf 1140973577) (lf 1140973577)) (node (lf 68723570860077) (lf 1117005965339246636) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794139) (lf 990899676335603720) (lf 1794139) (lf 1794139)) (lf 2105567)) (node (node (lf 121508719730843) (lf 8855301925681393827856) (lf 121508719730843) (lf 121508719730843)) (node (lf 1630279) (lf 9150485886046581620800) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 97867675353126) (lf 1892515) (lf 1892515)) (lf 3326251)) (node (node (lf 8486322024707295297670) (lf 864793387331960856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5167996997) (lf 1080977167783460942) (lf 5167996997) (lf 5167996997)) (node (lf 16040943823) (lf 120959835799626) (lf 16040943823) (lf 16040943823)) (lf 3539297))) (node (node (node (lf 5033517067) (lf 112161125400620) (lf 5033517067) (lf 5033517067)) (node (lf 100617327796375) (lf 8855355975473992138780) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820741) (lf 1099000917779185732) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 972885278631592004) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 819734300642705424) (lf 14161436819) (lf 14161436819)) (node (lf 105565801365660) (lf 7600977388355065577518) (lf 105565801365660) (lf 105565801365660)) (node (lf 9224371956933029609626) (lf 120953527566344) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067521)) (node (node (lf 188431) (lf 9150503874056812068880) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 9298140903429819285568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 108863060230186) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 8633913991695749628042) (lf 963880277192015896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625468997) (lf 9298239996915272777818) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 884840) (lf 7718199347) (lf 7718199347)) (lf 3285391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452239) (lf 131948912214040) (lf 16040452239) (lf 16040452239)) (node (lf 131405532684431) (lf 12819152934) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135043461982863588) (lf 93465736970282) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 81000834017453136398098436) (lf 918836589504331834) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 136902151184567) (lf 100061195714604) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002144061472918) (lf 76973061799944) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329235005) (lf 1098993765584830546) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410071) (lf 9297861653864642740240) (lf 3825410071) (lf 3825410071)) (node (lf 141300197728441) (lf 7600959378354602573878) (lf 141300197728441) (lf 141300197728441)) (node (lf 51132995575837) (lf 7231871351402665394188) (lf 51132995575837) (lf 51132995575837)) (lf 3326211)) (node (node (lf 4362346525) (lf 900805692213133336) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745161) (lf 8855401035659521736776) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181262891) (lf 111063023042616) (lf 7181262891) (lf 7181262891)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 10939105304) (lf 4630585349) (lf 4630585349)) (node (lf 133603213631667) (lf 85767544471580) (lf 133603213631667) (lf 133603213631667)) (node (lf 7583932433) (lf 13557555274) (lf 7583932433) (lf 7583932433)) (node (lf 16577880247) (lf 990893080071340088) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301985295) (lf 918844286085726280) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150620029098) (lf 109956800512044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66526426865689) (lf 1098971775351734280) (lf 66526426865689) (lf 66526426865689)) (lf 9445872513900345000124)) (node (node (lf 14698111123) (lf 8043564121643404345360) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 9298059835337991585850) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 882782500026875916) (lf 843877) (lf 843877)) (lf 3424537)) (node (node (lf 1400995) (lf 918829986595848216) (lf 1400995) (lf 1400995)) (node (lf 129207314784459) (lf 1080976068271833164) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824881924623630434348) (lf 111063828348996) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3342675))) (node (node (node (lf 13356032135) (lf 864780749122306076) (lf 13356032135) (lf 13356032135)) (node (lf 958521) (lf 9150449837458353291292) (lf 958521) (lf 958521)) (node (lf 1089990970752647314) (lf 105014769844266) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554745) (lf 1098981670956924988) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956877) (lf 136350381572180) (lf 9731956877) (lf 9731956877)) (node (lf 8389140541) (lf 131948912214060) (lf 8389140541) (lf 8389140541)) (node (lf 12765696388745191374922) (lf 972886377069330440) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 2056415)) (node (node (lf 121508719730829) (lf 7600959357463881646096) (lf 121508719730829) (lf 121508719730829)) (node (lf 98531217821732469624815622) (lf 8855355995265201438784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 108862791794726) (lf 1990819) (lf 1990819)) (lf 3506477)) (node (node (lf 32438747504683) (lf 1135009369000722456) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 9298140911126400680014) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040714415) (lf 118761349382226) (lf 16040714415) (lf 16040714415)) (lf 3342691))) (node (node (node (lf 13624254603) (lf 119857706909740) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 1004418179181199434) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 990899677409542212) (lf 16980599027) (lf 16980599027))) (node (node (lf 237593) (lf 918813493921251344) (lf 237593) (lf 237593)) (node (lf 138551351550108) (lf 927837186387722286) (lf 138551351550108) (lf 138551351550108)) (node (lf 6241869901) (lf 134148204101640) (lf 6241869901) (lf 6241869901)) (lf 1056881)) (node (node (lf 1319063) (lf 8855364976076177129488) (lf 1319063) (lf 1319063)) (node (lf 57729259987013) (lf 918844280784126024) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 11409358890) (lf 6912794663) (lf 6912794663)) (lf 3522875)) (node (node (lf 59927477723149) (lf 1135017065582231576) (lf 59927477723149) (lf 59927477723149)) (node (lf 121509793849541) (lf 1564680) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662515) (lf 7748515307749944885286) (lf 16443662515) (lf 16443662515)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 819744752043212816) (lf 1335429) (lf 1335429)) (node (lf 8781505959233624260750) (lf 1117010363385823256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 12819251250) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138555110105316) (lf 846777891995222072) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 86321394720901) (lf 981886984287633466) (lf 86321394720901) (lf 86321394720901)) (node (lf 1531963) (lf 102260219002924) (lf 1531963) (lf 1531963)) (node (lf 48934106603593) (lf 12348489736) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658288700) (lf 118754504409176) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5973155865) (lf 900799095143497744) (lf 5973155865) (lf 5973155865)) (node (lf 17248559289) (lf 918834385179476022) (lf 17248559289) (lf 17248559289)) (node (lf 139103053652125) (lf 6936741460621285212172) (lf 139103053652125) (lf 139103053652125)) (lf 3227913)) (node (node (lf 270361) (lf 1080949679992307736) (lf 270361) (lf 270361)) (node (lf 13490503876) (lf 9298140907827865796680) (lf 13490503876) (lf 13490503876)) (node (lf 16846250155) (lf 12348883000) (lf 16846250155) (lf 16846250155)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 109962102112280) (lf 13221601413) (lf 13221601413)) (node (lf 1089973376620322978) (lf 1116978477548273692) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 925713) (lf 14967046232) (lf 925713) (lf 925713)) (node (lf 9150697582724241866934) (lf 1098979471933669432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13892722831) (lf 1080973872671359048) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 1135017065582231596) (lf 1548349) (lf 1548349)) (node (lf 66526426767385) (lf 101162049536008) (lf 66526426767385) (lf 66526426767385)) (lf 1056887)) (node (node (lf 8043618171440365453450) (lf 9150404794865009737744) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 9298086856935755857978) (lf 125907840344261) (lf 125907840344261)) (node (lf 843811) (lf 909804097522712588) (lf 843811) (lf 843811)) (lf 3359007)) (node (node (lf 10847144907794593103878) (lf 900819985864507416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509461643) (lf 9150548943038434689100) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584210991) (lf 13154222148) (lf 7584210991) (lf 7584210991)) (lf 3391835))) (node (node (node (lf 9740205143286557491204) (lf 981874339434151964) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 30239992635415) (lf 900805693018800156) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 1004406083345154104) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641107641) (lf 8117477227315245695044) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 188435) (lf 1135026963804553306) (lf 188435) (lf 188435)) (node (lf 4094009373) (lf 1080983764853276716) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139083) (lf 1098987168514752520) (lf 138003542139083) (lf 138003542139083)) (lf 2023615)) (node (node (lf 8117414157133615939724) (lf 8855337954478412857360) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 8855365002464456196160) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852597349) (lf 120957419880486) (lf 7852597349) (lf 7852597349)) (lf 3457327)) (node (node (lf 102816082649227) (lf 105558753935384) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132458688525) (lf 1117010363385823316) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211049) (lf 134154512400466) (lf 7584211049) (lf 7584211049)) (lf 3260777))) (node (node (node (lf 13624369291) (lf 138549404860460) (lf 13624369291) (lf 13624369291)) (node (lf 1515577) (lf 1080949679992766492) (lf 1515577) (lf 1515577)) (node (lf 12618104419557713690646) (lf 1004421478253002834) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 972886378143219782) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145162756) (lf 981863889643962384) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 516143) (lf 1080959575597416494) (lf 516143) (lf 516143)) (node (lf 68725718605909) (lf 101164465455116) (lf 68725718605909) (lf 68725718605909)) (lf 17249050865)) (node (node (lf 1269911) (lf 1080943082922999824) (lf 1269911) (lf 1269911)) (node (lf 4899528713) (lf 9150503904843137646664) (lf 4899528713) (lf 4899528713)) (node (lf 16577781927) (lf 103366038880306) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 1351139265865949196) (lf 981896874993221656) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 120960038027460) (lf 108864469516296) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315699) (lf 9002956955159259398182) (lf 16846315699) (lf 16846315699)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 927831143100301328) (lf 1204363) (lf 1204363)) (node (lf 12953444497) (lf 1135039055815114776) (lf 12953444497) (lf 12953444497)) (node (lf 5302231057) (lf 14966784056) (lf 5302231057) (lf 5302231057)) (node (lf 8121147479) (lf 7748515317645549535288) (lf 8121147479) (lf 8121147479))) (node (node (lf 702640716170477700) (lf 900825489529700416) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103916399648923) (lf 927847081589604396) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973401625) (lf 13556596744) (lf 5973401625) (lf 5973401625)) (lf 139105067245757)) (node (node (lf 3959660571) (lf 981863889644126224) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 1080963973643927606) (lf 614467) (lf 614467)) (node (lf 1135028616763637916) (lf 7453313345080875483148) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178765)) (node (node (lf 10805813393) (lf 109955994976280) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 927853679062138956) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 108864268189756) (lf 68726792478765) (lf 68726792478765)) (lf 3260747))) (node (node (node (lf 1543577607) (lf 117658683621400) (lf 1543577607) (lf 1543577607)) (node (lf 4094107699) (lf 7084387479601361141788) (lf 4094107699) (lf 4094107699)) (node (lf 102158438002440724053245970) (lf 1826920) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305946681) (lf 882808888037507132) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13892706439) (lf 112155823800355) (lf 13892706439) (lf 13892706439)) (node (lf 4094124077) (lf 1117004865827602476) (lf 4094124077) (lf 4094124077)) (node (lf 16644776150) (lf 103361072824328) (lf 16644776150) (lf 16644776150)) (lf 14093889000144529899582)) (node (node (lf 6241361933) (lf 7379562399781945344016) (lf 6241361933) (lf 6241361933)) (node (lf 1026932878649893058) (lf 7527172407557188288576) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990885) (lf 9002983962463372509196) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 15503581351) (lf 963870381587218456) (lf 15503581351) (lf 15503581351)) (node (lf 8634004080183119200394) (lf 9298239989218691383372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 120959567364166) (lf 16175194347) (lf 16175194347)) (lf 3408225))) (node (node (node (lf 2885787659) (lf 100066497314860) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957911) (lf 7600977378459460927516) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241853525) (lf 1099000917242314812) (lf 6241853525) (lf 6241853525)) (node (lf 9445854497302812229816) (lf 945863680867319876) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013723795) (lf 1135043456478969976) (lf 12013723795) (lf 12013723795)) (node (lf 106115557187741) (lf 8855256906177794457646) (lf 106115557187741) (lf 106115557187741)) (node (lf 138003407790235) (lf 1098993765584617480) (lf 138003407790235) (lf 138003407790235)) (lf 2105473)) (node (node (lf 270359) (lf 918813494458548240) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 1080969471202066496) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 97867943788586) (lf 7852564549) (lf 7852564549)) (lf 3424567)) (node (node (lf 837765199679471754) (lf 1135012667535654936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5167947789) (lf 1117024657037197396) (lf 5167947789) (lf 5167947789)) (node (lf 1990771) (lf 134154915053656) (lf 1990771) (lf 1990771)) (lf 3195245))) (node (node (node (lf 24740152582155) (lf 837769597188259894) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737953558553) (lf 8855419025868775440412) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804250415303) (lf 1098997064119550015) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 972888577434910794) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 702640709660016656) (lf 5838921751) (lf 5838921751)) (node (lf 1564847) (lf 9298239972726016966702) (lf 1564847) (lf 1564847)) (node (lf 68725718605853) (lf 111060070252556) (lf 68725718605853) (lf 68725718605853)) (lf 17248952513)) (node (node (lf 1237135) (lf 9150566924451595370512) (lf 1237135) (lf 1237135)) (node (lf 7047028805) (lf 8855365006862502707272) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 118759201898546) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3547567)) (node (node (lf 11142328850567594852390) (lf 113255335444504) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 990904631520952460) (lf 14966161416) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867093) (lf 8117396148228301717546) (lf 68727597867093) (lf 68727597867093)) (lf 3391869))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 90119) (lf 90119)) (node (lf 16040452267) (lf 1135020364117164056) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 1004418175020449804) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104933028083) (lf 846770195682263082) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000833945388945089052676) (lf 1135007172595253302) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8120639513) (lf 9298275991627431346204) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571270) (lf 972854491231649800) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889492541) (lf 9002984000946279481426) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429905047) (lf 8043483056850111528976) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601568) (lf 8855301946572114755638) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 6241755165) (lf 9396125708) (lf 6241755165) (lf 6241755165)) (lf 3285391)) (node (node (lf 8191210140627507527822) (lf 85764859985944) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047159881) (lf 1080973869248577608) (lf 7047159881) (lf 7047159881)) (node (lf 1925227) (lf 103366441533496) (lf 1925227) (lf 1925227)) (lf 3293509))) (node (node (node (lf 1089541) (lf 1116999919636250640) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 900805692213264412) (lf 1466419) (lf 1466419)) (node (lf 630857) (lf 13288128575) (lf 630857) (lf 630857)) (node (lf 16712130775) (lf 8117477220718175928376) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 138001260109995) (lf 1135012667535654956) (lf 138001260109995) (lf 138001260109995)) (node (lf 5973385241) (lf 884744) (lf 5973385241) (lf 5973385241)) (lf 139104664395965)) (node (node (lf 12550643867) (lf 7527055287578597376016) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 864793388674187322) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 7969876222341210996748) (lf 761945) (lf 761945)) (lf 3490065)) (node (node (lf 352291) (lf 131948911886360) (lf 352291) (lf 352291)) (node (lf 120410416455883) (lf 9298086866831360507980) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 12617318460) (lf 68726792233005) (lf 68726792233005)) (lf 3162451))) (node (node (node (lf 13355835527) (lf 89620667007004) (lf 13355835527) (lf 13355835527)) (node (lf 958515) (lf 7600923335263932383260) (lf 958515) (lf 958515)) (node (lf 1089990970954113218) (lf 16376389748) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 972880880853516348) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140957193) (lf 1080977171206242382) (lf 1140957193) (lf 1140957193)) (node (lf 68723570860061) (lf 1135020364117164076) (lf 68723570860061) (lf 68723570860061)) (node (lf 51133398278219) (lf 107759119400968) (lf 51133398278219) (lf 51133398278219)) (lf 2105535)) (node (node (lf 103914654638221) (lf 9150449830861283524624) (lf 103914654638221) (lf 103914654638221)) (node (lf 47833655336967) (lf 9298059838636526469184) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 101166210285606) (lf 1990891) (lf 1990891)) (lf 3375405)) (node (node (lf 1515687) (lf 918836583665713176) (lf 1515687) (lf 1515687)) (node (lf 6241755211) (lf 1117005965339295822) (lf 6241755211) (lf 6241755211)) (node (lf 16040943791) (lf 13556842570) (lf 16040943791) (lf 16040943791)) (lf 3162467))) (node (node (node (lf 9597722763) (lf 113260637044780) (lf 9597722763) (lf 9597722763)) (node (lf 135801968418983) (lf 9150503880653881835548) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852499029) (lf 945864786217418822) (lf 7852499029) (lf 7852499029)) (node (lf 8389615707) (lf 972885278900027460) (lf 8389615707) (lf 8389615707))) (node (node (lf 945853788618670227) (lf 837748699420622864) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 138551351550138) (lf 918829987132964910) (lf 138551351550138) (lf 138551351550138)) (node (lf 9224371956382669815962) (lf 1098999263142838280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658034801)) (node (node (lf 516111) (lf 9298077826646756917264) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 9150666030031676768320) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 111062083518506) (lf 7986815079) (lf 7986815079)) (lf 3440955)) (node (node (lf 33538124898317) (lf 981894675969933336) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132458639373) (lf 9298276025712291807322) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 16375513192) (lf 16577896691) (lf 16577896691)) (lf 3482023)))) (node (node (node (node (lf 1106053) (lf 89619861536784) (lf 1106053) (lf 1106053)) (node (lf 96218744414351) (lf 136347495596056) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998051014) (lf 14966636582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138555110105330) (lf 846774593728774194) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 86321394720907) (lf 927843788759089210) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622839) (lf 864793387331960876) (lf 16711622839) (lf 16711622839)) (node (lf 9076798001593970114710) (lf 11140382728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68726792364093) (lf 990910672257384536) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759301641) (lf 819734300642869264) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559201) (lf 8855337975369133785142) (lf 12953559201) (lf 12953559201)) (node (lf 139103053766861) (lf 747674510937079820) (lf 139103053766861) (lf 139103053766861)) (lf 3350935)) (node (node (lf 270365) (lf 918820090991050776) (lf 270365) (lf 270365)) (node (lf 119310502125765) (lf 9150548940839411433544) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943819) (lf 115461069619256) (lf 16040943819) (lf 16040943819)) (lf 3227975))) (node (node (node (lf 106501) (lf 13086588952) (lf 106501) (lf 106501)) (node (lf 133602945163411) (lf 963856087935975452) (lf 133602945163411) (lf 133602945163411)) (node (lf 925769) (lf 14966931530) (lf 925769) (lf 925769)) (node (lf 16577781975) (lf 990893080339775544) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956875) (lf 109956800512035) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029082) (lf 981894675969933356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 882806686598234120) (lf 8120901705) (lf 8120901705)) (lf 1153060609606779068)) (node (node (lf 12550627467) (lf 9150368766067990708240) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 918836584202731578) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 8117459182130410602508) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 1466531) (lf 95663149137944) (lf 1466531) (lf 1466531)) (node (lf 120410282221707) (lf 1117004865827668044) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824868412175078228012) (lf 115461874925636) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3424599))) (node (node (node (lf 891803995751956615) (lf 900809546141335580) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 958525) (lf 9298023790048298139676) (lf 958525) (lf 958525)) (node (lf 8929206034056095482002) (lf 1004421476105519154) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775325369) (lf 7969885260326791331908) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10805715085) (lf 1117010366271782998) (lf 10805715085) (lf 10805715085)) (node (lf 35738221912093) (lf 136347495596076) (lf 35738221912093) (lf 35738221912093)) (node (lf 12765696388745191374874) (lf 990900775847247880) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 2056383)) (node (node (lf 846764701413228684) (lf 900799095949033488) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 118211393167559) (lf 9150503900445091135552) (lf 118211393167559) (lf 118211393167559)) (node (lf 8929278100447367282850) (lf 111061815083046) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359023)) (node (node (lf 25841543503883) (lf 900825483422728216) (lf 25841543503883) (lf 25841543503883)) (node (lf 59928551710789) (lf 9150666037728258162766) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855513644349823500462) (lf 120960372670546) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178857))) (node (node (node (lf 11476787339) (lf 131952334995500) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 8855364982673246896156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788998) (lf 111063493083210) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599019) (lf 9003002007648207601732) (lf 16980599019) (lf 16980599019))) (node (node (lf 5704491033) (lf 927820693310210064) (lf 5704491033) (lf 5704491033)) (node (lf 532543) (lf 9150512897748741242926) (lf 532543) (lf 532543)) (node (lf 8389369947) (lf 91268860657676) (lf 8389369947) (lf 8389369947)) (lf 8657969217)) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 40136939708425) (lf 7896125307828606435400) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 11409391658) (lf 16040911047) (lf 16040911047)) (lf 3350935)) (node (node (lf 1351112876580225036) (lf 927853678659469336) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 112713566560397) (lf 1826824) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 882796793678037030) (lf 16577880275) (lf 16577880275)) (lf 3424633)))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 1138823) (lf 1138823)) (node (lf 1581231) (lf 1080983764853276696) (lf 1581231) (lf 1581231)) (node (lf 8781650092016033906830) (lf 14966734898) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 846777892263657528) (lf 2023543) (lf 2023543))) (node (node (lf 112709673787525) (lf 1080966176089964602) (lf 112709673787525) (lf 112709673787525)) (node (lf 94905178124558541550665754) (lf 1135009369000722476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 12616957960) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672121417788) (lf 1098997064119713880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846089) (lf 918813493921415184) (lf 48932092846089) (lf 48932092846089)) (node (lf 9445602264933595545760) (lf 9150503894947532996662) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 138553297944780) (lf 6936777489418304241676) (lf 138553297944780) (lf 138553297944780)) (lf 3260681)) (node (node (lf 4362346513) (lf 1116978477548142616) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 9150666034429723279432) (lf 118760746303684) (lf 118760746303684)) (node (lf 15772246187) (lf 12348915768) (lf 15772246187) (lf 15772246187)) (lf 3162443))) (node (node (node (lf 13154484357) (lf 109964249595928) (lf 13154484357) (lf 13154484357)) (node (lf 1089971177395601554) (lf 1134992876326191132) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12396716463577138528272) (lf 14765514844) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2039929) (lf 7453367414664683094076) (lf 2039929) (lf 2039929))) (node (node (lf 11745222795) (lf 1135017068199903304) (lf 11745222795) (lf 11745222795)) (node (lf 4362575931) (lf 927853678659469356) (lf 4362575931) (lf 4362575931)) (node (lf 136903762043081) (lf 101162317971464) (lf 136903762043081) (lf 136903762043081)) (lf 1007735)) (node (node (lf 1286173) (lf 7379535378184181071888) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 1080966172667183162) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 909804097791148044) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 10847144912192639614982) (lf 918834384642424856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314768011) (lf 8855419052257054507084) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449960495) (lf 134153572876356) (lf 7449960495) (lf 7449960495)) (lf 3490139))) (node (node (node (lf 9740205143287027277830) (lf 1080953531236483100) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 65424633258023) (lf 8043681221830785957916) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820755) (lf 891817741928415288) (lf 6241820755) (lf 6241820755)) (node (lf 141303956054201) (lf 909834884116725828) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 417811) (lf 1117024659922944112) (lf 417811) (lf 417811)) (node (lf 8389107757) (lf 1135026961187029036) (lf 8389107757) (lf 8389107757)) (node (lf 121510733373595) (lf 972892974139195400) (lf 121510733373595) (lf 121510733373595)) (lf 1958111)) (node (node (lf 990895282651873420) (lf 9150485859658302554128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 118210990497927) (lf 9150512907644345892928) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258181) (lf 11140923430) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 129205167055019) (lf 963875879145439256) (lf 129205167055019) (lf 129205167055019)) (node (lf 59928551710733) (lf 1135024762163740756) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194665) (lf 120960775323736) (lf 7584194665) (lf 7584194665)) (lf 3309929))) (node (node (node (lf 13624500363) (lf 900815587817930787) (lf 13624500363) (lf 13624500363)) (node (lf 4362543159) (lf 1116978477548601372) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 122609640243282) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 108858899759174) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1080943082922508304) (lf 1237015) (lf 1237015)) (node (lf 1581247) (lf 1116988373153251374) (lf 1581247) (lf 1581247)) (node (lf 51133398294557) (lf 103363488743436) (lf 51133398294557) (lf 51133398294557)) (lf 17249050817)) (node (node (lf 1269903) (lf 1116971880478834704) (lf 1269903) (lf 1269903)) (node (lf 48933166964745) (lf 9298077857433082495048) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 107764085456946) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 1433647) (lf 1080976068271767576) (lf 1433647) (lf 1433647)) (node (lf 990904631520952460) (lf 122609103093768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 1098969576329019430) (lf 16309182643) (lf 16309182643)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 89619862028304) (lf 1335435) (lf 1335435)) (node (lf 1581201) (lf 1135043453861691416) (lf 1581201) (lf 1581201)) (node (lf 647241) (lf 12819333180) (lf 647241) (lf 647241)) (node (lf 8121147447) (lf 8117450199120411656248) (lf 8121147447) (lf 8121147447))) (node (node (lf 918813498284261508) (lf 918839888039215168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 138001394393267) (lf 105558753935404) (lf 138001394393267) (lf 138001394393267)) (node (lf 48934106505241) (lf 14093533192) (lf 48934106505241) (lf 48934106505241)) (lf 139105067049149)) (node (node (lf 6107144219) (lf 1080943082922672144) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1116992771199762486) (lf 680003) (lf 680003)) (node (lf 138553297830044) (lf 8117396131735627300876) (lf 138553297830044) (lf 138553297830044)) (lf 3195149)) (node (node (lf 12953329821) (lf 112155286667288) (lf 12953329821) (lf 12953329821)) (node (lf 50033081294923) (lf 7896134317226884448332) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 111063291478076) (lf 68727060930637) (lf 68727060930637)) (lf 3293515))) (node (node (node (lf 2617319431) (lf 117660831105048) (lf 2617319431) (lf 2617319431)) (node (lf 466995) (lf 7379535384781250838556) (lf 466995) (lf 466995)) (node (lf 102158438020455122562727954) (lf 884799) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66527500640313) (lf 9002893916859104002108) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 13892968591) (lf 112161125466188) (lf 13892968591) (lf 13892968591)) (node (lf 4094124061) (lf 1135019264605519916) (lf 4094124061) (lf 4094124061)) (node (lf 136354006221000) (lf 1098981670956531720) (lf 136354006221000) (lf 136354006221000)) (lf 2105595)) (node (node (lf 85837127663781805736280076) (lf 7527136352371890192400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 918844288368394372) (lf 7600959383852160712768) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876131) (lf 990868891083964428) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 12282290311) (lf 981884780365135896) (lf 12282290311) (lf 12282290311)) (node (lf 8634058123378647646346) (lf 9298276018015710412876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 13288407110) (lf 16175194343) (lf 16175194343)) (lf 3440993))) (node (node (node (lf 5033271307) (lf 102265520603180) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 918820091528314908) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973385285) (lf 1004418178778546244) (lf 5973385285) (lf 5973385285)) (node (lf 1121531563521802424) (lf 945863681135755332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 702640708586242064) (lf 14161207443) (lf 14161207443)) (node (lf 139101174472891) (lf 8855274920576303972398) (lf 139101174472891) (lf 139101174472891)) (node (lf 9224371956933029675210) (lf 990910671452045320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658067577)) (node (node (lf 270351) (lf 7896125277042280857616) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 1116998268757901376) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16443547845) (lf 101166478721066) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 1053944579064422562) (lf 918844280247222296) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7315628109) (lf 1135039055815114836) (lf 7315628109) (lf 7315628109)) (node (lf 7852679251) (lf 14764802140) (lf 7852679251) (lf 7852679251)) (lf 3244397))) (node (node (node (lf 24740957921293) (lf 864791194952532022) (lf 24740957921293) (lf 24740957921293)) (node (lf 66524816023607) (lf 9150566931048665137180) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 122610311331932) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 990902975944425546) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 7084252365015470014480) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 7379562420672666271798) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 115458116829196) (lf 6241820749) (lf 6241820749)) (lf 1157563659344281792)) (node (node (lf 1564823) (lf 9298140877041540218896) (lf 1564823) (lf 1564823)) (node (lf 4899512329) (lf 9150512912042392404040) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 120958225186866) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3178821)) (node (node (lf 11142328850567594852366) (lf 963883575726948376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120960037978252) (lf 134155384815624) (lf 120960037978252) (lf 120960037978252)) (node (lf 8389599349) (lf 828755797172748330) (lf 8389599349) (lf 8389599349)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p30817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bf277fc3251dfd0bce2fb82f29ddf0c947774ecb86323b2a762c1af1d893ba61788ee89dbf0c6c76f4ec9806a3b2275ac5131d69085617e821483bb06b40ee41e1835a07820efc1ad03bd3a6e1928e9a89bf148426f433d86420cf21e0c32507810eee19283ba87730c941dc44118a4a1042207c525081d1056292841484db0bec136427185f609c2139c2fb04e5111e193844685670be415942ad85f20ab2155c2f9055507160d581c483c706b40f14eb380de3aca119c1af046508de0d7823688930c9c224436386460d8a247c523091d1236291848c8917148c245426b85f609aa137c2fb04dd08ee0d7823a846b06bc11a4239835e08e20f2c1ad03c90d96191836486c30c8c1b0435d86460d721afc32306bd0ef619283bc877f0c941df444d864e1132243c523090d12262918488862f0bdc18b4f798b822c22273c52109cd138e29084e289c3148427044e58a421392755c3251d553dbe1918f6e9e930c9c7a44f2f835a3cba761c5231d853b860d78ee09d9b0bec766472d8fe21cb239bc73702d13dde2808f4e9eeb00cc1984f738a8618323afc75f0f631f0c3d8475d8fe21d726f8c045030d37b66f68df09ee3081403781e08aeb15d432d4f6f809a15dc1b240bb817602dc012433186320cc27b6c6f10a553be62148ef89ed72b642108ac49ed33d742ed4e5988c2116c2348e5888970c9c2254ded88b611a46f64f67859e3d962818f4e9ec7116c72d4f6182ba11ca7a7c19b1e9d3d7e33982ac9e873d0c6d784571b613d762df85bd0a9d3d6e3df87ef8fe21fba7acc18f0a0614aa7abce6908a639827aace6f08b23a2a7a9c6c10d921aa2225c5f708953d46291862f06aa12326f8cdf508b237c2225c0e508953d3e378852b1dda18527a6c3250b2e153a763c0351d8d0abe17c82ae8e8b1dbc3a2434387da0d0a7a5c52309793d262908523088d3d1e2ba85710db53d1633982ae9e87119422c8dce9dcb1bd47724f418dee0c5a79fc32708953cf62b480410b023cee02a8f398fae1c663dc87189e6f02a41004f358a6e06dc38787cc9e63067417085151e610ac617c82b09e670be433982b09e63049c0aa4f2f8b2e01dc0f14f2d8dbe17fc34a4f2b8aae16022e3c5cb0b8e153a196c31906593ca60d3805d03a1393e7948e6506f2393a794c38506de39d269bc99711f201fc4d44d259a4a34dc69483cf1a7d34de6928d37079a34b2793c3850aae0cc269bc3d31a4b34dc69983e51a4939561ee83cb1ca93c962c581a700ba3c3c0e887410e393c8e36486bf0cc13c86370869487ab0f541e88e6c9e3f0be42f485ed05593c760d3806503a13c6e2ad83328f0f1ee43c34ce78d4e183a66ec7890e571dbc3954cd999b2119c22b8cdc99b3336422d8ce69e3312942954f178dee1aba78ac5b505ea02a40ff43078dc60bbc0cd82d1060d3c4e37283049e230c641ed855b065d3c3e02e8ed69e1b3bcc37986da9e170c8c292852306c93c2605a80d0889f36d42ac8db685e70394227425985e60962783c7130f013c16249849d13e13bae1778eea9e0700b41974f018646011c05f8364845f009475b822f04dd3bfe03683ba9dfb04a409283ba9df7148c75c80250246061a77cc4350842256a77bc7710e9f201c3a7417182e2060c0684ef58f7a1cc63ff87309de719bc336854e814b163c2e740a1814200440524ef18ce2144c35744138a4a02fc2094eef80da0efa776c7790f831f0c3e04eeb83360c22774c66b02420a5a773c2f90cf63b962de86da9dc7148417c867d0db53b862fb80e5046d05662f3854f0c4a18420abc15702d6056276fc56d00860d32389c7f90e253b763008b8a8cc719cc36d465f8cc61b0432f4edb8dea1aa276cc6710d513b5e01483e3018e022276ac58b03d616aa769c2a1030d3b463c187df8fd61f7a767c5d70afd3b36319810704dd3b2e2ae803308d20cca764c54b0a7a3b1e1f983429d8b17d433e82389d8718cc083848a8e6b063c0b4852b0e6a201c3dd47298fca1ca2760c67109c516c6035809c8b5b0c94760452f8b6214bc2d64ec18b2e01dc1de4d6780d6080c0f0473b9ace1cea209c5cd0825105e29285cd082d1ace0f48d6a867f0c8419f46b18d621afc359473f8a4a104a387c70f0e7d1e4e3dc87928f2f1fdc3cb478b86420d0a381c7030f15001600280010ad606d275fc78b1acf1fdc3e7479f86421e7a3d5c58b0b12359a3a0c7f70e811e363c687988e0f1c1c3d547d18ad20d2a382c7050fa114ce2c085330c091e36382878c86830c841a0479f8abe0d0a385c70b0f3d3af63fb873a9d7715ac2c04eb9820204140124eb7820603fc0124eb58ce204a42714b098a420e9c209416782ce058c33482990d2e270e3b188070ff5185617783068c1f185429e860e9367270c584828704f626ca584c9c3161209e44ed49c3850a09dc14189c29d6706ac10781dc9d63129c252849314293abe15e8b269d5b05b40ba8154976b27e424e8bb49d57049409483be9d4f05bc0bb8154848b096c14942418356150c11681c4847b08f475382411b5508f6122824b047a3612754c6c70d7e049c1574241848235d2753cd87048b36641228d729c2b38542eb8e169d4b10d44a54ea388562552750c0450092061a74dc0351d353a7e015802f19053a7674e8d3b07ce3a4274ec3e907ca34e274dc3ef0685) (ReplayFast.packedGroup 6 0x2ccc7e98b3b204e2d9c0cf82e31e823c5c145866d046a40ba55ecfd1033a2af446b88d915b240f429280b50432087c57d8ff316ce01ec04c8095011e066c5dd8b331fa62cec0e682b9204e3d5c5f187730a2604a43a481f307be312c0c38eb7052626cc6fe4abd95de02d410c821f1fe601ec04c808f08522bac5a78abd03362ccc7e98b31039a0ae47ab8f6b8ee61d240f74b3383c217147f64aefa07a3f4481c819d1ed610a42108ba50a2a026479880d104322ccc0538ea7043e2bbc0e682b516ae16d481d81fea07b3f4481c819d15b22f3c20c8bbb0a2a026479882191676034457d81cd014e3a9c10f8fc5056a2d9c81dc74f03361dc47ab5039a07226042118bcea07310d4210896ea06f173405f84148e971d2c56c5035a06a26042178956a06b10d42188b969f1f02e47c7503382de054a804c0fd201140c615c81cd1f4540be56c8afb16762c8c0e682bd205b08a46fc502b8532409430a50298336409e0e682b90cd604847ab8299204b1d943b94777886a24ba3a5c43512411d1e2da82b9039a07cc3a3874b0e9e1ddc0ff815f1f053f461118fd0a0473bdc0ff4fd385c23f4a810c19b1ead3f4637a821b044240844a38921125e066c7f4896f015a10644b285150bb61b2c35782b505c23d5c49d8fd10ee14086211842b0442086c37a9023204a40a481090270ce60b843578515101a2e92814c80d16ad409e4068b32a04b20345775023901a2b12810c0a903321bd415c81cd1eae1dc43a781ff0b66176a7d9c50f1f652dfe5bf896f083e255a5bfc43108462dfa80fc4190856109c4a6501ba03626042148964a03b049c7a2501b885610d45dd50198bda3f3280bc5ed0c21401e80381331f4a0ac27ffc66b1ffd403e807812d046506de01f81b6a01f3b848078234a02b16540f150138cce1a5a808c2391d8a17dc271500f8bea138a774c2291dd1402e280819520154036083848ca017129c78cc52b1e321a520b3c1cd02cd3ffe0e68f151ffe0a62804c62104b1401e1d7900582621392801c3a70d7e1b0c800c4e502ee1cfa7ffc7650ea13ff60bb84e48a6f1c1429b4ffb8e4a1e227fcc7090e853fde38287809feb031c69c4ff3833a3c22724c4a71ed938e672484691c713fc678c852a9fdf0b3c7ee4fed8b2e1cfa7f5c57306c53e463388f909fd31bd44064fe786a610427f2c53b0a8e18427d2c1e103ba165c7d24fe386a610527f0c6af1fbf1b2c2ed47b58f6a1ef27eec6151fb704fc39987789fb3025477d4fd7824604940124fd584ca08da7e9c1271e653f460e6874f1f893f3e1fe8fcd8abe18427e5c6c10d921aba7e4c7250fc53f1e31586da8be317c436d4fc58b7607fa7e1c67b05613e6e1698f9a9f83047433482989f7f157c1a04fbd8dca3eee30a86971f731fa43b94fb7839a0a627dac7af08e93ece3388fb182523e427d7c19d01323c223eec7050fb93eb601a833e9f573adc1384fa98cfa139a7d3c62101fa11d2118c677025608c41594fa582661392398c7310e6d3e8e090866b05313e860ee8f2f01260fea7cfc3a709c13e762e185da9f371b9430a4f99825213927cbc57706c53e560bb80d09f271dbc4004f91874e13927c7c3ab00f13e361d3841282cf19a434b81670ff61d3c0ff4f8b826619f42724f89869e10427c3c34f082a1b442464f85831a3e0e37786149f0316cc0ff4f7f8e4e1de20f8c19b0de218543b9874903de0f8c0f84f578de2185277acef5027d3cf603680a29e6f19c4272472f8e5e1de2793c5bb04013c9633384ce8f9b1fa43e64f1b8a561a5c78cc7e90f793c4e04c81509e1f1d1439c4f0387fe0fe41d3851a9dcb1c2438647cb82d21f2a6b3c5c1082920362e085da90170d3c246480988b632a2403c0e50bee08e2402c6950ab21a5a117c2fb045d14ce2aa85328fff0de479e47fd9cb23d5a3fcc6e91e310f561eb83d48fef07ac79247f1805a3c9a1a1c66f1dc90c9619283428fd70bd479b47e785de3c4a3e8c3191e351f0e18c8f028f7307ac78747b786361f423bec1ad1acd0c26177830883ff0bd40ff41d1834e07420e9c1a703a50d3618d834c836f06940db41b5834a06d20d9c1a50365080617a820083f70bd40fd43a3863a0e8a0fec2f503f90c16177830486070bbc181430185de0c02197c319065d0cae18c832a86670c64199443d863e10f21a5c31b06951dee3be877a8edb1df43b647618efa1d820b4c7c302d11cce3e187328edf1f0c3db47278f861c9a397c7c30e5d00363b7800c8e4b1dbc392471b8ede1c6a384c7b90e111c8e3dc87228eab1f9c3aa474b8fce1d2a3acc7f10eb11ebe3f887ae8fd31ffc3fe47b58ffe1ed23b2c7ff0ec91d263ff87488f93201c3e447b3900e1eca3b1c8070ec51d6e403875a8fcb1f943f447a58fd61e923cdc7eb0f351c863f587208f471fe43d147c78fee1f1a380c7f70e011e9e3fb87a68d7b203435e47cd90121af23e5c80b0d791f2640286bc8a6f1f2429b47c78f8e14da39cc7cd0a6d1c363e5853682d31ce40b4400d8e1a0032384c70900191c06380800c9efb0ffc1df429785e20a5a14cc2f105310e9618e83a487430c741d0443f863e10fa7b8c1ad1ee13db60cd8f6c9ebf0be47af4ec18a423b027a0c2f71e813b1e1908ec69e9b06b47a64f4585f23d12798c0991e613dee3788eea9e3b163478e4efd864a)) (q (ReplayFast.packedGroup 6 0x19545f68113186542863538c3718820f943e8509f85f20bdc2328c37029a0b9283bc53b20ed427611f8c14a1371c3c3c4505b98020be417d82f7046a17b484d82e70d9e0be436382f720b60b9284dcc45049e307a84cc013003a027a84bc58b0b55425600b809ea1270ccc76885aaa123004c00e80a2a11b0a041448b04a11706c40e44c4d87163132606c041181941ee2b485d706e615fa835c56906f201042eb8c2d80a630a679c857e981b100c1a54bf58806017c1d1417fa11a2fd4000817f181a41ac61d8c2917da41ec1bc8c23185a422a828c6d90d8e41425fad08d17ea05fc606906b20fe30ec6148c2318222fb41b980411859423e2b4857ea11b3004620817f078630ec606906b1852423c60881eb0b164232847d07f181942362a9856906e6175c2bf87dd0b55422e83f8c10985b0f0c1f78c2d1882162420180650f6e1e363c683a2a113003c1a047438e861c8c82b4bf59876155c0bf83c3181a41ac5fa832f0f021c143c4871b0efe1c0c6148bed189b01042b48c4ca10f17ac79f508595fe0a045a250838a8e0792840c02d06623c1c02947938f261c3278ec58d1e1e3c7283fc2f905f60bf4833c1df20ce0772637cc3b0aae308a0bfc17f18de303283ec0db0e0141ee0168beca0f3010402a50778a8e183283ac04102220152839c2350466150c836c01903892fd61b6838517e931be6378c3a811301740444c6f97da41ac614906b0db21b1c1bc8c231882176c1ca85d707b62dca626c7b700a610942bf4c498b2e01dc0f2417f981a41ac17d82fd02fe14e42a8853b0a7a157c0e28039002e00648368c4505f20bec11d8c15185230ec18d85e103520d9c17c82fd03ca15a483987030f8e31bc3db8c4d080216241de8c48a0e70d9c3e7857f0bae3102637c569063631ba838c3c90b5541b6606817f05fa0bec29c81c5001e0cfa637c7030f8e1edc2c6858b08020ef46374fd18bc2319e29b85808307060c7e889f282ff05fc5f64c578b1a0e8a5dac9f912bf41cc58b418388d6126c5da417f981a41ac36c818305f60bf420a817f0f16003c00881c50a820ef20bfcc0d20d6060c36c841502fe11ac83686cf02f20bec17e878b001e004c01a81c502e2150c79f8c0109ce30b48388c67018e257421d896082ff05fc8368c0d20d61b640c182fb05fa0bdc3c5833d001e004401a81c5082a05c42a083bd180230b44af84b7038e26cc62b507384fa0a045a74c5783061b6420a8c5720e3031c201895a92bf031c4af417fa0da1b54606906b02fe12344f980f1175141b68368c0c8f231c1c3c8497b92f6127447c506f91ca09fc474506da0d61b640c182fb05fa10543c5800f002200d40e28541077a30041e58c2ca0d70bec17e90698aee01340e250678a82005c0e250658c6e130a76bc05f1dad418e2af8ec6a0c317ac305505f81ca17dc11d505d806a1e2a82dc14d0d5141662f68234a0af017404550558caa0a4a829c06b03b90d361bc856900820d32828c5db05fa0bdc112503f894240fa827c2cd0fcd25564aa8435084225324aac95508462df2826c54306c2412e222848e8be317d42f850498cd21a5a823c099033a0552822c1330cfa138a78cc6e31e31410e05780b100493dfe7bf8308a08318c41394fc185b607347e0503f81f6187423949a18842268281ec42f083e29ba81dc42114b13bd60c7811f09e23bd42955035a06a38cc31e8e98a06b18e431f8e349c23384450784a313d540be50a8b8ea05b40b456b84f1146d40b62778509146128562588a14a04f168434c4ff5820e123a7f6c4ef13313f8e0ca8118971f3f8c5c784b313c93f8e24d849d13d52856257849914293f5630e86429cab39546924fd189662ed27dac0e301be061a7abc5050a0e13b45404f219e421414284898e9e4327ec28389989d3b3a747314e438962129c5c44e11895e12944f14c4b8a0a141c27f8a7897c3199c27a8f209677064c16686e505060c124b7c42b083225ba27cc6e50cce13e47dd4ad985f2049c0c34abd817a17047f1497d824e0ac249dc129075a1392497c177068a1024238843909c123662808827894e3d3a3bbc2411fa91d2e37685a10cce13bc34b466f9fa22af480d90350e9640e47d988d915b210d44be88270cde0b8c49789468cdf236421a8abd1fa2406c81a874b20722b64413893b1f6625f428a82bd125e251c0cf8f411e2e085c145866d0cde1ddc49a823503be2cc60e6902c925f24ec15e86ed033618548138771125e1d8c2e684131dd23cbc49a8aef83720852413cfb312fa209c28a867305c2049c7a286af1e2e1b0c4a38415069e25ec1798977059213ac21d8e4295b323647e88abd2072406c7d9874b017e1ddc2da843502ee029c28a897d15b224ec170903295b30734335812103fe1d443b282bd053123667e88abd2072406c7d985150e9626045f1819911b205dc05f8afb20660b841718b3b204e2d9a46ccfd1157a40e480d8fb317c6260428a874b206a23641ff83fb07562f7456c84eb206e0d3c1c78be109263fd466f48d983323ecc5f188d911ae1454049809b15b2104c81b83ef07520d4c1a7802517c2048c577867305c23d1478b822b16ce0a4c4d98a1b0592127425e8e1095df40dc1a78be1068a173459d81e3042e08545b381b905720e6c5918f5709222bae07e86211f6a1dd256cc19915f6) (ReplayFast.packedGroup 6 0x445c88cd0a71861445e8898c0f08b2114c63083450a4644561ca84baa227444c29e855f1e92311c22d8c30a227303c0c281730a4a445476390d1221a03445f78c03185e444c6215115a22a30e422b8c30a22b429c61c8467188d31d622e845718e941d60159074a227031c20185d712d9444608989e2981f148c2928c0e8d5b0b843565089a1120d7a887c5230a4a0e3c1ae510d8dae1b142ed510b8f0644263ef85a8a20f3af43885105807e160439d81b4a1d3148c29290e8a20701ac0f051018caa3d2a87fc71b0f292f365e18501179943f612d8234a1f71484292806d078143e601a8340a1ef148429283ef1dfd31de63884c718ed2f965f28a849fef108c5634f2b9fee3caa87ac6890c092f962788be4a1e708940e3821495ab13c456a40438806010a767c5531d9d43c61c287c2a19704dc86550ef826e146a876c70520f543ae2b5857ea1d315ac2b48c0f981e3dbc61550e783361bc41848eed1ed943962018bc2a1bf437c04350e3884625ca06dc4c701b5438682b8ffb0fa1437e85580529783129c5e04043808615b41a550dd8a7a1e2a785c5230a4211247a480190a863c2a86dc6cd0d8a14841f985170a32053435550d98a4229e42788bdaa1af148429290d580ee165c1e050d38bda08e2868c3ed218d433e0638904a19b1a9c28d50cb8cfe146a864c0170139431e290852507760ee400890c58a761e2a861c419084227da860c9ef0852280a85fc52513fa108450650bd85360b9a85dc6cd0d8a1aa285cc5230a420bca85bc017078142d614d82e4943309cc14948c3918613c42848a18a16717b43094fc5815a3f1266eccdd01e9408e05685bb204542ae3908714a153066c378866709de0b348278fb99f721a52853c5eb1e91424e32a84bc85e70c9c1794c4d8f021c143c4871b0efe1c0c626503d8dc61a6281dca791ff313bc5394fed8cfa04cc1584fbb8dca199c7dd4f978ab6424a7cac04d1f2d264e28085fd0ff23d6c321497ba07a40ec52948c39fda264a3f0c6f90cc1198e37a86628f3b3fdc2bf470d82d63e52385c4b312f51c1e02181b4868f0d1c654439f8a8e078a1a4c40312d10d1e2ef8013063e0d1c2a18563194e093c64b8559048e324c11c8295053632440d3839e868f329c65280270ab2093c64b8347066e0f0c03e80350022003c21c85d706920fb465186890e0e1f8429781eb1ff23242383c45b0bbe03643f287070c0a10f431b863908d612fc65043498ab232742c4870b0e8a1e743cb87db115e07ac1a48c908e171004201836119350d2664e805f0ab2093c64b845b0bbe036418f8707087a11ac1b18c9b08061d143d0870b214e077420988c316f200341a4870ca14f0a6c838c24719253fe61fd85971e9a078c0f082a30536081c2fc8ff90c560d8a7fccf7103c6105482283c090131be432c87a98da2176a384c30b05cd170e25989f0868f0364654845b194e093c64b83470f521f7c1f18ca7194a175c0088bad194a155465385c30bb61be437a86fd175e2ec45a586390d123d3a2e1c5c10b8616f41de8c9d115e07ac0f08c90868f329c65285df0022003c21e843f08d613141f185d7175a0d1c40485db0b821c241dd8c9c90131a9428b47098b8216fc1b28b9d0806326a1a3c4c5194e2fb45f78ca30d12131c5d88c9d1ea60d0c1df433b8b2e0efa03ec0350abe0cec19c8347101201f422d8d0880fb0044013845b1bce036429d831f1bd23fe40f581ed1ae236ac0f181e1053607dc1018d851ab606a42b5803f036a1cf438c870900fa03c40284ff987c60e2c554408d87c6031c0464f35898622f437c86da9e3b145c094851e9e1f145c28f8c0d8252139a45ec4c30c4e12ea457c5890bae41c21a3c3471ff11eb62b5803f03691d1602f8589214d0e7e2c58f0f1e510d1e29e853b0aa214e401380130022003c06c90ab0bbe0e7c6538c83049e325c1a387ad0e8a091c6498239052a0a6c7948c90868f0c7c21e843f08d613141b183bf193632742b4805f0b120f5c5b688bd068e3b921cfc53d0aa23cd41cf90a90e711e462b4837900820d2a39cc2471b051c3e2b483791819166e21f87910f6d0e7e29c85510bbe036429e853b063e093c126823704721c3c3ca87ad0fb210f421f846b098a0d8c1df8f1d0ad20de4020834b0afe22bc5b6839f0e72166c6e44f1d852a362c6ce8dc11b72096c14d83d71a9a359445e856b03d63c72387c29504a61d1438790af2166096c6cb8d871e520a6c6af50b3852a35647948d490536350a794c58b03d63ca279ac5df063e3cd485650b18ce61aaa857c56b036d3cd6127824d046e08e46838cf719ea094c12d829b19de33c40d2856b007e162c79a50ad848e33ca855d0ab1a113b3e1c58ecea15737a465490a987c60e2c5b650a787ae0e8a7fccde7004e004c6f2853d1a0a036418f8ca5048e093c1268d811b4e365411b823904b60a5414d8d571ada069401f858b03d601747fc8f289feb18cc7fa50a58dd60c14851c7f50c853f7632a8ce68bcb06347ee40db81b6179421f505b8226015260dc6550c1d1fd63bd87f4982b416c60a8c1b0486307a850c2930c6e160284fc6eb0c8642763fa877b061130ce37583089837416c60a8c23213a306c60082f905ee0b9c172814d0d9e1b1c354803301ae427c17c82fb05ee0b9c17290a1026e1e2439580f50526))) (q (q (ReplayFast.packedGroup 6 0x4141b04327864e0c8c2435213835e0c9c2fb854ea42312948e789a2905f20b4417854e90e721c4439854ea41f050c051520d849e37726bec2471af9482e3358121099d45e68bc89a301e6261a35aceb9091919262f586108c8b192435a8644a41303040c352079232107c48a52058f7e1ef43f787e90c86480e35b8f2ca4030b843554d2787d6349a8eec48d23ba121a809c06f03c13b7676e8b9a977f18045df47cd8f9a404a39bc7650e6d1a4e3f787e90bfe1a4a8ffc2cd1dd947f614282871335402e0ca89930bfa1adc80551fb8a2a1aba8fcc1290a2213928fbc5131f3124a620c8928a3eb0a6c0ef4ae5884610ac57246998dd20b5c2d385ff0a0a1a62040c081144d40f608382729fe33fc481e51f3a3d235e41bc907081fb03f423951f181da03c453a517981da45e28f7c435084224628f4d1e91bcd47b6020834d23d743fc02946938d261adc32151e9848e36028f3c2df047147960768a76a3c71b8c280852a96470a2413e8b22a3c3067489351df8a120b4c77651dd820211328edc12502a147660ba8272a3af03e412c4bcf844e09625ddcbcf08322eea23ac61d08e947567b78394a3a712745e951d18082460c84751cf894e12cc56751cd869e173a8e5c0e1030d4726347868b1c61471e099812b089947163e78ebd0ad9470e0838270a3831b2c361870785c21aba2b6c56d0e0d46fe2598ad29c87038472151bd9f6a11328ddc9df167a0a245ba51b996862c3c13e89e8a36f053417651b5a36a0a1c13d88e4a36b24d413c88f8a36713a41ff4b6793b20a1c5b34dc387e60cfa6bccdc3048e35e28c5c069231546c60a683f487a336d468383d11b9145ae8b58db507ba341a8d7cbad0b422ec28d6c5a10b462dda8d0d1a11436129c5ee51ab969a10645aa49db93b6129c5af51a982660aca783cf0700b1469e01f9172a34b15ac3d6873b8e7615fa838d071195125b64b6841912c5468e2118b54a34312cc2528a0ca33f187c4c9519d809611fc1b14e43853a08e2708ce431c21466e3ae87ef04b2091c32151998e22014a8cbc4b3223946560788942a3271b7c2ff86428f97187c07c87caa32319542b050c9801e43228c7c49b134946361238d4495a726a424e8ad2a317050404e518980d205040515187808242028c2c02b19313db60a680a09ddb3db47769154a3073ce402951818c763a5a8bfcad10bfe2b3a8bec01d013945ee0dc8270a2f303c451651778caa130a8b9c02d22e545d62118ac2a2e7014c8b8cf070f8545be10885ce952f45bc16682b7152d45be54782c1154d45b68b68dad07ae33e28b6c3e9079e33f28b5c3db07c633e28b4c06b013d2b6e301860115b5459e06e8236a2cb00b41c29163807e1eb48b0d10700a5457e0ce814e800b15ac1be857f0f9e1f5c75e8787000a0cba8aec37d1e21456e3ce832ea2b31fb4321515780e607827bec21103bd152e2c78f7c845f152c11751438c56450a3f5c1970fd543d62ac90f493271b7c4c9408d805202323bbc0490eed409e3709026a0171b8c80550078cfa401a895c0e1225520fe0c7883e9eeb13c47ba436d8aae0db2331c2f90cc541ee2a9907a915f154c4574e438966390a899c10322653e161678f84a09718ac825493b8a2224ea7cdc18d1f353e462878f909f6314447d847f186321fc28aac6f106053ad62908eb4a2a706bc0d6915185ce453e176914d824e0aca878c55721e1452e01a83ef1e7945261c1845f0661451e26883bea28715342a58eb9004a0d5c2464e4989d63922806c3ab017210425bdc6332019264e252899284b3187c12c496b92d6254c2118b7a92ab44fc4aa4e738252138a4b5c431083e25aa66dc24d195117e636886cb0bf23d72665ccdb07160dcc6654cdb9ce60dd466d4e4f8cea450a1afc04b06bd0da67278ccd06d2330a8a2c17502da05428a1c12908821444271504d8032040482651418b1e0f0289fc431085e107c4b6513d8ade0d8289dc6d90da2148c082848d2273011c0c35137884e10c420f895aa26b10c4217842712c544ce0df8270a263128c25889fca25f090c6be47eb86023bdc3f54e51833a02c40c34cd19ca244bc6688373198d44be8978e5186fe3942897ccd1198144b61ba8dbe9ca30e2c1ba8e5099a30df41b48cd0a25705ec0bc91298be208e2893c525016a061a41fc4f10a5520f641e883f0a9d31fe24d8c7e919f12744674a77932e03c453b5125a24a03cc07689d4a24b262c0788a48a247165c03b85150a260efa890c5c50a9d3fbe0c786f11fdd447e03581e2a2271b0c36586a8a1cb1bcc32c50cf833e0c5a7bac11f031e04fa63fc6e91fa931de1238c1686db0db47ba4c4d8abe41725fec5ed0c192fde6268c25181e1b5c362852517ee0de4020911300562ff42a985db20f6175c3eb8bc50e32108c0294bfd97ee157c8539113181e06140b9817b17fa034463b8403185e43440a88c09219e31fa63bc52512d2031c6014bfd8a42149476390f718fe31c463b90e497ef303c8898bfd221a175c0c281730a4a2f14201842317ee25d487b80d0a1db09246104c4da1da303c1b685570066444c1988c4d17f944763748ef4a2372f142118974a1db303c1b68557222600cc19890ed0f01445e14d82eaa19f04f48674f498a4614847a484490a7a004c1a050dba0c6436a889d113222e30942348c46a22f) (ReplayFast.packedGroup 6 0x477629c853d242a4774973c44d00320d82972c5730db54b8e0d58214a5c3104c7978214964f0b041668b26a5bf065c30a4e5d9cd6115c72e4eaf9d5e0b2415b8a949d5f3abc54f522b8a8a48aa815d02b15320b3455a502b85920b5c5a34f838cd2057a3b2c1e91b4d1d4633888f501e225ca0b1c1c704e5057e15c81cd0dde16d43a881ff02be058c81547518ea21d3c3b287710532056c7c14bf797ee30f28b6c32322d92da637686e316d1485e28184eb14f9452601591488eef03743bb449f8b22127a8ebc28123ad47de31992169efb16447be504d8c5641328e1c67123ed46fe31991c2a0970404825493b8cf224ea80ec2e12039463e27490e69a3b0f8c1e48d1c95a72b4c8df918ea2db15bc2a743d1a2da0f4268dd2df07b60f8c68d52df9c460f7469052438dd214aa758c5a91da20caa5eac3c91c35233e758924317a920f641e88cf108520f6259849b1079490e2599242a5bb33c46d449a3934612c45564ac99346127456449a58926129c4d24f3d87e23cf296dccf903d6358a964cab708422aea678d2c903da07a467852c9a59233da91fd23f1d854b662178427083e2e8a96bc421178e12cc4fe52d5869e2dea969c45f0ff9106e20d8b78823304643978300a5a30ecc28c52af88d24aba963d2c71bb54b3e39287e30a5d474e2528a04a2df45bc5068493142545be25391d2893f15c48b74495892a127c2558ac8a59b2ac42108aaaa5972ab44d1849f159145860149160a59307ac0f68d60a58b4b1464152c79ad207ac68052c583d63242698c3e3079234c2961c3ed24a94b0691b89e8a51b4a345b94c5780ca315a745c45308ba3a2a95fc10709794af66e7845b1bc54aee566842115814ae65d68421173915762ae8de6a56f0fcc35452b58d56418c35752b38d961b0c76386a8a563156c2ab8de4a55f11646ea522987b648a26d7cdaf08b636da956cb8708422de271ec8631c7a22c42538834a5234a44955c427085e230271dc5c51dde47925bec41916f92dd671d8b749c7b22c444e8f67109d32e671e8cbd06fa32e271ec38b06fe38f241dceb1107526e613f89b88423084492552a982223642466c407014920ee41d88cc9e0f1f0c0168f069ceb06bc73a506f8bee41ba953c4031b8d4a962788baaa54710a420c8a6ea5430a04581529f9a420f2c7145275975a140c53249db93b612cc93a529d8bae369a41dc4b310754a6e2d18746a533005400f80a2a52f07347e25295833a0342949c6d10ade485492d5291915a10a445a51bd8db21b5c8de528f8dde0c22946c42116d54a2e13f8289136d4a260d581c8967f4a242178421167d4a265a1841f16a949d625289d4a4d749ac2179274a50f0264939c5150e1a411a935cb4d084e2d0a933c42913bd2f565ea849d141d47361d384109caf12cc25292429cab024404b8eb69c8305b40be80d09c7712cc4ef4d25872a2eee935839a90ef21dc1ec83c71c6d21de72083c51c751db6365812b24e60aca3b0d26717751af62b791cc8a6f21dc29b429785e2187c13d82290d7a1d843b6825984b2058414b4b3b8bfa12942808f1887ab349472a83d507d60f9c72b46458bfe191459d50a98bfe42a250aca1506d11fd62118b3e8c8b1fd43225285900e3fd27a8cf510a9d4a0e1a7848ea5030afc1608a4ea09f17fc36f8197050a413c3fa8fd4a407480c8c9527f8fd21a4293ed27d128939d693980249be31b6436b8e751be2071293ec429127d49ee14389cea0df03942264947a0de251c14388e8a0df0a0c14288f88d03407c89b894a8c831f243408640926b10d42158b4c926324d48378289050224c249ac94711f209f449a404f86b6013a93cc41f12e149de1a9804ea46f10bc91b527588522cf2939c6d90dae03748e5527189863642937c477072949b62b78364a4d70d3c25e52698bda08da8f2c0b5082129de8f28a76a4cf10a42108ba496c7293477a8b62a4cb02c402752638c3a428a73ac0492489333673a838b06e6333273acce106ea39d2930c19b031e06544c5525f9366364292ec4f10a062e1292dc56f06b9495e29c9256a3cb47940798a0e8d6b18042ff8a10864f0c9c35a4a41856e0b2c1668a40a4b31bbc5cb51aba35610842148b48a4af14ec2e752298ab645ca7edc18d05963f6c91452458db21b2c36b86c3248949562c783bca4a701a40338186a4a300d404e4ed38db21b5c91d90131da5493e0078011018149360238360a49716440f0524984524022923c073030d49167a381c4a487126c5045241801e005c0514023804600841188f5ca47f041c9098272a47b1b7c25985050a55486e2ff86e924351cd6278811f0e6948ee2c881dea4731ec43bc5237884227825e7c0f9179d48d636586c30d5548ce14084b30dd2466c164877522a9466e07c861f233548c60d78272a45f129c251899ca45b10c4903522b80360d82914c18d05960c128ffc50123fd489e2a185470b9d489628a911294470b2c15b8a22a2af0ab48ab82aea447477c5165211a44609ca851c289167617fc85151cfa422473c4d4522382ea0aca910c34f090d487e0d581af04d948762c89102a437481429551218b92448290bc107242e3fd224ac9a3092a269290cc2d9144912d609982e8895312a455989a909562b3a254c4a9096a12b455644a9933a12a44d152178bee09ca90ac48b090e)) (q (ReplayFast.packedGroup 6 0x4f4616e90cea79f18a432d5171805a45c29e6c61f04fe190a73fc3c51cfd1a460ad86908647064c94740fd887603f2190c32106460e5241fc6e9107d4f2e16e88b2a7930c2c96e523d832a48f293fd27f0f79479e8f38f409cb7114c72d53c786420c8c66853c585a64d4234ac6670dca1a529e1c07f0bc94f060bd86daa77f18a413648b3824e0aaa39ac6e30e6920de41b80f111654be631492f8a77b156c0f585ab1da21f0a8b8d17100a94eee36486bf0cb94ee622c8e86a76f196c9dac6c90d554b4e24892d282cf0b140b350498b4241229d9c19f05c63d029d8c17502da054a744c4591d114ebe6d286b38d6637829d6c5c1081d105e05f8416a757124487353a9843607829d3d0d3100e0384760530d896e4c329d2cfad02a14e8e121824f1b094e8615d904894e713b428384ff14e54e7e37984bb0cc13c9e03a83c09b6f3c9c6db5209a4a6482291fc3550c6648fa3abc603094e1d5a9cec435120d1d5e2808756a73747c40798994a7331bcc3305175a2ea247a6d6cdad1b6a0f146e44dad87b60f246d64e3f81ca3b0a583cb0704f238fa9cbc6d10d8619821dac0b907694e569588db50aa636ca9c9c6070c12153a9c8cdd90c7637728c0d1811d292efe37d8bbe938b277416089c49c7f09dc4ec4e399c72117c2308e3ea71f12cc776538d8202122a858c6f721612c1e4e08283160d4e2e0f081dd0b2a0aba3cec32b0ad61e729c4c5730c4e0d92686c3e31a1934ae9a08d4126820f6c69553878c4e122a9c2c2431b014e0e019832ea70302d405783bca6ff0c8c1aa810126fd24a65728928800b155c002537f891611142a7537d8aae15ac8ad537b9b2a4de631c8d9893ab4d1c4ea43b5876a1cfa9bbc42314054dd64038ecca6e71704936407d867e01f419e5371816a4c4a9b7c51507fd40f6319903c9e570e1479590f09e53134483747438e863ca29b6c34f0f454dae33d82b2a6d315dc0e38ecd038902060408914a6cf3ce42c044d58b2613541df459780ee165c0f050ff8bde113283cd0ff20f14d962af8612a6c71c0c3c8536189a21132942d2851d9947ee37b82e323f531260ee80b918914d7e29d85470c254a060a99063029d2906520928114794d762f58612a6b7151c2264fc78a463f1a9acc5f104754d5e80e82af0cee184a9aac19d02a5430e05a8f87069e39041c983ef23c9430686190c0a6a74d4c233845d1bb94d4e6f184611bad4d46372811f09fa17929a7c6731e2d4d361a791e4a697155c1c29080a69314e42a1861284b30b0412c53298df64ca29a3d347043e23c29a3c221086a2832923c1dd00de491a5dfc28d0c5219824e1c9c30c062efa9a2d06f1fe94d0e142828313f134b61f083df1a594d061ee83e31ce14cfe4e8827916013fee1ee8031065e3fec0434e5f87b6397a99ec1ed19e915762ab855ca6770f2c7404d319a6234ec1e58e7ca673168c2d38bdea5c706b497152f98df20a3c33051cb85f603fc8e592db8c5209ba7f8cfd7029d3f8e96d8db49d0b3af40d94e5f87ba0f6469f47b78f6e399c22c8e848f6f117c2298e5e8e5b12cc21887750fde1ebc3968289086a1ba423a80fb25f231fc7f1855500821eda3f3ca5f0a122ec2349c6e5050a1f9c3ba86930ee51d5e3718ff08b97239411488e684b309ec11486690bfe09643ab825084b31d6c3b1825882630bf42e586da825b04c409653378df6198299ad3330bb53f7e35f8fdea6671be437a860aa66311dc25e5315898612f41a79314a65f3b34996d06f1d854c6e207931b0e7d4c5698a8414a6570d3c1ca5329851a433a993c6750a9e0ec42725319869e4c62992c5e90bd639ca991c1330cfa0aba401c8030ef61852405c627096e202a990c53f0a9a182a98fc55f06794c762e4835908294bd636186c125e904b60968024a63705dc20484e6a6331224243817d0da21052974d2e90a9d4c5e20784110da24c560be848e9ffb103c20886cb1ff93ea60998fa88ceb19d433c854ea627170439f47a3816a10523ccc7a30f314c462e0930f8df2176a986c6f90c4e1962985c40924994c26036809ea60f019c036873e9ea30c8419a8f508f4b1e943e9501f8c7e0e342c243a58b120e925b5c02900a51a06340901f08462daa624d23b18921cfa982c6070c124482981c2fb0c521b6a19dc077067540fe026903ea603189c32d52ff802a007c04f4ea19d420712040c083010140fe2bb8360a02b0a8c80a4f27848e35da76ec5f104693afe76e86030bfe2e222f7c5f30bde1b6a4e1cbb10bfe2eba397cebf211d1a464e182988c8f17a42f386da827f062c16d807f027d178e33982b289eb199c27a86908b370b4430a40ad815a3c9a264c6f103360c243ba87ef0c3a191c97980fb0e5e15ec144861d0de2066c17784210baa439c18487750ee21ebc3e48475207e178c26480d90082166a397c2890e5d1ede3ba87af08ea108c8478ebf0f6d4bf631286230a9d4bee37988bd917a196a97cc61d0942191a97bc62725eb0d3c405817d08291cbe7f1872f1ef54bce30e86eb06121dd43d787ef207e116c321447581f6128423a52e1844a02fc2e692e0a13b1ba4142909d18fd4bc637986a8a5df0d3c81b52ed85123dea975c2471ab94ba600f83be891b181c87240598906012c1b140578c4e1232000c0590002015a870c3e921c14b9e2a0854725cd) (q (ReplayFast.packedGroup 6 0x9549d986f71de20af412bc83105ea153429f85490a8a0a44145881310de21b4439882f10ba02a42da887a8403408477b820082bf21040af8257035e06b408e8f5f10620734425801f002a221c03d809d25320a64810821f11110a660d781ad023a3d7c3bc87331eea2254338850f0d5e1bd480188970842223a12bc1af035a04747af8831039a212c00f8015059e079c0f48889043e02746834255906207dc11241f9835e06b408e8f5f043e205c21a8221112d057e0d781ad023a3d7ca0881ad1ac1047641881ad105a216c43e81f9023a057c4408509109508f640c84231141057e0af823d106207dc0d6882d10fa4b7404c8225023a13a442d8255103213bc21188a5114204a412b4255906220b412a81cd035a21f40af823d03ee4b7404c822510b6047433484e920421dc43a787631f8a40c414c811b0a0223144648257a0663de20afc831105a09540e6887d035a4b74703815f25fd09560fc885b023a1404448411d83f221f442d882d047a20c40fb81ad023a095444482ab0b4233c42d38897111a026440b8f4f084610c4248888f111620dc406889327ae126c44c4255835a21f441888811059057e0d6882d10b6169c67885a1013204fe11188c0823b07e443e885b105a08f4418801f035a005408e884d10960734334815f10ae04fc9fb8cf0827f19a437293a10d223ef208ec1f910fa216c416823d106206b43068889039a04747e08e050ed61da43b187330eaa1fec09f90491032229c12b82548c1b07e443e885b105a20c40d68f9b0ee21d8c7e082ab19e24a646d283f31122366c22f8f4e855721f46d4425790fa20b40d6801526e23cf496e42559f8a22820fcc1af035a0aac09393df10b607e4284825483f306bc0d682ab024e226c03d825703f2216c372811b055a19949ef887d0bca183411188d48c1b3ef40c9882a84af20b40fc885b0dca06bc0d682ab055a199409393df10fa007c00a809d109233c43b987e90d2e4f6c12ac4ef10a907e60d781ad0556046c093860d27be21f442d882d047a20c417a801f03560054452887f109a13f40fc8819013a4f7403f87311a16095468b41f9847a06bc0d682ab024e213442d93df114a13f4306887f055a199443e81ab1a9221f442d882d047a06b40fc8e070b42088c45341f9847a20c443e885b105a0bd40d781f90446229c37085a10d2e383c12b87fa913721f44168887835a4b7243ec85b105a08f40d781ad05a20b6c9fd88b31099216e416823d035e06b4455887d05720b3c44d88b310b521f64168831035a21f444d8881839a358243ec1af035a0aac093941290eb088c46d486b84522202424c6e525be3e6c408482d905a21069718846905b08f443a884110c2212442f86e5035e06ac43e885d207a21144358871105a1284931487d835e08a46ba4849835e06b4459484190c206bc0d6884105a60aac093884684af095c3e44845835e06ac14793be90871e6c62b4833833606544194841a6a221823a9c03120ad18360d781ab035a0ab415586c923b108f610f8831035e06b43e58753047a0884442860d279621f442e85a1058a0734703460d8ea608f43e58849003e06b400a809d10ba0b6c96e423d908215340d7853f003e06b400a823d0c1a1bec867831702d60aac04e940725ba361c13c882c90830a4429f854d0c1a06bc9d18753052214fc2a6860d108206bc0d688432796211412c85ff10be16847264845906206bc0d68899045237e40e68870908736ac2ff885901da210a420c1af035a088442088d704b2225c9e580ed10ad1d4e41487cb110e08843a988da8f9706bc0d5828b04da09ac360816d062d1d4e4228191282a237441880a90f96226c3a988748f971b9c41885b505ea06bc0d682ad0556199408d87ca8ea72114a0a88dd1062073478a87530eba08a48eb541585221bec8679413908a03b442d5411a822217c16a884aa8230af415f8846a80f501c16082d710bd501e43a82bd113520f60d781ab207a153429f85490a8a4efc41e52e381e621a26c1c23f1b0520c64188219280e4b8c211821b1045503e27588a2a5c74b8c10d88c6a81b12948f1540b8bc60b92a04c6f50bb5501e41892e3280b10d4210881ca29b06bc0d6914ca807500c42a84eb10a5500e278850311914d4615d885e91ab235442b88db26a2234246ac6ef2806216c46a811f0bc9500e2d0884726a221b2a00c857119603bc42053ff8a9a14fc3098658a7fb40f425f53fb90c222ac1628888a7f321bc45382b9112d4b8e05f85cd25c521ee335812103221b9c3e54831906203c443d53f784460272824c6e120914f7e09993dea7eb0e9c80053f38966486a9f8c3210e1a02547eb53ef8b9a49529f6c2e31e2d4fae15782ab27d3165488153e7824e4f2c15885f50d7e08dc14590ce9ed30c8437c8f68a7cb192c32886da865715fc19593e38a62442a9f0c46508b238aa9dcc2e102a533760198cdca5a71b4436186589cb310d4214891699bb337419847fd9cb21ff496993b89f731b947dc830286e30da41bd837099830b34534437187120dc466053df835e06b433e82b2a7bb06340c58818a7b7142434b53c789ce1384338851e906f4bd440646218e1a053a190c321278e20da07ec62101f94f6637c865aa58b4b1465353d78df61be411253d58c5209c29e9c6e30a551cc60548731027d) (ReplayFast.packedGroup 6 0x88c3404ac99e0a27cc2538ba894c713a485d43eb87d614842928a6308422e842758b9c94c70fac29089ff976e13ac5d649b1936214042758bb8918f231c53484ef14c526c65d884ef1755231e2788509177122e663b8c469147228c28192a49147298c2758a5e909329742108a6487d70fac424488f807e01046074867801e4252428c555188d21261ef83c718e10fae29085251dfe431c4248c6307d63012424c3e507ce3022414c4a51eb1208e19f833d001e14e41b04645850e1912410c49d08422f0240fc491103e108450691a109264e1c509481f892227f424984a513fe4e1c502481d903a26bc2598af6903b129425389b08913228c080848890330fc47b64811826619f47f682af0b2e3b847d4423d902208f437e86bf0dea188a11ec80d04791976313865c902f07ac6f448139d7a1c14857825321412046944811d106207dc30a480fa07a0a4a30ac30b044908f630a880f280a2044110823c901f1854a02880f1023108c463480f901e185441880a9023a0ad440882e11026219c4479021039a1dc43a78f812811204e211861490230bfc7ef8622901f185400f8015013a203c2118850901f06b40d782ff023a0bb417285e30236007c2a493df0782203c1fd84e9023a0ad421186f12786219a407c42b084622e230ac615280a088441146159022206440f8829103a501441186150326203a30ac81310321b9430a88171fbe4532408c819103e20a440e811d056a20c440893dd10260ba49ef884910421dc427e93c515923eea40fc81f023a2cec17180f310212cee40e823d16d2205c59d880e96d3066c37888130c2b047415a8831039a408c30a4b3b823a0ad49ef82e12806209a564c74f03d63f1246bc5110252235a4d2c9a515912cc6025913891bb22240a848db824e4ee246bc19d1e2523561df85930d5d23260208ee4918b36ac1238d749183067c17181290a26054a459c0bd004922ae28390e6914f066459d48a3890e2dec31582368f271e4c1a5443f81b210fa450d285207e46fa2c2c6d10d86196a2c1c09101a114b62c2852d0b05227e015905a913715bc9724899892e1874275843b1ec21fe244bc2d71e590c861909392912b0c84974489386424c9a33ac3210ce904b6190812c91230c847f8488d86423f62444c3211fad221e19092fc910b0c847d5488386424c12440c3211ce921fe1908e5490fb0c8489045f9864217e243dc3212085171e19085c690e70c847ae486f86423c32436c3211df50566190815890d70c84779486986423ada430c3211d71009619080248a9f0c842a7485fa15a342242ec1ab1ab606bc0d5918c90b744b4652485799de07ac6a1485589e23fba08cc193023107e60fc83f89097189c25b87e0908305e49e0482f86ca20b625e8398904b065c184481b809a4da2340d1370d01205625b92f68eab081c3aa4623a2a60472117c54d045d1236311848c8ff71bc45b447cb80d640521dac5c5076902ee19081f7106202ea3b5c6df24091da613d919a8ec738ec3d147558b223b4a3a8c36724591b9e37290a285570de48f6422f8c5a08ba14cc4611d15095e2b88df084ab02f493b40218a9a008479f87fd116107e61ff85110781057e2ad85a8823b0aac08e82550dea07e40af88310dce0a6428a82570d5e1d44110902910310a66373883103f20aac0e681ad053209540af811d0eaa095c97f82211a2a20641f090291c0a144c41047558446206a373c83103f20aac0e681ad0532030c37392ff1a2a031c65546e7823a095437a875502bd0aae12b88130556108c43342ab84aa3fa408e42978a2a0fea12bc22304ab07e414c815f04aa095c14b82ab0ed2218442e90210ee21d8c373904702523ba443646e78dce1da612a815f0ed202640af82ab1d4e4a5412a476985320aac0d6883103f2073470281af1bf20a5c70383df10d50aae0af825703f20a6408e88310a9a008429f81ad002a1454289878b089a0aac3b481cd1c0611647004769823a057c28a86e790de10a443242ab90622324451902910d10a5e14c81af035640f442284bd1076368a12bc21f04ab07e414c815f023a20c40d781ad04aa1bdc9d98ef1052e1f2c12b8b3111090a5e14b815f023a095437b8ef1276607e414c8831035e06b43e58257039a37e4155822911050aae0908ffe852f04740af8255276620c441185b505220a5c3738824852f07e40af811d0dee3bc4410866b27660a6414887cb104a0a5c40a41f9906207dc155876903f208923b4c11d0dea057c15581ad035e3d7c42f829925ba4bfc3aac5151fc10aae0af811d250e0aaa359d04701321c32155c1af035a04747af87688533057c0d781ad023a3d7c14c86b30eaa026415582b90ed3088c30642ab8ed20a640af87550132088c15547558eaa06b40af811d053206bc7af87691fe61a4411193f88ed3087c14c475582be047493982988d670a640af86b310ca026414c815f023a1acc93988648d670a642148697844621ba348c429084222e2338c0b50e7d183644b842911190aae4538429113d0a6630682b70556047414c86f502be19c477888a48ce30aac430815f023a06b43388515281e1aca338c671055610ac44f46718556183440c82b91025183614c8221035e06b408e8f5f11120b2442f42ab84420a660d781ad023a3d7c14c8817086a225a14cc11d02be))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc3554c51883e2502627c1772065311e36486bf0cb5310e61e8c99071636ca61ec37d06fe329253cc1490286061a524ca4905a20b3c53c4a4996c20b6c5244c3988be044c8a48cdd0f12002438d889e986b0de48e8475f8ebe3e9a618c88708d930be0e286c5024e4902615cd9f08063672612c55722b5308601f856b185930761268daa982f1b3404f4c138df23c8c97c847189920712237c0cf019a061a0b0c7bf0f761ebc3d9846f08e21adc0b084ce981f157c9ae4c09981203c407988de981323c40768904980f341c2a98d04980b21ac3544aab9556481a601c24d1bb92ffe06e810896332d5c13e8b1895571d442118aaa97f70a7409a4bf98c4e48525fbc525046d2cae2c983c089b7136c4204b0d926e108c59549339266108c58647f58fea24f25f9c43124f1079615481e485e7201c7c582f2875f04b41d7807897e333ec6e081eb1ac92fbe6b58d0303d637825f5c50909de295a5e6c12f02560092242c4851fd52c5e13e8289162d2f0607f80e6977321ec06842ada29e0ab25c1c19d0a452cc60638cbe95b33d341fc4a6d8536201a05dc0bb042929ae101859680930124022818694c705dc77e8eab0b8a10524ebc04106f2275a4f2c5551d75275e088802b00a927261528186920f01cc0c348c7833e049c16e814e917322e45588aa90b3e2ad245cd1ad16e6169c5cc489b877a0eec2c984e28cc3189c25b8660911f223c08981151929223e9548ca0805f00bc598486f805e226a428c02f27c91f360178edc8f8f00bc9044729805e43fa38bc02f248d1b6e0179358826300bc09846d7805e472a369c02f22511b3601792528bdf00bc2f74647805e191a362c02f1d41198e01793028be300bc72845e1805e198a2bec02f1e69149601785f08a4700bc56c4521805e3ed21a1c02f068513260178f4688db00bc4374451805e3b9a21fc02f0db5061e0178186887b124c4eb43a388262cca1c0c02f16620d821b6cf57118d0cc62cb8f8a863714c41d141b7851213220c2c96f174a108c4b241818926129c4f2417b970612744f141738a861842017c02f02f60ad44838331188e06dc31b8c3d10a205cc87480d908b62fac2f0837303020db46124181863630e429290d116f2100c61741738c6e116c18d8c39030a05cc2928381184a436c8688c0317de03440c08c2e87030d9c87480d908b62fac2f0836d86da1dfc3c287810f4e1f94382843f087a18142be846d0dc2199c18d85d50bae1f320dbcf4b036d0cc60178907063e06dc2918525188e17846158c0f08b630f45f7885106621dfc3f88c25221e0e3c29c9088866343a40d287c714c6310a0dbcc35005e1b1429186d30cb2233a017c17b0a420c6c61c90a71fba06dc0178c3d186230d461284590066155c19887890e362fbc447889e805f05ec18d8c390d4e14847ee802f0dae1b14291855f0c2630f42f685db18a2313c2eb916e836f05ec18d8c390d4e00bc0db855f0c2617b460b41b782f60c6c61c85211fba06dc61e838114d506de0bd831b187214847ee8c61187a0e145fd417b97de06dc0bd85210a46424c61a41b7987a06dc2a98c42836f30f41c6888f21d2148c44f8e5726cd05ee623824f1841035e00e81e2805f090c113802f0d9a05ec12380d718aa0abc62e90a718b22fc40158c3d17ee43a401f910118b61144229838d00aa1c4475e81b70452272206bc0d70a4300bc60e40d781ae089c18d8c390a4230f445c8fdd214e1a9c5fb8c351862114c5f7802b007e0e34089889f0e2e1ca487780f4869323cc24d88f88303031c1a4402f97722fdc13a86d3030206c4138827514da0c6c61c8bb90d4e429c290851b026e053411f8c031862305c01785ed0c2608d42af8c4305363094609845903d643825dcc24d188d2ede391808694db43b460e4a6b98c20e345f949078a42148c45c82f3186117862ef85e1120e30c2531c5890b1630bc86b8c12920f42e460b4793921a13bc483445197e2044c62d43eb8aae00cc199431b87d629ac18d86d7281242fc29280ed0f2647c21f5ca6307d6114418d8521187a44345e08c7b0bae485a1f5ca63214e0fac2328c5e87d7298c2af831b14da429c1f58c7517f22edc60383ef006a31b41a08403071e31a25dbc18502e6148403d813d018e0344275890694c7298c535c31b176e29ac86c4bb789d614842818501150129b65db84f70a4214942818a6c976f148429284eb14d929ae18d85210a123fe23c9c42114d50c6e1f584e902f605cc0a88bb9063613a40bd817302a2429c3c9845708ca31b487b8c5e8f2713a40bd817302a20c6c1f583c3185e310c87d90f70a76151c61286110066156c31b83330f0230f438290e906fa160218dc3eb09d205ec0b9815101321484292831b179a2edc3c94bcd87d613a40bd817302a22ee604c86cd0d8a1aa45dc431b88ae446418d4bb7873a429c5db4bc396a6108c4a14793a1c62f0a18dc4e902f605cc0a883eb0a461484233845708ca31e463290b9088e3c2c7a483ef18a61774635836718e632045ff81a90636010461e85890806154c874879297832fdc880908a8b7716ec1004acb95a213bc5654ad78a0213ac56b4bb98a4a2ee427584ef1792108c4bc4bb98a4214944b98423179925ce4b9850112fd2ede61784c718611cde39b8fb696d34d0c5a7828713a10fae88683ea9677) (ReplayFast.packedGroup 6 0x20a637488288e63088c11e44d189a20fb429d83bf003a14f422644c9836213220c5c18b0e61456e2c593bca2a7049c9ab4497892e4bca3b5c5ff0ed5453e16e93e68e8748fc5bd44a183d61d0a0dbc4a1036d42760cd909ca29b108c4f74ba5a29a108c5d284b313dd453647684b312c92d265a4893e98bb0f0c62e5149a0a6165c291814907e90f161ed83c51c5144a65ce842312b939a67008e6308ce39a2883d129220d3d56111823d1ea9450e73383df1cc5135e26b83f881cf17b407351398946060289bc26f243e21a27e0cfc1035609aa898c9cf01da290a730c45708ca3982894c3d907be388a890c5f7238e201a442d21f110944661438b5ea21f0a141418a0ea21b0a0c4f549b584ee0a0c4da5109879e389a883ce2f07b6387a880c0e1030d43fe25189f0a09b08cc82682349f7b44bc6d14f6390c2122a7aac8731f79312e0ca89d094d33d5475c8f628fcf312c3f347298a421ca23f3c7e70a02140c53450fba26227845bc80ef14a52dbe5b78499096227ca5b7cb6f13bd431e3139398954b47f44d48283154935f66be843e954f431c90c8aa69357266c4d591df130d1a4e0c982cd0d2543de37a86ae9f6f3edc0d782b281cf17ac07350ef853e08d2876c075077543a604780950049438e776900aa1af435c4cd4b8385da2e0c17350e1820a22324d1d22f1345436e3398c28a1b31b2c3574cd586e6335286bc9ab05a6261a868c19d01320342863c2cd059628da65dccbb0716391285fc6eb060542ee19a8394a173502c17650afa4ba289a856d045089619f2264c17f09913da640486091ed1429e0a0846ea147176c4069140a14300d47ae500b954a266c553900b153d42562aa8c20a1270d541ab8d16a11704b427041e79a06079c6b55089823a4fc40a947fd88961ff2842c2fb10d200940c380e104e541fe2848a549e371b8c78d506d8132416e3868efe9417282c2778a109be308dc8a84a7388ce37c2451ca731145415e43f8e40a093318425e5047897a0e6a317c62f0af13a863178ea0969f3d3c5a78b50825f01e4444812f05d1410e17c8186a06b047419086aaa06700bc76983809c431bd42ed86cb25692fae5f5925d14b52a062758a808e7715ac39d90ae995f32bc1c5837f1c4140c6430803518c11ea636087a8995f32bc1be8cb48b87170c5d750298a820d92811c71d010d3ffe64881e9192d1d963b28d6c9ff3050414e82e89fe34b7468381e71add3e061f18f809e9b165c7a64d139a2607a468c4f738a723dca26bc3c109ae0ffa7f7c38b1935334e1b98375194916362c68e770716334a2c6c37306ea33a2021c58d00853ac66a181e91a911e362ad84630d123ac2021c06508061e340214b6f893a2dba7f5c59503bd3f8668383cb1b913e0620187998e8a1e6421b4d1d9a3a4a7a7abc2f9054a3e026ffcd0503d635b26fdcdfb03da079c6ff4dfb9c2e07ac6fd4f4d89864b1a150cf4d05f63d241508f569fb340f481f8b7a9e9b0bec0ef87170b2a3d324e4c2fb020e27247664fd79b2e33d40f58d5e9483290416782db05862ca2614c6f50d552c4658889eb136a09fc4e74bb585920b5416b8a4e9623421413e828916212c06614800092bf2ed44af928b13a1257e580895e9f8f05f439f4fc18e1609ba7dec5990a9d3ede2a7823110f53a9e8a1937f209539f632386109ca30acc33b8e5086df35e46db9071230e35e46db836f20e12f961e68e7c94fb2f9428484ef14f938fe71f8ecc88a311447534fb58cee0aca7cdc6c91f3531d663a87169f5715d432d862903892236047888c9e9316547a44f9b8b321c2a7c0c18701ba2fda33ec67d23513d8637d86609ebb1b34051412b8256061c06e82b298ef005c63b4f598aba36da7abc1871e9b098c21f4f4b82821b343e3800f013d3d2615181de9e8f0eac39f4b4f93a22d3c79ec19527e53cd68f8939b14193c569ba8ec29e2711f425e4f0d890a10240c34f0b88121f1a782c02f06c53bfe0ce81509dfb1b2414f82729df713243624ef7a0da08da65bc113196d2c5e34f8b169de741fc0b790130a821b12773c70b087d3b966cc82471ae53b4e76983949dbb150c79f4ed3873612dc9364ebb8de6198a244cee109113ae62348f549d6f039c0124ea78cee153a6becfc70c5e153a5adcd7d1bb922f645e84c2887b10f44ea849d16b53a861aa85789d1710ac5a4c423169110f6253843c8eaf06543ab46b78332229c35b89929ceb441c02a4e6f94aa2e3c5c4911d170925ce4b984eb09de25e272bc19511d1395619085849ca319ec2a74e4d84620acc33e84469c7710844b44ce3822204546714e31a06a4602715c5ef1c1f148479f4b178d4a10fa580cb1705022c02703c14b0345381681b90d49c0711a42338e629c03117c230845d1cdd37e643783609be338c422d8e2a8e1718c4316854e86931c2c1a44d178cea345609684e49a1711f47b7496d9df225b266ec593087d32fe30382ec92db10ac4b64cab8f3e197a640c321256531ee3268653087d31e66db9071070a47a263bc01d021131d6150818698e70a4c638c64f0cae10fa636c2db13b91216025848498d701bc0604c6990c20d7a632d1090fa5318e0428083120131861ca847f0735317e1ca9331073531762d683d098b701ac9f581dc813b01a404e4c5980d2483a62ac1b102fe061c43486c498a7)) (q (ReplayFast.packedGroup 6 0x2e1427d8a5489e713cc2868a56a553094c149520fa5520e525bed20f08522df2911d2230c213d667ca8ec320d10dbe7ac836e974711dc7b7475f8ebe40224b6c96d1745203e40784bca7cf05dc0b7814e998705d414e8272939b0dec66149c5938a0adc16689cc9283108421a89409d4b2e642108b80998f101c1ca48b3817222ca5d9c04508292e7e89a8ea516e5240e5cf8bb28db7440436d462f8842240a1acc3590c5d0dee1c4837b070e331a146c28d09854f9681e93c51d854f8e03c8860a7bb031c5f653db8bea25f2762c86904e517be23b85ee89fb2e2c52a84fd17092d860638cf696733b147394b27964e2d8415b8b389afb1b046be53d7825213829e6c6730f994f2e8808bf69afb1b243688d7ca78b41bc7f68806a787093c6f353c1888e489c2f753bf8d921b4436a8d7ca087410c11b53bd9b4a04f467b4ac7886a124c25388f295272b1c54e82bb15254d760d8817f0292050c0248b2d8292050c3e342c3a6ba16aa153c2c305b62cb206bc595054e035c36d53bb8cea139a9dcc6f51fbe1aaa71bc3db079238da9d1c42314a5386e01f856b1c35393e49d8e4f0a9d4e8643586aaa727086c881538d8a06439a483c06f120d45f6009917c98db404c63a499998da26644c54c6d859e31b2631ca0f050a27525afcaf9039a2ce2040cc630101118e231868902bd2c7e58f827d16bd2bfe25d8df9091d290600c80c12201273e5208a96936b26d44e7827915fd4dfe77783cca6ef4dc42f053758b0a4c3a9b8c223047a16f42df8e54a3934a9428f4e3585a22362346d1c91c6a1a3471753699702108c4ac527f8dc649fc9e9499985a2266293dc8fd084628aa163ca27058e2a42082cfff194d013e082804ea21b06649e947d1a4f60a14886415f82be1f42027c0bd009d49ee93d8b44a6c3162c7cb5143a2860f641ed8e90a6bb3b4419751099226248414488e0a1db19cc1724e298436165a711cf331fda43b255bcab70846245a696ca9d0846244a592c2c505a22c921e6c3cd1a5a0f9488445798d9215e21e6ce231c5e0f347145359865e4f8c612418f8332063c46f532788b2374a0afced102bd351e6c58d5f1a8e010c6c6505f9b2e4c9c6c34f3b8ab6442c78849bd84ee26f22e1c5c3094e12944fc4e1b9e7615fa11dc23b20be4e32696ce1f07a6386a2f7c5ef088d2d266968b4897ab003c1b14181929e108c5bc417b830205ea1e2c3c517aa388a9abca2901e62ae21aed03f06b94d468808236a687157c830533186223d2421f4e65a7764bc20ecc1d9042926864d089a6958b2b1449044db89b6061a1afc5d70a590d768df835d06be15cc1384ce18b9a4cc2661ce6519c20df46614e6587160dfc7324e7b879e39ea6b4cd691bb54cf61c58ca0a66302fc10a4b2b80da2caa1a4c349030535c621f886f0c69205e68488171ae14c9e0f48d5e9bf73e2c8374a1f8b42287a689cdfb1a26348297fd2ff1b2d3ace188830f1e92419c91d8eb3087e09a463a5305a20208ea981c337012e00da97fd33d1b0d2b162118ac4a5fb4ecc30752f780d6492e103924a9ad335a40f48da2a5e721f433850279ef61dcc3f482d10a4e409a975c2c91e9d3dd603f8f74a5d3038415852e5a20208e2971c6fb219d4abe43e840e9cb704ec6834a818a061404540445f88ba117c72d5277a1ce2cf27f8d0e7168139b650180ed12f5397e6ed8ff11a01391672385d71c8934a672f8d289a5b10ac20c8940869310ac1a44d299a5a39b41f18d289b9b176c40692549b5f4abc6d74ae595ca249a4b8d277084210d44b84b9f88422e7a410cdcd08b6377240fd16f1042207a7f8c1ed1b4533c66788ff085470a8c17352dd81e603c44c752c1a6e6176a660c25d053a061a5a8c5d71b6523169d188c485b333045a882d9148933061658cc0949329245688a9f05a628b2936c5cd24d94ad61a883a90a9d4ace474842313a5456e0ba915aa553104c7b752a5829605140c3529f883e2b0a94ac12d09cd23be477843526ed4a3633a84e2a517051c0a081869f371b447cd5287a68a12f293cc239244e1b4a93bc98308462f42939c4191585440606e9100a4c7120c23d83909cc316fc2bc4a6994d2119c730525da5d635c26bdcdcb048e35ea1dcccdd0771451e34e86128e53451c2a3936089b7136c3945253a4d217b4821c0e101ba410c11a524799ba0efa8f8d1f1141948fe379865aa46f274c21089d8a45f0c8428d522d967e0a0c501522b8c26488e913864699bb163c66e521988864e1a90ac42f16d93be659591410cc5280e9609237083e280a2c9c58f0b2631c25d1cef912c6108c5d1520fa5b24a32904c69d23ad481e304846c91df23dc21088eea40b16542c88c7aa397472c48d51fd91da10d44fb4d3387c60f2469951dfa3be165a773c2fb1dcd0eee92a83bd077619e463d5083854a420c11d4ad98a8214ec2a38ad8a1ff12c487f51ed87520d928efd0370b594766281850114b5475e36486bf0cb147469118ad09cb3396455d51cb886a2b328d6c95d086a2eb28d4d0e71285466e53784231211463643e8414a30f1b2c20a4ac19236108c560515b82da053a61cc38318712ed61f4915a9123047444844978326125a511c2c914452a9e5da8aa69c0711847014ef3841e3bca634d22b18d1460637593cc8b0702bc2c150ef8bea43ba6e1c0351b85) (ReplayFast.packedGroup 6 0x2a62a14cddd28523282550ceed15412a667768a989cf34b141c58dfe99d715bc4664cd599d60e2c66a4ceb9cf20dd4675543f84462d929c7cc4924512aee2178abaa6731d849c791aa9f07012c0844b2f97622ae45a58bad15ce3e0c59751afa67246baa1ec5d7184150ee6ff838d258950e68ad871722b6148aa1ac25d286950de81e8107286b31e40c3536786f22fc46ff9367258947ce6bc907123d247cc9b3c5690082014c2aa936686630cc433e538197e237fc15592c4a6ab22e46d452658c4e4392814c86124c9288e05880b520524e0243bd3551d5621da15fca23147a0afaa19d39b286549be25e926f0985268611189a0a86311ec7074e0981da088c21489e88eab017c02e8e0889a7145ca188fa909a63b8c7708755056550ce11191f0a86333749c04579a46a15e28c1d1830b0150be2cb92c6a85b439c5514bc588322f12a15cdd90bae376aa14cdd91aa6376c2eb9094a083197c9cc8612971f21bc1b1441b970e106c5b64841a07a41041b244dd86f22e3c96341e58d4a0c3203ac07509ba2102039c073108216540f253f180be0e929a2d3451d994f8e2818501146d4e162a985d718ca41ea9b9d10318b6151c82144fd9682295427e85e489ef13dc5f142c5858a4d466db83db25b31ce46f452c98356013401252a18432501a92cd26514b148c68a58b26a44f2d4c2108b5c9c3f4f8470f4ed183da325a26ec4dd077d3b2e9628fe3070a37fa0b9c53902e531e603982a5073e4b925f2d3bf091d0b162278c790589296e880922694b348c48424a518dd249622d7ca59085229422acc5590b5e3b4476542d585aa289c1658a98947f3ce400042d585920b5452142c787ca2f92162cdb71e0e41c2153c2c7054e296c1628a3e858f0b1c55a5227a6a2489c54a436b97e24b1c1b58fe2a4e7087c176521984464862547d3851b4d0afe54782bf144948a60ee81df002e40a290ccf0916f947de01c802486f337fc962837917e1468e7ca81c8a32f15546f285591bcd15562aa85531bd119e68228f2f03c619e426f512983da34126ffcdff1bc938ee1e48c5696cb4b24214927296c7061c8808e3a959f4d4480992e8949f066c567476b9dda14ac5b18eed0ed6293c4ee919716c93c2e2cb8cf0969f219c0a38f0b25150b6616c8b4ea23742649f350b1a1ce24fa545d0e7151532361ed8c8ca11302a44ad45798d5615e49d04ea18b7e3a827fbcff7124512265bd84889e8f158c1b24bd78142052460b4261a3ee12f41498261091d25064a0843523452c8614784bc95d72c845758bd69caf29a47708447118a42b41734bf792d244a2567c1991cad2a567a38bf69137044c50544e191361382081c6d1207a09cc0819372951b2a345678ad104b22a52091c12302a52bae5758f7a8c63019c06041318c6204c283cc00f003247ba4dcc9b913a5387622b8e1c869b41e41a6508389920712593c38f082127164e28b269d6f222475b503b9ee641849dd4f7f832e3dfc0654969883210ac4b44c6b841e31aa125cd931b4a092c6f1503586a246324e2c4a713893f9e276850517b52c669508b189e7b0a1c79e4b7da5b22df2711c5ad1c4538ee03990829a670f7c6994b2988ca38ea071c44b01c5125e1448496952f2ca454b459b817a3f9a1acc5c906b10766372859a816f02dc0ec503385be42c2080c10124313bce0bb8ef284271644109487590ea08f2468c23d0446234209fc13f047922d611e82231169232e11e822311951a5e34b823c969f2da45a7412f802e04ba7dbc6d9206532062a18c808c831b7c320432b8aae0caa753c1771f6d30be29e8ea685eb0be4617418b85ea062a786c19d211131560d58c5491ab01b446a4eb98de640d23c6c3e50f1939361bf92289c770ca475c46d58daa3c32718c2751c61038e0718e4c95032a0481d40d7a496035a5f3d11b086a38ea543d1ef128929fe5f38a8709de29fa950c289254147be1a993f0a2eb47bc8ba41e783ce36928cdc17502fa4f8a317d19b086a18bc8cd539da42e140c275939ca84f1eb401f9161818e458251ec2d514460af451e5425838e33841125423a49610fa995d32b09792ca616482bd05ae2ca25f3c50909e22f9a974c23725d208d2a10c8110469507e76684bca4fb10d447e40d781ae10fa72cce59085610a448f4935926a49f2a02d4050449063e0ca818ea83b08dc11a80e11e6506e60dc8224a837071c81e42138426404aa0cc20d0449505e1cd9415a5de12f260ed41504923072a0acd87049e36629dfc6c1277d504e4a3842b16d150460df810304a9503e0e281c8a81707040e45407872a41a40e4520da20208ca66bc8cf197b48346d14cbb8d7a121a643ccbd19750d1e66b8347190d50167808f6f04294ff623084531ba932f61c383891979348e1a885c9081d01e6092807896632cc469153fb8e7e10442e483629bf737ec40353f990fa1cfa7acce4302a13a0e8f4838b20e1143689a850c88b73a4c22d8e828abb40fc2098f5889b74ff4149444f8aba113a23cc47b08f2136a9fbc25f053e10fa9f9c4290856260a9f8c8b308293d1e17c8232895f12bc25889f8928b00944598f46928325044a2430d861a1bfa8fbc4bd23ee0a4a037c06f1d47011c0604b9f85264a1c4074643833e2242286cb9f08523a8a27dc6e90c8513ce2798a5116da13dc5b844f389e6))) (q (q (ReplayFast.packedGroup 6 0x2d6c95d84a71341121631182e7056a45442cc8231044e3d444d28aa10ebe2a2a1b7c6371d3e088c06191f305364d9c95d80f113410b66176905b09d239045c180b5016205bc17382b504ea088c162924d0a7215042a1834118da004c6f8823723ae3a0c2488ff11406209c59f42c58c6e0ad47208e9f04ea030c8f98ee121de0a6c9b389a315323334327865715fd095606d863705da416c7208b83016a02c40b782e70e1a0b1412a938905b20e6c32b84d285b339045c1816f24310b1606d863705da416c7208b83016a02c412a938910460e3c8eb82c51dc23ca478742c5844639045c180b516b641c408990c084c3129c95c4255844639045c180b505ce3a7c06191f305364d9c5b241e580fa332a06dc2ed20b613a47208b83016a02c4057816f05ce0ad438682750446030c1498efd0c46095446b81e504c22ee401b833707da130c7088df901b62dec6668a9905361372130c22b178240f49e0425584463904176905b09d22e0c05a82b504ea4ce4860413f88d64e0206dc2e71dfa3a7c8a888411d0641c48f481e11af215542c38041186a014c2eb87111a0e37243cb83cb17e90086010819d027e086406680db058a0474066808f012a21a453c86b081b7033410c81c7043e008409f867f011e025404c819d0186053417090a720a6098431b828f0de6483412a844f1d0641c48f48db705b20e6c63083950c9e3e0c2908eb514d2491c3f890810efe1e143c0803f0f4e1f9438285331bc637cc6f580db1be90b6631b80c306de121416c90e486df41c46db802d23d2113c1b78d7901e21ffa16cc47f0975095606682e1033a48340a682d909f241c431b80c304a913e61c7841ba3ae4bc216cc14d028202640ce93a484c3088c149886904ba20c4306925d039a21942148696827f00840ce821f0432033409f8261051e0b16462920d2086049c33b937305610ab662d812720a5098608e80cd044602640478095033a0a4c4348a790a460984462880725ca29a42a38eaf10ee2cba130c8c521ba4b9209fc0cd0432087c010808f012a02640ce82231706053409f828f04c20ab40d78ee122022ce44308a691f061d8c1ca8cd108350ab613a813f04c20334047809904460ab47a4921d166631cca2242ad85ce05340a080cd17060ad4111809901863ed49b582ad0cfa3bbc33286cb23ae19c42488b65058a36dc5be91ab072a31840c983451cae4ae457585a707b23c6a130c0cd012a02640ce82d904c2437482142d9a18a440a130c63705ce0504111809901864dac156867d1dde1b2c8eb867120e22df41c78255805647ca09fc2e7019a2e0c15a808f012a0264111829310d215142a4853f0a9a188c9ef88950d9619c4a1f883323561a4409f887511a2169c27c402184aa0084130828f0de60334067923527962312130c021023a095410f81c7019a033c14988c5286a440412e825f08de1b341308097004a496416c8cbd27ca233a16cc4bd06ae130a150c3f30d610986462829304ba1b3408d807b0446028c01a8261139a0e6c65e85af24d60b645ba8a511b360f642f242618526097436680a3006a088c1308133097a0a8416c8395069e46ac1648b6485b349ac16582c9157616ba150c51911463692130c4910526097c111880725ca098426184bd0d620d3c27491ab25d62d92010c25504ea008410f828f0de60b943398219019a033c15081af053a4404821846f152a123416c8091012e4adc4408861005e445216cc48d092214f42a381af0de6088c9208bff0d52320425b847f09d2334493b8e090b5d0a8606780cd05ca19cc37982a121ca189c16c92b70bc50b6617282d9006a178e4e6839b02f62d6a150c2e50ce61bcc638921d0eda178c03482a1012e4adc22783c30c6e030c3b5836720e247a46db8f2b22e615ac01c885d00491dae22780c31d0641c46db8e3d23ee45ca150c2e50ce631c490e867d0de61464354402184aa087c0e38219019a033c172829319820a4c81e82e50ce6203c3b5887f0d821b447a982a107e60fc44e6839b0ac200847cd487f84e648440d6887e8ed70b9416c8035073640bc5ad42d9a3120b6227ec06b16650b66051806b0bc5095610f9273289201ec553825504320334067910105b21dac14791d725a6410c9068a950a8e204436e91030562046c46689cd073638e427e48cd87e632f43fdc5271b491daea24927304aa0334067910105b202440d78097004a071c3b5902919ad1dae7088cbc85b351249398255019e033410c8aa705b20a3c3b5920c85b32a9c14982d904ba428216cc39b139a088c9aa4255a4e651240d7822305b2024404b87fb051e195c32781c70432033406780d7208644049068a5b0cee009402782b102ea095425d47fb85b2025c0489449035e0a4c122825d04be03340678a592882088c25f804f1cd90b6655392732892424416c828f046608643b5c8110a3a0db46d242d9844642442488aa724e6512403d8275052609742378219019e3d7401a8cb924c236a445c83950ff60b64099836d0ed50b6611186ff047244ac2a188cd1c6e1f9c16c544b8a7214f477b5449a4e62312a23c1c7101d51161cd8b7ca8870b3c8d5542d885250b28e8c4291561438e04c8620a017438c80593e323a1510625e902986ae40a2953d2a71b7d18860ce86209e53288c794848a9577109c55d50afa15e) (ReplayFast.packedGroup 6 0x65c065485d88622572423ce1124e1210646784bd1b2120ce11e80130032426446e48279046426411c47078ce61c1a411cf5902ad1ffe19e833f0a722f523f8d19511d11f362a0853b1fca30123d3c95d01e223b23c2d09902111db60dd82248ed708943afc20903911d562e382248ea750c40c347439f921d4a0b1c16305251ce662386a88e6f04748708eac86bb0d747fa46d9844a18fe14893b28c7b4dec31f863d1bcd1a5e13381c48d23175c1be82c28cef3b84822900e8ccb0e2c8d24623a53a175c8944255836205fc0d5920682c30584519866524f905861118255108e188c33b873724f628a419b8161157a25148be86968ccb188c51682231466095433b8421145228ac0b080b509d62c245184255930e199412a8a328ccb088c2e0927a84ab10d447e8223146609542108677145628a405a821f144a199451a84b3051206dc8738a2f069e47343484665844628cc2108a2b043e28942e285c90db2211c51684a70cca09d401090e711064f8a332ca25108e395451b8aa711b1188e51382550862188a0b0c67714521ce41d38a310cca1cdc51986ed086a23f43d1936d130e0d145178195093a14ac0b0843b1459199633b8a29074e28c41f683ef145a19941c787a311fa10d4519930f2812203451a8a370dfa199c55388a68ccb28b44c384a71a723a4466f8e8f018e175c33247398ce2103c47e8345033210c421a8a2714660d3c39b8a2f071e28b4a048493146e4f4c3df87af1f4e28844c3847525f228d239bc22311fa10c44c38a27044649ec1ca834f145e088c93d85c10442289447e930f146a1cb639692ec8d2f13a42e088470d220fde1d383f72002348c19a86748d2328c42758a2c8cef10a421586659466188e11188fc8553078485c40738e2e0aa4039859122ad0e7e1198235003a0e7a306d0ff16d9178e6868dee8bab4054a1141d18b1607422cac3f90b27165c7eb4581850604622bcc19b18950f9e1f38e9c8ac71b0c86c4549a4ae488a1f3c3e71a4e399a178c2f101521cda1f3c3e707ca34ea299c43f04be1f3227cc47f1f05137628a815689a741a45d981c4890b2ac421a891487a72a742108aa286df165c33e42d98a2a1ac2118c59503c104fe55d91d11551036e1e98e528043008410f80db027e08c4248836f09a6276c16482d886df475c6294231804204fc10f80db046208640e3836f118a32f413a86b109d2143c873906f090a0fe42cb8cf11b5e2a7a242c6b10a1e047419a838f0af21bcc5cf436f81b604fc4628cbd09860a3c130c6f3246a4f346294231804204fc31080db043208c424888c50d621464130828f091a5082130c2230b8610a48d04231804204fc06d8219043e09d4358923509d2088c87391ab0ce2165c678942d153504fe06d802104c204fc28a905a827f04fc2488021043e0b9413081c70432036c7208223090a0e6c1b786a50a1e0fb411892d321ca19c431393c1103d08c624882930462233a1b7c335092219cc1fd92f106de0a4c467822d04563b0c3a183ad0899134e24891cf24ca2692242c13f0922036c010821f134612140bd92651c2104fe10f91250042087c26980db05ca19cc10c8261056a3a7c13a8eed09d245e406183ff07f64bc42cb92c7071e04fc25e44d384c2008406d821f056a086438682750446134c4bd8f9104aa12145218a571dda13ac52a425584aa289a269c2e5056a1c3411184d3090a44c43398eed09d20fec9788f4c89a7134c9668f91215d134e217841f15462b0c7768f9115a9121674190b51cf10986010821f0432036c15a8e41044609840ce905b1fe60b842748b65218246ac38b92c5022609d477642618042087c0e3848501b63904111826109ba1244214841909a62654537849d016a3e1c53d44d38922390411184d3016a3e1c8b744dd844613e426e84e90a6610a49758a4a8a8b50bc69845338446021468385a301da4bac4ec44dd89f20b943398e411d3e088c061836f1a52137485a90c123564b146ff92c70aaa0e3c5f89367270206dc61a44f984ea088c5b284dd09d250b226ec3671d3e030c8898d290f460e3ca14426181b6008410f81c7090a390426e849104c202d47c38ac884c3088c13090c089bb0b94339822326ae13745228a65131e10849758a5d09d2444c978936d14ce06dc53044dd89ba13a497580ed13a113763398e4122264bc41b790b5258e134c9b684bc89a7088c07690c0890b0084269821f044612142d784dd23a2021468385a301da27a226ec9df01e22db2242ce83216a1212269c19d2431121673c8aba86df3d4c9788a1881b7008410f80db0c422a9c16cc621058b36a4111929d286509562178a3284634cb481e40db804208640e3821f1c822e0c17682e702de02bc05880b501b60a3c12a823120b613a438683f903f215042c9839b07020b12118c2ed20b6095406d863709d204dc7208b83016a02c40b780a705ce0ad474f827501860fb416c8367066e0dbc1a29389071e475c96986590c461b745dc84850462072c14d8b5b20e247a42aa84d309ba175c96c44dd8a5a1f5c38c84a70001134e111922706061dc43a784d30baa175c0ff8739204e2be2269c22301862bd461081fa84630cdc19a83670786088c0618599046237fc9638ea71ea215548b785630bae160468387d70eaa2eda242cb83016a0b9c11184850536)) (q (ReplayFast.packedGroup 6 0x5c42994b8f82e22e3a660c171198138260b894368a9305c42a44c7982e231e252dc17114b538160b894309c0705c49064b4f82e22d3a700c17127ed2b3e0b88ace96c705c45b140d782e2035a23cc17108f117be0b885ee9bf305c48e446db82e21b6a596c171165929e60b88a78982f05c460b4b0982e22c226b8c1711ae137d60b892e49be705c49234def82e244026f5c171254922360b8888c9bab05c49024d8f82e2383a6bec171251533760b88cdc877305c41dc43bb82e20eea69dc171214d2c5e0b88b169a7305c47824c7382e231ca698c1711bf1349e0b88efa98f705c463d4c7182e231c2618c1711861304e0b88c12809305c4024446f82e211ba1c0c171070100be0b8802e90df05c4437485182e221423e3c1710f8d1c5e0b887168da705c436946cd82e21b32323c1710c8d1b160b886c498df05c489345f182e217c22bec1710af914960b885248a4305c4290434382e20d0a236c17108d921b60b8886c887f05c421f418782e2061a636ccf122e931460b88e2a988b0e9c28883fa90ab047c42a4aad929e2ab403f8a548ea705c43a94c41988231443fa4c4188621fd261dca2f26be440a59ac39921f12c965928b3505722d625edc38f07e92a0654084f10a0614245ed4a4182e249e400e8a4096fb50747af447182e208d49348673003210fc2e3847088a31b242284b3b96762df261bc21f23fa03c48d6418d831a2742611c277136d3086141933e983f04dc07692dd13e13056009822b226d2dd60b8922a895f12bc5ba4c118b263472600d2b527f12fb64449280963f41a47618f6e842740dc2cb821296330fbc984491f890a10bc48f402182e200824dccd091b5607b46f441e182e207824dac97912ea167c4ae47d98c7a4e446c8474395d63792367cab1257109fe367908d137609fc4ea46cf963e283a363c79f07350bde71f92c882ff3f341ca41718e860bdc0bf855f21f205c20bfcc3b17da05fc1c5874305ee310462286cf0d8e370c3548c370d12119c5c5417f9802311461d817f17da310401485d718d91d0e8288bed02fe30ec2b5802b007e0d9c06180530e361f647678c408aaf2c644dc8a0482e305c482844d187da134217ec61f09f50bee2ad81eb0e86425a17bc2f717d90be6583842f13690bde60a817f184606c417d82f718760be406185570c6e0a4c0e442f9984631bc17c8c3b182205fc0d882fd0f4930460bf8385005a17449ee8c208aaf00fc01685570ad60e148c142f985f2305462081ed183d0be660a8c4105f20bf469385870b16077c6084d2798460fa40188c3b0d23155c3484d0d8d361a842644cdf88ee421a66bc6f91f392fd65fa8db499a72db44ef84a724ed332e4598410997317b49b249e5807e32e431c89e499730e3444f49e59e722792640c547077d31de24d9242811b175c967808c88b70e149be414f833e053a14cc45b0532119c22b8e8698eb39a47018e0108ca3a4a3cec5570f3931b61c58a5697af31642378bd698d73cbc2cb93231c09318e19d93231e5d312e1bf87c2985f00fc01683851842168c8b94bffa7ce50e25facd6303d2366a5eacc831da2329a530c04114c11ca61f18d0489a313443c5801100261ca25b2cb65044610625e2ca6b1bfd0bce24482f29783144c8374bb7829250c453c4aeb8792371a1d7c01f075d2b562a38aea816f007c05b4a35863e28d20bcc17702f104ae17c812a8037006c56a4bb389fe3f9a118c2311f492ade2808ab6973f0b7c9a74b43808a31aa097c011025d2ce62b78fb6965f154c9ac42c38ab60b0a584c55f1cf92bfe17b9330911b067444643af802e0eba575c54d185d2b5600791ee88c70f942314ac3823a4e8255eca29256526664cc90d6899b199c27784cc857b0af47d14abb86424bc21d6c54f075a3d5255bc195094e4f4a0f0c90703c12ac62148bc487b30f6c1ec8e7e90b7216c6698fee95534af423384571ba92a8e120854f038208da550cec505251b8610f850c82cf1b840b34a9f9e160fe254ec42f253d107e752841f085e2f4254cc4e907f60db2545c8eb086a27a253dc43516850c8e91c832294df1be49604a6787fe2aa24b8cbe70a0225c222dc29908b5299684d87c294c3017c01480c70636466252ecfc91da907463a081d094b3031c8d34a57818e4252528c91708622aa2522c17702de05421a5c15702c10c6e3cb87030082100c18d834a948721845f24a378d9639cc8a04a35835241f2136cf6f04d928ce4a0897105a245d2409c77f10261e02518cfcb0ac611b2346c68d1c32384c3448e169233409477448a9824e22a220ccab70856106448c4213881e084c2084a2f84060722454d2530565111e8d883f881c7111c0718547202515d69a48574914b2f7c21a897882f305d40bc8c74909b047415a88a9114a44744264a2d844643048d582890ec104b6096844c9457175c6ca45b5a22e30720b3c5b50b42059a514c223246d02de2a785c7016d289e353923e944b31dc4834a21929e10ac5b64a1990ce2cb405044879afa121a4edc55f21f1261e40d8f9491fb04ec0b047a5844a0c2c0e444378f4a10da46ec629247d234606387b921562daa466c0c72879229e2ad83db06fe0b0a44ac43f10a23f940ac488189224cbc467487f9cf63a4243bcc63221e446222ccd8908b2363a43ac6c1276921961ed8f3a8197) (q (ReplayFast.packedGroup 6 0x2d92249c5ed046a067c37b828b062d0eee2e080c085eb083c29d85ed0ce60bd41dd819f042e0a2c56743bb85ea3f4c09f82930776124c0ea806b111a055c26e8ec31fea13a424884c3069e2d949758b4887770bd409f820f0526097c2af853b097a233c1dd886311390eee3398fd321ee086c2f08515220617041dd489d897a22744ec80f116b922762178435073624f2431c13f119e12f413a85fb1ef61dd43f786f10cde27341cd8fd5171a10d44a84493827e083c339855f09262f0487b886318be1212431c673178243dc09f820f05ea0a4c11585ed089a398c12f8ee304ea157c11385fb10c63dec16487750eb20942431c9412006218a446c673178243dc11248638a1a49bc97a449385ea04fc149822b035e3b0c7fa84c3069e0d5c0128fd3041e157c29d80372206026c10d896c85eb19cc7e9820f0abe04fc17a43bb9cbe2d9217ac53b276628bc0e482252206165ca2586f509ba099c21f85c107a22da497f8b64841f04fc80b41c3819a223209fc6070c1204fc353878509260bd410781c311161b640ce886323b617241dd88d72281222e111823d10e5070e09f82e10926053c34e86070c12070c2df8f5483871824303849305ea04fc36c87850385083e304860709261b44107904090c73fcc05248338f3e004c84348318f462b8a249c20f027e1a9c34e8c7b0de639ec3d486630c4e0b8c418916f106610f621e82831376124c4de48338a4e248a418c2e31bb2376c2eb8b071b211e1609f86f30d3a1824303878505ea2bdc1078c7b0432198c73d862703ee20c44438141028e1a9c0e48a2f0ebe01242cc8d7d02123a6c1cd8833075225523c2c13f0282051c34e86f30f0a31ec3318d2703911e1609f82e30c0e1824431823d0f09218e09f807b041e0b841718095013218243c589cd073638b441888ad10c622d4445929b1139083e09f869d05c2181c30486f30caa192c428937105ea1b64107819d012a023c06681411bea1c1e0e491371a4d0bd60fb88310b8d083e32a813f0d3a21449b886d903871a9c82d414f840e48ea09fc6070c121bcc08e813f0ce63f4c0a786550c9622549bb85c7243a1b640ce8bfe829f1bcc09f87070a2a3f4c80e8673029e01ac0a4924b18f610fc33181c90c4a494c10782f4829f04fc30381270ce60474304814f22be070c63d8e7f8b8e1e164398224838704fc093915f0de63f4c08e860927324e5c44381d70bb61b6209fc13f03861e148639399039218a482c8e7f19e228bc8334e7f934a3ef23c2c13f0de6182430393b30386055c34d811d112a171c43986210449070e73f813f03864ecc08e860915ee1dac11281b91c7e1db40de8a3104aa145453c86270f09070e09f8607033a03346fa82191d0e08640478095033a192c0e191370ac6050c12b4e878de64e647918fcb0c52050c69341c3823a1824379864b112a11b434d81c31e1939fe09f81c89c5b220c59d413f852239fc09f8dd5223d04fe57b86550c1204dc716809920ba4e541cd813f1ad2041461c8bf49c5b193408e86070c121bcc1128e530b8e38b46274e7f82ae047430386090a2a1a6c63d88830b8e48ec6788b649cfb05dc9f386a702a139ee351869d087d399e2328de09cc72f048e088069c5b1a6c21f46ad8ce61ab248fc6f30e71121648f84310909204e2b58812944319cc90049239c5e175c716491d94422176213885c92272d240c28289229a23b230fc6bf0dea4542140c8e10966065414089131cce1efc921861f124624740b080ef1235247637b82e31de22474275891a8c3f187c7314e678dd212cc3b449138dd212cc3b489130eea4bb2731c99312353446555822325992be68ec907f17152bde37c8223047a181c304887f90e6176a06dc0db10fd2bd61688c40858f02d44468ff281b70b1c06d8e6690ff21fc7314a099592212c2e145e39a22178a24cc4b109322822579c5231be92bc602f83cb06352bb67ef8eda95cf049c16e815295c740dc11241e583ca334226ac6cb09aa1cfa377c1f70ddd2b8614892e29257170440a481d903a1bbc495843508462bd49888aec891b12347b449af966a0e5a40ece7b15c239ec571881d135e39f457b86ef125610ac2118ae715da1704a04872d21ce2be457884ef069e2bcc1d393ac9cfb39ec57b89af05122b8273dcaf50dde10d44954ae395c61bbc218892a95c308845704e79a242061a377c2190ddd39b62eb8b2e93770a0c13b89ba9cd30b241668ad094733954618483f983e297a377c6ef04462bd441f842915cd20fe7368ae3135e39a41418e69135e20fc578849d21ce13a483680ed147120fe1118af5096e430c2108aec8ddf39a41118af50dde26bc0c98af7051239e473d83090ef21f0440e81b708422bc457680b51f5e0d3c8e68a39107e2bca73dcae7044610a457a4e7995c639b6111842f15e939a610f821915c1395e3c8804123d531ae6358cf089ef2f7427b8a829ca708f411285c721e538fe10582249c7b298468f4e398d6243b43544e378b824fd2688c3dd07b63442715c0331b652f5e682813b1b4d05c60b88bd6976f05c45db4e1982e24c1270bc17123c128960b88a24946305c45184a1982e22862039c17100e5241e0b889069c2705c47a5489582e22252243c171090d383e0b88eb28bab05c42ea473782e21cda5ffc17117fd09860b882608a67) (ReplayFast.packedGroup 6 0x165c149825d04be02dc1118275014a3f940f0819d07f20f442e181a11cbe45dc93784bd250621ca0d0c16115724e3454d4131814a33c409885ed047203848af9178826319cc38682b081af02942f6864d0de60a3c06b40b7814a17b480c86f30c9a02dc06bc237283a007406b40db819e033463c846e816f0a3c80c40a5814a02dc1cd80b7014a17b472186a7035e157c098861101b6459c11b8ee10cee4e1c009801d00321e7c23783fb077e39ec443862523da0e6206dc5ed0342184205bc5ed014a036c30480b7034318a41479040816f036c09f80a50bda390c8b390590536078c10a80b7034108568bc846f258d078e06d86090d4e1a742f6823700260d0482c86a3003202947709167270e2e3c14d8e4308be4b2c0f1817b08de0daa0f1c6a70d3a036c0528ee10bda459c9c390590c1208dc009834108be4b2c3518019171e0a6c05b836b22224b1206dc0a501b6416416f8e110526497a06dc0db1cf6097c13381c881b7036c09880b7041e085405285ed1c861a9c80b853b08963b0412d8239003a0efc1fe83d503c64d5c25792c684b70a6c81781a1a58e45e206dc6a301b6085405286a70432087c81782230bda390c30885490abe28543e8884704ba385c23790b507ce4b1c53340db842a029435186a7205e1b442f68e430d3a06bc4378d3924b63e540b6819d034221f420382710abe27341fa8f3701b609d42798cd2842b029435386a30d3a17b40d786331d862dec73d80e5100e21bc3e6844d1f16101c10a82230432173a10ac6331cf602945bd8ec3100e1a9c2f680e5089a3e2c203869d0d4634c400b92550c22157c05b83fe814b029426185ed04b61a8c35380a5102606bc238869d097618cc73d85c710fa041c111865527aa0d7445084c901ca208c22640a584b611c42f68e43014a11bc132825d0391029612d86a7044611c42f68e43035e029411c93a71dfe004c00e8019042a05fc41f86a70d4612f43e686330d7a39ea41fc21d05c9085635386a30d3a198c44182151da60fec3cf40a584b60b8472086a30d4e088c238869d035e20fc331865511064f5410584c9014a0fec43f90c101e22ac243fc3fb10e743040768848907f1a9c2f6817f071e0ffc69482e125ba0b8435385ed02fe0e3c1ff8d29107d208e0528f8a90271824261425b88e2096c40986a7041e0b9409880b71a520ffc411822110c7406c14391fc9047085c351869d0bda06bc3048663044221f41878a4090271a9c107825b0bda08e400e8131016e1a8c34e81af1026078c29d85911129204e17283ff1a520c2c7eb935684b7096c16f81310d4e02dc69483ff08e21a8c34e85ed035e2da43048e7f0cc5096e09886a7016e083c23883ff1a520b7c14d867f26ae3f5c7f1825b00664ac46ff8ecb258a0cbc4098e6d1ab111c682c82df20aa208c14d84711fae0b848bc4471a0b20b7c82a86a30bda06bc4d986090c9611c40e448238bda459c721846f016d1d5623e8d70826302dc35385ed035e157c0988239046a4e9c009801d0c221e7c10a83fa8bc3265c142898a8263157c2f681af026221cc2af933485eb072410d9082826317b4098822b00260b7c14d855f016e1a8c34e81af05ea39ec30888950f3e056432686270b320ea48ba8fd7087a4b1a17ac5ed05be157c0d78754826317b42af86a3035e21fc2f682df0abe06bc3aa86a70bda08dc2af86a30d3a06bc33187cd1dcd02de351869d041e17b417a82df22fa08dc2a581b9044a04c42f0855f016e49422f0c20f05ea45f416f85ed046e152c0dc829b044a338405086a707ea01b44aa839b0bda08dc72186a70d4607241ca8e0119be3b048a0454b8bda083c8be90c90142390c35386a30d3a06bc3d48e7b10e617042af83f500da428c760854b072a337c1cd454b9a623344299c49301e603b44f14493931a03c452a43bba746240217ac5ed041e45f411c42158d461a7433188831df1083e2f681af027e083c17186a30d4e0b849d38239046a007400c80ff05ea08546be83bb1cf6099c3d492e10925085610782e105ea17b411c801d0d4e4e9c351813f035e0854249c7cd0781085610782e305c217b4353882302de4e9c11c801d05ea0efc79782351cf6099c10a82250d4620321dfc5ed035e152c8a0855f10f90bd610785ed05c208e411a80ff0032007435386a30d3a0b8c17a90fd04be14cc2ea83bb1afa3a7c1df8e53284a157c1fe896c877f17b40d7867f0ba221cc2e0855f07fe0f545b28dff1fc63b2c597937d1ab10eee10683bb28310bd62f6820f05c208d411c80ff0032007435182e305ea35f41df8e7b04e2082ca0c880d01810efe10782e10bda08e400e823501fe0bd46be83bf21321a9c0d78f9b0abe0fd21dfc20503b90bd610785ed0d4e04fc7e7820f05c21a9c35182e3027e17b411a823901fe00740098807035e1f343cf81e307aa2da442388411fae218a107c13f0bda083c29d855f05ea201c11c8235003a03fc24985e103c60efc28a909919e22a94423884110c718cc9418b64877f14ec75a801d01fe0efc0ab83f521310efe1df85151f96158c13894090371178617a85e10d36313c0ab86cb041e124c29d940910c5178610782f5092614ec2f0856321ee055c6278863a23e43ca2f0c20f05ea17b411a825f047203fc00e853b0a2a1a8421f911b14f2078c6788e590b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f82457d1df19e122766b48e5f07e645a241fc62f01de23ba3ffc3a9255d1f766c3823f1ae91e6e6d38795a25237923c8c5ed014a184a3c7c38d13c91d8e18591508ea75094a0246ef886a2e5a369ce111b2115465858429161d14fe3cd878e82bf11940af44e18052154c1c588cc891f15ac76787dd115d10563e491588807387c9f08e1c878f00cc8c2436d86ce0db43ff913486db0d9c59d431f92522b920f3c15706da079a186ccf117e24b146ff82b5044a1e449e487951fae1c6c4eb429f811e21a46be42338cae0c320a1c5550e7504ae11993db046d028e01a879f0145036621f829f0da5028e20a80a320ba14f40a4803501b204ac226801d00323c3404f412b8146417429d8eef1f5a052420a80d9189e2c9c29e80350cf2313c9d88c1d118a2bcc067916912da1ea47ef848f16424ba206cc4150146417429d8eef0a7e14f42a881491f5a00d433c8141028e22740be8753164e04ac6f08aa9063e0362095c141028e22740be87531dde0f1c55483df113a05f4777831f17562e7409584c7080636ea095c1471af64a9c6e58df5053e175c34488db102604ac0a143c789c2374c6e484c7078e2eaa270c45708ce3a3220ac0a30cf202843b1822302e3430407680d68293028c28c80a31d8e14ec777853f0a723b2401a879f0cf205240a685171c4248d40b8840f02fa25b40478861097a3ae43398df511890c7e8b486ef2205050e4bc8bdf176210749d68bc8814700d433c80a30f3e3b1c764853b0a7e0c7c0a48143029a1384066808f107e11bc5db8861097a235c04783bd082a00842c248d79f52386446244e1814600d4270817d02e1232618a86fe8be710d45de45dfa35a10ac4da44e190e6028c18f8ec9176e3eb459384e118190c7e05080350146316405180351d8e424406780cd0a7e3b243a9831f0092009403693c6863f00d43cf88d68147028c33c905d0a7a0c7c4398ffd1f3213867ef896c863f04a406680cf011e1d4c739918709c1028e01a92990142028c920914b019a033c0348d15211617cc3a941a7a31a138206ccca30056373c6f18ddf1b8a35ac3d58dbd063e03642ef856900ca069c464489d9a76051c60b47ff8b823f7c2be46798cf222743ff8dd2921f031c1f080868fff0e3c03e4679871e11dc3ff407780ee19e419d48d78042072244ec38f1f5a0cf419f807d0a72003c1b18477113a33fc64f8dd107c6031c2eb8b730446252a44ec38f067e003c19e853906c611dc03e8c9f0716374244ac1c9043212067b78481163d10962128bc891272b5c565488da1aa2a62442cbe7095a40e2439c035163121261fc83d10cc51e6e2c4879b0fbe0e8427785a89087484c7e0483d842e420a409c19f15cd1ce6387840310861e3a2facdeb1d5100c6018802d190515ce66d8c948aaf2a74688454987de00d4036804d0aee06ac8a5809f038622240678a2304323152289c017275109b676683650ae609b226ec28716ad08e62118556824b09d4092813f04721ea491f423984ea4ecc092813f11ba2c1c1388239086a10a43d34271824a1bcc09f827511ba086413892890cbe161462382392766137483c854889bb2c1c21490c12356108413e8b1284e3049409f82750cbe04fc97d426b93a609e458142398a2a049409f86f304ea1ce2092c2752766204c2898515024a026c0498099047a21a411c86c10da23f2c7a980a504d6176c0dc4239a766026c04980990a2a221489b81b9041e2bb2092c513024a14547a986d10d822c241ff412584ea204c28984dd0a2a09c4092816d23b50496092801d27660b8428a826f22f6029411c85f51db63bfc11242718a26145482d82751026144c13893b3154a20f428a8225228a45ea41ec4dd0dea175428a92c7257e09bc0528aec84e3204c13a84910a2609c4798884884e3204c13a883d0a2614549d988730ce60b847e5913308e23ab413890f7037121ce13a88130922212678a88ce8a2709d49d99413102609d49d9819d10ee2da455284ff0432144c7f28849023a21cc41f887f97fe33c2439c8db03be4eba424c275276621dc27f88130d4e029476688cf097a375a289c275276621dc5b484ff154a0674111881310920ad417088730a2605340a288811e9e21fc58b814f258e12f40838c6f235521fe13a88810c6612f460148739ea6487c89980ff20b52126358811d1026188441fc143012a023c434846e90471a6c350843e81ff34ec07f90e8902709d49d989b28f9b14044f8479399de35640f68d488d7b19540104663931e03c452f43b1876216622ddc0a90b75184673d82a318f5138e2718ec1269219d22e3c24d1bc504ae095808f012a25f429188691be111c604d809308e115263318c710a13420c0e44397872e157c4d744f3808a18c2238cc150049117e3648627171d1146111823d12890f9e21f86751be50f961148d8484773b0c11d428192420a0448743bf822a32da1b5c3e51f2d0d762e083a7263611dc9d6425f818e347a12dc223047a0b9c2289150848b1e4c28484f112fd08561ba8a6083c72a9c4be8a96835f22243e3413184d2061a06dc67509c6110444940d7a546212205bc21f014a17b405b80d70526091412e8131019e033406d8df50a46405c9e2855122f2030c5fa8c43020a06bc9939081007e35620d7ceb1185e1d920d0ceb11ab104c606b82190262) (ReplayFast.packedGroup 6 0xb4c1c984df09c604a40ce93a51676385c36585c91ce63e6402c84ed088212ec8a18369077d13b60ce8b3b016a385c2748e051b1e1cdc0838b3b0daa3fca271c1291676385c0ce80b51d6a148427191c30f461b0c2e4856309da38146c781070daa4862276c53d0a9a4c9460244e389063b7402c44df8726088c26f8507084e16ba26fc3930446198c93a850324290e4e59d850d0b8250241c9843108560efe5bb850116d90e4e1c98505084e25621c9c9670a022572169c39304460b4c213842f13fd0e4e169842708622584275895c85a70b4c5b884eb16d90b4e215842909da254c1118b9284b701fc4b185a112cd084605a834f1f123e1c1c9914b1c81076610889f7077e27ec27189d103b2198c79082d31e9e10bc860849113be0e641a78ac883b30efc4fd84e313a2096c0ec81cb09c627441df89fb042227dc81084350ee623b48608749033a02d4068807b133e16840f941d98a9206740ec821113ee108478489ee83b308444fb83bf13f6137c10889f703b210844f741d980f6138c2bc89d1077e27ec10889f7107219744d6843511da067404a808f016a267c168874703b2271c3b985230fd221a43a589f51fda19f40a686768cbb08642a444df8b42267a20cc6030d290efe1df89df042210bc4fb43bf842227dc26f841913f2267c10889f709c627441df86631f0a1de43e0882913e1138e108821f23f90efe0928419077e138c17090330d6227442e1918e877f0efc2fd8125083227e484e89f30b863dec3ba87ef042220e48c090c1136e504416344e3877e04947bd87730e92271c10882b7218206744e38f0900f6267c10c89ad039a07ba20cc65d09c610644e3465d842220e433185490cba27c410f89d105963d9456490c11106205232ec549043e198c4e8899f059e152420c89c70ce61bcc35484e91e9e1244010865e8a9308448fe44e38ce60b8409f8c52883308444fb841909bf10d4476441993e20d3409f86f30832087c4e882b71e9e13a42758ed913e9106609f86f309222b24010865c877f087c4e8434d983e198a19fd01d0446083c86d421184420cfc13a821113a227c4504834d13f6140412d8f4e869b0cfc13a8211141227c44e881250cc63d9c4cf433f844623b421189ef0b8250244e8834d067e439a1a6c5c31592084411188ed084624ac4f7433f8f9a27ea108c22311da10c44ef4183859e01fc0f940ad83ca170c0568d910442060c0f28399199a46ea056c2210af2086c0c1822303ca028c1b684bd039211ac0d88211056a0d3419f81cb0426244c18f8b4906021dc43a780ad211207ea1a6cab916ca267c54d880d11b21bd455f433f9d3e0cf46ff8bf1069a4b12108c1e50306130c60e860f0dea20341088b64830719e4111818304420794a09833e83070794286896d07320d3c0c18d9103ca218a19fc5c31b210cf696281111fad096e168899e83cb079419e80a30cf212dc12d870d067e1e8c8f28ff30da21b0c2c2855f0f3e20cc00880151be6220c28f84e2867f088c186d0c101e21b3a12dc30d03ca0cf425b87a90df24c449878fdf27b216fc2de93711122157c3cf88330dc200446e684df136208849d4841904b64eba186c33d0cf2028c4b68401206e3964109830c867b4e5c987833f23fa0cfc32f81e507324e5c987833d1e46072402683bf0a921bec5df883c8a930a0c49a43bfa72e4c3c6c883bf022632d465885d708a62eb219fc1e50732197c19e93971e46072410c8b1f20d219c475d85491c8232e496d433d981e431c41941e5935e4c7c2c28679067a0cfc29e8013137a079437c89b5167507969808f3f03c926f62488b6d183a0ad445e86f30df62ddc7bb8b3c936b1e8c28649afa63e197a41ec83d0391265e03592509263007403580ba847308e4498425584aa48fa4c7cb6705060a1450d498d8c4a343491f4951a67e3084611494b932e0a0c5264941866a0e42494c04d0d0122e68f2823d199500c60188c99005233e2448c55f0bda222a3dbd0e7168d1e16008801711211b863cf8c0f0022495478742118dc20e54051879f0c1e0724678801104225022370c7a90caa0e54051879f19e200449d4834320ed1b560a681470282248c37093a5029a051c0a0892312824c2c0178d3906c21b546be8407090601dc3c289cd12511e163c290f300420b1c09f865327fd1e163c289cd1172252c3db910716d925060a6892323be0dc449489410f0a22e44a58d910a4e38ba4a5d1b919c6499a3c2c7851cc925060a6894124121e149784941828e0b9c2868b3b004203343d186cb115124a65888293220e12bc6c849239252088c40c8873139a1ea47ef806d0442250410d85971246194c57b828f214619dc8a849238436165c1118873139a1ea403682211282071c11e860f0d46029449190a30cfa0b9404d8aa0928308843f08e110fa23642494c223103221cc15a8c7512521b7437e86f50df227345c5894f17122d040cc92df08561de45b687c108462de41d38b8509de38449214929844621cc40c8c75139a20340c0492380da3732340c361096e0d9217bd1bf05ee0c9a2adc50d275a1a021c2c385005a156c39e8ebd0f0e1f3c19785a321d52486388877f16d6020c19748db8862248222fc6f31f2a117c12a9300900722e425d87b68d2b1b94401869491af2b6c8bf434b89d204f41a548cd8f52)) (q (ReplayFast.packedGroup 6 0x1d9a07cc0ff12ea10c45c38125141a2f9c5ae82251ef604043ba87af01fe25d4977903717a60d143968fa717ba2c7409f864881b703fc4ba8431170e10ac0db8be701b62f7c171851505c24b8411288ab038e4bbc25e813f123d036e50680f9056a03fc5ae810112ea10c45c3842b036e2f9c471830711921dd427484ef0f5e2f6443d83a71ffa2f4c06d80fb125d03e615a80ff12ea10c45c3842b036e2f9c16e88e3141a0c2c07c8895166e19a40cf80ff12ea0664178811b02422f64288810d02a122ae07f8be7141a049417182e125c204040e38d908d2b13bc43d8bd881f3283407b80f901f62c745e98ecd25aa0d3c40592870a0b144443d410d8a0a0434274814d1e7a4b8c5ee410d83ee414c59b80ff12ea232c0868bd91f620e9c6918675066a0fd2086c669039a064427781211bfa04341784505836e03fc215897481ff087c455895d141a2d7414188e305924554282877517be1d7407f86f3027e28843248021166e2c7434a924917a503fe5ae8a0d0506238c455895d117e06dc4658bdd234248cc8738b1d156213a47f9941101fe3c32282c8ab117e06dc50682d10a0a040477648ab916e25dc53a88bf036e26a48b788aa935329d445f81b70a0e4eac45f895d04221b3a4bbc21f16b925765c388bf084e06da45fc21f117d23b61d380da917f283445f906d11c62d7450684e90a2a2f7c16888c982023d3a45fc0ed14e921ee1a783a71ff91a5625b8b5d141a1a541418d908d2b0404506419585223d82080c491032a46848b784b1170e23242fd88bf17be232c29388ed17ce1b3c10f839b21a22d7419b88e310f60b44080869517b123b6313880b2442303c93148c98cbe4b4c010881517cd22fe09f9264916f283410f828316b921761418a0c8e8f06ec26146f19aa632846ec8a571bb91ab61bf89a88caf195c464463f86ce12fc8178ccc8b870c4c0d1445f857e19cc553426d8de64eda0ddc63f027e1bcc13689550a1a1454356822525c2173481b81bd0376071c22f426d86a6145413643539fd22cea0dbc1b712ba2ae442e8b6d06a62eb45fb81990b8208845a582c90de240843bc87c1069a170c29584e9116e2ebca048fdf176226c430789c304363e6482785971752205c363c34f0645170e0db88b70b850d4e0db85d123590c8e3a38398836f0d341918baf043e2d2c0ec8223175a21745b688bf0d9e06dc7f98ba9011e025443088ec864721745b682230d9e0d347f980950646008432a86c6864721745b68ff3033a02d410f8b4b03b2088c5d688bf03ca0e6c1ca8491096e0d141a98ba921d21b5c58a827d06463e9a42ec85d085e2eb242ec22310b922de8d6931117ed1bf637e880c8f6f0fbc20746e18dd60a147ed447589de4432221c28916a50f964bb88f10512250a05ed04d07c902e605e8959043e2d1c14484b3017102f625980bd168e0a2405cc63701721eda05ec2210dc102e65c58af9017a25645cd89ed168e4bb425987750ef21ebc3e080b91c922e5205ecb9b171627b405e87c50ef64bb410f8b46817b088c0ca86e9094a14ac02c841f09d602646228b9481731ba40ca852b09d2016445b843508462e645c08f79074e02f405c8ffd27ae31141a2809b08ea00942218b90935b10a44c74215879608524d4c3dd14b11486218842f11ed04b60c385210259269e5b2944301ad267e11189d901da292a498cc8d190924ae600918c91c7238c4d348ed9f5e4d341a78a631c2d238e0788acc914b22942778bd891630c3c11243bf9dca09341df48ad9436287c4d448a7a35e2b348d78ad10b3e2ae244ac2171039062e47b88fb11c2239c0b388e2823f047c0c54863861620f60cf812902a5196609f86f30a2a3d4c32c4839871e0cd4730854e856700d44cb809d0565200e03585d48f9b183c6c2474781460e521d7cac3029a30120d7c23d035d09b609f8aec8357155470d40af83560e6c1cc8335066e01342bb80af01220fbc9648219019a033c29081c5163e08bc97940af873215dc026839b066e0cd40d58e41043207143a3826d112a3dbc58f82f71e2a41bc42180af03b60eba3a3c70d1c8201340d580b51802151c1178fc1003a3e3c1168f7d1289136e0e384da8937126c7ea8f5b18ed148e2918e028e6f1a2466a46ef9126235c74946e1886a2e6236ac37d07b64df2354c9d71e72423a32ec2cb059205821a5c07b069505261f981488c930a3c46e445182de39f21f4c5c108a10dd61ba8af085f70fa417d445b805a116a29cc2031c1d01d666e807489bf14e426f43af80220eba315c62b15a912060088930867f0b8419f42719a1612020c6c22304e106260c4818c8b93007460a45af8abe19220bcc16b02f1006e00c801a8af3473c805454d83562a8a224c141169d0eb639883ac80e705ac039412f828e384a00fc01f025d038e07184488a93003c8144543a64240ea285c6d1197513b67ab86da86370dd418d44e3805a229a26fc543206911e623c8c5088672c9454940d9952a099c06c43bf9b0a08fc77243938dde255a1b4c24517d610cc53e42d39cba119474442c79456365a06dc73f0d963e6202cc39304460b4c59d852709d2137c094819d09c601643d180db058e4aac45b88b10a1622b2163c19d005e13a49d280b504460b1c25d8d8f228627344018b6c81b7150c29e854d01b634e202cc4e90a4e) (ReplayFast.packedGroup 6 0x1f46a4855d1b350ade17f902b056e0b52040c34119e2106417f808105f640ac15bc2b7067e2a4217dc081026e0d042e88d611b5201f467b82fb1b3502061a08cf108320bfc11185d105aa35846d4807d19ee162c0188d9b01020b0a1a0c41905fe165c1a082d5104a106417f82d5017a1f446c343418ab60d02412cda70ba201f41e881c70062366c9be8d488feb4aa439d455b824e3f7c157841905fe0cfc8158597017a1f44111855b12463afc5988cb907f1156e2cb8b3b27ce4c4a1a0c2230b2e077c0ee8c490a8214ec008801706c2156c1a083f888eb106411189150dca02f417f87d1104a1de43e08fdf133a2acc48a84a91a2248f423a8a511f622aba05ccb9b017227b220cc0bd083208845a38b45044624f43e8902b0d6e2d0220cc22104461bd43fa40bd8df226dc11185d1116a08842998a4f134240ac4dd86f9101a086c05e828d03022aac7ef87a9161a140420c85111ce6401c1988a6d1dc22fbc147913308e110661468181083225aa4ddc6f9101a08841118c409343088c0dd86f9101a0eec11186f9101a03cc0c041439d3237dc0a18cec9323165c85c498793d203c406d48eb9a3e044464442e1a03a0b8410786b0917b088c4d080ef25751fee2eb852d0aa631923ccc31111790f4e11183d30506268213cc9bb13aa09e458246d5833a02647d7870d0701164e735838b198915762eb86d48a7f164c1fd4461809a15dc340434b930e2a9a14fc095053d01f66d4834b1b46325c1c484611b42119c6d3879900fa175c23084670696325c1f983ed19ee2d846cf84e11f0235242ae8d9c88c30d2c6d184670a7e36ac2308c9702260e244f1453f8696368c64b8113023a157c2f590f90a7e36942688b61071223ac11192f3140514fe2af90f90696368c64b84e91321119e29f8da70aa60d9c1a58da3192e2d842eb84671b0e045c51f901e88cf369c29f8cf7192e1384233453f8f32418c29f479986961fec6d1453f9b56369c1a58da3192e30743c78467838e35221a5cc97069633dc05183c307e60fbc6d48da508ce0e3c29f8da688cf369c1a58cf701460fcc6d289db1b56119c6d486890542325c1c58b8a8a7f175c2a98d9f1b3a30ac29f870e869736a44e88da700f6325c2708d490f32367c1f68da514d60d2a3cccda7192e13846a485d7071601ec5b089d107863e046ce838f207e10043cc49d18cf201ec64b8b611b4e36740148da90aa641aa4c8d3bd02ae369422e811313210d2e678834a938f3e2c1188feb2009270e394887315d526f65ac8423129112666c88fd715a50ba60ef834305d105ee89c849902f526de4068b3a854b0a9438b40d5807a035438049b5847a34547cc90c8935f0e340898e1a926714c46124385870a1eb2491c95712b2253c166819b094a140490d47f5901a1fd2464c28d15ea2aaa461c21b20d12286461828914fd1f765ac8b1b04fa281a398ccb31c4a38f471345218a422a2a25dc38f11910b0640d8f6e84e30e6413881c8851b2fcc9b442298fba09241218d72817b088c0c0829516761cc43d4930f1fbe16fc2de80bd10120c849b482c1051a2fe460785eb100e184c7ec91dd126608a407983bb23f214441ff89231ae90a3605e82950e624c3c2de85bf10120c8466b82211a220b9c0bd8306817b12ec4508223030202f40dd80f3077502f6111865526d209d40c082950c0626bc620828d017a24ca4d7c49123fd228625d930f0b7a16fc14a873104464dd472a88a126d24164160822105ce1f724d4c64d0ca6157c411864726be4d242a740439b7e35b40218d5690434ff441045fd8bfa2f824c4c0591e9d261e15a845f18a525de81784c11b2125d65538127152d25760ea85d49297008414980b7283524e651285d4925f3b0c7ec81071cf123b62268298843b088c30788cb043a02cc5c148cb8ca62dd21bcc37917e24b1472b8dfe90af215c6ac48c9839223242bb8f6f0826071207fc21f01fd23260268398917f157c3c848b7a61e224440448aba0ee375461d48a5a07e104c4c3489780f6031c9624895912a0f8c1f08e2e912b34841ef8d1e850b0a14502487b9b8a37841eb8d0290bb360c6cb441da11e30d43e7841d26c5216610c90688177444c05d483d887e33ac27247af8b3e10ac47b4769849e32a213bc769131609dc4c44769850609e451d45e18bc20a1c4a547678a8e17a42f691568e5b4fbc67546e3806a027a34ac88308d9127608e8fcd0bd217b42f3860f1d8a3c5c14943079ad2414c72f42f1823a00d45f642bd97ca12f20e6c62f01da23ba0b3c85510b1043683084bd20ee290a080c8831cf503fe07d8c0901f6036c37d891b0522085c9e893b3103a24e44bc8167085213a44b98be7085e06dc7d883a7129e3c8c5ed8ffc81f710d406dc0db23e103e625d8d9081b703fc4ba80f917be03ec5ae8be7085610c40db8b87141a043406d8bd30202439c274869481b703fc4ba842b036e036c5f380fb16ba03e45ef849d021a439c27484ef189e23b45ec410d90ba2d7207dc0ff12ea10ac0db80db01f2238c506810115c22f7c37180ff12ea06645ee80fb09d214442958bd90f7a199c3f4889681f72f745068bdf01fe0b5c79e883d114903e607f897517ce10ac06d80f9036e4ecc7d98515173e28345ec88e3166e0b6409f8bdd23421ba410b881d039a0a2c15e8b1d0ed2))) (q (q (ReplayFast.packedGroup 6 0x160c38b80e3217a3ada118c2010446177c0f285ff0b2a0cd408e8219043e033404c809107e6186c24892310b4a417c88182310a8228c454085368c3702bc0e445ff8402177c10c85ff019a370c11189db123e1a3420f84fd20be238c2178ab48bff4bfc11185578aae3fcc8bc45df8bbe130c36985df843208040e485df019e03342ff8d910732473c467906920be041c30cc9c90e2d17fe2ef80cd019e047410c80a3071e026404884c1246240c42d2905f0e2e27245b182288bbf088c2cad2ff0bbd080611185df0402033410f80cf043207249ca8caf2512030c2ca8c951b1245cc01c80411b16216414f86190bfe198a30cd289053e15dc04b809118aa2f3417245ff818603b478345958bfe03340678219195e417c70a84fd20a616541a045ff819a087c067821904460ad482f84fd20a6165459f8b3b059e02644bd459584320724a0389c923a908066578219043e088c0619395006207240d885f90b2a4bfc6c48c951b2a0ad487891730f121e04003803b0e4a1c142ff85d71d9e2d345748565040117fe0618d21183e021a2fcc2230bbf0b1c47145a5917a05822d1c583260600922cec2231205130641684c08b0b088c4c4926a8ab7088c86082832355152e11189ac8a6f439c89245098cbe16141c787a282f7108496b84a723a503e60bd80f888872f1c22189fc8833168c0db42bd8252147c00ad31f057a12dc41986550ca204a478e85170a121e7c00a80110146157c30990b32692191c9dd92c308323fcc42e80f10bbd142628481290f3e005400880a30abe4c7c15e8651096e195441985171e3a184c85993490c8e4eec96184191fe64fcc3d7885c857b04a42af860b0bd23dcc5fe907720c21e7c00a8011001e028c33c8f0f077a40dc15e8fdd283e503a15ed15b057904a609485098c1e069e32a81e48253069c60d8128834f028c3078655034e11d422d41298abe028c0ab8791228a291482d879f002a00440078679263e0af43258651096e4b6c41981291be610444b68cd71fbe14220d3c79f002a0044051855f0cf24c7c28387e7148a451415e84b710662ecc094c129264a069a15ec55f20c241dc15e450791d622541f1811119c9116e22d82230856237a23ac4750a0e079223ac1e50a3e37841f18d0288b710a44ca44198df237321ddc04707310e065458393050e25da1b5c46506d50d4e2d083418102261a17fc2251026414a17dc3db0d210b5672585271c8d0ade6a18d6d1922116c6b14119856e046437a8223014243241f982d5101a3f7c6988cd101010b5608c8223056e02841f990c90dea2034a048ed3056e046411180a10a1e0b541f994090dea3e74406839b0446432431890cd01420fcc2b0917d047a12f417d830b0b8649bc63085f9017a2fec0c342fb844602841f990c9044215844458223047a49bc0e485f904820b9216acfdf18522bdc16a82b70446046405083f307350b5615b940925ee0b54110917920be1784079887685ab0adc1118119014212f41f98c610dea3e74864880d0c62170c0e3818702360adc111811928124bdc05086f5101a0fcc1e184e900f6088416a8161158a1b8469642d58ba22fd408281a108b6369c32e9124856f046437a82230a2a053410d82b705aa203450c82fb0146412217dc119029a0b54710839a85ab046428a8352856f2bdc9dc41198232158ca04411995da1a7437a81190446028415b82d50446219c10d886f136e20341cd812f08fe0d9216ac6f5064626da15bc119189a2bb20b2c02b135d046608c816528121bd440682232226158c2a585bf0d9602041118221056e4324172913d0566334215bc09b028e05047df838119a1059637a821b04461ea47ef940915da088435792f70a960594049809b028e05043834165a1720b940ba82b304de501a08cc1650dea088c08c8fdf28122bb411081c70d5e152c0cbc293030340f4081c1031059046604081650dea203470884c30232502492d8ccc82331bd4406811904462aaa08cc22102ca130c708821b0232088c0d18147067e0c1a08cc16509861bd4406821b044604640bb8631227650220b2caf71fbe4bc208cc6f5101a130c4978292817b024c0d186cc81730fd459583fe8103086c05e841905fe1f4411185d101020ad417d87750ee21d643a782b71fbe0b540cb818101720eec23a8e1102320d0429b411982ca031408c45378dce191434986bb0c3618642d2859d03fe15fc43c8536868317fc15a81cb22a2089c128418181020adc0cb82230dea20340788180832f0b5415a83410832088c05e82ff0fa20bec3bc87c1136e1bd42ad83bb032e503448e455b92b210ac5bb4341844602f420c82ff0fa20ad417d87710e9e0d0449289150776256437a833f101a2c3494b894c877719fc491434185aa3f7c05e841905fe1f4421189e10b823ec4a0489e7215202e216ac0bd056a27ac05e866f1736106446c8b88856f020411180bd08320bfc3e882b505f61de43e082ed0dea203405e822307762dfc41481808103106404082c9056d020605e841905fe1f442e88da705aa020482f81c7020a06843fa81fd8aa636a2040c2d5010201ec0e58419044602f417f87d11ed60bea055c1fb03fa02a4055856518590bee85f8301032e255a16ac08100f602f420c82ff0fa2088c48a8ab315121bac0548f7f1b0e369c0e3802b1b52) (ReplayFast.packedGroup 6 0x87c13a82230032280c59f8193251e1de43e084211676088c04a841f011e087c59f8a53002a09d45bc90fb271902561118a03156e4ab2047c51520d9015e1ce84cc803300647f985328033088c00c9291106a3ebc076884e8033005410f8275085214cc04c8095011e016493b8491095e2dbc0e1862706b60c9a00ac01900ae0054057c427068100662148056802b015c1e180150646015c00c821f015e0d3c25e88cf0a963642057c057078602bc11190c101ae03bc55840af802a015c1e18323033a086400a808f012a4a240e480cd0aee01344448c548033005402b83c3064600640ce8095011e08640e480cd20d21b5c964401980ae0f0c00a8019006a028c6554019802a015c1e183230432072483486290aee4904944839b0d020064057832111b902be02b83c3043e147c17687e7154e369200cc1c900ae0f0c10f853b0a8e0ed42e292f307ce095428f865105da1f9c1254015815e005402b821f016a4a24008801d1772067400c854b00ae0f0c68e92d1112902be10c80570446030c07c8d1d0b2e02ba061d289016a004400e8bb9033a015c1e1810101861e7c28440c3a51202d4008801d17720674080805707860f449688d28816b030c05a805707862d9410f855b25fd040602b83c316ca087c11180d7134e02142ad8d18816b030c10c870d1c824a2402b83c3016a3fcc59984df0202202c0bd8d290a12157c419928d146211d40f3816082f74a2405a84df00ae0f0c28c84d502f617141d8417b9d72147a080c219016a2ccc02b822301f202be68980ae81f3015c10f854a8187015c10f80150186152c68d40c3802a00647f98219016a2ccc02b821f018608442a584988187086400a8019016a2ccc7f984011d3e015c1e180c30cf20de48bc40198432015c1e1821f145a30445b2401584321c34720928900ae0f0c10f81c901f2005496d90690732063444a8eff003205ec13881010ab506360e482191c82005496d9069073203e40c686a7077d063602b83c3057a0efa00ac0f9002a22fc32f401581f212dc225801502f6029448f417b8e1a3bfc02b83c304461f9c15e85070a12430200cc70d1dfe087c3258f5305d900560e48219002a1bcc4c68a270d4e4f3c0e286d10032036200ac0570786088c28f80150a2e3fcc6238c0d16ca43042d6833c81f3390402b83c325420f44694839b072a18a451384b7144637e2057c42911c5015e10f817b00ae088c4c78421015e03841428a2881c30a0c26e40af81c203e47d782e500ae05ec4d9820125120724057818d066a4caa0c6d05728220864155854704823f020bdc0f901c2015c10f819b02f64a2410c9407066a06347d782ab197e14220c6c057043e066c0bd80f901c20724057849104f2088c5838421056a0f4c1358f4f1ece140413b818d0fb9066e07c884503ca015c0c6819d033618a4899821f01c208c417385c90b45079607c884520ae4b6c10f80e105da0294324419b81f2087c0708faf108a18a4176810111b903e607080f9043e066c31481e5108a09f4a05839b03920e54494829f05da0404324429f816a0a7c7f9427d843e076407082b50b0a129c306419b80ae087c5b440f9843e076407082b500ae257c0f292a1044649ac4c4827d09621542070c0f900ae03840c6821f0446254458386b31f5e144421084e907a609ac13c87dd03360b442d08e351f76280207cc0e121c603840ce821f023a015c5b4855b0c5202d47f991330dae43a2070c43705f203e410f8057087a2da407088750c5a18cc7e6904681c3087c21e8aa50bc20384358850f10ee22047b3912481c3047482b826f22f644cc2f68fcd153e025c048802501c211ba21ec21f023a18a432491330c12502c51c846d0d2a28c476985910ab60fcc67885a4886f0be407c821f023a015c1188201016a18a4379865b273e182498e869486ab325c1c58da685f3087c02b817b01f2087c08e8057044609dc4d98951160e09b43798607084209e430486610a060aac1e9826b059e10f47a742ab816a24aa0bdc22305f103e607c8c9702f6369c1c585328403088c4c7842f0fa105ee07c8057040203e46d383670556100431b817b018610dc29642ab81f2087c02b855b0402072411880af096e47542338da88463088c91642019b4e087c111898f02f7175c6d440f9843e2a9a071c3570385015e10080e302f608c40f28219043e088c02b849101f213a415590e7167d0aae2748491043e3fcc29b40f9844614fc2ab4057843236444d180f91c824e1c02b870d0a7e32547eb83890a66067470b851125ce0782118c0e3108d05ee07188470402038c118821f03ca03348688dc3006a3efc13840e384020d9c07180cd02f60794868861b071e088c0618d8b192a00ac79a84211cae3652138c91f05d905ee07180cf040200d410c817b1b22233c1cc835506ae0d3c94481c9038a09c440d82650d9a0bda0bdc0c3071e13042358c951b1600ac1558d9481c70d9c11882190402087c111870d01c617e47eb85971e9207240bd838f042612f424f85831de603440ce85950a7e139445187308b2b124427485368b0718cc9a2843f09ca1a9437f417b843217e47eb859701c63644467934d044605ec8d040e383924a2410081e5066e1c3472082310432087c0578491096e17e429f8fd709d20fb47a4853723f206742f890d10a2a)) (q (ReplayFast.packedGroup 6 0xfde00c83f68c2f0054413460d802a5092224c015089117fe00a8a4e8bf700545fb45f9802a2b022f8c0192335179e00c8d148bcb006454345e1802a39622efc0192529175600a89688b9700548e545b1802a2d0a2d2c01512690d2600a83488b470054a09450d802a14322cec0191289165600a93f28b2300549ae4585803222ca2c1c01511dd15de00a8ac68ab700649df4557802a45f20c7c015031d154600c8e4e8a9f006495a454b802a44222a4c015165914fe00c8e508a330054433450980324eea283c019255d0c7e00a831e830b00540c24503802a4322272c0151785137e00c922e89bb005431744d5802a2f9a266c0152351130600a8ba4896300647b144af802a2d22256c0191f35129e00c9092893b005470344978032345a23ac019186111be00a8aaa813b005404e446d802a3022235c01512e5119e00a916888bf005440c443d802a1f1a21bc01522e9109e00c8f50883f006433a43e7802a172a1e9c01911110ec600a9098873b0064443437b802a4b821bcc015128d0d6e00a924e864f00641934321803221f217cc01523150b5600a91b4858b00547b642bf802a44fa155c01512a90aa600a896e853f005480d4283802a34da13ec01910d9056600c815884f300644354277802a16c2138c01910d109ae00c8860813f005404f40a1802a0282060c0150181089600a8224834700540d14263802a23c212ac01511ed009600c80248497005448d4241802a238211ec015122108c600a893684470054473421f8032153a10ec0151259086600a89268423005447d4201802a253a0f3c0151279079600a8958838700544a941ad802a25320cec0151209066e00a8978832700544a1418d802a256a0bfc01512c905ee00a88f282e300544724167802a23e208ec0151309046e00a88fe81f3005448440e3802a237a06bc0151215034600a8900819f00544c040cd802a260a061c01512c502de00a88e8816b005448640b3802a24fa058c015122d025e00a8948812b00544b34091802a25fa047c01511e9008600a8960803308f400ac01500320f0c0584015802a0244310808f00320f0c05a4015811e00641e180b5012200547208ff30042195409f817b0439023e04780d7012e023c06b8019078602440ce801504463fcc06890c10d9e1d845b280b3004212b404a84bd0a89023e08e8015011e008400c83c30122313419180f901c612f204bc019078600540108c4d012a12f407c408f8c42024200cc015012e006435e80970032005404880b71f5e434405980f9011e008400a82230ca6157c5ba40b7812e02c600c8091033a02d490c401981220674261801924323eb407c40199c22130c00c80150122333436a808f1ee6008204bc097002a00840588655016e157c1cd40b18122087c00a802121a202c47d7809502e620ba05bc0150042024486880b31f5e088c09f88ca812f024400a8223012e02dc0108219027e1954329817b16e902de04b8091033a3c2405ac0150042313432a80f8812f087c04b8091033a00547848021189a02665dd8322812f005411191ab03b206dc3b084970b3a008404ac0151296183a048c091002a008404a8223189a030c07c8655097a45dc1a7817081230054010809504460f0c04b8099043e0bb4172867f016e1a9c06780cd0432071c198809102ea02d46618e7b20aa0a4c07c86370c0e18247df8b35237a0d9c9c3811b110645b42c3881f1bb21fec6ed411b843e449400a80210132025410f82ed0d4e02dc17282190662024411194010dda500c08d82b500f609d42f28eed10a6129c41540b5802a008404a8099043e0bb405b82e50d4e086419892610bf601ec13a86170c9a0a4c31980b51076213484f887102ce234a05ac015043e008432682930c6602d438584bd02f7157c07c40b5802a025404c821f0042193417680910da2185c10c81790d3a49842fd8275044616648a5817b016a05fc84f8a1b01da2a0a0bfc21f133d02d600a80950da2026410c809102f2008410f82ed0d3a16648a5817b0752108405a8a2901da291a05ac015043e0084326861724c217ec13a909f14e203b45024091843200540108099012a087c17686a3016e024404b90b908de0aa40d68803016a21842a085471baa18d204cc21f0132025406680cf002a00840e3817f0186195408e8091012e12f48bb847d0a92421482a417f802a008432a817e8133025400a802101f20fcc0c6865301322a9c22f86ae8133369c04c82d4831b00540e38015004203e40bfc09507e6024404b849c816b02d400a40d78616005204ac015012a0c2c06b82ec812b025406b821f154e01f204cc5d70131025604a80d701f2306c00a40f9873603e20bdc49106f60e6c00c41018af22a0428d8bee81f3273400c40d78e1a390400a80210432087c0e380b701ae03e47a282bf05260d54139903d0032179c0bf8101271e33c2080c22311c6473c25e8e4481f3035c10f9261002a008405b85fb038e08643868e4104ea088c15a86a713220a4c1fd82730c2e1b4433891ab21821d8425990a481af005401080b7043e086438686f30c12193430380d70d4e39ec4c890b90baa16441fd81ad002245b43cf80c281af005401080b7043e1c347a282bf0589030e66883950033088c00c8986816b01ac2ea826308dd02661118f34812b008400a4019802a) (q (ReplayFast.packedGroup 6 0x88461b412f825e028217bc63305ed0fa62a386ce87c337ac1fd43df88d2205a1eecdc313b61ac21e4c6c110190f1623584cc859710bc16543b5833e4ec40d743759b1a315c6af435d945e08921a3c43503250b2e21880f8854b10d427881c284e729ec0f3425f80fa366a0f5c597138d06ae107901c834f10d410041618bd2451a0a1c39502860e6c46181071d9a088400f84910346069c0b0810704363f5c0378618834f08840d1804d043610f41528ff920be05862fc89ab01de05820a1c01f03920e6c1ca8c6109222e8c0e482211fbe086c0a181770dfe13cc03884e7034d050e10d81c91fbe050c5358c0d034e16448a484030bf5069e1e283f91362145c32d825f1965050e0a18fd708b217e20a1c5911afa39cc82f86a51126439a09ecd7d0a0504a62e892c51bfe06ac42b401f82520e6c00f8129106e1bf498888cf1b222a942e0801b262204a441b839906a2007c10d81c9119e134c7ef87a9027a050c056833507d200742e4822f1892153c7aa41438786151498386e2827b0cdc01a85450159007e09488372622233c094839b0b82502400f8fbd197232f200fc5c1003650243d481290dfa0e6c0e3836726220a4c09e825304360e641a888370bb617441738295034e08ac12e90bd045a4b1c00f860f0896235c1a38d3d1c161fdc0a1401f85da00942c28deb076a007c10f83b30abe1bba0d3c5c10c3e09cc2cb8fc6827b4c1c01a86e30d5e1944012862d07e61cfc1158709189d04a609e81290f524c442e0838f275a134498a413da6224caa094d31102524cac1c78d67275a1abc52241299fbe1704a04931102522a0425e835d0fcd04a62e0940906ce04f41e180a11a520e3c09481a6827b328c3d493110b8204f425e9315069e49bc9d682130d5e2fba09ed31109221704a048fdf0dfa04f40b080ef022229242bc413d83b226644d5899b1c6e04f20d3c1a719120f8c67241a79d3e17446f0919707c61ca420e8d2e827b22847a7413b9bd6061c25a851a8187030c49883e31991030e1ee8930811b35740f58cf28043028c0468d05014619e4010808d1a0e3a7c15e836d1906301c33f8cfb0bae41ec20e87d3270a1f7c2c4852f115e33f2046c021263e028c0468bd5192e114447e408d86ea008498f80a307c602343cd845117ae198a046c3e300420af433f85d70276031c061807d044207b405982cb011904ee1f18021263e028c5ea8c9708a204ec3314021857a1a9c05180211a06341c1ef81a7036e115c2d78cfe804300841ba8ca680430af435383e3034e06dc01080c71946115c2d78c9e80430f8c15e86a30d4e1e7c008836d0cf200846ef8dbd0bae3e040618dcd1b8900861f181b7034e0af4351869d0d4e1e7c00880211b9a030c2eb84570b5e3742010c3e3004204f433140219f3213ac0104375857a0dd435384791bc20f840db4375a63e0e3c6e080c70f3e009c626807d08a6396c1e48dc900be0dd48114479857a1a9c6f083e108ae069c2d78dd288a70e3c03e88af1cb60584228c2bd071e11442f08d6716c911261f183c907c237842688dd3194e031c6ed811308a6098a1e4cdad189a3f841f183c919f90f666c982491b4908ce28686c7061901de02c81c70142053403b82e106160dec1864099827e3f9203bc09900b208cc02c8615061602840a68147061a173430680bf082611e403b409981320e6c02c830b006a119c306830c8133143402cc1190a320c2c7ef87a900b21be498789b7101a200c2df915106463b4c34088b680b33f7c050814d028e0464185809900b2028c01a86e30d5e119c033931307b222a417343d9806a1abc1c0c731076241742fd853d11d9016602c8323013202840a6821b02320ec41cd860f0702164c1ec84f90891164e0db926f16510e06050814d1b6a36c408c80590736183c050814d07be06dc9378a6880b302840a680811676170498386e3187a01642c940998702019c371809909fb310c04040998a32086c1c0863100ce1b8c04c4381861604641738fdf0142051c10d8d7d1982041c8a8806b09fa1b8c8238b3a86ef2bac6748e7706ee2bac74a4015802a0e0217fc01505fd0a0600a8280817b005405e42b3802a0aca3a3c0150e8d0b8600a82e08ed700544e14761802a26f23a9c0151225148600a85208ea300544644731802a26d2146c01505191c3600a8ff68e17005441f4019803226a21c9c0150725073600a81cc8e0f00549ce46e3802a1b8a37fc0151d450f9600a83e48dd700543a845c3802a170a086c019021906ee00a81ba875f00641d74239802a08e21b4c01506d104b600c812c831700540c546e7802a2ab2370c0151161185600a8614835f00540d746d9803220e236bc01514651b5600a8c6c85ef006417b46d3802a2dfa12dc01504b51b3e00c87fe8d7b00544cb46bb802a2272359c01511b51abe00a88728d4b0054696436d802a0db234ac01511091a4e00a8752848b00541224471803211c2318c0150c6113ce00a84f2841f0054107448d80321232348c0151c7d1a3600c8a3880df0054037467580322fb2242c015090919c600a8c408cdf006455d41b9802a06e2330c01512e1196e00a90b08ca30054928464b8032290a322c0150f4904be00a812e8c6b00543b5462f802a1fc2316c0191d89121e00c84868c4f00543b64621802a1b6230dc0150f4d) (ReplayFast.packedGroup 6 0x37c9ba813f0bd617b46e88d810056492c8a884c08057010402d9075005628d438840df847220b47fa8441268902c600681c9015a01446ca8221003e4c3c11c81c1037e02c41ca882d066e0cd47fa8ecd268a041c07285f70aa200941d681a3120d02c600680ad00a23654110801f261e08e4a048ca50392086c160826500a602c41c780d31a0a0fe406382a881a713cc2c881a3154e04ec6d340b1815a01449878053001a3654110801f0472502465281c91fbe086c1cd8dd9163e0fcc268811711024d0c68291f90c7a0a0a029c051003e00340e48f6f015a086c1608d95044208e40e080530736376458f8337066a220490982f7076e129a029c0ad00a2377c0068d950442007c0e4821b036232946f283c30ba20e3c5ed8ba31b6638a46e8802d1ada11542c5881d09ca110c1f2815f0b7501462e8834100a217049878ca50712130c6ec4051801a072481f85d110b60d02021c0490136024c3be90530a82071462a8471079213ca006c0ad0162014c1f78dc7016202b40298221038e014410d8ca51bbe37941f78035023200ac0068da70d1e010c0bb809d024e4c4c7d087650e19010e6ef8da71bca1a3c7ef83ef006a1cc408c804302de4c4c38682c90ec1010e08c8153150100366ab803f034a379418e803502320f0c17c80eb1ada0bb40328093028e010c017802501a600343d08e3b074a1004263843d01be3742021d12d008503ae7ef87a90232440c90e817f0305020622e889a80a7341465280511bca02b41e185d104360fec0e385971aae37fc6b6803f11a21ee41c487251bb21f8c84b852f232e19fc60d4051816202b41e183f307da086c3d481c7044237946828dc71aae3294063805f007e01446ff879b02fe03ac74180b1015a0f0c11083f31a0a329406383ed1b8e017c0e38d57007e3794028879b01d6465c10d82151b7e00a4040855b1012014a075cfdd0d4e121c1768367026e0622028c03f034a017c18e80c700523b5c38e871f0e021c4c02880eb049502c66f280b1056e36cc05685d11c560b4c6ef83f11b8e16242718ca485a702b41e185d108ca0dac9b08587272635b215bcdb301624e5408c80ad078617440e3822104363294016836d0e1246dc1768ddf026e30e46ec82d322060adc2c584631836379a169c5d10b0e16f433d82d308c6379a1b6cdb301623294016821b023217446d387652206161c62188650d1622ac6f3415f8d1e057a0c1c2d323d102c60e393951a0a13f41cd8395194a156c6ab40afa0ee440a056c183015a02c403b80af006a119c174c7651bc902be6d980b1272a02b403b83c7015e086c110801f06ce37946d385d10eca16b488187430b0e02cc19782d1221502c6057857901623412169cc7b20ed0a2680e834303bd05fe8fa8343217902c60bf80ad1bfe071c057801f0b5a02c409b8367194a371c6ab805f007e031c0c4c02921bd05fe057801f030637fc2d6817e830715e405740b1815e007c05887291a820f2c74085ad1bfe164a058c183016234140638ca4830708843318189016602b40e387a9043602bc00f836704ea37fc3cd87950396165c17483010ef21dc43b987330e9e1d240c6807f0306322c69a8d0f0b1200fc2118f7517420e847c587a109d21c6c44f90e684330984553418d84323f140c640af8ba20d0414480af03b2376425581b6815f0a2405785d106821dac4e642898ba20db41a040af99d217441a080af07123a52057c5d10682163467485d1068219e41bf8e70815b0a2405685d1015d0aa65e2854a851302b4144801f05a60722144c289003e072405681190a320dc405186af043613345758b1f1c664d0c71882a885a734141f18b6507962f147404289815a34ac14481c9003e02b41cd83711746086c7b784f318c2175453c82d2851302b40508d2a82ff2bac99d8d04815b08841bb8367015a2cec2e08caf261e07640598289086205fa1bbc081003e0724056839b072a088423087531b290dc62e88323068216941bb86af06e116962e883230682028c66844c183c6369a029cdd9194a34146f2801f06ce17441f180c711a2014c6b687110e2a165c3cb87210fbe371c2c483d700be13042d484c5010e432c1fd455b871e1ab46d944db8ba2215c6ff8bf120aa3b7c2aa872e822b35a408a905e892b01c437f43278ab60c9a1ebc3d727e102ce0598495016610c459e44959d16007c2d244878c1e23342e8834109b6183c9af8c1b0df2203498789cd0abe303c7df90f92526121c0088ccd275250ec24a44db89b61bd42e883410b2b203437544db8b2a136c08c85d1068216d65ea838b0f35165609f86f50ba20d0440694090b2a16bc70892931999136e09f80a50442136a2cac9cd073602022c9c3c30bc215e600f8b648a9f34146848c830f1e33ba278c13f0de638e2269c13f0cbd0f7e1ef8fe284db04fc48f426184da04fc1478261118909b6136813f8c0e182426984f1027e13e22a2c43508d913e62368435273513c6278813f08da10d4a0480da89e31824303832111161352269c88b281103fe11080fe87fb35f46f583fc89371ba424d407382ea01ca266c21b182512d65d989b0812b165404a409981324d7a1f4c53b07d111e6016892088b3193430844578b6a0efa229c755087d0eb620f83ac80e705e4039425b810a096a228c029121d02562f98094883b))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c3d4800d0526094c116860f015e15541c780ad250e2d9449d86d8819701648db8bdb105902ce029801f0bf62d940288fdf0f52086c0588011003a1e2c3cf853d10124c349ec8f3f071e0a3c55482370a2e3c3c1b782e7115d02c6987801f0bf62d947ef924b24aa33c48a88891261a112c7878aa8815f014c00f839b072a02bc8ea84bd14de072498780170caa16f492580b116ca0f7c2fd40b189ae07e40d18b38815f014c1cd8395272a000c00f836700a2086c0068477096e02bc0e380b107f2165c2e8860f0526094c056873b1bda17e2058c0af038e09d4029839b096e00c49ca85ff014e000c00f8367043600342e88b65063e061461987710e9e0a4c12980ad0e76072c05540af80a60e6c25b801f00a20724054c02b0285029e029801f008f13940788abc8007029c029801f00a2000c64b8bd50e1a0b343524003814e000c029801f00a20ad4173804716ca12bc962829b192602a415e9070815306a400f8b65258a072c10d831f06ce00341cc8ca10582072413a81f10a52408429387710ee61d3c3f48fc5031a2e9c45d80a903fe1ae42dc85b71f723cb44028fd0808f01441738295014e011c09b800300a6007c7ef83c3066a02bc96291510e1a17e48598e9f0c06320c0588cec815f014c001805105ce0d9c10d800d0b2e0a6c64981a920e208fc3079365194e327464a86370bba154c18e8589038e319c2b58c8e814f011c0018053003e014410d8035014e4874881905308ce176c29d854707e64ccc057829b20e102be23391031276325c156906f19b239a427240a7808e014c00f80511fbe029c64b810512fa1c3435284330576108c11e40a780061abc0238fdf029a3e640288147056a00d403d8053003e086c8a882e7015e0cd48598dfb19b213942b98275016606bc6be83bb014e12442ff83010ef21c9c06583c4816709d404980f704d6097406e8f830bfe0e6418084910ef216043e08a1114164f4a057c12f00ee1ddc0e4404780a20bb45538c968007000c0298395272a007c1b380511fbe00342e88637261e3b4c29680170096011c3eb924b078e1e1c05780c3065e3262057c5031afa02ca001cca71932014c1ca801f06ce014410d800d0ba20f6c0018597193a16240198b2f05f6157464781c7058202bc64a91f501a62b643a940af992e1a2c5ea80af1951000e1ed939500a6007c1b38051043600342e88c910b16037c0698c971ffe1c3435285ab05860aec3ed800303a1037e01892c505f5034e1ed82ed072a0d9c0a08147078e00bc21e8c2518c23d1a029c0530b8200342e8834107160e1c7ef857d194102ce0f18c96816312846564053801a17441a083730716014402986f916760a3405880b319a216341f9860f0e6e333a059c0b1001a17441a0838b00a21d4464b8b3b04360bb4049809b0282051c37f8c69030d02c6029846f00a21d44146867116761be436986dd001a17441a0838b070e086c962885b0b2e40fc1fd81c909d209d418187750ee61fbc3f4920280a717441a085db0dd616fc00685d106820dcc1c5805325ee041464d8361249a012c09e40538b7a00342e88341071602cc42d40518f52086c00685d102321bd4a048343101a16fc028834107160dcc02980b101662fc491d93a9067e00447df9235216a35e2059c5bf06c2144c96240b1801a17441a0837d19a23f8c289836080a71bd42ca40518dea20340288b6500a20d9ca0485bf0dea20343d4834302323f7c029813f261a19249b8866f04c212740e38e9f0bf624e4078812880a7014437a880d0f520d0c08c8fdf043602c476d90f7014a02cc17280530662034c9d480110f3e0f541a640d391462fba059cfdf016243dc76d80a5281204643d4821b024a0a247eb81c7032d02c61b39409023200340588125067e053c6788fd70d4e071c149855504a602b2058c0510dea20343d48343281204647ef821b01620ad451e93b919e2388c8ab889118ba212416780b28163014437a880d0f520d0ca0481191fbe086c05893b919e20d342d6923b07a222448ab40b181620144a0485b30dea203410d81c9036211b42d1831f0fd612ba058c00d0d4e15541b394090232071c1498253015a42d40c040ad8ba202b2028c7a928120f0c1b383430dea046400685d100a218dc09f930d0c9212349b882610a5a155491281c70b861f5c74f89390f0e0cbc8bc8fe30162177436c40b18ba2003429687d50fca155408c867f102e04a4078860480a31ea4a048fdf0dea20341a18119043601441fd83ff1db643dc44885af00a6451451b801702c60724137908280a7264417281331e4d014602887a928123f7c1b386f50686086c274850f0a2a068c0298f7103c24ea400b80b1038e0a4c12e8e09020502c629b888105e9014e28a811900a63f5c8bc40538a2a1bd44068119001a071c149825300a633c48bc405389d2174415a8ce700a61554056c8570e764b12029c6a5239e3d3a028c6f5101a00ae1bc842301c20a144e9400d801a072405680510436007c05885bf0b7a00ac1608f6f00a611dc90983350735014e0158051001a007c0e48f6f1096014c056821b20d20b0413280b10b7a32946f2822106ce174458f838f1b66034c6b68e290efa0fe2069c02d0b162ed44328d050cfe034a015c0b1015a0144652800d1b2a08847ef801f06ce0e546df83351116) (ReplayFast.packedGroup 6 0x25f40138893134a439a01cc21b00a600041cc801f0046004c1cd80350042024c37f8d7d009609c4537829280570ac4013c30701024eba010cfdf0a322d9402c8a6f07a60ac41a483068027008c0e3805300020e641cd8003003e01443d4800d0ba20d5c009848b02ea05b40108b65004e00ac01c8059006a054c35d81a10cea15540b24039838e0004029839b00060d9c00685d110ae4b1c74f8113135e04a40ec8449180d00ae17680a119e1009e029801f00422d9400087a90026122c0ba839b000601447ef821b0b2e139c0158027111a14746eb811303b2116c69980851a7d009e10d8597004200043d48013091605b40ba80511fbe3c3c0a8402180021ea4009848b02da03dc029839906ae008c0e382750bfe029c177839b00060d9c0288fdf043600341e183370962016c01081cb0b2e01ac1fd85df0a3604dc3c282b506021de43b887730e9e1d2401381ef19fa33bc2478d06804f031c0c4803b007e05a40fd8d4f1aa2132c10e40218002004c3d4805307360cdc2588335091601440108aa705da01f2010c17d02da024c03c832523b5004e029800107320d5c01181c71d420e6c00f8fdf0f52086c241803900260cd419b80210aa20f4c013804107da3d542f5880902c501067ef805300020e6c01181c71d4200e4009821b003e0e642418021066a15441ab833707a6009c02a80410085015619b83350d5e024c3158f548087055c01c4041804601447ef8762804f165c03780271afa0f82013d38b055e00749ad81de802700e402980010732120c1ab839b003e01445b280130a8e14f4220905d0f16145c25a801127522fba009c053003e086c18f8b65004609d42ff80a700020e641cd800306ce014400685d1008600440098027006a0ce41ad80b1089a182c44581850aaa176c61980410eea1dc40e581dd03d61d743a780ab0bea1cec5e78e1a80872d947ef821b001a1e2c3cf853b1012061402180410b2e01bc9d4801d089a179c6fc86bb0c7226e2021c79f0d5e15241c04041902e18e4963403980a600041cc8483003e014410d81a3007202845b2851f0fce2fbc03781e10e2e061c2a391c68073068c02980010732120c1ab8023038e3a8413a839b003e014410d8335066e00e437f862b025900e60d1801d017a2a9c48380390bd61104404810080730eb4226402380a600041cc839b003e01443d4821b0fc2072458f82c11ede120c9a18023007200841768c1c807336443d487e1001a4de40c2402b80d61b8a010c5f70041008e3d480010fc2014c00f802a804341bc49d84268003008c029801f00a20724000839523aa118405440018002086c029801f00460724279802100a23f7c3d4838f0d5e00d40a480a30e6200e404980411b8236f46b2889303d201f417c8d7d028e09ac138882d04ae4c3a020c1c91876414c88193d9024e15042a384bd00864d140a38ef718b500e67ef80010d5e00d40a4873100a60e3c0108051150236f2010c0010046014c1b38051068a000c1ca8323066a0f0c01a86af001a15a41a28039012601043e787030e1e0082020c00d0ba214b42bf8637021a155201cc6af001a194435e805b00420c6c39c871113ae357a010c00d0ba236346e485530d51000600180530072008c2488367043600342e880550052031c0108d8b1b82309c2a983e3008235942cb8db9063a162402f81111602000429a87110e2a03543cb87210fbe0f5c3a280870b52101439a404187c629743dc40218436014c1b3802300720e5402a80c70052014400685d10082085461a8b6b0aa6155438a8dc900421c842cb83c307da35bc6f0805d01121144678813705d9015600685d1180e33d43548cfa8073014c1c780ae804700e402a802301a6511a01cc02301be000c0e3805306ce00342e881fd0526094c01c40558046037c00181c700a6014410d829304a60154065944680ab0d9c00685d103fa00e639d8d488047037c0298367001a174431b86550a5a1f5c3c38023007236ac234825e8073003400f85d507d6097a011d30f00464bdc029807b014e09d406f85ff06021dcc3a487750eb20d9c2e8800d0c6e14b43ea87e50caa16f414784b70df2071c248801f00a23f7c3d482e705da01648db9151012642b41138ee12146111c36c85dd00722aa412881f521ea439a01ccaa90bf1008e02880e105da014c1b385d1001a18dc29687d70e32029c98780df0006007c0288e9f004600e400b8055249602b438688d90bf1008e10d8053015e02cc19b80e11d3e04dc02882e7066a0f0c1b385d1001a18dc29687d70e4612dc987849101d6052c1fd8597004642b4012805b015a224c0458d02815b014407080531fbe454411380af071e029c13a80df0bfe0c043ba875d001a19542aa828f038e0d9c056900909b503ae0578053066e0f4c0538275231e0542070c0af00fa037e13a849100a23f7c10d82b501be4c3c32a834b014e078c90e918f02ad037e02980e100a2007c0538a9701be0ad400183671fbe086c00685d105262a9c4ba81e304a60abc2cb873b1cd203ac1c7928703d647e40a4818516ca18044dc40eb838e49bc6f640e180a2183a06fc051001a306c2aa40cb9fbe007c173829d236e0164176809b0126051c06f8293019620b424a8cc081bf09ac149843d06ae0e5494386af0e61034e02890bd05da0b9c0e38053003e)) (q (ReplayFast.packedGroup 6 0x1792097c2611f9a4dba03ac2e31f96158c46086f7033e235403a81548067362442e8d95006639b204ec0a3013a02f207cc0f1022d028e89182e11e5d0276051809d016217340c292ef027a04bc1c780f8825f197c092849881f304f404e936f024a3f5c09940a381624bbc09f820f203a3cbc09e80f8813b027405186af0ac10276051809c81f3049442040a38d5e02c4977839b027e12f204ec0b10b9a06141a883af0de61abca0b407380e603e405183ef0196104c058407381f200d47df807306161e62039c07301460fbc07c83f3019600d47df815f013a313c39f409d833e032c361856f081a433c8ce828b0a462312039c0a307de03e41f980cb082605fc0b180350aae140c32886bd013a22e42c2859d27f61b4436186cb08fe07bc36681df061e0ac46d282a7025e0b6c0394163806a3efc05183f307ba444c17193070ca105261c7814881f3028c1c780f9017a057e1f783f3201a1044627865081f30e3c051833507de00d407c87b7201a40dc283859b03a2057c117924481f303e40b1838f0292040417181f882c70e3c0b1830b0291058e05183350d5e00d40d78041014604040b1809303f1058e0e482170ca2067c05183f3045601240a081fd02c64eba115c4f30ca2067c05183f3006a0f4c13e83b518aa12f41888574835f348c80690370a0e166c117940e829302c481b80bd822e03c4080409984e235f2020c0b1206e124405e81c9072a0c8c5178175006a418c2af8041013a039c04c905e81cf1e4485c4099847209b40a440418392054401a855f016206f4357820b145e124404983d3004a02640b680e70082052204cc1c902a200d4049802507a6054c2af80b1037a28bc1788def04fa14fc04c82e70d1a12f205ec0bd016240dc248814982c606bc7a78046817b02c481b8395006a1abc0518149123e054c0e48a2f105a0cd48898aef037a0544020904b004a02f423d89b31b3229cc08040918bb210d41158ef50121010e06d85a1008508ae04585a10169089610885a1015d08868e2907a83e30d4c0d441e58832036a0d4c1e5034f10d41a04073886201ca021c04301b505ce1ed802d1266138a039c42f00e505662368435032d00de0d38340802f00dc09f8fe502e60fc428786a703e206a41108823002e0d8c23e8e1102b1005e350869b006e143c09f8fe503e206a400b83f10d4e013402784b9205e056200bc3c1002e34c2110c407216e44f210ecca50bae329a0d4c03707da0e6c0f8813f035204b4789882283531a9c35080370a1e07c41f683f10d360e6c09f81a9282a43520d4c13f03521734204864715de114a10dc435036107c601b83ed07e21a9c09f839509860e540ac84a9205e122463541599cbe05fa01bc6a10d4e086c77880a1043604fc7f286a10d4e1a6c10e83bd03e2208c32381590abe088408c813300360d3c6788d711e5e318c1158037004907c60f88221915e04ca10ec3b30219086e09f8fe506761a9c7778cf102650006000835c8433000413940fb800203ea10ac00109f107fe000823283fb000417f4015800200520fdc0010a4107e6000870a83e3000439641ef800220f20f5c0010725073600081cc83d3000438341e38002195a06dc00101b5078600088a683bf00041b4418b8002062a0eec0010dc1074600086148373000445641b18002238a0d7c0010dad06a600086d48337000412d419780023cd204ac001012906360008694831300043494185800220c20c1c0010d21060600084f682ff00042424175800206e20b2c00114f9058e000866082bf00043224153800218d20a8c0010c4d053e0008620828700048d7413d8002183209dc00114b504ce00085e0826300042e5412f80020b2a096c00119d504a6000850a8233000428641178002160a086c0010619040e00084dc8203000426a40f9800210da07bc00106f503ae00091a081c3000424f40df8002485a06ac00122dd034e0009274819f000459140cd80020afa065c00105550306000829e816700042e740b180020892057c00104a902b600089ca815700045e540a980022d52053c0011435022e00080f881130004509408780022702042c001132902060008afa80f30004067407380020332038c00115bd01be0008a1680d7000456e405f80022f8a02ec00113b1016e0008a8480b30004541405580022872029c00117a101460008afc809700045f44043884a066a020c2790b32087a01dc24d1bd100e615a8218805718041218d84804f01c406040238c72283a010c105071a35a200fc13f0835004e05080771afa11fc8d1400184420002006c5b1009204c4841400387e60282000c0a700a600041cc839b0006007c1b380510f52086c00685d10bfe008c13a81c700260084914802b004e00e40bf803b119e01041b28f7305261554129873b1aa50106025816280774c3c5378017249500e67ef87a91cbe233c37c88b700e60aba015c01f04360e64037839b0d7a440c90e8541261e22ac4678365009635f465e402180a600041cd800300a23f7c10d80390d5e00d401080a1013a0fcc1768731005645e201cc013004609d42ff80a700a600041cd8051004e4b1c67888cf1fbe22dc8a84027803e1c343728309134a17e43bc87c123c50086009802304ea029c029800107320e6c001801f00a23f7c10d86af006a00841f991f90072) (ReplayFast.packedGroup 6 0x35f407f805f0412099c27984c32506210202fc3bf0096067c9d98059029a01cc4038a6900b603fc8df884080b7036c07f8235073e380c54683110a4a357c6cb820d0b422d7a028c08100a201c412c806a80b34ecc97180ae80ab041408981168097016c16e804b042a03fa025c08500b60b7c16e80a1016a016401d806f0ae6035c10b81cd00aa012c816808902c9012e16f82dd0096038a02ac0550979012e044802b021e012a02cc06f010a016c06b80731b120f1c1df82dd05be115c24880b506ce02841e18503056a01ec227832f0efe1d043cb8d971b32357c02c858b07e2364c0e686890f1a0e9c048855880b3357c14e8367052a36341ba87ab00ca10040e981f7061e0c44318843d02761ddc8df940b06ca351a025c02b050e012c02c80790102047c02f40e385ba45e206bc08500de016c16e82df0ae602dc6c88d9914ee044c35a40b78076223c3ec81b8816b021403784c31c22300c42340ad911e07ea044c5a10111012e0158287009502260448287086a0472037c30b00b7016c0938ae100de02b41458217062a4fac770860f016a0ec454a921d229d02d640983f3188636bc01b8d25020102b602d8217024e4f4435f82b122062b8403790771839016e10b805b0aae307405686fb062e05ac0b693eb24d22efc9ea81c1016a48749f48850816b098460e8fed1f86137c54083d8815f183c60e40ad80b63074042c06f0c1d016e10b828b10220a44037808500b6029e02b808f886a00aa044c43500ad016e13a818f01da016c05a80d7048a12cc16b921a80b703b4044805b05ae023c0b285a11b51016e21a805a811f0b5c79e4089886a0162042c21b050101be37b82df0ce63c5c35581ab05be40cc281821700de3d040b593eb1e66487488188230392150434b406f85be1d9c1458b7d1fca440a02ec30b020900ae015819680ab0e9c1a79317081e110485d8320805702240428055036200ac058805d05a23d3c08b81fb01aa03ac2e688148057021402a808703b200ac37d808f0cce19a403780ad0a22218c9e8408f81b6021402a860303620b5c02b819901123c6406a84a3032a0d02044c08500aa140406d4085822e07ec0158089010a057c0a74089826e065a015c0db0056029a043c42b00af11b4043821701e6021c37d81fb00ae058c108829127a2038c0c5408783f6015c0b1824104220b5c04380b680af03cc05786ed011e015c1088125027e09843798a21056a0b8c11180b70c923bac48c817080af015c33f808880af023c131811709de199c07981fb015e1bb430184f510021dbc02b817b0aee10ec93f815b1e4903ce0b3802b04c5038e2808262810f02c40438262811308941204087815e14047a7811703f64bbc2bb402b8c0218dc01580e3010e03cc21c844b024203f409184350111048e300802b01c6021c07984390c6e112c09080fd0332187424d842b132610d427581d9035e015207ec0fd02f5048611f81250f9903f630e80af094a13ec3f984290f821ec40ec889908e606bc0ae89930421021e071802b094a1ba43008637010e05ec0b882d51faa21043f987ed05261ec43ad80fd2012023c113815507cd021e2528601024208ac04387bf04f61fbc17e4121805618dc0718125108210ac0fd8293025e0762079c0e3094a1ba409080f3033208ac21a852b1d6a13ac03740f3805618040bd80f3213a02da079c02b02f602bc090825301c618dc25e84a50dd218040798fd50fe61ec444c808f03be183c1088e970532167c28881d881e718dc079412181c618dc01584bd094a18043df87bb0fde048421a817b0c3a31fc092860f04223a5c63e81228243038c31b802b097a1294300808918fe03ce092860f180500ae07981ef0056048408b81fb069e004498b41218056038c09082e117824072090c02b01c6049421c84a5030a074421a81210c5e131487381af09fe07620e8c125094a02bc02e842b21ce076427581ae830b23040908199086a01bc05684eb24161ed43fc41218c6e088c047812109d619ac26787b30f7607443fc40e381e607ba015c0f301c607e408b80e303f60d3c015850508560762015c601094a038c11587bf0fde061404387c50ef606640fe86370c1e1ba48379345005609d435b830505162772071c1fd0c6e183c108822d0f7a1fa4117811703f603cc071850503b21a64120422f815e41bc047802b0bf908b6108850101e6038c05781fd087218dc30784a527a6056c08b81fb08520764282906f011e00ac7928f930bf907f631b80f3094a18040fe808704f60bf43f987c1045602bc10880e304b2467c11185ff022e07ec2148813118e0d3c0ec83f1262d08ae0cc8435281a0152043c171086a021a0fecff51d86130c1a7811683f310d404241ef810a10d407141af822e3ecc0d741dfa766230414589be83a307ec0cc85ff031e02bc097842903b106be047843500dd061613d82fc82c700448e1415f8022104a0aac2dd264504ce405817d1f11015e25b880b26320d3c0be843900ae1042097c2e323f6145416c866d00223f341fa41238bae174c32040b3841602ca05cc7ad007e39d204ec6d1040e484203ac24d1bcd006e2eb80da802f2d446da4011813a0b8c37b88c1002e0b6443a9235077237cc00d801100da190a00bc09d11820b8c0cf801727da158c3368075025e1abc04d80b90246))) (q (q (ReplayFast.packedGroup 6 0x76046885c802b0054006c01d0406071c0068229183a17b400980011f9a2a7a00ec203038e00341148c1d0bda0004009826126ca2a7a006c203016214e414d82df05ba07741888f49099205e436281c70026000400483f907f600344528335071e146c5df854308ad004e0008013003a080c0e380b10a720b7416f829b10ba02542d385a10cc6034c28f819b1a0500760e380010111004e0008cf10002043400982030162071c02680091892008c0b7819f16661cfc02f801d03b61b2c0768c1d22ae15342af88488047080c0588001021a1e6c0e392ff00123d0418b86c30df61cfc0608f710c7641dc4dc40138026084c0864013802600560008cf080270004038800d8406084c7a48179016207740708311001a2bfa000c023004e00ac000801300960c2c00a83b101420b1486993b300b236246c9885d08ca078200ac02b0046004c02580270012111c1fa86a705d5004e0588209005600040138009002a02846be801318c2483a009c013082e2cea00ac0270056002400a844705c9005601580270012111c05882030056008c10480870cfa009c00490cd07e900060008027073500060e38015040600040259052802b008c01581c7002a3c8c269803302a6021c8a84033802a071c10b8bbf006d00560e380270066012c10b8037037e3c540e0836319a2005201bc02b0622012c013802320b241a442e8cd103e24ecc34e8503210500ce01180270056071c004817502a6021c4d9885d1b1a32546c48d91070607c41e7867f006500ae0e38023005608a402590d320b2155c99492fc805702c4101800920be04142098111022d009e0048073004e00ac05882031ad2104c02a402b838e009c039802320c6012c10b9053060e04549d7845d268d009e0e38023189a00d417c80230abe01cc8318009004e012c1878539009200dc01d81c1177e12b424b90191d9a44dc46780931b22375c42e8dd90bae00ac14381808077157c0399069166900de10b8027806a008c00480b102a205d43af82031f7e00d417c855f00e60e5c07384bb028e024c13e4023838e30740e38009004e02c40c1815102ea054c0de8203006e05346be83bf01ba01ac35f802300e600f41df85990ac2484c53481b703ca00ec1e6403d8136024c0124023807a31d4011403d806a0094049888f00bd00de01b8073038e009c0ba80b10012104c01e89b308c20104065403d8012104c6cc8d8908d2040201bc027038e00da011c65f04fe32546cc8d951b22044c01140378cbe05d44d98d951b2e175c0cb4027856a071c03d8009042e012c18883bf004e05dc0be804509e6019c7d5803d038201a420685c5006e194466883950ac2210c9428509097e1ff47374037877e053402d82f309120a641cc863f006d01a60e383bf042e0c44013803d04ce01147d5804b0a4a01a403793b301ca016c11d80b7108101a60e383bf042e0c441878027007a099c21f85250382019c00480a10aae19448f38561083e146c1fa403d809641ca013c1c7077e0c3c188804b042e009c0c3826504ae1b6a013c1c7077e0c3c6f7804b00d2050409a80a1004e143c175402782820284034865107ea0026036808507de00240488db500da0fbc6d9806d0bae0fbc0138c9880130244036808507e200242328ddf1cce328c2eb8027822200aa004c06d010a0fbc9ca83c3078e0ccc3c4872b01220fc403d8c43004e329c6f08c3f02220924783917103ea03240628009007a1d3407a813902d1009e036808507de4e54048801b00da0fbc1e18c43078e0ccc3c4871b0e5629ac6528765022241d411f91711b7e3604004802701ea01d409b8087014a012c175409180da02141f781c7078e0fc41e18a6b192a36246c98caf08ca0cb43c087051b2a30646af8d97058e162c767835f06561e342b285670dbe1a0c2938414810f02940ba82ed028e494a013c04d04121024013405984ea0162042ca6b010209d419e80570056225c6ff85d71a0d01b6535806d014201c60e3808880db071c038806d0da2060c2c78571041602cc096819f27663aac362840b030e041c3079337057a4452036c087038e01c40368153041201149d98311010a1b2484186290c1d0216048806d02de01c404381c702a60c4432382dd0c2e082402293b302fa09bc9a481c480db021c0568d7d00da05d428c83b103fe0422036c087015a35f428c8217062201b43648269210501b60438311038e4ecc036809100e237cc21f84d9010a3c8c307408580e2071c9d980850c1d02b60e38a6b0111024604381c714d60534044c33d00bd021e0e38a6b020a417c088805e810b195409f83b101421abc02590d300b22174201814280e3071c0428c1d010e05d40384087810a1abc050805b073602b2038c06d0762117c03b8070810b29ac40b824d0103071c7eb4071877e08dc33b8c8080df0c44035c0d9077d019608c83a70195017e04381d880b3016c02c93b30096183c07f814d00e6017c4038065047e11946bb4065847e35fa02fc14d00e63d0a02dc059029a05049d9807300960efc4038a6900b6017c0328f9f0201019602c814d00e6012c1df880714d2016c2e380db276610d4235405f83c200ea02dc07300b2053402583bf100e29a40a0819f00b60ec430b81b72022151c9bf405b80b2024c04d804b033e4ecc1df814d00e6201c534805b04e2) (ReplayFast.packedGroup 6 0x2c00e80b103ee0d9c1c78015194a34146df803f22c215b200ac0270442326a005c0011a96323c6ab8cef071e154c0148d4d018e41aa003c005003a02c40fb8001002a001c6d383851a91001e00a92b1000200740e480b103ee0d9c003803f070a002c10382ed054601046398d0504a63a1423c400b803a02c40fb801506ce00040e48007070a00fc958813d1bfe01dc1e187c30efe3af40d9825320aa379c2348042800f4ac413a80b103ee00042488d57009601dc1e187c30efe1e243c087410e561c140278d430b16302c01682ed05ce46dc09b82951aaa074c23280070016018c030934b01ea064408581690fe60d7c2eb8ecf165e159c8c9404f81620104176404b8002215c058820700020a8c85e8c711a8a091c3078d5a808301dc04d809325ee1f2c102809918e500566528001191e0ca41e3855c800b007405881f7000200f403980151932329c1ed8c8f194a08740024015807a01cc0208db5008200f40399395003a02c40fb80151bca19943d691650e7a10b43c38c4a808300f40398001039209d41b384910082355c6058d4b0bae00b48ae83db165e30943c0868b0d0e1a142b385650e0a1f248ac835e808300f4039801d016207dc01f80171c9a00b41ed803d003a01cc9ca80b103ee0d9c788877f0f063af43ef81b50a620b5c21a85a8802f4e546d980170cc900f600e80b103ee0ad401e800119de2f543ca8367180e46943118d06807b0ad400e80b103ee00041b3807b03da2f546ac8029018e458c3ca4025803a00f4020808e803b009400e84bc80930c2c6d4402580660124081804b01160004012842b0cc5012e0198049020600042148663004b0d3c80683e9009e0d641ca8335066e087c325844500490126053803301de151406d403d807a015a019c217009200cc0294049842e01241e1804b20a601cc0088001001a0c2c148828b00ba00841e38bf503424e5401f93830632469c0d291710efe03c40748701086a00040d080510f3a073c3b28e0c80930124026c05f01e206da024c3b10096414c0398011001a0c2c148828b0256183c9a840118e8e004402680490162107402a80731b59015602680b105c6014e0cf887e809b00240088413021a0126008851507ea01cc1fd4041807a10d4020803d0162002425e92ef084602a2022c011052d010601e80b1097a124400080db1c6a010413a91bf019d01067b3800921ce108c27592ef0156040c0b18052807b00f407880da807b03c401e80ed0162002424892eb08520674080861b08263e34008846a807b064c076811b0162002401e85a105ae1d5a01ec0970022104c0234031806200f403f8056807b01ec058800909220104045811b020606747a785cd0079010601880b10922020c07d8663131610d47a781031f1a037a01ec42909d207a41fb8662806f46cc87340318062020c03f8663006e040c01dc0b1001200042e6841325de40dc1a883a9039212f41c7919108e900de018808300fe198c03d80b10012040c81b838f1e0500c6058800900620e3c81b80370922040c08080b1206e4e34023403180f602c4004803106ce07dc000803b2682178c8b180c2807701ec018803b194a326465380010aba323a01dc07b01620024018836703ee000401d8db322c6352a01dc0b100120d9c9ca9173000e03b47fd4037800209d40e440278bae4692004c027001200dc99e8dd8806f002401b8389194900de1c38009842e0d0421a81e70682000421081ad19c202fc00482cf05a20ae406881a90462028c0ea83a2801300041a0803703ce002431b87d11ef610840d68ce103961dcc3f4874903e604647c6803b03861d2c0d4403783e2086401b81ed023200ee00486370fa242fc3bc87c1000200ec01e82e101ee032a01ec07b001218dc3e890bf0ef21f0401d83fb24c200f41a08065054a124a01ec341001210d43fc820080770024274851524c21fe437340378232032c10c81f1000233842098f8d0146069c0e1885501a100ae0008bd51d3e02e43c94027a0ca0022009c95d03ae0e72004c0010392002401b80b10056004c01e820708b1002601d84910026002432f803d0082009a01ec037007a002201dc00100760722020c0370056004c85e81bb216900ee01b8009007600f609e80cc8077004c01b802b0162081c22c803d217a0a8c01d403d802600dc01580b1040e116437981bb1c721a7c85a803b98e22d6a01bc02b00670c2c006402b8026098400480010066321c0e4829105920b5c0154033806616d4004403380e6310c004402b8862025a013d07123d20e345ad4021842e0c2c189802710fe414c1749053188601cc0104013801210bc00940278096231a009c43100f1002600081eb001206ec0f8801d016207dc0068ca71ab2379401f80130f5a465c39e86550e32227c6ed4023800237fc0098856803b0a44006c0010391002600681eb0002072414880b10072002417686a7003a47a485a8ce1019500760f5803900120d042eb82ed0d4e155400a8013194d00560008d58802702c40fb856b220900360f5800103920a4401c800909e20bb2004c26103e236a2000c015001a004c0008009004602c40c181c702ea08240de8081047e093400e88170bda0294877916705da16641fe855f043d008e00a830b001a004c0008009010208fc126801d102e17b4052936507f1)) (q (ReplayFast.packedGroup 5 0x2e002800b00e600041b3800f096e00442258daf026100468f4907125b200ec6db400f80e60004692926f1b5e17e2005c0050922000c13a800f22d60e54026804507fe0fe460d81e30a2202f466385ef1b5e002a007c1490009002e06d8347086a11ac8734005800a002c1cd80b107de104c05e400b800a0e6c03b8035189a01f423388c500464f0c9e28821003500161cd8399001e000c0e380370cb20cd419b800526be005c32990b30c2617a4323801107da007c00c8129040e002a00fd0b300fa3ef48a989c4803305140a5802f24da02c2008c3fb02ae39cc20390d50ec5001674f8367007a00b400280d501b6004407c4005800a08740188056801f000c0e3839906ce00dc007834f0219003e00f80250f3e005c2af8019001e04fc28b8f1d26920d942038508804b3a7c0168ac90852035200fc157003e00943cf934926be157c329864d001e0d9410f8161087e4c9420384b510f62b246eb4025a6a6036c21481b6802b005465e4003800600048bc4023849e37a2001c003014e0c2c011839b00fa009465e81130ed1008e001830b00270a4401540038736000c009803504ee008c014813f203200ae00a8fbc805301f42af89cf1e3e184a011c2ed0d3a029415982e48027071c009807d007200da009c003038e02c417682e5027e1a7435180a5052602745844003838e0d9c001807d197a4f0c3b480b10cba2a9c0fb8023022600ac4cd4003838e02c417680130006155c35e80350175004e17685c305ca02c40e383671d3e0e6401b802d051e4b4c379926521ca1894780818909da004c8388029066a044c0ec403d8a9e3402016c02d1a0100ee2eb8172806f00546a98dd91bb632842708d008063044c6a98dd909c2376a016d42b0de100a642f83e325b1009e0788130804b157c00e4023806a0a8491a8481013d007680b82612165005e2d7813f181d00561cc88cf069e063408b4011896e04cc1d5834f07220fa44a08337064d002e2f89386801305fc00480b0800f4f0c1c58768800b031c10e4001800207240028011000e02842818073003a00943798261027e193c01d8e391da62c5a003c01d000a00440588007071e40dc0e64007801a4e5400380050022007401e803103460d9c31b84b70de60984147864f1272008c6414007803a0034058941504ea12440868037008d001600e80b103ee00041b38007000a341c6f28d59284e329a002c3670002007405881f7000a001c0399395039236a46f28d591b6a329c03b87ad07862992003c001003a072405881f7000e005400580731932005c6a540159836465a005c0070016007405881f7002a005c64c4015800e) (q (ReplayFast.packedGroup 2 0x1e004829100060024185860f000d000e000834100120c2c001800b04c205fc0198e112855002e0048001035205fc0f882d70091001e00383548013000400440038a6600060018001000b009c053400380060c2c002839b0abe0074009400580060c2c14880148007000c00281c70016195460d820f101d) (ReplayFast.packedGroup 1 0x1001a0012000c00100120c2c0018159000e0984005820f001e00cc54786b30af606c2007c00b041e0d541308021239e44ba005c2d90231)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30817 : (runProg 6 (evenMask 217) (s30817,get4 s30817 0) p30817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h18 h26 h40 h48 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s30817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),(R Z5031 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,(R (R Z6034 u18 18) u82 82),Z1977,Z1977⟩,⟨(R u26 Z2981 26),Z7434,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨Z262,Z4434,Z262,Z262⟩,⟨Z1404,Z5186,Z1404,Z1404⟩,⟨Z2229,(R Z6712 u118 118),Z2229,Z2229⟩,⟨Z3182,(R (R Z7815 u116 116) u118 118),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),Z4758,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1627 u24 24),Z5599,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u48 Z2360 48),(R (R Z6912 u18 18) u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3317⟩,⟨⟨(R u79 Z753 79),Z4901,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1832,Z5767,Z1832,Z1832⟩,⟨(R Z2671 u20 20),(R (R (R Z7224 u18 18) u82 82) u116 116),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5075 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z6192 u18 18) u82 82),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u63 Z3037 63),(R Z7649 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z297 u86 86),Z4522,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1481,(R Z5367 u86 86),Z1481,Z1481⟩,⟨Z2252,(R (R (R Z6759 u18 18) u68 68) u82 82),Z2252,Z2252⟩,Z3215⟩,⟨⟨(R u15 Z634 15),(R Z4797 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5637 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6980 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3375⟩,⟨⟨(R u79 Z792 79),(R (R Z4944 u76 76) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1892,Z5791,Z1892,Z1892⟩,⟨Z2768,(R (R Z7242 u18 18) u82 82),Z2768,Z2768⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4110 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u26 Z1292 26),Z5137,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2121,(R (R (R Z6226 u18 18) u82 82) u118 118),Z2121,Z2121⟩,⟨Z3092,Z7708,Z3092,Z3092⟩⟩,⟨⟨Z349,Z4610,Z349,Z349⟩,⟨(R u26 Z1507 26),(R (R Z5390 u86 86) u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6839 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u127 Z3249 127)⟩,⟨⟨Z705,Z4851,Z705,Z705⟩,⟨(R Z1762 u106 106),(R Z5710 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2530 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3517⟩,⟨⟨(R u84 Z952 84),(R Z4988 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,(R Z5817 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2840 127),(R (R (R Z7263 u18 18) u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4270 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1375,Z5159,Z1375,Z1375⟩,⟨(R u10 Z2152 10),Z6552,(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨(R Z3122 u116 116),Z7758,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4735 u76 76) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1536,(R Z5457 u106 106),Z1536,Z1536⟩,⟨Z2343,(R (R Z6875 u68 68) u116 116),Z2343,Z2343⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z731 15),Z4871,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,(R Z5737 u106 106),Z1814,Z1814⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7191 u18 18) u82 82),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3579⟩,⟨⟨(R Z1072 u86 86),(R Z5013 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u40 Z1939 40),Z5860,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z7288 u18 18) u82 82) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1161 88),(R (R Z5036 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,(R Z6096 u118 118),Z2016,Z2016⟩,⟨Z3002,(R Z7466 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z270,Z4470,Z270,Z270⟩,⟨Z1413,(R Z5317 u86 86),Z1413,Z1413⟩,⟨Z2237,(R Z6727 u68 68),Z2237,Z2237⟩,⟨Z3194,(R Z7837 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),Z4765,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1631 u24 24),Z5606,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u48 Z2364 48),(R (R Z6916 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3325⟩,⟨⟨(R u15 Z759 15),(R Z4908 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1836 40),(R Z5772 u106 106),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2706 49),(R (R Z7228 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1236 26),(R Z5079 u86 86),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z6198 u18 18) u82 82),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3051 127),(R Z7665 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4546,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1493,(R Z5373 u86 86),Z1493,Z1493⟩,⟨Z2256,(R (R (R Z6763 u18 18) u68 68) u82 82),Z2256,Z2256⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z648 79),Z4805,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z5662,Z1712,Z1712⟩,⟨(R u48 (R u40 Z2471 40) 48),Z6997,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,Z3417⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4950 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1900,(R Z5796 u106 106),Z1900,Z1900⟩,⟨Z2774,(R (R (R Z7246 u18 18) u82 82) u118 118),Z2774,Z2774⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 (R u10 Z1300 10) 26),(R Z5141 u106 106),(R u26 (R u10 Z1300 10) 26),(R u26 (R u10 Z1300 10) 26)⟩,⟨(R Z2131 u106 106),Z6318,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3097,Z7726,Z3097,Z3097⟩⟩,⟨⟨(R u40 Z371 40),(R Z4654 u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u26 Z1511 26),(R (R Z5397 u86 86) u106 106),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2301,(R (R Z6846 u68 68) u118 118),Z2301,Z2301⟩,(R u127 Z3253 127)⟩,⟨⟨Z712,Z4858,Z712,Z712⟩,⟨Z1775,Z5717,Z1775,Z1775⟩,⟨(R u113 Z2536 113),(R (R Z7177 u18 18) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R Z4995 u76 76) u106 106),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u40 Z1927 40),(R Z5822 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z2849 127),(R (R (R Z7270 u18 18) u82 82) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4286 u86 86) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1387,Z5164,Z1387,Z1387⟩,⟨(R u10 Z2156 10),Z6580,(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨(R u63 Z3128 63),Z7762,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u26 (R u10 Z462 10) 26),(R Z4740 u76 76),(R u26 (R u10 Z462 10) 26),(R u26 (R u10 Z462 10) 26)⟩,⟨(R Z1550 u86 86),Z5478,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2348,(R (R (R Z6881 u68 68) u116 116) u118 118),Z2348,Z2348⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4876 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1819 40),Z5751,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2597 49),(R (R Z7197 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3594⟩,⟨⟨Z1085,(R Z5018 u76 76),Z1085,Z1085⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨(R u113 Z2943 113),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1168,(R (R Z5041 u76 76) u106 106),Z1168,Z1168⟩,⟨(R Z2025 u104 104),(R (R Z6174 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7638,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z277,(R Z4486 u106 106),Z277,Z277⟩,⟨(R u84 Z1438 84),(R Z5353 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2242,(R (R (R Z6749 u18 18) u68 68) u82 82),Z2242,Z2242⟩,⟨Z3198,(R Z7844 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u10 Z579 10),(R Z4787 u86 86),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u88 Z1647 88),Z5615,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2383,(R Z6930 u118 118),Z2383,Z2383⟩,Z3351⟩,⟨⟨(R u15 Z763 15),(R (R Z4914 u76 76) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5778,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2739 113),(R (R Z7233 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4062 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1280,(R Z5083 u86 86),Z1280,Z1280⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z6212 u18 18) u82 82),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3062 127),Z7684,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4562 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1497,(R Z5379 u86 86),Z1497,Z1497⟩,⟨(R u48 Z2260 48),(R Z6823 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z659 79),Z4827,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1736,Z5678,Z1736,Z1736⟩,⟨(R u49 Z2514 49),Z7011,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3452⟩,⟨⟨Z917,(R Z4964 u76 76),Z917,Z917⟩,⟨Z1911,(R Z5801 u106 106),Z1911,Z1911⟩,⟨Z2779,(R (R Z7253 u18 18) u82 82),Z2779,Z2779⟩,Z3722⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4158,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u26 (R Z1310 u18 18) 26),Z5148,(R u26 (R Z1310 u18 18) 26),(R u26 (R Z1310 u18 18) 26)⟩,⟨Z2137,(R Z6444 u118 118),Z2137,Z2137⟩,⟨Z3109,(R Z7738 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4698,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1515,(R (R Z5402 u86 86) u106 106),Z1515,Z1515⟩,⟨Z2326,(R (R Z6853 u68 68) u116 116),Z2326,Z2326⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z719 u74 74),Z4862,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1797,Z5724,Z1797,Z1797⟩,⟨Z2541,(R (R Z7182 u18 18) u82 82),Z2541,Z2541⟩,Z3538⟩,⟨⟨Z1048,(R Z5003 u76 76),Z1048,Z1048⟩,⟨Z1931,Z5836,Z1931,Z1931⟩,⟨Z2859,(R (R (R Z7280 u18 18) u82 82) u116 116),Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4306 u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1392,Z5170,Z1392,Z1392⟩,⟨(R Z2211 u47 47),(R Z6624 u118 118),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7766 u116 116) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R (R Z4744 u76 76) u106 106),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5488 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2352 48),(R (R Z6902 u18 18) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z745 79),Z4882,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1823 40),Z5756,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2633 113),(R (R Z7201 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3614⟩,⟨⟨(R (R Z1098 u18 18) u24 24),(R (R Z5022 u76 76) u106 106),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z1959,(R Z5988 u68 68),Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z7361,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4006,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5050 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6185 u18 18) u82 82),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3019 63),Z7642,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z288,Z4506,Z288,Z288⟩,⟨Z1471,(R Z5363 u86 86),Z1471,Z1471⟩,⟨(R u48 Z2247 48),(R (R (R Z6754 u18 18) u68 68) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R (R Z7852 u116 116) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z590,(R Z4791 u86 86),Z590,Z590⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5630,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6971,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3357⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4920 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5787,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2750 u118 118),(R (R Z7237 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3663⟩⟩,⟨⟨⟨Z88,(R Z4086 u76 76),Z88,Z88⟩,⟨(R Z1286 u90 90),(R Z5095 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2083,(R (R Z6220 u18 18) u82 82),Z2083,Z2083⟩,⟨Z3085,Z7692,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z341 79),Z4590,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1502,(R (R Z5383 u86 86) u106 106),Z1502,Z1502⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6829 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u10 Z678 10),(R Z4842 u106 106),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1754,(R Z5692 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2525 113),Z7027,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨(R u84 Z948 84),(R Z4983 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1918,Z5810,Z1918,Z1918⟩,⟨(R u63 Z2824 63),(R (R Z7257 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4182,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1364,Z5154,Z1364,Z1364⟩,⟨(R u10 Z2145 10),Z6512,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R Z3118 u116 116),Z7754,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4724,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u26 Z1519 26),(R Z5415 u86 86),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2338,(R Z6870 u68 68),Z2338,Z2338⟩,(R u127 Z3261 127)⟩,⟨⟨(R Z723 u74 74),Z4867,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1808,Z5731,Z1808,Z1808⟩,⟨(R u49 Z2546 49),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3566⟩,⟨⟨Z1065,(R Z5009 u76 76),Z1065,Z1065⟩,⟨(R u40 Z1935 40),(R Z5844 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u40 Z2873 40),(R (R (R Z7284 u18 18) u82 82) u116 116),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3800⟩⟩,⟨⟨⟨Z244,Z4331,Z244,Z244⟩,⟨(R u26 Z1397 26),(R Z5177 u106 106),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2218,Z6672,Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R Z7795 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4749 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5493 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2356,(R (R Z6907 u18 18) u82 82),Z2356,Z2356⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z749 79),(R Z4888 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1828,(R Z5761 u106 106),Z1828,Z1828⟩,⟨(R Z2645 u116 116),(R (R Z7218 u18 18) u82 82),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3618⟩,⟨⟨Z1142,(R Z5027 u76 76),Z1142,Z1142⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6008 u68 68),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2961,Z7412,Z2961,Z2961⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1156 88),(R Z5033 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z1978 40),(R (R Z6036 u18 18) u82 82),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u26 Z2984 26),Z7438,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z263,Z4450,Z263,Z263⟩,⟨(R u26 Z1406 26),Z5190,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2230,(R (R (R Z6714 u18 18) u68 68) u82 82),Z2230,Z2230⟩,⟨Z3185,Z7833,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z555 79),Z4760,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1628 u24 24),Z5600,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u48 Z2361 48),(R (R Z6913 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3318⟩,⟨⟨(R u79 Z754 79),Z4902,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1833,(R Z5768 u106 106),Z1833,Z1833⟩,⟨(R Z2672 u20 20),(R (R (R Z7225 u18 18) u82 82) u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R (R Z6194 u18 18) u82 82),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3045 127),(R Z7650 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4526 u106 106),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1482,(R Z5370 u86 86),Z1482,Z1482⟩,⟨(R u48 Z2253 48),(R (R (R Z6760 u18 18) u68 68) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3216⟩,⟨⟨(R u79 Z645 79),(R Z4798 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5650,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6991,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3378⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1894,Z5793,Z1894,Z1894⟩,⟨Z2769,(R (R Z7243 u18 18) u82 82),Z2769,Z2769⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4114 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u26 (R u10 Z1294 10) 26),Z5138,(R u26 (R u10 Z1294 10) 26),(R u26 (R u10 Z1294 10) 26)⟩,⟨Z2122,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2122,Z2122⟩,⟨Z3094,Z7719,Z3094,Z3094⟩⟩,⟨⟨Z353,(R Z4621 u106 106),Z353,Z353⟩,⟨Z1508,(R Z5394 u86 86),Z1508,Z1508⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6843 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u127 Z3250 127)⟩,⟨⟨Z706,(R Z4852 u106 106),Z706,Z706⟩,⟨(R Z1763 u106 106),Z5714,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2531 113),(R (R Z7173 u18 18) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3524⟩,⟨⟨(R u84 Z953 84),(R Z4989 u76 76),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1924,(R Z5818 u106 106),Z1924,Z1924⟩,⟨(R u127 Z2841 127),(R (R Z7264 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4274 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1377,Z5160,Z1377,Z1377⟩,⟨Z2153,(R Z6564 u118 118),Z2153,Z2153⟩,⟨(R Z3123 u116 116),Z7759,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4736 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,(R Z5466 u106 106),Z1542,Z1542⟩,⟨Z2344,(R (R Z6876 u68 68) u118 118),Z2344,Z2344⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z732 15),Z4873,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,Z5745,Z1815,Z1815⟩,⟨Z2594,(R (R Z7192 u18 18) u82 82),Z2594,Z2594⟩,Z3589⟩,⟨⟨(R Z1074 u86 86),(R (R Z5014 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z1940 40),Z5866,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u49 Z2929 49),(R (R Z7289 u18 18) u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3885,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1162 88),(R (R Z5037 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2019,(R (R Z6169 u18 18) u82 82),Z2019,Z2019⟩,⟨(R Z3012 u106 106),Z7482,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z272,Z4474,Z272,Z272⟩,⟨(R u84 Z1425 84),(R Z5341 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2238,(R (R Z6728 u68 68) u116 116),Z2238,Z2238⟩,⟨Z3195,Z7839,Z3195,Z3195⟩⟩,⟨⟨(R u10 Z567 10),Z4766,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u88 Z1643 88),Z5608,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2365,Z6921,Z2365,Z2365⟩,Z3326⟩,⟨⟨(R u15 Z760 15),(R Z4910 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1837 40),(R Z5773 u106 106),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2707 49),(R (R Z7229 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4050 u76 76),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1273,(R Z5080 u86 86),Z1273,Z1273⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6200 u18 18) u82 82),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3056 127),Z7674,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4550,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1494,(R Z5374 u86 86),Z1494,Z1494⟩,⟨Z2257,(R Z6782 u68 68),Z2257,Z2257⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z656 79),(R Z4806 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1733,Z5664,Z1733,Z1733⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6998 u116 116),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3420⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4951 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1901,(R Z5797 u106 106),Z1901,Z1901⟩,⟨Z2776,(R (R Z7247 u18 18) u82 82),Z2776,Z2776⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1301 26),Z5145,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2133 u106 106),Z6334,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3100,(R Z7728 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R Z374 u24 24),(R Z4662 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1512 26),(R (R Z5398 u86 86) u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2313,(R Z6850 u68 68),Z2313,Z2313⟩,(R u127 Z3254 127)⟩,⟨⟨Z713,Z4859,Z713,Z713⟩,⟨Z1788,(R Z5718 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2537 113),(R (R Z7178 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨Z1023,(R Z4999 u76 76),Z1023,Z1023⟩,⟨(R u40 Z1928 40),Z5829,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2850 127),(R (R Z7271 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4290 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1388,(R Z5165 u106 106),Z1388,Z1388⟩,⟨Z2189,Z6600,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7763 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u10 Z463 10),(R Z4741 u76 76),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5479,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 Z2349 48),(R (R Z6882 u68 68) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z742 79),Z4878,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1820,Z5753,Z1820,Z1820⟩,⟨(R u49 Z2598 49),(R (R Z7198 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨Z1086,(R Z5019 u76 76),Z1086,Z1086⟩,⟨Z1944,(R (R Z5886 u18 18) u82 82),Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z7331,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1171,(R Z5044 u76 76),Z1171,Z1171⟩,⟨(R Z2027 u104 104),(R (R Z6176 u18 18) u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7639,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z282,Z4490,Z282,Z282⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5355 u86 86),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u48 Z2243 48),(R (R (R Z6751 u18 18) u68 68) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3199,Z7845,Z3199,Z3199⟩⟩,⟨⟨(R u10 Z580 10),(R Z4788 u86 86),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u88 Z1649 88),Z5617,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2384,Z6934,Z2384,Z2384⟩,Z3352⟩,⟨⟨(R u15 Z764 15),(R Z4916 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1866 u68 68) u104 104),Z5780,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z7234 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4078 u76 76),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z1282 u90 90),(R Z5085 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u40 Z2049 40),(R (R Z6214 u18 18) u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3063 127),(R (R Z7685 u116 116) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4564 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,(R Z5380 u86 86),Z1499,Z1499⟩,⟨(R u48 Z2261 48),(R Z6825 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z660 79),Z4828,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,Z5685,Z1737,Z1737⟩,⟨(R u49 Z2515 49),Z7012,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3456⟩,⟨⟨(R Z938 u20 20),(R Z4980 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1912,Z5804,Z1912,Z1912⟩,⟨Z2806,(R (R (R Z7254 u18 18) u82 82) u116 116),Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4162 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,Z5149,Z1341,Z1341⟩,⟨(R u10 Z2140 10),Z6448,(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨Z3110,Z7743,Z3110,Z3110⟩⟩,⟨⟨Z406,Z4702,Z406,Z406⟩,⟨Z1516,(R Z5406 u86 86),Z1516,Z1516⟩,⟨Z2327,(R (R Z6854 u68 68) u118 118),Z2327,Z2327⟩,(R u127 Z3258 127)⟩,⟨⟨(R Z720 u74 74),Z4863,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1798,(R Z5725 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2542 49),(R (R Z7183 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3539⟩,⟨⟨Z1049,(R Z5004 u76 76),Z1049,Z1049⟩,⟨Z1932,(R Z5840 u106 106),Z1932,Z1932⟩,⟨(R u40 Z2862 40),(R (R (R Z7281 u18 18) u82 82) u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4308 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1393,(R Z5173 u106 106),Z1393,Z1393⟩,⟨(R Z2212 u47 47),Z6628,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3154 127),(R Z7784 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R Z4745 u76 76),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5489 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2353,(R (R Z6904 u18 18) u82 82),Z2353,Z2353⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z746 79),(R Z4884 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1824 40),Z5758,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2634 113),(R (R Z7215 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3615⟩,⟨⟨(R Z1100 u24 24),(R Z5023 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1968,(R Z5992 u68 68),Z1968,Z1968⟩,⟨(R u113 Z2955 113),Z7376,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4014,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5054 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u40 Z2033 40),(R (R Z6186 u18 18) u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3023 63),Z7644,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z291,Z4510,Z291,Z291⟩,⟨Z1478,(R Z5364 u86 86),Z1478,Z1478⟩,⟨(R u48 Z2248 48),(R (R (R Z6755 u18 18) u68 68) u82 82),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3209⟩,⟨⟨Z618,(R (R Z4792 u86 86) u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5631,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6972,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3359⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4941 u76 76) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5788,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨Z2756,(R (R Z7238 u18 18) u82 82),Z2756,Z2756⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4094 u76 76) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1287,Z5116,Z1287,Z1287⟩,⟨Z2084,(R (R (R Z6222 u18 18) u82 82) u116 116),Z2084,Z2084⟩,⟨Z3086,Z7693,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z343 79),Z4591,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,(R Z5387 u86 86),Z1504,Z1504⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6834 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u10 Z688 10),Z4847,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1757,Z5705,Z1757,Z1757⟩,⟨(R u113 Z2526 113),(R Z7029 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3498⟩,⟨⟨(R u84 Z949 84),(R (R Z4984 u76 76) u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1919,Z5814,Z1919,Z1919⟩,⟨(R u63 Z2826 63),(R (R Z7259 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1369,Z5156,Z1369,Z1369⟩,⟨(R u10 Z2146 10),Z6516,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨(R Z3119 u116 116),Z7755,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4726,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1520,(R Z5417 u86 86),Z1520,Z1520⟩,⟨Z2340,(R (R Z6871 u68 68) u116 116),Z2340,Z2340⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z726 15),Z4868,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5732 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2547 49),(R (R Z7187 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩,⟨⟨Z1069,(R Z5010 u76 76),Z1069,Z1069⟩,⟨(R u40 Z1936 40),(R Z5846 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z7285 u18 18) u82 82) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3810⟩⟩,⟨⟨⟨Z247,(R Z4342 u106 106),Z247,Z247⟩,⟨(R u26 Z1398 26),Z5180,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2219,(R Z6684 u118 118),Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z7808,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4750 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5506,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2357,(R (R Z6908 u18 18) u82 82),Z2357,Z2357⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z750 79),Z4892,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u40 Z1829 40),Z5763,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2664,(R (R Z7219 u18 18) u82 82),Z2664,Z2664⟩,Z3619⟩,⟨⟨(R Z1150 u24 24),(R Z5028 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6012 u68 68),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2965,Z7423,Z2965,Z2965⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1158 88),(R Z5034 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1981 40),Z6064,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2986,Z7440,Z2986,Z2986⟩⟩,⟨⟨Z267,Z4458,Z267,Z267⟩,⟨(R u26 Z1407 26),Z5191,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2235,(R Z6721 u68 68),Z2235,Z2235⟩,⟨Z3186,(R Z7835 u118 118),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z556 79),(R Z4761 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1629,(R Z5601 u106 106),Z1629,Z1629⟩,⟨(R u48 Z2362 48),(R (R (R Z6914 u18 18) u82 82) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3320⟩,⟨⟨(R u79 Z755 79),Z4903,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1834,(R Z5769 u106 106),Z1834,Z1834⟩,⟨(R Z2673 u20 20),(R (R Z7226 u18 18) u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4042,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5077 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u40 Z2040 40),(R (R Z6196 u18 18) u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3049 127),Z7656,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z299 u86 86),Z4534,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1490,(R Z5371 u86 86),Z1490,Z1490⟩,⟨(R u48 Z2254 48),(R (R (R (R Z6761 u18 18) u68 68) u82 82) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3219⟩,⟨⟨(R u79 Z646 79),Z4803,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5655,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6993,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3380⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4946 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,Z5794,Z1896,Z1896⟩,⟨Z2771,(R (R Z7244 u18 18) u82 82),Z2771,Z2771⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4118 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1295 26),Z5139,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2125,(R (R Z6230 u18 18) u82 82),Z2125,Z2125⟩,⟨Z3095,(R Z7724 u116 116),Z3095,Z3095⟩⟩,⟨⟨(R u40 Z360 40),(R Z4622 u106 106),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1509,(R Z5395 u86 86),Z1509,Z1509⟩,⟨Z2295,(R Z6844 u68 68),Z2295,Z2295⟩,(R u127 Z3251 127)⟩,⟨⟨Z707,Z4856,Z707,Z707⟩,⟨Z1765,Z5715,Z1765,Z1765⟩,⟨(R u113 Z2533 113),(R (R Z7175 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3525⟩,⟨⟨Z969,(R Z4991 u76 76),Z969,Z969⟩,⟨(R u40 Z1925 40),(R Z5820 u106 106),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2846 127),(R (R Z7268 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4278 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1381,Z5162,Z1381,Z1381⟩,⟨(R u10 Z2154 10),Z6568,(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3124,(R Z7760 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4738 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1547 u86 86) u90 90),Z5473,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2345,(R (R Z6879 u68 68) u118 118),Z2345,Z2345⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z735 15),Z4874,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,Z5746,Z1817,Z1817⟩,⟨(R u49 Z2595 49),(R (R Z7193 u18 18) u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3591⟩,⟨⟨Z1075,(R Z5015 u76 76),Z1075,Z1075⟩,⟨Z1941,Z5867,Z1941,Z1941⟩,⟨(R u49 Z2932 49),(R (R (R (R Z7290 u18 18) u82 82) u116 116) u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1165 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2022,(R (R Z6170 u18 18) u82 82),Z2022,Z2022⟩,⟨(R Z3013 u90 90),(R (R Z7486 u116 116) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z273,Z4478,Z273,Z273⟩,⟨Z1427,(R (R Z5345 u86 86) u106 106),Z1427,Z1427⟩,⟨Z2240,(R (R Z6729 u68 68) u118 118),Z2240,Z2240⟩,⟨Z3196,(R Z7842 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R u10 Z568 10),Z4767,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨Z1645,Z5609,Z1645,Z1645⟩,⟨Z2366,Z6922,Z2366,Z2366⟩,Z3327⟩,⟨⟨(R u15 Z761 15),(R Z4911 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1838,Z5776,Z1838,Z1838⟩,⟨(R u49 Z2719 49),(R (R Z7230 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4058 u76 76) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1274,(R (R Z5081 u86 86) u106 106),Z1274,Z1274⟩,⟨(R u40 Z2046 40),(R (R Z6202 u18 18) u82 82),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3057 127),(R Z7682 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4554,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1495,(R (R Z5375 u86 86) u106 106),Z1495,Z1495⟩,⟨Z2258,(R Z6792 u68 68),Z2258,Z2258⟩,Z3226⟩,⟨⟨(R u79 Z657 79),Z4808,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1734,Z5671,Z1734,Z1734⟩,⟨(R u49 Z2509 49),(R Z6999 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4957 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1905,(R Z5799 u106 106),Z1905,Z1905⟩,⟨Z2777,(R (R Z7249 u18 18) u82 82),Z2777,Z2777⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 (R u10 Z1304 10) 26),Z5146,(R u26 (R u10 Z1304 10) 26),(R u26 (R u10 Z1304 10) 26)⟩,⟨(R Z2134 u106 106),(R Z6342 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3101,(R Z7732 u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z382 88),(R Z4666 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u26 Z1513 26),(R (R Z5400 u86 86) u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2316 u47 47),(R Z6851 u68 68),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R u127 Z3255 127)⟩,⟨⟨Z717,Z4860,Z717,Z717⟩,⟨Z1789,Z5722,Z1789,Z1789⟩,⟨(R u113 Z2538 113),(R (R Z7179 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3533⟩,⟨⟨Z1025,(R Z5001 u76 76),Z1025,Z1025⟩,⟨Z1929,Z5831,Z1929,Z1929⟩,⟨(R u127 Z2852 127),(R (R Z7278 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4294 u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨Z2203,Z6608,Z2203,Z2203⟩,⟨(R u127 Z3151 127),(R Z7764 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z4742 u76 76),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5481 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 Z2350 48),(R (R Z6883 u68 68) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u79 Z743 79),Z4880,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1821,(R Z5754 u106 106),Z1821,Z1821⟩,⟨(R u49 Z2610 49),(R (R (R Z7199 u18 18) u82 82) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3596⟩,⟨⟨Z1096,(R Z5020 u76 76),Z1096,Z1096⟩,⟨Z1955,(R (R (R Z5962 u18 18) u68 68) u82 82),Z1955,Z1955⟩,⟨(R u113 Z2947 113),Z7356,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3998,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,(R Z5045 u76 76),Z1181,Z1181⟩,⟨(R Z2028 u104 104),(R (R Z6182 u18 18) u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7640 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z284,Z4494,Z284,Z284⟩,⟨Z1447,(R (R Z5356 u86 86) u106 106),Z1447,Z1447⟩,⟨Z2244,(R (R (R Z6752 u18 18) u68 68) u82 82),Z2244,Z2244⟩,⟨Z3200,(R (R Z7846 u116 116) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u10 Z581 10),(R Z4789 u86 86),(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u88 Z1650 88),(R Z5618 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2394,Z6935,Z2394,Z2394⟩,Z3353⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4918 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5782,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2744 113),(R (R (R Z7235 u18 18) u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4082 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1283 u90 90),(R Z5086 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z6216 u18 18) u82 82),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3068,(R Z7687 u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z335 79),Z4578,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,(R Z5381 u86 86),Z1500,Z1500⟩,⟨Z2262,(R (R Z6826 u68 68) u116 116),Z2262,Z2262⟩,(R u63 Z3233 63)⟩,⟨⟨Z669,Z4836,Z669,Z669⟩,⟨Z1750,Z5686,Z1750,Z1750⟩,⟨(R u49 Z2517 49),(R Z7013 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3460⟩,⟨⟨(R Z940 u20 20),(R Z4981 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1913,Z5805,Z1913,Z1913⟩,⟨(R u63 Z2815 63),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3735⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4170,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1355,(R Z5150 u106 106),Z1355,Z1355⟩,⟨Z2141,Z6452,Z2141,Z2141⟩,⟨Z3113,Z7744,Z3113,Z3113⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4706,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u26 Z1517 26),(R Z5409 u86 86),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2329,(R Z6855 u68 68),Z2329,Z2329⟩,(R u127 Z3259 127)⟩,⟨⟨Z721,Z4865,Z721,Z721⟩,⟨Z1799,Z5729,Z1799,Z1799⟩,⟨(R u49 Z2543 49),(R (R Z7184 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3540⟩,⟨⟨Z1063,(R (R Z5005 u76 76) u106 106),Z1063,Z1063⟩,⟨Z1933,(R Z5841 u106 106),Z1933,Z1933⟩,⟨(R u40 Z2865 40),(R (R Z7282 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4310 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1394,(R Z5175 u106 106),Z1394,Z1394⟩,⟨(R Z2214 u47 47),Z6656,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7788 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u10 Z481 10),(R Z4746 u76 76),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2354,(R (R Z6905 u18 18) u82 82),Z2354,Z2354⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z747 79),(R Z4886 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1825 40),Z5759,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2635 113),(R (R Z7216 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3616⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R Z5024 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5994 u68 68),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),Z7387,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4018,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1216 88),(R Z5055 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2034 40),(R (R Z6188 u18 18) u82 82),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3024 63),Z7646,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4514,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1479,(R Z5365 u86 86),Z1479,Z1479⟩,⟨(R u48 Z2249 48),(R (R (R Z6756 u18 18) u68 68) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3210⟩,⟨⟨(R u15 Z621 15),(R Z4794 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5635 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2398 u112 112),Z6974,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3372⟩,⟨⟨(R u79 Z786 79),(R (R Z4942 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R Z5789 u106 106),Z1871,Z1871⟩,⟨Z2762,(R (R Z7239 u18 18) u82 82),Z2762,Z2762⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4098 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u26 Z1289 26),Z5127,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2107,(R (R (R Z6224 u18 18) u82 82) u116 116),Z2107,Z2107⟩,⟨Z3087,(R Z7694 u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z344 79),(R Z4593 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1505 26),(R Z5388 u86 86),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z6836 u68 68) u116 116),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u10 Z689 10),Z4849,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R Z1759 u106 106),Z5708,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2527 113),Z7030,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3505⟩,⟨⟨(R u84 Z950 84),(R Z4985 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1920,Z5815,Z1920,Z1920⟩,⟨(R u127 Z2834 127),(R (R Z7261 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4262 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1370,Z5157,Z1370,Z1370⟩,⟨(R u10 Z2149 10),Z6532,(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z3120,(R Z7756 u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u65 Z446 65),Z4730,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1529,Z5440,Z1529,Z1529⟩,⟨Z2341,(R Z6873 u68 68),Z2341,Z2341⟩,Z3264⟩,⟨⟨(R u15 Z727 15),(R Z4869 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R Z5735 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R Z7189 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩,⟨⟨(R Z1070 u86 86),(R Z5011 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1937 40),(R Z5850 u106 106),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2912,(R (R Z7286 u18 18) u82 82),Z2912,Z2912⟩,Z3811⟩⟩,⟨⟨⟨Z250,Z4422,Z250,Z250⟩,⟨Z1400,Z5184,Z1400,Z1400⟩,⟨Z2223,Z6685,Z2223,Z2223⟩,⟨(R u127 Z3166 127),(R Z7810 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4752 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5507,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2358,(R (R Z6909 u18 18) u82 82),Z2358,Z2358⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z751 79),Z4896,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1830 40),Z5765,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2668,(R (R Z7222 u18 18) u82 82),Z2668,Z2668⟩,Z3620⟩,⟨⟨(R Z1151 u24 24),(R (R Z5029 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z1975 u118 118),(R (R Z6024 u68 68) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2977,Z7430,Z2977,Z2977⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1159 88),(R Z5035 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,Z6080,Z2015,Z2015⟩,⟨Z2992,(R Z7442 u118 118),Z2992,Z2992⟩⟩,⟨⟨Z269,Z4466,Z269,Z269⟩,⟨(R u26 Z1410 26),Z5192,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2236,(R Z6726 u68 68),Z2236,Z2236⟩,⟨Z3192,Z7836,Z3192,Z3192⟩⟩,⟨⟨(R u79 Z557 79),Z4763,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1630 u24 24),Z5605,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u48 Z2363 48),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3324⟩,⟨⟨(R u79 Z757 79),(R (R Z4905 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1835 40),(R Z5771 u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,(R (R Z7227 u18 18) u82 82),Z2700,Z2700⟩,Z3639⟩⟩,⟨⟨⟨Z35,Z4044,Z35,Z35⟩,⟨Z1235,(R Z5078 u86 86),Z1235,Z1235⟩,⟨(R u48 (R u40 Z2041 40) 48),(R (R Z6197 u18 18) u82 82),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3050 127),Z7663,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z300,Z4542,Z300,Z300⟩,⟨Z1491,(R Z5372 u86 86),Z1491,Z1491⟩,⟨(R u48 Z2255 48),(R (R (R (R Z6762 u18 18) u68 68) u82 82) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3222⟩,⟨⟨(R u79 Z647 79),Z4804,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5656 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6996,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3397⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4949 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1899,Z5795,Z1899,Z1899⟩,⟨Z2773,(R (R (R Z7245 u18 18) u82 82) u116 116),Z2773,Z2773⟩,Z3697⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 (R u10 Z1298 10) 26),Z5140,(R u26 (R u10 Z1298 10) 26),(R u26 (R u10 Z1298 10) 26)⟩,⟨(R Z2130 u106 106),(R (R Z6232 u18 18) u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,(R Z7725 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u40 Z366 40),Z4638,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1510,(R Z5396 u86 86),Z1510,Z1510⟩,⟨Z2300,(R (R Z6845 u68 68) u116 116),Z2300,Z2300⟩,(R u127 Z3252 127)⟩,⟨⟨Z711,Z4857,Z711,Z711⟩,⟨Z1774,Z5716,Z1774,Z1774⟩,⟨(R u113 Z2534 113),(R (R Z7176 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3527⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z4993 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u40 Z1926 40),(R Z5821 u106 106),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2847 127),(R (R (R Z7269 u18 18) u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4282 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,Z5163,Z1382,Z1382⟩,⟨(R u10 Z2155 10),Z6578,(R u10 Z2155 10),(R u10 Z2155 10)⟩,⟨(R u63 Z3127 63),(R Z7761 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z455 u74 74),(R Z4739 u76 76),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5474 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2347,(R Z6880 u68 68),Z2347,Z2347⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z738 15),Z4875,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,Z5750,Z1818,Z1818⟩,⟨(R u49 Z2596 49),(R (R Z7194 u18 18) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3593⟩,⟨⟨Z1084,(R Z5016 u76 76),Z1084,Z1084⟩,⟨Z1942,Z5868,Z1942,Z1942⟩,⟨(R u113 Z2940 113),(R (R (R Z7291 u18 18) u82 82) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R (R Z5040 u76 76) u106 106),Z1167,Z1167⟩,⟨(R Z2024 u104 104),(R (R Z6172 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7586 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z275,Z4482,Z275,Z275⟩,⟨(R u84 Z1429 84),(R Z5352 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2241,(R (R (R Z6748 u18 18) u68 68) u82 82),Z2241,Z2241⟩,⟨Z3197,(R Z7843 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z573,(R Z4786 u86 86),Z573,Z573⟩,⟨(R u88 Z1646 88),Z5614,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2382,(R Z6929 u116 116),Z2382,Z2382⟩,Z3328⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4912 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1846,Z5777,Z1846,Z1846⟩,⟨(R u113 Z2738 113),(R (R Z7232 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4060 u76 76) u86 86),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1277,(R Z5082 u86 86),Z1277,Z1277⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z6204 u18 18) u82 82),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u127 Z3061 127),(R Z7683 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4561 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1496,(R Z5377 u86 86),Z1496,Z1496⟩,⟨(R u48 Z2259 48),(R Z6819 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z658 79),Z4811,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,(R Z5673 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z7005,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4959 u76 76) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1906,(R Z5800 u106 106),Z1906,Z1906⟩,⟨Z2778,(R (R Z7251 u18 18) u82 82),Z2778,Z2778⟩,Z3719⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4150,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 (R u10 Z1307 10) 26),Z5147,(R u26 (R u10 Z1307 10) 26),(R u26 (R u10 Z1307 10) 26)⟩,⟨Z2135,Z6432,Z2135,Z2135⟩,⟨Z3107,Z7736,Z3107,Z3107⟩⟩,⟨⟨(R u88 Z393 88),Z4686,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1514,(R (R Z5401 u86 86) u106 106),Z1514,Z1514⟩,⟨(R Z2318 u47 47),(R Z6852 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z718 u74 74),(R Z4861 u106 106),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1796,Z5723,Z1796,Z1796⟩,⟨(R u113 Z2540 113),(R (R Z7180 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3536⟩,⟨⟨Z1026,(R Z5002 u76 76),Z1026,Z1026⟩,⟨Z1930,Z5835,Z1930,Z1930⟩,⟨Z2855,(R (R Z7279 u18 18) u82 82),Z2855,Z2855⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4302 u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1390,Z5169,Z1390,Z1390⟩,⟨(R Z2210 u47 47),(R Z6622 u118 118),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3152 127),Z7765,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u10 Z472 10),(R Z4743 u76 76),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5486,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2351 48),(R (R Z6901 u18 18) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1822,Z5755,Z1822,Z1822⟩,⟨(R u113 Z2632 113),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3613⟩,⟨⟨(R (R Z1097 u18 18) u24 24),(R Z5021 u76 76),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1957,(R (R (R Z5964 u18 18) u68 68) u82 82),Z1957,Z1957⟩,⟨(R u113 Z2952 113),(R Z7360 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5048 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2029,(R (R Z6184 u18 18) u82 82),Z2029,Z2029⟩,⟨Z3018,(R Z7641 u118 118),Z3018,Z3018⟩⟩,⟨⟨Z286,Z4502,Z286,Z286⟩,⟨Z1470,(R Z5362 u86 86),Z1470,Z1470⟩,⟨Z2245,(R (R (R Z6753 u18 18) u68 68) u82 82),Z2245,Z2245⟩,⟨Z3201,(R Z7848 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z585,(R Z4790 u86 86),Z585,Z585⟩,⟨Z1655,Z5623,Z1655,Z1655⟩,⟨(R (R Z2395 u106 106) u112 112),Z6960,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3355⟩,⟨⟨(R u15 Z766 15),(R Z4919 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5786,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2745 113),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3661⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),(R Z4084 u76 76),(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨(R Z1285 u90 90),(R Z5087 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u40 Z2053 40),(R (R Z6218 u18 18) u82 82),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3071,Z7689,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z340 79),Z4586,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1501 26),(R Z5382 u86 86),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2276,(R (R Z6827 u68 68) u118 118),Z2276,Z2276⟩,(R u63 Z3237 63)⟩,⟨⟨Z671,Z4839,Z671,Z671⟩,⟨Z1751,(R Z5690 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R Z7014 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨(R Z941 u20 20),(R Z4982 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1917,Z5808,Z1917,Z1917⟩,⟨(R u63 Z2821 63),(R (R Z7256 u18 18) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3739⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4178,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1356,Z5152,Z1356,Z1356⟩,⟨(R u10 Z2143 10),Z6458,(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3116,(R Z7746 u118 118),Z3116,Z3116⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4722,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,⟨(R u26 Z1518 26),(R Z5411 u86 86),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2330,(R Z6869 u68 68),Z2330,Z2330⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z722 u74 74),Z4866,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1800,Z5730,Z1800,Z1800⟩,⟨(R u49 Z2544 49),(R (R (R Z7185 u18 18) u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3563⟩,⟨⟨Z1064,(R Z5006 u76 76),Z1064,Z1064⟩,⟨Z1934,(R Z5842 u106 106),Z1934,Z1934⟩,⟨(R u40 Z2871 40),(R (R Z7283 u18 18) u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4329,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1395 26),(R Z5176 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2217,(R Z6668 u118 118),Z2217,Z2217⟩,⟨(R u127 Z3163 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R Z4748 u76 76),Z512,Z512⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5492 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2355,(R (R Z6906 u18 18) u82 82),Z2355,Z2355⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z748 79),(R Z4887 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1827,Z5760,Z1827,Z1827⟩,⟨(R u113 Z2636 113),(R (R Z7217 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3617⟩,⟨⟨Z1129,(R Z5026 u76 76),Z1129,Z1129⟩,⟨(R Z1972 u104 104),(R Z6000 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2958 113),(R Z7397 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4022 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5056 u76 76),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z6190 u18 18) u82 82),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3025 63),Z7648,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z296 u86 86),Z4518,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1480,(R (R Z5366 u86 86) u106 106),Z1480,Z1480⟩,⟨Z2251,(R (R (R Z6758 u18 18) u68 68) u82 82),Z2251,Z2251⟩,Z3213⟩,⟨⟨(R u15 Z622 15),(R Z4796 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5636 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2400 u106 106) u112 112),Z6978,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3373⟩,⟨⟨(R u79 Z787 79),(R (R Z4943 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1873,Z5790,Z1873,Z1873⟩,⟨Z2767,(R (R Z7240 u18 18) u82 82),Z2767,Z2767⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4100 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u26 (R u10 Z1291 10) 26),Z5128,(R u26 (R u10 Z1291 10) 26),(R u26 (R u10 Z1291 10) 26)⟩,⟨Z2108,(R (R (R Z6225 u18 18) u82 82) u118 118),Z2108,Z2108⟩,⟨Z3091,Z7696,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z346 79),(R Z4594 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1506 26),(R Z5389 u86 86),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6838 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨Z695,Z4850,Z695,Z695⟩,⟨(R Z1760 u106 106),Z5709,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2529 113),(R Z7032 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3506⟩,⟨⟨(R u84 Z951 84),(R Z4986 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1922,Z5816,Z1922,Z1922⟩,⟨(R u127 Z2837 127),(R (R (R Z7262 u18 18) u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4266 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,(R Z5158 u106 106),Z1371,Z1371⟩,⟨(R u10 Z2151 10),Z6548,(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨(R Z3121 u116 116),(R Z7757 u118 118),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4733 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1530,Z5451,Z1530,Z1530⟩,⟨Z2342,(R Z6874 u68 68),Z2342,Z2342⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z728 15),Z4870,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z5736 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2575 113),(R (R Z7190 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3578⟩,⟨⟨(R Z1071 u86 86),(R Z5012 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1938 40),(R Z5851 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2920 49),(R (R (R Z7287 u18 18) u82 82) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3813⟩⟩,⟨⟨⟨Z261,Z4426,Z261,Z261⟩,⟨Z1401,Z5185,Z1401,Z1401⟩,⟨Z2224,(R Z6696 u118 118),Z2224,Z2224⟩,⟨Z3177,(R Z7813 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),Z4757,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1606,Z5598,Z1606,Z1606⟩,⟨(R u48 Z2359 48),(R (R Z6911 u18 18) u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z752 79),Z4897,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1831 40),Z5766,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2670 u20 20),(R (R Z7223 u18 18) u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3632⟩,⟨⟨(R Z1153 u24 24),(R Z5030 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6028 u68 68),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u26 Z2978 26),(R Z7432 u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30817 ok30817)
