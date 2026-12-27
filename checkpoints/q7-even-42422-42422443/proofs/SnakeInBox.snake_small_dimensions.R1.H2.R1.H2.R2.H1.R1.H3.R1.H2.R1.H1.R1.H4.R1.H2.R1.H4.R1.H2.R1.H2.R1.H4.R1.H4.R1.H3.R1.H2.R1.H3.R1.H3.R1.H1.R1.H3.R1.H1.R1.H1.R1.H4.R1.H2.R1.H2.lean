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
private def s28707 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9297861653864642740240) (lf 90119) (lf 90119)) (node (lf 1974417) (lf 8855355999663247949896) (lf 1974417) (lf 1974417)) (node (lf 9076798002144061472918) (lf 107759119400968) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056431) (lf 134153572778052) (lf 2056431) (lf 2056431))) (node (node (lf 86321394720901) (lf 109955994976280) (lf 86321394720901) (lf 86321394720901)) (node (lf 1564859) (lf 14966816776) (lf 1564859) (lf 1564859)) (node (lf 139103053766861) (lf 8117450174931155845132) (lf 139103053766861) (lf 139103053766861)) (lf 3309863)) (node (node (lf 85232590957988797898440714) (lf 783712102706954268) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 7047028805) (lf 122610311905372) (lf 7047028805) (lf 7047028805)) (node (lf 16846250187) (lf 990895283523780650) (lf 16846250187) (lf 16846250187)) (lf 3244397)) (node (node (lf 1368227) (lf 119852807913516) (lf 1368227) (lf 1368227)) (node (lf 120960037978252) (lf 122610311299164) (lf 120960037978252) (lf 120960037978252)) (node (lf 16577781943) (lf 972886383511928902) (lf 16577781943) (lf 16577781943)) (lf 131952334995500))) (node (node (node (lf 13154484357) (lf 9150368766067990708240) (lf 13154484357) (lf 13154484357)) (node (lf 101717107957911) (lf 8855419050058031251528) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 990910671452045320) (lf 48933972287513) (lf 48933972287513)) (node (lf 8658034753) (lf 990902975675990090) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745239183) (lf 900825483422728216) (lf 11745239183) (lf 11745239183)) (node (lf 581699) (lf 1004393985764278284) (lf 581699) (lf 581699)) (node (lf 942181) (lf 972854492574449676) (lf 942181) (lf 942181)) (lf 3440955)) (node (node (lf 121506572230797) (lf 7896125283639350624284) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 14966784104) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 972870985248866346) (lf 7449731119) (lf 7449731119)) (lf 3506557)) (node (node (lf 15503646887) (lf 918829987132964910) (lf 15503646887) (lf 15503646887)) (node (lf 647185) (lf 891789696731021320) (lf 647185) (lf 647185)) (node (lf 1153058410315284664) (lf 16376070252) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 900825489529700416))) (node (node (node (lf 1188989885655097350) (lf 8855337954478412857360) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 136352328261814) (lf 9150548943038434689100) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388745191374922) (lf 747674511205515276) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3252619) (lf 134154914988120) (lf 3252619) (lf 3252619))) (node (node (lf 679955) (lf 963882476215304216) (lf 679955) (lf 679955)) (node (lf 125907840311429) (lf 1004396186532397094) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 97867675795494) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 221199) (lf 9298239962830412316700) (lf 221199) (lf 221199)) (node (lf 8634058123378647646346) (lf 107764958167108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 12617924712) (lf 1990771) (lf 1990771)) (lf 1116999919636250640)) (node (node (lf 129205167022219) (lf 1135007169977679926) (lf 129205167022219) (lf 129205167022219)) (node (lf 120410953375891) (lf 990885382684229640) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846250171) (lf 115461338267730) (lf 16846250171) (lf 16846250171)) (lf 119857706909780))) (node (node (node (lf 13624369291) (lf 1080943082922999824) (lf 13624369291) (lf 13624369291)) (node (lf 9224227824150619963546) (lf 1135024762163740756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369947) (lf 882806691430170636) (lf 8389369947) (lf 8389369947)) (lf 3293461)) (node (node (lf 5838675991) (lf 1117010363385823256) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489772093634) (lf 122607895920682) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 134151559512102) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 1564815) (lf 963880277192015916) (lf 1564815) (lf 1564815)) (node (lf 7315628109) (lf 111063493050442) (lf 7315628109) (lf 7315628109)) (node (lf 136355885498596) (lf 107764757495876) (lf 136355885498596) (lf 136355885498596)) (lf 900809546141335580)) (node (node (lf 11745452199) (lf 918839882737614912) (lf 11745452199) (lf 11745452199)) (node (lf 48934106587207) (lf 120958627840008) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606975708) (lf 8117477227315245695044) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 918813493921251344)))) (node (node (node (node (lf 1138821) (lf 900799095143497744) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 8043708267617806041160) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603593) (lf 972886377069330440) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023647) (lf 1098989373040967750) (lf 2023647) (lf 2023647))) (node (node (lf 702640716170477700) (lf 117653515894808) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 175926223028256) (lf 122608834625544) (lf 175926223028256) (lf 175926223028256)) (node (lf 138553297944780) (lf 8117459182130410602508) (lf 138553297944780) (lf 138553297944780)) (lf 3375405)) (node (node (lf 14698127515) (lf 864776895999770652) (lf 14698127515) (lf 14698127515)) (node (lf 57729259970569) (lf 14966734956) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478765) (lf 7305793452179133595690) (lf 68726792478765) (lf 68726792478765)) (lf 3482023)) (node (node (lf 19596607532) (lf 1117010363385823276) (lf 19596607532) (lf 19596607532)) (node (lf 113813078204559) (lf 12818677864) (lf 113813078204559) (lf 113813078204559)) (node (lf 1693423836756623464) (lf 990902981044699210) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 900815587818102830))) (node (node (node (lf 4764803079) (lf 7379562399781945344016) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 9298276015816687157320) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 120953259130888) (lf 8120901657) (lf 8120901657)) (node (lf 17249050873) (lf 134153975464010) (lf 17249050873) (lf 17249050873))) (node (node (lf 11745222791) (lf 1080969471201902616) (lf 11745222791) (lf 11745222791)) (node (lf 1630403) (lf 891817738975625228) (lf 1630403) (lf 1630403)) (node (lf 13060808272824844976194) (lf 1098999264753451020) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3350935)) (node (node (lf 121508719763613) (lf 9298077833243826683932) (lf 121508719763613) (lf 121508719763613)) (node (lf 99740291233316286277107722) (lf 122609640898642) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1098999266766716970) (lf 16175194287) (lf 16175194287)) (lf 3539327)) (node (node (lf 1507494) (lf 9150512897748741242926) (lf 1507494) (lf 1507494)) (node (lf 630801) (lf 76972793364488) (lf 630801) (lf 630801)) (node (lf 1153058410180837560) (lf 972885284268736580) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1080969474624847936))) (node (node (node (lf 1812045835) (lf 918813494458548240) (lf 1812045835) (lf 1812045835)) (node (lf 1414197357364863002) (lf 9298239989218691383372) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 121510733373595) (lf 7231889365801174908940) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 16375447656) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1135019264605519896) (lf 14161240211) (lf 14161240211)) (node (lf 1026930679425286276) (lf 122608164323366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 860261) (lf 882808892198256678) (lf 860261) (lf 860261)) (lf 3162443)) (node (node (lf 1319067) (lf 102260219002924) (lf 1319067) (lf 1319067)) (node (lf 6241755211) (lf 134155385471044) (lf 6241755211) (lf 6241755211)) (node (lf 16443662515) (lf 107764085751876) (lf 16443662515) (lf 16443662515)) (lf 13086588952)) (node (node (lf 1053944578863022218) (lf 9150503897146556252218) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1089988771729391762) (lf 12349489160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025499227553884) (lf 134154915643480) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1117012565295038554))) (node (node (node (lf 24740957921293) (lf 9150566924451595370512) (lf 24740957921293) (lf 24740957921293)) (node (lf 139100906021021) (lf 1135039055815114836) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398294557) (lf 990893082487259148) (lf 51133398294557) (lf 51133398294557)) (lf 3391773)) (node (node (lf 14429642899) (lf 1135039055815114776) (lf 14429642899) (lf 14429642899)) (node (lf 8486466157489704943750) (lf 990896932791222314) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 134152365359146) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539297)) (node (node (lf 4362346525) (lf 1135017065582231596) (lf 4362346525) (lf 4362346525)) (node (lf 51132458639373) (lf 1004421478253002834) (lf 51132458639373) (lf 51132458639373)) (node (lf 8121147507) (lf 118759873773656) (lf 8121147507) (lf 8121147507)) (lf 1080953531236483100)) (node (node (lf 16040452263) (lf 927847081992372288) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713690646) (lf 107764756545544) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1139548161054572732) (lf 8117513256112264724548) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 981863889643962384)))) (node (node (node (node (lf 1204359) (lf 981863889644126224) (lf 1204359) (lf 1204359)) (node (lf 1089971177395601554) (lf 963880277192114248) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973401625) (lf 972888576092618760) (lf 5973401625) (lf 5973401625)) (node (lf 9445859000902036996286) (lf 990900776921169990) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 918820095555379332) (lf 918829986595848216) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953559225) (lf 120959097602056) (lf 12953559225) (lf 12953559225)) (node (lf 138553297830044) (lf 8117477196528920117260) (lf 138553297830044) (lf 138553297830044)) (lf 3408175)) (node (node (lf 14698111115) (lf 7527172387765978988572) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745161) (lf 122608701341764) (lf 57730333745161) (lf 57730333745161)) (node (lf 68726792429613) (lf 8117459198623085019178) (lf 68726792429613) (lf 68726792429613)) (lf 3449251)) (node (node (lf 1324087980348203014) (lf 8855256906177794457646) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 999912930287337614) (lf 16376127596) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905775554777) (lf 118759604682840) (lf 136905775554777) (lf 136905775554777)) (lf 918836589504331834))) (node (node (node (lf 11208417415) (lf 8855301925681393827856) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 8855365009061525962828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564376776) (lf 16375414792) (lf 14564376776) (lf 14564376776)) (node (lf 17249018049) (lf 1098999269451071570) (lf 17249018049) (lf 17249018049))) (node (node (lf 1187857) (lf 109956800512024) (lf 1187857) (lf 1187857)) (node (lf 97926681115943860034904130) (lf 972882532268441612) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 846770199574429734) (lf 1876131) (lf 1876131)) (lf 3473729)) (node (node (lf 990895282853224602) (lf 9150512887853136592924) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 129207314784459) (lf 12819333224) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 12617973938) (lf 16040911023) (lf 16040911023)) (lf 89619861700624)) (node (node (lf 58827026571307) (lf 1116988373153251374) (lf 58827026571307) (lf 58827026571307)) (node (lf 925713) (lf 97867675254792) (lf 925713) (lf 925713)) (node (lf 8255135803) (lf 134153573466180) (lf 8255135803) (lf 8255135803)) (lf 109964249694280))) (node (node (node (lf 5033517067) (lf 9298077826646756917264) (lf 5033517067) (lf 5033517067)) (node (lf 138001394393267) (lf 1117005965339295822) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 765688909446594572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3293449)) (node (node (lf 696339) (lf 1080977167783411736) (lf 696339) (lf 696339)) (node (lf 98531217821732469624815622) (lf 1004418176765280294) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 134153036415014) (lf 16443547845) (lf 16443547845)) (lf 3490133)) (node (node (lf 1826977) (lf 105558753935404) (lf 1826977) (lf 1826977)) (node (lf 59928551710789) (lf 1004423676470984774) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846315699) (lf 990910677223440472) (lf 16846315699) (lf 16846315699)) (lf 109964249595928)) (node (node (lf 59926403964941) (lf 9150666026733141884986) (lf 59926403964941) (lf 59926403964941)) (node (lf 5973385299) (lf 118759201898504) (lf 5973385299) (lf 5973385299)) (node (lf 1711438235534458972) (lf 12617351272) (lf 1711438235534458972) (lf 1711438235534458972)) (lf 1135039058432458864))) (node (node (node (lf 9887652997286160605194) (lf 85764859985944) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1135012671898730652) (lf 105012755791880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6241820749) (lf 882808890453426188) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 963870385950048390) (lf 918820090991181852) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57729259987013) (lf 14966784178) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282196226605860028488) (lf 972878685991010346) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3178857)) (node (node (lf 270361) (lf 1080976068271767596) (lf 270361) (lf 270361)) (node (lf 112713566560397) (lf 134154513014866) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986667575) (lf 16376103096) (lf 7986667575) (lf 7986667575)) (lf 102265520603180)) (node (node (lf 131403384971407) (lf 9150566950839874437184) (lf 131403384971407) (lf 131403384971407)) (node (lf 135804250415303) (lf 120958896275464) (lf 135804250415303) (lf 135804250415303)) (node (lf 974959) (lf 8117540277710028996676) (lf 974959) (lf 974959)) (lf 702640709660016656)))) (node (node (node (node (lf 1335443) (lf 7379481334988652527632) (lf 1335443) (lf 1335443)) (node (lf 1396180759832092710) (lf 1135017065582329928) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 5973385289) (lf 972892974139195400) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 1098993771355979850) (lf 1056893) (lf 1056893))) (node (node (lf 3154239495) (lf 981884780365135896) (lf 3154239495) (lf 3154239495)) (node (lf 12953526433) (lf 12818677768) (lf 12953526433) (lf 12953526433)) (node (lf 761945) (lf 945832894541742092) (lf 761945) (lf 761945)) (lf 3506487)) (node (node (lf 51129505521677) (lf 8855337961075482624028) (lf 51129505521677) (lf 51129505521677)) (node (lf 13490503876) (lf 122609640865874) (lf 13490503876) (lf 13490503876)) (node (lf 110016382146554406048989228) (lf 909820590465564714) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3219847)) (node (node (lf 12282355879) (lf 7600959373956556062766) (lf 12282355879) (lf 12282355879)) (node (lf 647245) (lf 97865930211336) (lf 647245) (lf 647245)) (node (lf 141303956283577) (lf 120958627971164) (lf 141303956283577) (lf 141303956283577)) (lf 981886984287633466))) (node (node (node (lf 13745036271623) (lf 7600959357463881646096) (lf 13745036271623) (lf 13745036271623)) (node (lf 12953526455) (lf 1080976068271833164) (lf 12953526455) (lf 12953526455)) (node (lf 16644776136) (lf 846767998806310924) (lf 16644776136) (lf 16644776136)) (node (lf 3187075) (lf 990910672525819992) (lf 3187075) (lf 3187075))) (node (node (lf 9731956877) (lf 1117002666804314136) (lf 9731956877) (lf 9731956877)) (node (lf 11953940565911115702338) (lf 122604942589964) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990891) (lf 1098971778707177510) (lf 1990891) (lf 1990891)) (lf 3178821)) (node (node (lf 270363) (lf 8855401011470265925660) (lf 270363) (lf 270363)) (node (lf 129206509461643) (lf 1004411581708681284) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129856946281) (lf 12349489260) (lf 62129856946281) (lf 62129856946281)) (lf 927831143100301328)) (node (node (lf 10994736881380184383498) (lf 918834385179476022) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 63227757764691) (lf 101166478606344) (lf 63227757764691) (lf 63227757764691)) (node (lf 16980598971) (lf 111063291723850) (lf 16980598971) (lf 16980598971)) (lf 112161125466188))) (node (node (node (lf 13624254603) (lf 8855364976076177129488) (lf 13624254603) (lf 13624254603)) (node (lf 138001260109995) (lf 9150666037728258162766) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 990889783952375820) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244301)) (node (node (lf 696349) (lf 131948912214040) (lf 696349) (lf 696349)) (node (lf 127008023060679) (lf 122606687453222) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 1098993768940060710) (lf 7047274567) (lf 7047274567)) (lf 3391835)) (node (node (lf 1826971) (lf 1135012667535654956) (lf 1826971) (lf 1826971)) (node (lf 59928551710733) (lf 134155385487430) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104933028069) (lf 120958225317980) (lf 139104933028069) (lf 139104933028069)) (lf 138549404860440)) (node (node (lf 11142112669538808283150) (lf 8855337980866691924032) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5973385285) (lf 12617973768) (lf 5973385285) (lf 5973385285)) (node (lf 141304224719069) (lf 891820485338775620) (lf 141304224719069) (lf 141304224719069)) (lf 819734300642705424))) (node (node (node (lf 9887797121271134814221) (lf 85767544340504) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 516155) (lf 12819251208) (lf 516155) (lf 516155)) (node (lf 6241755165) (lf 103363489136652) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 3959660571) (lf 981870486713892892) (lf 3959660571) (lf 3959660571)) (node (lf 4899528713) (lf 122608835510342) (lf 4899528713) (lf 4899528713)) (node (lf 7315742763) (lf 134152768012330) (lf 7315742763) (lf 7315742763)) (lf 3309929)) (node (node (lf 10805813393) (lf 1080977167783411756) (lf 10805813393) (lf 10805813393)) (node (lf 990904631520952460) (lf 122610042863704) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 990899682509815876) (lf 16712130743) (lf 16712130743)) (lf 113260637044780)) (node (node (lf 1974447) (lf 7600977402648716738632) (lf 1974447) (lf 1974447)) (node (lf 135804116066455) (lf 891820483057057800) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105583) (lf 990899677141106756) (lf 2105583) (lf 2105583)) (lf 702640712344371216))))) (node (node (node (node (node (lf 155655) (lf 783705503087034384) (lf 155655) (lf 155655)) (node (lf 131954281660560) (lf 9150503904843137646664) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 107759387836424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056415) (lf 134153572810820) (lf 2056415) (lf 2056415))) (node (node (lf 112709673787525) (lf 112155286667288) (lf 112709673787525) (lf 112709673787525)) (node (lf 1564855) (lf 107764957872136) (lf 1564855) (lf 1564855)) (node (lf 121510733389981) (lf 882782499758440460) (lf 121510733389981) (lf 121510733389981)) (lf 3326247)) (node (node (lf 10537361555) (lf 7379562406379015110684) (lf 10537361555) (lf 10537361555)) (node (lf 4899512329) (lf 12819251304) (lf 4899512329) (lf 4899512329)) (node (lf 16846250155) (lf 103365502369834) (lf 16846250155) (lf 16846250155)) (lf 3309933)) (node (node (lf 1400995) (lf 131948912214060) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 122610311331932) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 990900782021443654) (lf 16577650871) (lf 16577650871)) (lf 136350381572140))) (node (node (node (lf 1105927) (lf 7379535378184181071888) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 9298140907827865796680) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 118754235842568) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056881) (lf 990902975944425546) (lf 1056881) (lf 1056881))) (node (node (lf 13892722831) (lf 918839882200645656) (lf 13892722831) (lf 13892722831)) (node (lf 614467) (lf 860280996711710732) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1098997065730162700) (lf 876647) (lf 876647)) (lf 3473723)) (node (node (lf 121508719730843) (lf 8043699236229295472668) (lf 121508719730843) (lf 121508719730843)) (node (lf 58829174300683) (lf 14966784108) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175194347) (lf 1098997067743428650) (lf 16175194347) (lf 16175194347)) (lf 3539325)) (node (node (lf 15503515783) (lf 8855355985369596788782) (lf 15503515783) (lf 15503515783)) (node (lf 7583948817) (lf 945832893064773640) (lf 7583948817) (lf 7583948817)) (node (lf 9445854497302812229816) (lf 891820490975920196) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 927847087293972544))) (node (node (node (lf 1188989885655154697) (lf 9150485859658302554128) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1531963) (lf 8855419052257054507084) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 1098969577939058700) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293443) (lf 120953527664732) (lf 3293443) (lf 3293443))) (node (node (lf 12013723795) (lf 981896874993221656) (lf 12013723795) (lf 12013723795)) (node (lf 1026932878649893058) (lf 105015307190310) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 97867675828262) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 188431) (lf 900815587817930796) (lf 188431) (lf 188431)) (node (lf 8634058124478159274122) (lf 122608700686404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 12617924716) (lf 16577896691) (lf 16577896691)) (lf 1134996725959720976)) (node (node (lf 837765199679471754) (lf 9150666024534118629430) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605092909203) (lf 93465468026888) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846119099) (lf 134154512990290) (lf 16846119099) (lf 16846119099)) (lf 131952334995540))) (node (node (node (lf 13624500363) (lf 1116971880478834704) (lf 13624500363) (lf 13624500363)) (node (lf 9224227823600260169882) (lf 1080983764853276756) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869853) (lf 891813890684928012) (lf 6241869853) (lf 6241869853)) (lf 3326229)) (node (node (lf 3691175955) (lf 1080983764853276696) (lf 3691175955) (lf 3691175955)) (node (lf 7896134315035445444742) (lf 891817740988891178) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 134151559544870) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 1826959) (lf 981894675969933356) (lf 1826959) (lf 1826959)) (node (lf 6241755149) (lf 122609103339594) (lf 6241755149) (lf 6241755149)) (node (lf 138554908754148) (lf 108864269123654) (lf 138554908754148) (lf 138554908754148)) (lf 927831143905607708)) (node (node (lf 11745452175) (lf 8855355995265201438784) (lf 11745452175) (lf 11745452175)) (node (lf 12618104419557713788998) (lf 12348882952) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153060609606975676) (lf 909834883848290372) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 927820693310210064)))) (node (node (node (node (lf 1204357) (lf 918813493921415184) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 8855365006862502707272) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882133) (lf 108858631045128) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023615) (lf 945864780378947654) (lf 2023615) (lf 2023615))) (node (node (lf 918813498284261508) (lf 131948911886360) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1441222253865320480) (lf 122609103093768) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 121510666272924) (lf 891789699281633292) (lf 121510666272924) (lf 121510666272924)) (lf 3391789)) (node (node (lf 12550627475) (lf 8855301932278463594524) (lf 12550627475) (lf 12550627475)) (node (lf 7047159881) (lf 16376127666) (lf 7047159881) (lf 7047159881)) (node (lf 68727060930637) (lf 882798992432857130) (lf 68727060930637) (lf 68727060930637)) (lf 3252619)) (node (node (lf 1368103) (lf 1080983764853276716) (lf 1368103) (lf 1368103)) (node (lf 131405532717199) (lf 14966161512) (lf 131405532717199) (lf 131405532717199)) (node (lf 1693423836756623448) (lf 111063023288394) (lf 1693423836756623448) (lf 1693423836756623448)) (lf 95668451049518))) (node (node (node (lf 4765048839) (lf 7527136352371890192400) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 927853679062138956) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426767385) (lf 120953527566344) (lf 66526426767385) (lf 66526426767385)) (node (lf 17249050865) (lf 972892975481421906) (lf 17249050865) (lf 17249050865))) (node (node (lf 13892706439) (lf 1135012667535654936) (lf 13892706439) (lf 13892706439)) (node (lf 1663171) (lf 1004411577950584844) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 76973062553612) (lf 1892581) (lf 1892581)) (lf 3375425)) (node (node (lf 121508719730829) (lf 927827290783072284) (lf 121508719730829) (lf 121508719730829)) (node (lf 120410416455883) (lf 118760075133016) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 93465736970282) (lf 16040943823) (lf 16040943823)) (lf 10939293740)) (node (node (lf 1400875) (lf 963865983540953134) (lf 1400875) (lf 1400875)) (node (lf 925769) (lf 76973061799944) (lf 925769) (lf 925769)) (node (lf 2056315) (lf 990899682778251332) (lf 2056315) (lf 2056315)) (lf 1116998271643877440))) (node (node (node (lf 2885787659) (lf 8043699229632225706000) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751532957843482) (lf 963883575726997582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138003407855819) (lf 7305676342096147333132) (lf 138003407855819) (lf 138003407855819)) (lf 3178761)) (node (node (lf 14161436819) (lf 113255335444504) (lf 14161436819) (lf 14161436819)) (node (lf 1026932878448541828) (lf 1004410480183771174) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693637) (lf 972880884745830438) (lf 7315693637) (lf 7315693637)) (lf 3195211)) (node (node (lf 1319063) (lf 900825483422728236) (lf 1319063) (lf 1319063)) (node (lf 7315497035) (lf 1004413780866187334) (lf 7315497035) (lf 7315497035)) (node (lf 16577880275) (lf 107764085784644) (lf 16577880275) (lf 16577880275)) (lf 95668450738200)) (node (node (lf 8633913991695749628042) (lf 927843783457488954) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 12617924616) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1711438235534573676) (lf 120958896373852) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 1135026963804553306))) (node (node (node (lf 42333143965709) (lf 9298140877041540218896) (lf 42333143965709) (lf 42333143965709)) (node (lf 139101174472861) (lf 9150666042126304673878) (lf 139101174472861) (lf 139101174472861)) (node (lf 68725718605901) (lf 101164465848332) (lf 68725718605901) (lf 68725718605901)) (lf 3490077)) (node (node (lf 12282159239) (lf 819740897712635932) (lf 12282159239) (lf 12282159239)) (node (lf 1646665) (lf 1004423674591936554) (lf 1646665) (lf 1646665)) (node (lf 13282160193960349040712) (lf 103366442434602) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467)) (node (node (lf 270365) (lf 927853678659469356) (lf 270365) (lf 270365)) (node (lf 59928551661581) (lf 1004423677276291154) (lf 59928551661581) (lf 59928551661581)) (node (lf 8121147495) (lf 120958897029212) (lf 8121147495) (lf 8121147495)) (lf 1116982328255512604)) (node (node (lf 16040452239) (lf 8855365002464456196160) (lf 16040452239) (lf 16040452239)) (node (lf 119311441748167) (lf 108864268189704) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153060609204125884) (lf 945863680867319876) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 1080943082922508304)))) (node (node (node (node (lf 1335431) (lf 1080943082922672144) (lf 1335431) (lf 1335431)) (node (lf 1089973376418857106) (lf 981894675970031688) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526426882121) (lf 111057654333448) (lf 66526426882121) (lf 66526426882121)) (node (lf 2105473) (lf 1098999268645765190) (lf 2105473) (lf 2105473))) (node (node (lf 1171471) (lf 95663149137944) (lf 1171471) (lf 1171471)) (node (lf 141300197728441) (lf 122610311200776) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827035) (lf 909804097522712588) (lf 1827035) (lf 1827035)) (lf 3457327)) (node (node (lf 14698373275) (lf 7600959364060951412764) (lf 14698373275) (lf 14698373275)) (node (lf 119310502125765) (lf 108864470450246) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 891806191687614506) (lf 68726792233005) (lf 68726792233005)) (lf 3506553)) (node (node (lf 1324114369164197927) (lf 837765193840148526) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1071978770998050958) (lf 16376389740) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905775554745) (lf 118759604715608) (lf 136905775554745) (lf 136905775554745)) (lf 927843788759089210))) (node (node (node (lf 13355901063) (lf 9150449830861283524624) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651925142) (lf 9150512914241415659596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776150) (lf 16375447560) (lf 16644776150) (lf 16644776150)) (node (lf 17248952513) (lf 134154512302162) (lf 17248952513) (lf 17248952513))) (node (node (lf 1140973577) (lf 963880277192015896) (lf 1140973577) (lf 1140973577)) (node (lf 11953868503918762827842) (lf 1004421473555382284) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1925351) (lf 7231889380094826070054) (lf 1925351) (lf 1925351)) (lf 3506497)) (node (node (lf 8117414157133615939724) (lf 981870486714220572) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410282221707) (lf 12819333228) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 111063023894602) (lf 16040714415) (lf 16040714415)) (lf 79169333854224)) (node (node (lf 58827831877675) (lf 1135002771931168814) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716463577138528272) (lf 103365233393672) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16980599027) (lf 108864268468294) (lf 16980599027) (lf 16980599027)) (lf 1080973872671359048))) (node (node (node (lf 9597722763) (lf 927820693713305616) (lf 9597722763) (lf 9597722763)) (node (lf 103916399583387) (lf 1135020364117213262) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 1098971776962347020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3326217)) (node (node (lf 237593) (lf 1117005965339246616) (lf 237593) (lf 237593)) (node (lf 118211393167559) (lf 1004421475300212774) (lf 118211393167559) (lf 118211393167559)) (node (lf 16376438980) (lf 882796793678037030) (lf 16376438980) (lf 16376438980)) (lf 3424599)) (node (node (lf 1269911) (lf 963875879145439276) (lf 1269911) (lf 1269911)) (node (lf 42336231399437) (lf 108864469794886) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 118759202029656) (lf 16309182643) (lf 16309182643)) (lf 112161125400600)) (node (node (lf 7315234829) (lf 7527172407557188288576) (lf 7315234829) (lf 7315234829)) (node (lf 6241820755) (lf 11946229768) (lf 6241820755) (lf 6241820755)) (node (lf 139105067245789) (lf 16376103016) (lf 139105067245789) (lf 139105067245789)) (lf 702640708586242064))) (node (node (node (lf 9887797112474236461066) (lf 864776894657298456) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 138551150198940) (lf 122604941836296) (lf 138551150198940) (lf 138551150198940)) (node (lf 8389369941) (lf 909830488217698316) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 5972893705) (lf 927827290380140572) (lf 5972893705) (lf 5972893705)) (node (lf 40136939708425) (lf 12819333298) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 990893084500525098) (lf 1925227) (lf 1925227)) (lf 3211625)) (node (node (lf 4362346513) (lf 1117004865827602476) (lf 4362346513) (lf 4362346513)) (node (lf 121509793849485) (lf 134155385585746) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712130803) (lf 909834889216999492) (lf 16712130803) (lf 16712130803)) (lf 105564055535660)) (node (node (lf 8781505959233624260750) (lf 9298140903429819285568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441649815) (lf 12617318408) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093889000144529899582) (lf 972885278631592004) (lf 14093889000144529899582) (lf 14093889000144529899582)) (lf 7084252365015470014480)))) (node (node (node (node (lf 1597587) (lf 7527055287578597376016) (lf 1597587) (lf 1597587)) (node (lf 1396180759832092694) (lf 8855401035659521736776) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 8120901717) (lf 990907372917112840) (lf 8120901717) (lf 8120901717)) (node (lf 8658067521) (lf 8117540281008563880010) (lf 8658067521) (lf 8658067521))) (node (node (lf 5301985295) (lf 1080963973643681816) (lf 5301985295) (lf 5301985295)) (node (lf 17248559289) (lf 14966161416) (lf 17248559289) (lf 17248559289)) (node (lf 1585337443753328672) (lf 1098993767195230220) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3522871)) (node (node (lf 6241361933) (lf 9298059818845317169180) (lf 6241361933) (lf 6241361933)) (node (lf 118760746303684) (lf 118760075100248) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824868412175078228012) (lf 1098989371161919530) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3375485)) (node (node (lf 11745419399) (lf 900815588623450158) (lf 11745419399) (lf 11745419399)) (node (lf 7583948877) (lf 101164465094664) (lf 7583948877) (lf 7583948877)) (node (lf 136905641107641) (lf 134155184046172) (lf 136905641107641) (lf 136905641107641)) (lf 1080966176089964602))) (node (node (node (lf 40133852274697) (lf 900799095949033488) (lf 40133852274697) (lf 40133852274697)) (node (lf 136902151184567) (lf 1117004865827668044) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 7231871351402665394188) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1098999269853724760) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 1135017065582231576) (lf 10805715085) (lf 10805715085)) (node (lf 125907840344261) (lf 122604942622732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 103366039748646) (lf 1925283) (lf 1925283)) (lf 3195205)) (node (node (lf 270359) (lf 8855419025868775440412) (lf 270359) (lf 270359)) (node (lf 8634058124478226456770) (lf 1004418178778546244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211049) (lf 16376070322) (lf 7584211049) (lf 7584211049)) (lf 89619862028304)) (node (node (lf 102816082649227) (lf 927841584434233398) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 103365501861896) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 111063291756618) (lf 16846315739) (lf 16846315739)) (lf 1080976071694614604))) (node (node (node (lf 11476787339) (lf 9150512881256066826256) (lf 11476787339) (lf 11476787339)) (node (lf 7010609527555859234970) (lf 9298239990318203011150) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 97865930965004) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 1243039678521868306) (lf 136347495596056) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 118210990497927) (lf 134153237741606) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 972868786225610790) (lf 7047274535) (lf 7047274535)) (lf 3490139)) (node (node (lf 1237135) (lf 918844280247222316) (lf 1237135) (lf 1237135)) (node (lf 6241755205) (lf 1004418179181199434) (lf 6241755205) (lf 6241755205)) (node (lf 1135043461982863588) (lf 11946262632) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 89620667007004)) (node (node (lf 11142328850567594852390) (lf 9150485886046581620800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6241820741) (lf 107764488110088) (lf 6241820741) (lf 6241820741)) (node (lf 141304224719037) (lf 891820485607211076) (lf 141304224719037) (lf 141304224719037)) (lf 837748699420622864))) (node (node (node (lf 86321394720907) (lf 1080949679992307736) (lf 86321394720907) (lf 86321394720907)) (node (lf 516151) (lf 14966734856) (lf 516151) (lf 516151)) (node (lf 8389369885) (lf 134153036201996) (lf 8389369885) (lf 8389369885)) (lf 3326245)) (node (node (lf 6107144219) (lf 1080949679992438812) (lf 6107144219) (lf 6107144219)) (node (lf 48933166964745) (lf 111063493656650) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 882808892466692138) (lf 7181262891) (lf 7181262891)) (lf 3342697)) (node (node (lf 12953329821) (lf 1117005965339246636) (lf 12953329821) (lf 12953329821)) (node (lf 112713499443340) (lf 118760074477656) (lf 112713499443340) (lf 112713499443340)) (node (lf 16577880279) (lf 107764488405060) (lf 16577880279) (lf 16577880279)) (lf 10939433004)) (node (node (lf 12953444497) (lf 918844280784126024) (lf 12953444497) (lf 12953444497)) (node (lf 9076798002144061571270) (lf 909834881834975240) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105567) (lf 990899677409542212) (lf 2105567) (lf 2105567)) (lf 8043483056850111528976))))) (node (node (node (node (node (lf 1161964988953346054) (lf 819734300642869264) (lf 1161964988953346054) (lf 1161964988953346054)) (node (lf 102816619585683) (lf 9298077857433082495048) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 134153572483080) (lf 1777753) (lf 1777753)) (node (lf 2056383) (lf 7748542346939895201862) (lf 2056383) (lf 2056383))) (node (node (lf 112710479126669) (lf 113254932512792) (lf 112710479126669) (lf 112710479126669)) (node (lf 1564847) (lf 122608700391432) (lf 1564847) (lf 1564847)) (node (lf 139103053766813) (lf 882782500026875916) (lf 139103053766813) (lf 139103053766813)) (lf 3162411)) (node (node (lf 10537361547) (lf 7527136358968959959068) (lf 10537361547) (lf 10537361547)) (node (lf 57730333745221) (lf 14966734952) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 103365502402602) (lf 15772246187) (lf 15772246187)) (lf 3342701)) (node (node (lf 1466531) (lf 136347495596076) (lf 1466531) (lf 1466531)) (node (lf 5302214727) (lf 134155184103516) (lf 5302214727) (lf 5302214727)) (node (lf 9150697582724241866934) (lf 108864000065606) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 136352529055788))) (node (node (node (lf 1006706695) (lf 837748701165731856) (lf 1006706695) (lf 1006706695)) (node (lf 101717107859607) (lf 9150666034429723279432) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 118754504278024) (lf 8120901705) (lf 8120901705)) (node (lf 8657969217) (lf 111057923014730) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222795) (lf 927847081589604376) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 105015306977292) (lf 680003) (lf 680003)) (node (lf 942183) (lf 990868890815528972) (lf 942183) (lf 942183)) (lf 3506491)) (node (node (lf 103914654638221) (lf 8855355975473992138780) (lf 103914654638221) (lf 103914654638221)) (node (lf 58829979607051) (lf 122608835592262) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194343) (lf 990885383489945642) (lf 16175194343) (lf 16175194343)) (lf 3383707)) (node (node (lf 8486322024707295297670) (lf 9150503890549486485550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 630857) (lf 972854491231649800) (lf 630857) (lf 630857)) (node (lf 1121531563521802424) (lf 909834889485434948) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 105564055699520))) (node (node (node (lf 1138699) (lf 9298059812248247402512) (lf 1138699) (lf 1138699)) (node (lf 1414164371814563866) (lf 9298140910026889052236) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 121510733439179) (lf 828755799320117260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 134155183390812) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1080976068271767576) (lf 14161207443) (lf 14161207443)) (node (lf 918844288368394372) (lf 122607493234726) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 134152365326374) (lf 7315726437) (lf 7315726437)) (lf 3211591)) (node (node (lf 516111) (lf 864791188308672556) (lf 516111) (lf 516111)) (node (lf 1679437) (lf 122608700719172) (lf 1679437) (lf 1679437)) (node (lf 16846332147) (lf 16376103090) (lf 16846332147) (lf 16846332147)) (lf 89620666875928)) (node (node (lf 1053944579064422562) (lf 7600959380553625829434) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089990970954113218) (lf 93465736462344) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298289549712696230074) (lf 118759873118296) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 136350381572180))) (node (node (node (lf 7453250302387237781643) (lf 1134986279256752144) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106115557187741) (lf 1135026961187029076) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294605) (lf 909828289194442764) (lf 51133398294605) (lf 51133398294605)) (lf 3490073)) (node (node (lf 5838921751) (lf 1135026961187029016) (lf 5838921751) (lf 5838921751)) (node (lf 8486430125394151096454) (lf 909832139498405930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 103366039781418) (lf 16577781927) (lf 16577781927)) (lf 3490145)) (node (node (lf 8191210140627507527822) (lf 1080973869248479276) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315496973) (lf 122609103372362) (lf 7315496973) (lf 7315496973)) (node (lf 138555110105316) (lf 111063292379210) (lf 138555110105316) (lf 138555110105316)) (lf 89620667334684)) (node (node (lf 16040452267) (lf 9150503900445091135552) (lf 16040452267) (lf 16040452267)) (node (lf 12617969311018801217558) (lf 12348915720) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445872513900345000124) (lf 909834884116725828) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 79170474541072)))) (node (node (node (node (lf 1335429) (lf 927820693310373904) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 9150512912042392404040) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5973401673) (lf 108858899480584) (lf 5973401673) (lf 5973401673)) (node (lf 1958111) (lf 1098993771087544390) (lf 1958111) (lf 1958111))) (node (node (lf 918820095555379338) (lf 136347495268376) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1441222253865320480) (lf 122609640030216) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138553297944732) (lf 1098987170125365260) (lf 138553297944732) (lf 138553297944732)) (lf 3457325)) (node (node (lf 14698111123) (lf 9150449837458353291292) (lf 14698111123) (lf 14698111123)) (node (lf 5973286921) (lf 16376389810) (lf 5973286921) (lf 5973286921)) (node (lf 68727060930605) (lf 882798992701292586) (lf 68727060930605) (lf 68727060930605)) (lf 3375481)) (node (node (lf 30239724199943) (lf 1135026961187029036) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405532684431) (lf 16376127592) (lf 131405532684431) (lf 131405532684431)) (node (lf 1693419988264484952) (lf 111063023321162) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 864793393975787578))) (node (node (node (lf 11208351879) (lf 7600923328666862616592) (lf 11208351879) (lf 11208351879)) (node (lf 135801968320663) (lf 7896134317226884448332) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043081) (lf 134155183292424) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050817) (lf 1098997070427783250) (lf 17249050817) (lf 17249050817))) (node (node (lf 13892968591) (lf 918844280247222296) (lf 13892968591) (lf 13892968591)) (node (lf 1728707) (lf 909832137485139980) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 134149814681612) (lf 1925349) (lf 1925349)) (lf 3408193)) (node (node (lf 846764701413228684) (lf 8043708243428550230044) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 129206509478091) (lf 122610043551832) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 134151827947562) (lf 16040943791) (lf 16040943791)) (lf 89619861536784)) (node (node (lf 32438747504683) (lf 981880382318870574) (lf 32438747504683) (lf 32438747504683)) (node (lf 598033) (lf 134149813927944) (lf 598033) (lf 598033)) (node (lf 8389615707) (lf 107764756840516) (lf 8389615707) (lf 8389615707)) (lf 918844286085726280))) (node (node (node (lf 5033271307) (lf 8855355968876922372112) (lf 5033271307) (lf 5033271307)) (node (lf 103916399648939) (lf 981897974504915022) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 7969759128750899150860) (lf 138003407855771) (lf 138003407855771)) (lf 3211529)) (node (node (lf 945853788618670227) (lf 963883575726948376) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1630279) (lf 1004411579695415334) (lf 1630279) (lf 1630279)) (node (lf 893029) (lf 103365233934374) (lf 893029) (lf 893029)) (lf 3293521)) (node (node (lf 1319055) (lf 918839882200645676) (lf 1319055) (lf 1319055)) (node (lf 5167996941) (lf 1004418178912763974) (lf 5167996941) (lf 5167996941)) (node (lf 16577880243) (lf 134153573384260) (lf 16577880243) (lf 16577880243)) (lf 105564055535640)) (node (node (lf 3020251149) (lf 9150512904345811009594) (lf 3020251149) (lf 3020251149)) (node (lf 8929206034056095482002) (lf 107764085456904) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1711438235534573660) (lf 120958896406620) (lf 1711438235534573660) (lf 1711438235534573660)) (lf 1117024659922944112))) (node (node (node (lf 42334217707533) (lf 9150666003643397701648) (lf 42334217707533) (lf 42334217707533)) (node (lf 105565801365660) (lf 9150666044325327929434) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398229021) (lf 101164465881100) (lf 51133398229021) (lf 51133398229021)) (lf 3408159)) (node (node (lf 14429642887) (lf 864776894657429532) (lf 14429642887) (lf 14429642887)) (node (lf 4899528773) (lf 105014769811498) (lf 4899528773) (lf 4899528773)) (node (lf 13282196222757368004680) (lf 882806693443436586) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3195235)) (node (node (lf 2214797329) (lf 112155823800364) (lf 2214797329) (lf 2214797329)) (node (lf 59929625468941) (lf 122609640210514) (lf 59929625468941) (lf 59929625468941)) (node (lf 8121147479) (lf 12617973864) (lf 8121147479) (lf 8121147479)) (lf 1134996726765027356)) (node (node (lf 96218744414351) (lf 9150512907644345892928) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415315) (lf 111063291478024) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 945863681135755332) (lf 1056887) (lf 1056887)) (lf 1116971880478343184)))) (node (node (node (node (lf 1204363) (lf 1116971880478507024) (lf 1204363) (lf 1204363)) (node (lf 8929061901273685835922) (lf 1080973869248577608) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106505241) (lf 111057922768904) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658067577) (lf 108858899759174) (lf 8658067577) (lf 8658067577))) (node (node (lf 3154255887) (lf 1116988373152940056) (lf 3154255887) (lf 3154255887)) (node (lf 12953559201) (lf 12818645000) (lf 12953559201) (lf 12953559201)) (node (lf 1827031) (lf 909804097791148044) (lf 1827031) (lf 1827031)) (lf 3359031)) (node (node (lf 8043618171440365453450) (lf 900805693018800156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118760746303684) (lf 122608835559494) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824881924623630630988) (lf 891806191956049962) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3539321)) (node (node (lf 1324114368627269638) (lf 8855274920576303972398) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1071978770998018190) (lf 747674506507681800) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905775325369) (lf 134154915610712) (lf 136905775325369) (lf 136905775325369)) (lf 102265520816186))) (node (node (node (lf 13356032135) (lf 9298023783451228373008) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 963882476215369804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006221000) (lf 6272640659568023879692) (lf 136354006221000) (lf 136354006221000)) (node (lf 1157563659344281792) (lf 134154512334930) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1140957193) (lf 981894675969933336) (lf 1140957193) (lf 1140957193)) (node (lf 11953940561512800755778) (lf 1004423672578670604) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 765703203097755686) (lf 1990887) (lf 1990887)) (lf 3522881)) (node (node (lf 990895282651873420) (lf 1080949679992766492) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 129207314800843) (lf 16376389820) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 118759605289048) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 837759150552727568)) (node (node (lf 58827831894059) (lf 9150666020136072118318) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 91266713174024) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 108864268501062) (lf 16980599019) (lf 16980599019)) (lf 1135017068199903304))) (node (node (node (lf 10403029131) (lf 7896134284241535614992) (lf 10403029131) (lf 10403029131)) (node (lf 138001394393259) (lf 8855419053356566134862) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 103366039535628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178765)) (node (node (lf 5704491033) (lf 117653516222488) (lf 5704491033) (lf 5704491033)) (node (lf 127007486189767) (lf 1004423674323501094) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1098986072358551590) (lf 1892455) (lf 1892455)) (lf 3490135)) (node (node (lf 1269903) (lf 1080969471201902636) (lf 1269903) (lf 1269903)) (node (lf 59929625469003) (lf 122608834936902) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 118759202062424) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939432984)) (node (node (lf 1351139264859291660) (lf 7600959383852160712768) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5704933445) (lf 11946262536) (lf 5704933445) (lf 5704933445)) (node (lf 139105067245757) (lf 16376103020) (lf 139105067245757) (lf 139105067245757)) (lf 79167790186512))) (node (node (node (lf 9887797121270329483274) (lf 900805692213133336) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 138551351550108) (lf 122606686879752) (lf 138551351550108) (lf 138551351550108)) (node (lf 6241820701) (lf 972880883000999948) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 10330573015638421454856) (lf 85767544471580) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 5973286983) (lf 107764958773316) (lf 5973286983) (lf 5973286983)) (node (lf 7449976939) (lf 101166479114282) (lf 7449976939) (lf 7449976939)) (lf 3228009)) (node (node (lf 270353) (lf 1135019264605519916) (lf 270353) (lf 270353)) (node (lf 121509793800333) (lf 990910678095855704) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 945863686236028996) (lf 16712130791) (lf 16712130791)) (lf 109962102112300)) (node (node (lf 1581231) (lf 9150666030031676768320) (lf 1581231) (lf 1581231)) (node (lf 135804116164807) (lf 12617351176) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105595) (lf 972885278900027460) (lf 2105595) (lf 2105595)) (lf 7379400270195359711248)))) (node (node (node (node (lf 7158066364012550996100) (lf 7600842263873569800208) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512784544503480342) (lf 9150548940839411433544) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385241) (lf 115455700910088) (lf 5973385241) (lf 5973385241)) (node (lf 8658034801) (lf 972888577434910794) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956875) (lf 918836583665713176) (lf 9731956875) (lf 9731956875)) (node (lf 9445602264933595545760) (lf 16376127496) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 843877) (lf 8117540246923703418892) (lf 843877) (lf 843877)) (lf 3359035)) (node (node (lf 10478164982626875817996) (lf 7600977378459460927516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14497161414) (lf 122610043519064) (lf 14497161414) (lf 14497161414)) (node (lf 1957999) (lf 1098993769208496170) (lf 1957999) (lf 1957999)) (lf 3391869)) (node (node (lf 15503581351) (lf 9150485876150976970798) (lf 15503581351) (lf 15503581351)) (node (lf 647241) (lf 103363488350216) (lf 647241) (lf 647241)) (node (lf 141303956054201) (lf 12348915816) (lf 141303956054201) (lf 141303956054201)) (lf 1116994973108994106))) (node (node (node (lf 1188963496839159814) (lf 7896107262643771342864) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 16711622839) (lf 1135019264605585484) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 7969741114352389636108) (lf 51133398278219) (lf 51133398278219)) (node (lf 3219847) (lf 118754504409176) (lf 3219847) (lf 3219847))) (node (node (lf 87970662170764) (lf 927853678659469336) (lf 87970662170764) (lf 87970662170764)) (node (lf 112713432342661) (lf 134153237528588) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 882803394640117798) (lf 1990851) (lf 1990851)) (lf 3227973)) (node (node (lf 270351) (lf 9298140883638609985564) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 1004421477313478724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194665) (lf 107764757446724) (lf 7584194665) (lf 7584194665)) (lf 981874338628845584)) (node (node (lf 129205167055019) (lf 963870381587464246) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222074355730) (lf 882798990016725000) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315707) (lf 972892980850131026) (lf 16846315707) (lf 16846315707)) (lf 113260637093966))) (node (node (node (lf 13624270987) (lf 9298086833846011674640) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150620029098) (lf 1080981565829988436) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869909) (lf 134152365113356) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 1237015) (lf 138546787287064) (lf 1237015) (lf 1237015)) (node (lf 127008023109831) (lf 134155385225254) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 1098999266498281510) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 1564823) (lf 927851479636181036) (lf 1564823) (lf 1564823)) (node (lf 7315497029) (lf 972888583004946506) (lf 7315497029) (lf 7315497029)) (node (lf 1135043461982863588) (lf 16376021096) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 837759151358033948)) (node (node (lf 11142328850567594852366) (lf 9298059838636526469184) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544200349672429731908) (lf 115461069619208) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 141304224522429) (lf 1098987173883461700) (lf 141304224522429) (lf 141304224522429)) (lf 864770297587499024))) (node (node (node (lf 112709673787531) (lf 1134992876326060056) (lf 112709673787531) (lf 112709673787531)) (node (lf 516143) (lf 12819300360) (lf 516143) (lf 516143)) (node (lf 68725718556749) (lf 7453367388276404027404) (lf 68725718556749) (lf 68725718556749)) (lf 3162407)) (node (node (lf 3959644179) (lf 1116978477548273692) (lf 3959644179) (lf 3959644179)) (node (lf 57729259986953) (lf 122610043469912) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 945859287249993770) (lf 16040943819) (lf 16040943819)) (lf 3178861)) (node (node (lf 12953329809) (lf 1135020364117164076) (lf 12953329809) (lf 12953329809)) (node (lf 120960038027404) (lf 122610042896472) (lf 120960038027404) (lf 120960038027404)) (node (lf 16577880247) (lf 107764488437828) (lf 16577880247) (lf 16577880247)) (lf 117658683621420)) (node (node (lf 1581201) (lf 7896125307828606435400) (lf 1581201) (lf 1581201)) (node (lf 8191327264458147414166) (lf 972885277557686280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105535) (lf 1098999268511547460) (lf 2105535) (lf 2105535)) (lf 8855139796094808195088))))) (node (node (node (node (node (lf 1106053) (lf 864770297587662864) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 927851480038883400) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973401685) (lf 945864778902454280) (lf 5973401685) (lf 5973401685)) (node (lf 2023663) (lf 8117477228414757322822) (lf 2023663) (lf 2023663))) (node (node (lf 112710479093893) (lf 5637505048) (lf 112710479093893) (lf 112710479093893)) (node (lf 1581121) (lf 108864469516296) (lf 1581121) (lf 1581121)) (node (lf 139103053652125) (lf 1098986070613721100) (lf 139103053652125) (lf 139103053652125)) (lf 3309867)) (node (node (lf 12550643867) (lf 7600923335263932383260) (lf 12550643867) (lf 12550643867)) (node (lf 48933166948361) (lf 12819251308) (lf 48933166948361) (lf 48933166948361)) (node (lf 1126030764498567338) (lf 134153036447786) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3285391)) (node (node (lf 827437) (lf 138546787287084) (lf 827437) (lf 827437)) (node (lf 131405532717255) (lf 134155385667676) (lf 131405532717255) (lf 131405532717255)) (node (lf 2039929) (lf 972888582535184458) (lf 2039929) (lf 2039929)) (lf 138549404860460))) (node (node (node (lf 2617319431) (lf 9150422809263519252496) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669463) (lf 9298239987019668127816) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 134154914824200) (lf 5973286937) (lf 5973286937)) (node (lf 1056833) (lf 134153975431242) (lf 1056833) (lf 1056833))) (node (node (lf 13892706443) (lf 105558753935384) (lf 13892706443) (lf 13892706443)) (node (lf 1614019) (lf 1004410478438940684) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 990868891083964428) (lf 843843) (lf 843843)) (lf 3522875)) (node (node (lf 121506840682637) (lf 9150503880653881835548) (lf 121506840682637) (lf 121506840682637)) (node (lf 99740291179273090748661770) (lf 122609104027722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 990885383758381098) (lf 16175194319) (lf 16175194319)) (lf 3506559)) (node (node (lf 1515687) (lf 927837186387722286) (lf 1515687) (lf 1515687)) (node (lf 925773) (lf 990868890009567240) (lf 925773) (lf 925773)) (node (lf 1153058410315055288) (lf 945863686504464452) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 981890282822516800))) (node (node (node (lf 1006739467) (lf 7600977371862391160848) (lf 1006739467) (lf 1006739467)) (node (lf 1414197357364863018) (lf 9150666036628746534988) (lf 1414197357364863018) (lf 1414197357364863018)) (node (lf 138003542139091) (lf 846770197829599244) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 134155183423580) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 1117004865827602456) (lf 12013756563) (lf 12013756563)) (node (lf 8412634141899923931268) (lf 122607895887910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 972878685722574886) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 10551816850932691550222) (lf 100061195714604) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5167996997) (lf 134153573490756) (lf 5167996997) (lf 5167996997)) (node (lf 16443662547) (lf 972885283597647940) (lf 16443662547) (lf 16443662547)) (lf 10939105304)) (node (node (lf 1053937981793255562) (lf 918836584202731578) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 981902380672499858) (lf 134151827439624) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072701) (lf 118759873151064) (lf 2072701) (lf 2072701)) (lf 1080983768276009050))) (node (node (node (lf 1155085) (lf 9150548910053085855760) (lf 1155085) (lf 1155085)) (node (lf 139101174472891) (lf 1117024657037197396) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605909) (lf 972878683977744396) (lf 68725718605909) (lf 68725718605909)) (lf 3277083)) (node (node (lf 12282159251) (lf 1117024657037197336) (lf 12282159251) (lf 12282159251)) (node (lf 8486466154191170060422) (lf 972882534281707562) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 97867944230954) (lf 15503777959) (lf 15503777959)) (lf 3514795)) (node (node (lf 2214830097) (lf 1117002666804314156) (lf 2214830097) (lf 2214830097)) (node (lf 59929625468997) (lf 134155385520202) (lf 59929625468997) (lf 59929625468997)) (node (lf 2023543) (lf 115461338890322) (lf 2023543) (lf 2023543)) (lf 981874339434151964)) (node (node (lf 11745419407) (lf 9298077853035035983936) (lf 11745419407) (lf 11745419407)) (node (lf 12618104419557713788950) (lf 16376070152) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153060609606779068) (lf 1098989372906750020) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 963849490866044944)))) (node (node (node (node (lf 1138823) (lf 79170474704912) (lf 1138823) (lf 1138823)) (node (lf 1089973376620322978) (lf 9298086864632337252424) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8120901719) (lf 134153706717192) (lf 8120901719) (lf 8120901719)) (node (lf 1958079) (lf 972886378143219782) (lf 1958079) (lf 1958079))) (node (node (lf 918820095354028164) (lf 138546786959384) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1441222253865320480) (lf 122610042732552) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1135028616763637916) (lf 7969903243938975268876) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3359023)) (node (node (lf 12550627467) (lf 9298023790048298139676) (lf 12550627467) (lf 12550627467)) (node (lf 7047028745) (lf 14966816952) (lf 7047028745) (lf 7047028745)) (node (lf 62129722466349) (lf 7748524317148222898218) (lf 62129722466349) (lf 62129722466349)) (lf 3424633)) (node (node (lf 56628003266567) (lf 1117024657037197356) (lf 56628003266567) (lf 56628003266567)) (node (lf 1071978770998051014) (lf 16376389736) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1693423836756508760) (lf 990907379091210322) (lf 1693423836756508760) (lf 1693423836756508760)) (lf 900822190994817082))) (node (node (node (lf 13355835527) (lf 864770298930003984) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 8043708269816829296716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221000) (lf 7248609288) (lf 136354006221000) (lf 136354006221000)) (node (lf 17249018097) (lf 990907373722501202) (lf 17249018097) (lf 17249018097))) (node (node (lf 7600842263877932630150) (lf 927851479636181016) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1613893) (lf 1004418175020449804) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 134149814714380) (lf 1990885) (lf 1990885)) (lf 3440961)) (node (node (lf 990879889489084556) (lf 8855364982673246896156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113813212455051) (lf 122610311987292) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 134151827980330) (lf 16040911055) (lf 16040911055)) (lf 734172510832263184)) (node (node (lf 25841543503883) (lf 1080959575597416494) (lf 25841543503883) (lf 25841543503883)) (node (lf 7583899665) (lf 765703198936973320) (lf 7583899665) (lf 7583899665)) (node (lf 8389615675) (lf 107764756873284) (lf 8389615675) (lf 8389615675)) (lf 109962102210632))) (node (node (node (lf 2885902347) (lf 9150503874056812068880) (lf 2885902347) (lf 2885902347)) (node (lf 103916399648923) (lf 1080977167783460942) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407790235) (lf 8117333081340843999244) (lf 138003407790235) (lf 138003407790235)) (lf 3227913)) (node (node (lf 204819) (lf 981897974504865816) (lf 204819) (lf 204819)) (node (lf 98531217785703672605851654) (lf 1004413778718703654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827461) (lf 103365233967142) (lf 827461) (lf 827461)) (lf 3162451)) (node (node (lf 1564833) (lf 927847081589604396) (lf 1564833) (lf 1564833)) (node (lf 51132458688581) (lf 1004421477447696454) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315731) (lf 134153707601990) (lf 16846315731) (lf 16846315731)) (lf 109962102112280)) (node (node (lf 7315234859) (lf 1080966172667183162) (lf 7315234859) (lf 7315234859)) (node (lf 51133264076883) (lf 111062620389384) (lf 51133264076883) (lf 51133264076883)) (node (lf 14020102025499227553884) (lf 134155184078940) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 1117024662070427760))) (node (node (node (lf 42334217805837) (lf 9298239956233342550032) (lf 42334217805837) (lf 42334217805837)) (node (lf 138551351550138) (lf 9298239996915272777818) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605853) (lf 134152767766540) (lf 68725718605853) (lf 68725718605853)) (lf 3473695)) (node (node (lf 14429905047) (lf 900805692213264412) (lf 14429905047) (lf 14429905047)) (node (lf 48933166964805) (lf 134153237774378) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282196226605860044872) (lf 891813892698193962) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3309923)) (node (node (lf 4362346521) (lf 963882476215304236) (lf 4362346521) (lf 4362346521)) (node (lf 121509793849541) (lf 122609640243282) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 12617973868) (lf 8121147447) (lf 8121147447)) (lf 100066497314860)) (node (node (lf 131403384971431) (lf 1080969471202066496) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 118759872987144) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007735) (lf 1098993770953326660) (lf 1007735) (lf 1007735)) (lf 1134986279256260624)))) (node (node (node (node (lf 1335435) (lf 1134986279256424464) (lf 1335435) (lf 1335435)) (node (lf 1499191) (lf 1117002666804412488) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 134153975185416) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067569) (lf 134153706995782) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301739535) (lf 918834384642424856) (lf 5301739535) (lf 5301739535)) (node (lf 17248559293) (lf 14966128648) (lf 17248559293) (lf 17248559293)) (node (lf 1827023) (lf 1098989369148653580) (lf 1827023) (lf 1827023)) (lf 3424567)) (node (node (lf 1286173) (lf 8043681221830785957916) (lf 1286173) (lf 1286173)) (node (lf 118760746303684) (lf 122609103994954) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824881924623630630956) (lf 909820590197129258) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3187075)) (node (node (lf 1324114369164140550) (lf 864786791604420654) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8781650092016033906830) (lf 765688905285599240) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303956283609) (lf 120958627938396) (lf 141303956283609) (lf 141303956283609)) (lf 963872585778118714))) (node (node (node (lf 891803995751956615) (lf 7527172381168909221904) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 9076653868811560468630) (lf 981896874993287244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221000) (lf 801732002532605964) (lf 136354006221000) (lf 136354006221000)) (node (lf 3162371) (lf 990910672257384536) (lf 3162371) (lf 3162371))) (node (node (lf 10035172900632860393480) (lf 1080973869248479256) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11953940565910847266882) (lf 105012756545548) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892515) (lf 765703203366191142) (lf 1892515) (lf 1892515)) (lf 3547567)) (node (node (lf 990895282853224588) (lf 1134992876326518812) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 120410416439435) (lf 891820491177246788) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 12349489256) (lf 1974385) (lf 1974385)) (lf 864780748316999696)) (node (node (lf 10994736874783114616842) (lf 9298239972726016966702) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 50033618231379) (lf 134151558971400) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 990902981313134666) (lf 16980599003) (lf 16980599003)) (lf 927853684363739212))) (node (node (node (lf 11476770955) (lf 8043708236831480463376) (lf 11476770955) (lf 11476770955)) (node (lf 102816351084699) (lf 9298140911126400680014) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 972875385442861068) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195149)) (node (node (lf 696345) (lf 119852807913496) (lf 696345) (lf 696345)) (node (lf 113812943986823) (lf 122606687420454) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 7969939287029645459494) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 1564827) (lf 1116998268757737516) (lf 1564827) (lf 1564827)) (node (lf 51132458688525) (lf 134153707708486) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 134154915561560) (lf 139104933028083) (lf 139104933028083)) (lf 131952334995480)) (node (node (lf 1433647) (lf 900825484228100160) (lf 1433647) (lf 1433647)) (node (lf 6241853525) (lf 16376021000) (lf 6241853525) (lf 6241853525)) (node (lf 139105067049149) (lf 7969885260326791331908) (lf 139105067049149) (lf 139105067049149)) (lf 783705503086870544))) (node (node (node (lf 9887797121271134789642) (lf 918820090991050776) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 532543) (lf 105014769303560) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 103363489103884) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 1269787) (lf 963856087935975452) (lf 1269787) (lf 1269787)) (node (lf 7047028807) (lf 108864470401094) (lf 7047028807) (lf 7047028807)) (node (lf 7315742795) (lf 101166479147050) (lf 7315742795) (lf 7315742795)) (lf 3260777)) (node (node (lf 532513) (lf 113255335444524) (lf 532513) (lf 532513)) (node (lf 120960038027460) (lf 1004423677678944344) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130775) (lf 972885284000301124) (lf 16712130775) (lf 16712130775)) (lf 112161125400620)) (node (node (lf 1433745) (lf 9298239982621621616704) (lf 1433745) (lf 1433745)) (node (lf 118211661586583) (lf 16376102920) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105591) (lf 1098997069488259140) (lf 2105591) (lf 2105591)) (lf 7600761199080276983824)))) (node (node (node (node (lf 13221601413) (lf 783705505637187600) (lf 13221601413) (lf 13221601413)) (node (lf 101717107957927) (lf 9298122893429356281928) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865737) (lf 134154512121864) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056889) (lf 1098997069890912330) (lf 1056889) (lf 1056889))) (node (node (lf 9731956871) (lf 1080966172666970136) (lf 9731956871) (lf 9731956871)) (node (lf 565315) (lf 16376389640) (lf 565315) (lf 565315)) (node (lf 876645) (lf 972854492306014220) (lf 876645) (lf 876645)) (lf 3391803)) (node (node (lf 103914386186381) (lf 918820091528314908) (lf 103914386186381) (lf 103914386186381)) (node (lf 14497161412) (lf 122610311954524) (lf 14497161412) (lf 14497161412)) (node (lf 7584210991) (lf 972870984980430890) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 12282290311) (lf 7600977388355065577518) (lf 12282290311) (lf 12282290311)) (node (lf 925775) (lf 882782497342062600) (lf 925775) (lf 925775)) (node (lf 1153058410315284696) (lf 16376070248) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1135009371618508858))) (node (node (node (lf 1188989885118226438) (lf 8043681215233716191248) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 16711688377) (lf 8855401037858544992332) (lf 16711688377) (lf 16711688377)) (node (lf 51133398278171) (lf 747674510937079820) (lf 51133398278171) (lf 51133398278171)) (node (lf 3227907) (lf 134154914955352) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 112155823800344) (lf 1204243) (lf 1204243)) (node (lf 125907571875973) (lf 134155385012236) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 972875387187691558) (lf 1990819) (lf 1990819)) (lf 3293509)) (node (node (lf 221207) (lf 9150666010240467468316) (lf 221207) (lf 221207)) (node (lf 8634004080183119200394) (lf 1004423676336767044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17181843694) (lf 118759873724504) (lf 17181843694) (lf 17181843694)) (lf 1080953530431176720)) (node (node (lf 129204361715851) (lf 1080963973643927606) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361377491) (lf 891806189405683720) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846250203) (lf 990907379359645778) (lf 16846250203) (lf 16846250203)) (lf 1080977171206242382))) (node (node (node (lf 11476885643) (lf 981863889644453904) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150620029082) (lf 1117010363385823316) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869901) (lf 103366442188812) (lf 6241869901) (lf 6241869901)) (lf 3490065)) (node (node (lf 3691192343) (lf 1080981565829988376) (lf 3691192343) (lf 3691192343)) (node (lf 118211393151111) (lf 105015307223082) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 91266713714726) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 1826967) (lf 109956800512044) (lf 1826967) (lf 1826967)) (node (lf 5167947789) (lf 1004423676739420234) (lf 5167947789) (lf 5167947789)) (node (lf 138555110105330) (lf 16376021100) (lf 138555110105330) (lf 138555110105330)) (lf 864780749122306076)) (node (node (lf 11142328850567594819598) (lf 7600977398250670227520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 118759604551688) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 7969903274725300846660) (lf 139104664395965) (lf 139104664395965)) (lf 900799095143333904))) (node (node (node (lf 112710479093899) (lf 105557411594264) (lf 112710479093899) (lf 112710479093899)) (node (lf 1581247) (lf 12819333128) (lf 1581247) (lf 1581247)) (node (lf 51132995575837) (lf 7969876222341210996748) (lf 51132995575837) (lf 51132995575837)) (lf 3211559)) (node (node (lf 6107389979) (lf 1134992876326191132) (lf 6107389979) (lf 6107389979)) (node (lf 5973286981) (lf 120959098306652) (lf 5973286981) (lf 5973286981)) (node (lf 16040943787) (lf 972880885014265898) (lf 16040943787) (lf 16040943787)) (lf 3195245)) (node (node (lf 105563922071696) (lf 117653516222508) (lf 105563922071696) (lf 105563922071696)) (node (lf 990904631520952460) (lf 134155385634904) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 134153573433412) (lf 16577781975) (lf 16577781975)) (lf 119857706909740)) (node (node (lf 1974465) (lf 8043699260418551283784) (lf 1974465) (lf 1974465)) (node (lf 9076798002144061571222) (lf 990899676335603720) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056439) (lf 107759388131396) (lf 2056439) (lf 2056439)) (lf 9150287701274697891856))))))
set_option maxRecDepth 524288 in
private def p28707 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92a194c2a306513cde0c18f369e6705dc7994f2b85023caa740c4931d013c2e13f8f0a9d0f0a9c7434f1583063c52786c2811e193bf60428efc9e83189c1474ec585563b12763c2ab1d8d0f362a983cc9d730aac75c4e85830a3a1275ac2791d693aae1508eaa9d13007c74442c7854e0b1a735c4851cd507ce14281f28387060c0e141c78306071a0e2c1830389392e1558e4a88a3124c22842c3854e0b0a1a1c2ab06850cf6155833c86770aac19d4391892e0e421c7c497071d0e5624b839484630a0c1184235850608d211bc283046d0f1615683c484c70a04131425d8502097212dc28104b506960c081a48393060c0e44e6780b6399a106c185041908460c28210878f0ab41e342e785520b9a201c4950805100624a840087ff12541ff422f850608ba119c283046508560c28214841f06141074213830a084a0e5c18303950ba615482e885cb0aa417242e185520b82171c2a905c50cfe155833e86830aac1a043cb855a0f2a1fdc49507f50ff624a83fc853b09fc14e4f3f8a4e39a222cc49308b11156249845488a7124c22944578926115a730c2ab1cc13cd61548f349e230ab47884efb83063bea741c4951d053ab60c28eac8d930a0c364466d8cda051a79ec4731d6d3cee25a855c8d331a6436ac6e70da91a5e38886969e7300b40b24f3783c6016c0e344e589ca168279ac03509ce0ba2054c0a9014a007215bc29f056d3cce313849a9d830e9c7604f31931e0e7c4bd43c9855a0f22797c4751d6d3cb609d83e69d6f05dc75b4f2b8b720972794c5250a461302793c6e30e1f1c443874f2582d611d424d4f2386a20dac64b4f219bee0f446f74f1f9bfa3c761ea8e309e3717dc2ff85e08793154c1e44f19892a15fc16c840099b333641ea8cd49e2f2dcc1ea8b489b87370c1ea8db08793032c1e44eb78c4e126c75b828c9e2b0aac28284c09d0f007c743425f8502097a165c36f05953c4e24a84329e23124c24a83c49e1f139427086109e1b16e412f4c1b9e1a306c1e88c209e1b0f5c1e98c189d6318ac7584f0b8c5a0a72784c2ad07913c1e26c802909da3c160208f038df2194636e86509e0302540ef4efd82f209a42438efc84c30a041304eff850216e41304efd820e04ca77dc50500c6072277cc6150b993bb67768ef29def131c276452d8a6214b426042b3853e0aca779c04b0371375e7798df305fa375a779c30905e6383a778cef11de632041a88ca69de73bc4779834f19093bd618484c7056d3bce1aa8ef1992a32441b38c7c9bc30d7c1a68de09ddf13e40258ed703723bb634286549dd72ee40798cf09dd317fc2fa85a69dcf185c2e6435786ae0d4c6fd46bf8dba1afa330c6dd0cc13b962ef855e9dc71b04331c6a90cc53b8661683d3183d3b7e20d849a9dbb18b42f34edb8c320a3a145c61b05153b6614f835d09960ad276bc04b1d393b5634286729da73af431486109da30aa424b849505d106de02881b69d9f028c05e4ecd899a380a1e6c0cb0799086e13d821a9d97193435d4ec9880e104445f428f84ee0a3a104c01d1cda08241194ec780b20cf2762c109020a0cf2761c4951cde007408181649d830ec41cf88469d7f1aac347c7250d1d053e0a78161017919a6370871f0cd13af62da85b30981024627e8534811b023400480909d7716dc24285e68727125c05683929d7301641a04eb78d661b9637386e4851f05dc1474eb58b6203fc1244eb385021704758c5230c213abe24982810b861842756c5530196084209bc543098215d42b04135826a052409b4eab89ba00ac1684ea983123a9e01f87198cea193638c864c8b5316e430845a58b5217dc2d24ea58c561782746ce8d1b293a8e38086769d4316dc2f04e9f8a7a0eca320c6770c82196474ec3651d3702d403a4e9989ee146274ac25302c93a4e35e87018e161c02747c53d09d53a366c98e93098606247468d93096212b40e78cf11ad207241268d349d1b13446bb829f1b26130c74a8e8d1d1e0ad2746cd931d1a130c322c6bf0c8a3a5e33c81889d2b0d441b58d8700b2319a749c6790c8a1afc2688d77053e130c749835d05693a4e2688e8f1aed1b262c180ef046518e636486391d2319cc0c44e8f86023642746c1cf03a633c402b8c669d171b2438b86729d1312f42578e8786ea0b2a742c5510b86084a741c58301de0ffa163c01f058d3a062db84549cff015c0444e7d85561414031833e9ceb128c275467d80ae07840e345eb9cea19f21c9c53307250e5e24b8533072d0b1615382c48bd317a42fa85ea8d07125c1c946498c921a0a73dc7170d9139e615382ca8d8718e43614e778d8639d638b86f09ce70a9c73946858e2e1a12365c6c50d951bce26c82ce8c7b18f437946c58c7a1b12164c2a7059119fe38c867e9ce713441654e718e2e19f2737c0e901da0072736c0eb01ce0072735c5b702121152734c49306560e4a0a2c145028216bc12585cf0acb1a74392871a851b09dc146455f8aca12bc2af4e67830207b40e14e65883a106c20388e09cc7052c0a981329483231c2088a409cc3041408483409cbf0dac6d24e5d843e090272dce591b520c2c6d64e5986060c045f94e57830212d410381a49cab35b429e8d6e9ca70ec441b4e5187522102727c02d00620592725c01f1c9539367268ca106d238e2726c36b06ce3272725c3710595) (ReplayFast.packedGroup 6 0x3c342f385f9072a0b4c43383cd10c611741db8dbe8f9f1f347c682451fd23f447b686b1015a208428f83b102aa024c24388690f9e209c1348fe28f9f06b42d880ff03ba1a4434f824a8f9b3e341228fe91fa23db424386b110da29b40ba87cd02aa02b44da8fe304d209ac4e88fd913e91f367c682451fd23f447b68a6d10da121c3588fe50f9a0e041be832f14ce269422e8fe705a60c4c53584071f5a30823e6c1751eda29b43e787cd090e01fc04389a507263f9c1b8832d05ae0b4c00e8a6b0206270c2dc82691e1a3b74102824111ce10442198d6893873f9c1698a6b059a14cc0e481f503e627d40cc831f13860a2420289a981ca15c47b786ae934b05d44da89cd1f1e27447ec89f502f609ac7858edd047216cc1078fde848b3e340bc82450f9a1f3c4c78fed092e028c0fb81fd136a3eac4fa8067010a020403d8177148e27347c789d1035a3f641448a6d0d5a1214084868b03aa0d8457481651cda090467942459352028c0fb81fd1f56021403d83a7134a27944b9851f02ee27347c789c9035a0a24355868f0d3a07740a08244939b071c2958fa693533fb47c68fe902f23cc41d3839f1466021477e80bd03ee273404981fd135206b44f6851f1fd607727f6cf8d1fd205e44c78a590732291c0428efd03ee274405e89b5035a024c0fe8f8113ea3fae34781770d560a227f4cfe910da0e8452c4fe987620e7c42d4fe78a6602b41ca46b18d62263a7f2cfe510da0eac4214fe587620eb45124f4b814e3d2a7f1c14d02613efe0728fbe9fc306b47ad4fdf931e26d44e88fdd835a33927d8c24b1f620a327edc1771fb306b42d880ff0512092c7d8c69f0d5920861d888208d630ec440a468d9f620ad2344c51f035a0754344868d0d1e1ac40ee813d1ddd3e361008f8c9faf3afc0ee4f8f84d23e3a7c6c62b03f207fc7eb8833102a20840bb8fa310b6026c1cc884f090e14fc30085e704d20a244138f8d0d553f5e1d083a903fe07e43158fd91fb63f7c7eb8fdd0b7209a42f384870e0e28ca7efc70713d93f7638389cc9fb71c1c4d44fd98e0e25ea7ebc09502ea18ac0d682890d561a3c0ee851d0a7d3db62408f6c941b283442d839d108528361d683a114193f561cc83a9074a20e27e8cfd110da0e9c4274fd3820e3c327e8c3a90762291a7e7c5491f113f362a485609f7b3ef40898f5d04c13f167e2810d04193f2e01381969f8b3ab47e2820e9f93140c0e44fc784263a142a984549f8b154422a4fc188e605c47e04fc381de10027e0c41d0e2f126c38b85cc828b06b40a24fbf8ae2086a7dec3330222115a7ddc32b0bea17e47dcc45702aa1a0a7dbc15508ad3ed631e84a89f6719743604fb189da3ebe31e86ba9f5b02d464e4fab82f23b3a799c41d1e653ea638b849a9f4f14143414fa589c60b9a7a7c5b71e9d3e8e31587069f430b5c1c84f9f895a12e42b04f5d838e070c2828f5c9f3b0b5c1ca4f9b8bce3e66300853e8db31b643704f97851a047433586b29f2b02047614f938206041400e4f91845208427c7c1071dfd3e360d6868f1f013e2e1bf8f8989a215827c3c5f70bfe179a7c2c0770a3619743824f838af618422a6c54d0c213e0629081dc9eff18f433a4f7d8b8209827bdc0f90b5e092a7bcc4d105913dde30d8f75851a173c7b9c6eb0d593dc60d6824a9edf1b4c1f44f6d8b6e3dae0848f4e9ed305e40428ece9ecf18f437f4f65803e0b127b1c5c308b13d862b880e507d13d7e190837c841716f4085820b04c53d7608984569eb703fc2d8824a989b31340e98d209eb30cac22945298a5214fa7abc10908ad3d5627382e69ea7055405e4f518d521c827a7c32b08ad3d36751851a9e970cbc0324f4986560e4a0a2c5af0b9e051438d868f03b93d1e08985c308ad3d1616983909e0f0b4c1ca860708013c060b48eef8c4a0a3276fc51d03b93b5e32f86b28cd319a408e4eb180b2023a394c5b708ad1c9e31b86b88ccb199435947258a42077a38fc5ad08851c7624d85cf0e2f1bac3704711810a04ba385c38106f60cac24646678c86199a338c1470ce11c2629383948e0f149c29f46f385a61002377c0cb0aa6084a104c28304111bb617e8f068dcf187c76f435786b20d5a36ec1d11ddd0b2e2da8eb085570aac16546db84fa3c02145c277051506de27d81b68d6f074476b467d85421bca168c1830cf9077613e81dc84f70a84168421d84f608720efc27d03bd076613e81d8864f0a8c193421984f60862123c279048d076e13e81da851309dc14442b5853e0ad2158c29f05610ae614f82b8859f0a8416743bd854a0ef235ac6b70d691a9e35b86a68d371adc34d41478dce051a368c6e70da119ae373866a8d531b9c36d465f8dce197a332c6e70cc9001635480048cf71aa433d465d8d521972329c6a90ca5190e36e86428d9b1b74366465b8dba196a349c7090d251a36384868c8da71c4436946eb8e3e1c7236cc71f0db11a7e38f869e8d171c7c34546d78e4a1b5a34ec7250d391a56392869482031c1c08046598e161962337c7170cdd18de38b86368d9f1c5c36745f38e5217ca338c7270be512a637684a88cdf1bac25446678dde12a20a3c671028d191e33781468203199c08040058c8e0012321c643000918fe31f80048c7718ec00246378c6e00127a1c3810681091613c8244849309e4124424b84f2)) (q (ReplayFast.packedGroup 6 0x73c80884cf15fe0d9c5b8c64505712bce0d98af296c303cc0204b538b36157a38ac6b50e292d06120858709d92c0e310858b15f71c5457bc6b505192b8e310828c9587045c1364ab7825609b2551c4ad1605192632486c094e339c40ca41b3a04206cc5388b8c950f002c00a808a950713e428c4a79801e022a53bc00b002a023a538c2810506400a4c9c02700811ade31c81cb831606a20d9cb47053e18e426d900b05020a0c142820d041e00542a084b90a92072c5778b7107aa1adc0c48301056e1ae433781b10366264a35bc29f0ce619bc27c8b908c7318e45619035160d19f6187867c8c7329dc1908a790c72074c0e78aa28c7329dc53c901f0c721324561901d031219d431e8aa9150e19d431e86790cb618e42648ac3203a14f45548a710d6e2b8a53cd01f14f22b0c1b88a83039e40d456f4a838c7213240c48ab7150529de561901d14ee40d457b4ae59d46146253bc639099229e41a28ac315521bc43618a771ece13dc81a8afa94ef18e417b84d91586073c53b901915ca19060148640966f1464382d0290e092aa626c853d05ee13aa538c63909922b0c80e8aa914e240fa576c03f1e0613aa541ca830c722b0c80e8b3709b2132417e8029204e062255bc639099229e41a28ac3203a19e435f902f056919061c282ce8c732e245618639039e410231cca95208a18e45a08645156d18e67f88641208a2b0c80e8b5314f20d141b88b61070a40f45768051039e18e41935045899a2e22320c6411711410680c8aeca0770e140268326956f29e41a2903a8c832adc54a81d320822d840268641208540ee81d82b4a087074c2668188a0832adc0e984cd152a407c57681890096190274ec65b1d393fc627c84f715da407c5b04aad8c1e17f47f84aa39546407c556503f89b213aa81ed01915853d9e26284d905ee14f42758f670a3129c653882fd15511b2e36583268d0f1a1c32d8ada8cfb00a426c867ca0772b0c80e830905e62d4a81cc5471e1140de25c81caa0470adc765803ea0330a04141828514fb071480c81c294f329f453c90218992133c5a04a7994fa29e45614ed986123bda5abc02900812c0e25c855c8c87012c3214a7996064074140828516ae2d1c81a8b07204612cc53c8189039e408253cced914f1408e1408283050a06940078a791db206240e79022a06b0a0414182852067083c10684b5206300440d24b4785020a0c5a3900315e92d5e140828315ee400c5ab502f85e20c245434b0385020a0c5c69003160540b60258074a05718f427550298cf6062253bc6050502183c141828514ee12cc28381a5001e070a53bc281050a073c0e28a769db30bf433c86bf1db1409e33986790cea1b0c328863d0cfb19f401f83a309d5407e14082851627141403181ca94fb2b0c1408283050a29f425584af09a20694008821516152ba61a585189483290457488c094fb2c4c56181a714f929061ef840f14812c4e80f8ac3203a0a04307816105060a1473c80070012002c00f81a5072a053c25984b5067e08545528afb034e05843078395162602d41c28846a03f407c561486790ce10443f650258e320622811c1c315bd40860e28adea03f4074140860f02c20a0c14283951cf2001c004800b003e069425984b5067e0854552834d15f5190e3218678a03b0a0c142901b89ce00d40d250198966003c0d250178ce619e433b8e7b0cb61c0419380750746146280ac5870871404e02686790cb601da808c12b050209fc2ef8270a01f1344743500d8a8e156a805c2810506402606585530429401e00f8e788a2f1c0428b4fff9ffe01d2802c281050a3fea801c549041d4006140827f04d92b6e025807695872b6c5614fff8cb219da7fec59b0481087634c821c9ff7015c0e14ff98b0e09027fbc2fd09b23fd6014827a9fe70bc426c8ef69fe314fc142827f04052b6e1408283041e152456d484190820ec41cf8838908321041d08a0a9fdf12d41728fed8786100a2a6c5510a993fae2d785ce9fcb02140bc81329fbf009c0208ecb05653f6608985c308a91c5e30c87169fa3027404f801c9daf3b5c1464fad81f216bc1244fa78b0208da10ec57101ca08727bdc1ad1ef53e761cf88849f23133c15b4f8d87560e744974f6f873e2462334c16b01f6118c334849a93db27b446d841911713cc64708a1c9dfb3bf44c6846311fd3bf6230847b11f1238621388e09dcf14342e84e4d81de100a07ac17101e928767268a1d085222ca726c40f082222e2470c425081a23826f0c56d0b1536fe6f08ef095d310a452040c5819203140b24a6d88ee11e422f893c90fb21f423b847b10ed21f6464847910f929ae7268df093eb109c20e8a1693db109420d88b093a311dc23c8471126d27262d684671dcd270e0b7828a90b70ea41cc885a88d7186c2d6846b1ee921a6140810702c920ce05585271f39209e08382609043042419884568f9f0554166838907ca0ed422947cd88e61d0620e8eb68d63395c7c845b58c4614342d684610b9d09167c682451fa23f947f48f6d0f9a1f3c1d888690e8216d413589c3106516d63e683b1048a3e347e88fe50d623fa43e78741104e3db44348487138620cc0bd8f0b1dba07d411c85b30b6a208410781c51fb9270e4138623134b05dc14686ab0d3a3ad2431c19903e51d067b688690e82121c2dc8269020e) (ReplayFast.packedGroup 6 0x1af635e85158e02145283dc4d909b6414c26c84db1f1a0f4483c4af995f23cd45625079892a125c5688f35169941de24a849705c23b44175802300812a2624a849715123cd453a4acd834e2b32563c495092e2c5479a8ac69557125424b8aaaa0eb39c43254195804e13b42f58194a0e7015c0e350718b363c4a837c6530d8d295e526847314ad41b61a38b5ea0d7087c1075069803e0b22833c493092e0dc47634faf96ca10f45b74a6f94de25024bec3a112f93bde7d78ef6a0cb009c7544a6f88c629ba831c60d02c6418610181a703e5262e231898aa0bf0e145c74e4d898a414c57483850dfa39ec726467f898a19fa813c30905691c0e2628a8b15d21bf43818e7b0cb639341d09026a0bb0f844664b55892a125c014802716aa3cd456c505b8c7a2aa282cc4db09d5415e24a8430a0ab0e145264b4b892a125c26d84d9159e3cd45a54ff38b0e3fca59cc495092e136c26c8acb1e6a2ce25a7c495092e2b4c79a8b4ea0a7125424b8add1e6a2d627f8cad51e6a2d425bcc3a110bd2c862a48ff0952f10745254855816a0e1442a885290f321e45908b7901e62a5a5c7c02b09ba0b3a590cb8f092a10cc2cd8b20a05312bc73c4855892a124c24b8855076e215a301c6030bf6124c1ba8489091604ac2f14937892624dc2318a649faf124c24b8b8b80c614141a14b6d8a92084a5b1c36f20a12d0e05a87f8960b177c2464ab9801e022243ccfd702c605442498b0516da21e455c80bd152e02d43f483b70fc921e65828b6d10f22d8c1ba8b8b07aa2d0a582c49516092e2e30685fb0a7e2e025b1c8791fae12542498b63118622fc1db8b6d160b0f245824b63892612242458b8b0c0617ec8148b4320a22d8c1ac8ab90256403c2f150518926125c19e833b001241062568e78a05340a41a88b62a07b0e641cf88c4a06b22f41d388d09703125c465839f11b121e643c8b810926118481e48e5849a09ba43ccb81092621e481a88e490f33f5c8208b81209e2c148268b6d07a6411443c82690a92083c590823d11b541062c3840f2081413e30185fb0bc121e65c08b05209a2db41e9849310f1413624a84931ea9412e0078342a09309341365047846e0902822c6030bf6179a820cf1316f121e646b846310f140f623988d6a06b117446e502f8a92158a7c0c09b1f013f5e24a8497119a3f5c1d082010fcd3f5e24a8497119a0e7c46f4ee39dc6036a290c09b0a423f5a814c493092e3b1c55c836b17153dce0bb86270b5a11841458f730b99405e81280429f1b151c7884f758b0e10ca7b7c59b08653d5615683cc9ea71aec31e867d8d82194c35c86c30cf92aae5558f3515413b5630c85d09d3f24dc74bc46112653a462e1811304c1382630d85ad1ee9325e01a8f54991b11cc3738f270b1530b67c68f6f1225305e31785a68b5318ac2d44bc59f5e13aa5dbc0c51e112e160a48f5290cf10a443346cf80560652250c1cd178906de02684f7202d01c603884a10a82002c76a8c3280e32fdc0388bc7001600245eb824d0426063e25c81c880e301c460b80c100160a945eb8be7039a30cc266818f176e087c10682431709063e26681cd009a3a4427d86850c6e19bc0c781b680e301c41a2836f186630b40e984cd17ee2f5c3678adb8cb63a5a367c11b15b62f1c366c24d1df5190e317859f094b181c29f43bd852209ba1d9c4c903110b0621488be832f14141a0407180720b0c6198c3103a60d940388c270626303c2628aa91efe0622038c3d112d900e600f800b098612bc26882c1057e065c01c8c331daa2eb201cc0070012190c01c8caf098612b403881890cea18f425584a500e2062433986c30cf2194433a863d0cfa323417383df0cee1c0436780c1077a10ec1a08ae9192d01c60e78c5318f607241268c5c8073190c25684c3076601c40c486790ca2196c18780b5008600fc000803880e300240e68dd51a5e07241268d5e8073035401c807087670f4432180c1098612ac15281d3031219cc33a86c30c7a3a7c1d984d905fa00a456f827b0c6e161c1ef804d086a387a1d9c1d3031219dc38086790d9a001c5748e0905ca0d9418780b50a7a0e0c1d94e9f8986074c0c486790d9a02d42568009067e0e0c1b2830f1d3d409e026835900e9408621c900b0c5e184280fc4890212124280ec489092240460848458a01710e42bb843095d313dc29e8ae8832f065c321500189b6009c0ca4ff1849a084a726c04d09ee39327b3c4d905fa00a4167464189b20bf43204ef389f207447794e8f8b72178a31dc4db1f95065e25784c3001618ec5d6819718b92b7e26c82fd09d9065e6378197195d1296252867f861e3a3a0cbc211042631ec10b821f049a310c62984db004e073c0cb8adf031118ee06084af00160a947b38c331b42357c10882131baa085c10f824d19c634bc26d80270096065c33f863a9ecf074c1b2896c9dab074c5eb8bf70426090c1268b85178d39361ac83269617087c1084643895e130c15280c11c9232b461881d300162c2c6ae8dd31b3e087c1098ce1049a009c696864303112e1627c81891daa3bca585c2111ab92bd62c18e4c95bf19fc33a4aa58e2a162a0d9c1b315ea2bcc0d98adf15492c1e2cd8ee495bf2b7c141827f07b60f64800812b170a2dd47fe86b695ff05a47cb4adfa00a2b7c5858aff160d2e26267818895ff))) (q (q (ReplayFast.packedGroup 6 0x9d285cc45b070142de1ba82c4a113015484450b582560dda859ca390a1a28f2858c50d0a1e2812850d0a111ce107453350af93c60e644f550ad8226098a855cecb008542a60139062a14f136c80090a58bd613aa42cc85907322132851c3a113d54286214841b11b1427e2b78a08a13b303c61882f11809426e01983f305cd27d6127821293db27d44f650998d2e086a84bc64b007d425621483baa127035c41750918c2a162a338c56f01be19c2847c59b09a52ae60038ab8a11b103c444508b911a10444c45089823e0222843c055023e023a842c0292045420e095808c9bb70bf41848ddaa1033c0c01f507f802a022283dc0d711e941e62cd8438a0ef0e844bc5063807e416e76582b4a0af1afc64641ef83de14d2639cc7306a231c282ac35318f1414e02b808aa04f380c7148353195d3fce1108fef818608427f6c3091f87009c8008fc1a0ea00fa7dec17902593ebe5e282b49f2f39c410b81929ed7017c0e34f4383de07125dbcf8d176d06de1a581b6897b13f47a14209897a08225b4c57b16d12b2e0b98aca9413185450446b180621ac2773c6171dcd3d4e30c8fc09e9f170c7de4a8b818e2a2a484c16b121115c6231857087c3131c1f045a9850216a2554c4c515512ba62628ae893eb10a44fa4f33899e0ad2567c0eb159d3c4e2bd8fec9043120c4104f1182d20a2a77ac4811e9d3b962418f6a9cd70a7c77a4ad7892639aa002c00515ad3b460c281831c9b09bc6ecc2751baf041c1314c8d898e409a605c01f06e23ac2603c30707b20ada5c9c44506812da625f84bd1cde007416d840096af11747994b4f865e029c1c84b4b8b063f0a504c41b1919086e2b7821a90af215c41f83a11411210657c88409687042422a4857875a0e7442b45558c0e18042aa8f2896732ce418782f7180d2ce670582f918392c962dd8b24965300cc17142ed9bae30241768bfc964f054c0a5812e964b04241df848308a92c6600880e91fdd2c2e27e834295f30eb41d5839d10b12b7626f82e495b3183c303849501da100456ac02f02c92b4e1d283ad073a211a568c3ad07560e944264acf833e08d2566c419084e232a565c2891d7e1b6a563c179013e0592562cac715962b1417b8c0095972b2c563c303158d2b2e5628bf8958f0c3c17c8dd8958b0c041768c0a9543409401e4a8b82b2055c53ac54d0425292e24b80a302c92426231849a8953103c25448a79212036406988a6921321cc06b8908937714140318487090a0d02381c52b09811b460b586271f2d1b1e02b81c88d8b17e430085e08cdf18a42cf460382f60a722b8c0fb02d60472254c61f1bc10f8617882b687bb0d945c143cd89a2401a191c549161508762a4855c81a30c8c0688005034e2c42068ca890c1a17ec24b83cd05fa00a4068821d098a14fc554853d0df2293c32883a1007d08761e684d11f1a0344544800502c605440ac83dd017a0f841c284a916c604bc55d821d170512a60d38b1687c30bf425384971ece214c36183b10de2132427543dd8926125c743906717062d947d79054879b2a240688a9b20fa14f40b18151092e293c1c283a11516218483380bc86470c8c54482f1098e034415b8f5315350eee30f8668864b293c1d0886086472a2417884c701a20adc82d86ba800b0344544800515960bc426382b70d7618f41918ad31fe63c4a072c24d04e500160728ad107ba03445448a75064a2b3c00284c515b10c9653a816302a205645b1906715aa04bc55080bd043b046c5a1400580520a8425384950926125c1c28a4b149a3d9c1dd86c70d8a001419284a881cb03441918a8902be12543048493092e0ab41da83cd046e3c441e384b9002a0d0c5678385149626ec2b880e5043a0f9a1eec4950926030456882ad079a2b121dcd00f0c050c8e56c80d11512125456e8f8d15a241f41f0853d14b9034606883231f1a0ee459d8b1107a241c459e43b99f1a0f641ed83d516d22dac5948b0716310c8e068849509263c5c15683cd161909ee18c843081a303442578f1109a22be43018b6316ce2afc5c981d31c9903465448ac71d0e2d8c0688a731536074c38140d196c60abc01482fd08b60a8425384c901ae2d5c376864b0ca6161c36186fb1ece09ec275840b0ada1874068858b0c6e1c4c36883dd077219bc1918b671dca2c9a563cac7159a2be459283d320e22c62592cac715f241c458f4af9970e0f4c5b94acd854e125424983cd1f1a2c32563cac71f1a2e1c1eb8b7e958f2b1c564c3d707a62da2563cb6b07a22dda560c0f31161179613485e495570c4c82b4a8995122d3c8299071158d2a2624a849715562b1c5448b2495570f4483f4a899512069c18884c9094e2aac275853d15b12aae54480f315f2413483c80c105220c4437c86610ca2036c0218117016209b4126907d20c5129e26d84d91512136426d8af909b2136c56384d909b6414c2a484db09b2413483c80c1210203cc25384d5092a125c5668f351da241dc59c8ac9004600443258aab0c6e084c025824d15812ce626d84d9209a41e4060908101e641ec25384d5092a125c79a8ed120ee2b2401180110c96194c31b82130d82093477a8ac1167201448338b4aa103136426d908120a52be624a849715f1420626c84db169e41c426c84db158d41fe8298f8d20f12c965928f35159141f630685fb0a7d) (ReplayFast.packedGroup 6 0xe7c4b84de5a35232aa64acc95069a0d7c6f24c95990a0d1c64a4c4783a6073c6235139a2723a0a8ebc3ab074a0e745184a51873e294421488caa3ab0b4c5a551d387b23c821cdc39b140d47461ea8e329a430cdc2454c4d989a34828e7c41b11a5436686c88d9080e237a86cc41d21b107be27081ee882b073c67a440988121054210897ea39b25948e5c39f12b947264af8887082a25fa67bcc6d039a33da5cbc1d3172d348669081cd1941323e1b2834b191d471e1b7914ca38b2f7c1878d90a38744c445b518786120bcc70b4fc1a30e2802718c3d107ae38c2333c0271f8100ae0158666a383260c1cf8976a37f28e41cf8a2aa37b0dd42f051bb8bc6403c2f351b98c0217e474385e0a36f13247244c15868e0d7460a51b5899213342678dfea36730141ea8c1ea36328541cf8a06a35b46b43d7841d0e9d2a860138aa0a31b46348d7c3a507561eea8afc52b1d7227c2505c3991415280e8af8a02a35b1ebc3d08f2f0ec145a68b48bbd06022f0a8b4c30f22d146ae8d58bf306022fa28d5c30f060636b23aace650ea92e5e0e78b96a353073469544a189422eaa626c1cf1899469e71e830f18491f161c380908eab1d543e250aba1560ad279cc1851e713d360e98f4ca2df154c8b74aa98d861bc45544bb9839e2ee2676c1cf19d946962318a36a3470e9c1cc892ea34331b41a68d8ca33f074c6ce519d947211d4492519b8a7a46660e98c76a32f31e40e68d048eab10a43aa458d8c42163414651958a1e1a228c9c00d002e023a8c8c1ad1f01463e30384df222645428c6c7ad074e1eca85fc60f0c1a42fa8c5c4cf2151462626790bca30f0e7c4fc5185830206a28b4c3031a1527568b483ab073e27528b4c9d9073a27aa52fca5f075645a28c1c085090e2e147f24a5f93c60e944ec48db94be104446d518186560e428bfc429083644f28bec07d010639b2745c1cd1d1545ee1878ba4a2cf052c0ad80bca2bf10a445650d3863236ae8af831e948f291c1ad83491b49291e6db83471b552436300810b22ce098a353c90d148d1a6e26f90d28be709e42b785f30d361a9c778c21b027e09226dfc41b08e61c5a1abcef11b7e0d5c1b683691bc9270e2c689c291c323841764715874227522c6c7150b1945e638a9090a2ef1bbc57a4f199e3213028bac2d3080545ce6b08d6f06a23592331c6630df545c630a817305161c546f05105a20a424279cd1670039383e307860d1c1e3ce40d2516f81960f2a41bcfd515a620da01bc2df006d40968128040a2db0e7442e516b85ae00da898c3ab226145a61d389d2a2cf183c30680c321a1459621c8e8ca2c70fac18c516189be0ba28afc2d3086545762a4821093e3028c1c8490d874e0e7c5194669921a19a44f8515b813e00da8acc56d1549383e018913e9813383c18782f71811383e61182f91c1d455e0bb816b02e221ca8aac46308ea284a8a8c4df05c117b62559150855b0ab42f651538c4a2892857d0af073e0e9c4ef5151895a14d28a7c4cb20c544fe30786010c1a17e489f514d89fa0cfa8a5c05500a605928a4c01f01113a56307860d226a43fc74a5147818e093c1065145805e0b928a1c4ff038d450602f8164a27f3c3c0d2513d881e235289dc007001e023a00dc01b0032082c794513981de444411b51378c2a10a423b849aa22f187c88b513589fe0712899c6d50d6544c61cf88aea25f18042fc85e2a25b4264895c6af1e81426606f9098a253061411b5127883a10644405125875a4422891c01305c9448625a84b90a69447e24386c49ed709747b5825ea21f438447a50d5a23e08da552caa51385223688790d51119447e0a98262a23b0b4c1fd511b83020614118511989fe41ca88bd10709353a9e75383b28e0714bc381511581de445457a4409910e102444450559b7641546d7441f883e259c44684211309107e20f842b0846257a20fc881083e221a88ac553046d444e1ff83fb01da0b92156c2ad05520fea888c185055a154c260510f8836435444347498e8e1d2426047858f061e14260510d8242023a4c4c5b101fe110a209c989082610244c2498992fe107c4c4507ba0f6221c06c88708bdb39bc200458f8a8e15822c6c58f0bda1632885c0af02c94426406839d1011441e37186e10e1e1bac2c591058bde3be2881c2690bc544061b68c7ea1bf100486f83faa1ff016c0e3466d8d3e19b287ec70f0dd6439a7a9c171141217bc7a950fb890e179a87cc1090906115a87bc4851ead20761cc881ca1eb09340e2499f87420ea44cf45d18c3e144c23b85d0a1e701ac47750f181de08da7d4cfa91da943be6ae8d4f05fa2f5a876c0d301ae24d283dc0d320f543ae1d8839f101943a60148ff720df41bc01f50e78b9617bc2c550e584ce084a871c61908e6126a525c1791495438623d8eb6a1bf03a41e550dd820a04ba52cc0df0435291e52c8399148d0fa62b683e8a1b73cd418c50d988222972840c029210240fa86bc25702c9435620e84291309434e1698534a1a3031c0b250cf8226042c1e550cd87660bf40148ea68d9f1bc473886cea19703bc11a50c9860630ba538ca710ce5431e6178dff05e63852862c6010bf2430e13485e68a2f145c33b46cf89ba1b3a860c429211527d606389f4a17f03141e550bd8c8a3cca745cadb205901e656d807886533a2c19450bb8256)) (q (ReplayFast.packedGroup 6 0x458201cc2c500720b0a81ec0a3242540d62438380a00b160c8784ef786123bdc6464ef3888a45ba343c6871de53fc616992109faf17041314fb389ce069c36481a49f5b43cc4044f859e0613b25bdc0630a0a071a5bac54b07952d762688562965711141e54b13a2ee1b22573c62d04d643ea561c1c3014e4802558c4ad0972158a28dcb1316ea2dec5958ac31562401457381cf099a3ecc140827f04de171c0c486770e020d8428d4b1395862ac4595812b1f592b0e5bd8ac303a62c4c573804b16ba19e432d836500ed2d768218b7a96272dec0e984cd1f662b0c5958281050a09fc5898b5d04de01341ac85c71f092b0e595828104fe2b0a7d9c281050a13e427b8ae716262d727d6c27f050209b45954fa98262403c0964f838a8e158a778c4b907953a6e24a8f829c57153410a4ded81de160c0cc82369a1b05e40984c8f81463c1c1699167062e0dc44f84c85a07a40d2624c61b01f611bc57f4b878b723b725c1c2d313e12dde184902296d712ac25a856296bf18c49114b5196a207f43f24b5183fe0ec446c4b3f8386016c8a04b2f847615e42d34b21a2de2bd258fc36306c23212580c35f06ca37fa575c35f056a3ecc03945cb86ba172a572cc8f19420d3470e4adf8a1e144c5344ab583064772549c62f047a169a538c28301ce4344393c5790465198e7c9812c8c7f312468681cd190917ce2668ae52085172e1af835b194d16262c48df507aa38aa2c4c3d907a237b229cc91f08f628f21a9c04b0c6d0a9643c83530a722cfc1d986770e020a948338b5f15d22e0a29cc2a50a72162454945398926125c1a28ec720d90a9654982a5170d0f7605a8e8a854b0a9424a8497004e00a47f842a5956a0f7455a85cb16be3f5c575804b1f1a2dac15285388b972ad4151804d0a7314e41a9863f0cb23a6a2c4c353099e198c85e4353970e172c59f829f099e17cc5498a7116be162455a804d06a614e415a8adf0e4d16265c38a9315be29c42e583770b112b7e01380d08b13172c59f8a7116be2e0c1a885f315262cbc2c48b87229e02c45438b21160129c67eb85888be7172c2f98b3e8cc70c2443c45f3860221e22e5cb871f1a2dac2688b8303a62ad400f85cb16a22a4c30685fb05920c4c29f8b7701e60f445c045cb970e2e0c0e98ab520ce2d7c1c28a931f1a2dac2688b1f0b962ddc2cd8fcd1601172e24a849701e641722c4caeb039e2e0a29cc0c1160241345b542478c360a2c35790fd0d59086e30c8fa8843313241d98f7f15bd03f6538818881c715bc2d786151de21c3438d90910b1217342e583d7098a038c3508fad0492091c07e81cf0be614e426b81890cf219d4330863d01b610ac27540e38b5e1854778871b0b9617342b7870d0b12131484886970432296410d84db01c617cc29c83d708f6109406d866309d53bc634a869d1de1044614285310c210436088810ca46718c42d35231a45e14fa7ccc5f51f3148be317862b0ab548b61f58432a42b10e421982d3242948ae3649229a2de3a0a913c3132439486e1c7921b0d05485690a8394a44b0b4c18c52238476180a19ac5bb09820cd422b521985a64862910c5450a8e2d0a57bc1130b86097a391caf70e451bce2bb842d0de5487e25884bf0ab5487626882c28ccb17e42fb8664821b043400e521b82aa0e2422c521987fa0fec0ad86070729479e8f384c0a42f0e3c1c88607242b056c2014fb7871e0e443008fb69ec7044c7b145bb8b7616fc26052138a4e1a0a908c0a30729483e1f58445172612e41e2520d863a0b0a905c527241318bc29f52078c5e15dc2cf520587124512901c05901153f5602980590d053c6615382bb1e3127e6342804f037203f431b4837906e3f541d089f8a40344d45898682a3ff155c2ac8702a3fb0a0c2bc8610832f018c0cb51f7806a47da8fdc5770b4147e600680170115393e72781a49a13342468582fd177943ce03690f2a3ef139c1724fc984aa3f228fac54d041d152e2a7854b0c2139de73b903e963b0da4646403d819e00f22b2c56504951c962a285430c2104760b38069023917262dc826288cf16b423385c88137026c3924b1b963a2c6c0b251f382ee47b28f8c5750ae61302805d00b0b4147be2bb866585a61bcc0ad839481eb03d43328f40a3db15b458143e981c2105c1f451d1840602b429991d095f7187c57d84a8a3d718a42f051e985a63f9a8f3c017068147962ab866ea3c70fdc01982e6880315dc20051e1896612e48f050df895612bc88990df23c30f2c00882e4a3bf138c30851dd830207ca8e8c3931df607ca171c02f05c5448e0b9828c9bd737e41e98dea9f634744700469f896e448a348c5af027905060d38236827b06b4312851f0d22077409e81411f611a46348868f0d3e1aac12581391ddd03460688878992b0aa464a49f78c4618644fb51db88ea117449d46b181861ac20f7c4ff03dd44562c191149e8713fc7a14b198af62c6287bc5b721ed432e2c190ca9e2703a478948218b7e20827e9c2691fa5430622d8eb6a11b0d941a58c64a117422c860908c992b137c2604c7d992a0d741b2834b18f947668ec835d06ca31828eccd7d06be31b289ec61f093539961a58d7291b7399446d84292279465e6239196910f221c213895e92ff221c208897e9113101c20e88889d630dcc7584c4983a6073c62451a992d6) (ReplayFast.packedGroup 6 0x1cc43c0877f0f0a1d243b780950a3e05b20dacf411d7e077a09ec1b5027a06140c180f91e5618740d6875d002e00343a580670112464c2b28f4103fa1e322b2c185030603e479586b30cd615c43cc85b70902179c3158fbb0f360e7c3c9425b8c3a075c101418d830a060c07c8f2b03fa1cd41d881ff0f3504f60c1856481f318740c28183031a1d1c12d80f9027a3f7423d875c84971cdc1d087a2827b04f43b6861d03ae060c0c69197010a080c07c845b0e8e092c39b846107421e9c3d181090d49092e30e818d0d4606b40c1813d0eda075c8cb808504061d1c07c85af08b63d04355868f0d3a3e047f0824b01ee11cc3de87c10d4b3f8c79f413d8c3a063435181ad0306465c682813d23f11a8e12d874701f211cc3ca40f984b61d1c0c6876d0c3a075c0c180f90d461e34352850d188e144c3cd8791010a1cd475b83a1075a10143c9878f24ea1c1c3cb9271081e1e72352c1851a851a8e0c1861d031a173e0d68565830a339209ec183031a1d1c2898c470a1a021408ec2010f7503e612d8747031a1db430e80170306003407c875f0eba06b42d7813d0ed204749468c46823b16bc30d8feb0aca3dda07cc25b0e8e06343b6861d03061d643c681ad01f23dec68086a50d461a7433586930e36047492887370f521d9c2e747598e8e063430e8f110d561a3c34e8f7b0eb2073c3a38f110d5a1bac76a4767831a060c006903d1d62465a3acc25b0c3a060c6808f810f26341412d8747031a005c0c1800d0a1a311c3cd80891d6240f22e7cf810f45096e0c2818304b6041c0b487470b9e11ec3b345cf830a060c12d81070eb2019c2e7877d0e8e186c07b825d0b5605a457f878304021f2a3c1cf7702de1d122e7c18d0efa1d1c30d81850306096c12e85ab020e05a400b800d0112092462386ad0dd6173c93c876788c21d9a3bec1850306096c083818d0eda005c006875f0efa1cdc044806918a91df63b68747031a061410087a90a1a350a3acc18d0e97060c8cb4747831a18740c281830e8e3f743cf4747830a060c12d81070eb11cae10087d08493186c8918f110e5d06360c681b58e961d6a0c6c76d0f0e1dcc30d90d10ee20a3c355869d0b5e186c3958185030206343b7900524b61df43c18747082e45620c6c61d030a06040c18ce51976350412481b5031a0ecc4fc8672a1a306140c190d0a4b706140c0823d24b51d360bb81710e994a2e65881cf199d1db63b681851a611db611f84b1097e157494547598eb2034c3b6474b81b21dea30ec74b03ee4a4430e83a103f21cfa30ec61d03f21efa94bc41b21c54a562e4826ca52718ac29f52918e961874947c3b1073e1ce26ebc1850306375a55acab50ece11743b24ab588c611d43e047cb8f961da43e88c490f8d1f2e3128ab50eda1f2c07d8afe956b14343ad8c490efd1d5e3b487c301aa1d5a3c5c4bf0962158c2cf4671a00a10d230ec0ad0a662ad20b6c5b101fe05b430e86708e971d2c06b878aa51b080404452518c2e4942945c1851a8905a60898168a51310a488b5287840a098a942c2a7170a02047c952838a664532940c26b1db949fe12f825b24fb140c8395267820e499c13085510bea084411c8602a4f716442cb86108d7b128c35e4d8f87b60f546c7525789b6132427651d38c0e17e42cf4f2187620e9c4054ee381822fe677182b689bb3c848e9925685eb0bb417f82f48057137401542f5861a0bd45fc4169830a060c2e1826282cf05a40b38736a4f311ec2e7527788b2114c2db8490a4eb19943835273a4e62fa417e8daca4e70bcc1788bf28ea32e1409642a7854e1d42931cd93039e33c23a8d2630ea12ee65dc8be4972f18bc2d044a1972e1282689c3091a2549c6318862f040549be2bc8234a4db186424d526b84ca180a934c5790b41409e2b7858a9c470d1c7114f239b5e0d1c6dd4de7a04e3c8c6f38359190d159609c8564855305bc77742a7854e0aa418c49098c3e2422933c26521a149961489196a26f05c489b50e5a1ca3c2a6f4c3d11bd1498e15382a91589369e1e883d91b4d17362d6861b0b9949860348afea4bf0564308525d83a6319a92dc57904614346083825a96e3133c5b84b37a1a235da3d8c4cd166d1d463a880d70f612a4e2bc8a92a0b7416c02052598bfe17d42d1525787aa38b292ac5a124a717fc2f151d3880a474a928c50d1fd5493e0bd826b1e1549360a9814b026138be1ea8e2ea49737340e78d00a493149c1c74397815a0e5a923c4051d6d49160fc81c6a4872db437780c71d01481e2169206a4833d94097493388be11e42388932a47f01841a1510ba296442a322c4cf0c8944e616c85832271086e20e821aa47b0ec43fd421b88e6086a86bc22921ad48ee87680d910f548e631485a6a0ef41dc409523781963a0a91ac0e921e1488e30385f90b4d0ce60538338a403155c2ac84c0a3bb19d4251902a8c8b191415b4b2f8c622cba8bbcdc907b236c28a7c4291d6d450607483fe9d1f18b47474bc5838e070c281825e85630ac426d8bc4a1fb138c2bb82e898770d9461d50fb960243ec65550f386ba43ca87dcb0106ba320a879c34b1bc543c62bb83fe80eb013403a50d186ba364a85ec0a3013a0cfa848c2a905b203a4848481d933e2072848c3ff07861302836c4c709b63eba19cc3390d05419e1d088d0a0bb1bbc364504d8a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x21e418887bf094e12545b0917f1f0924de1da8f8d0ff5057e00a81c882b324dc30485fb0b4212540b1815f02a2056446d8433163524de578860d054a057c24a86090926125c2a4887901a2062c11a820f042200540088b0f0bbe0934570902f095612b426882e906862c445918b15162e0d440e782f1231124b63f3840f0fd924ae32d8072919f2cf41888a848ff7124c24a8b0d1eaa2dca3bcc49509262c247aa8b6e8d3b200423087fa8c1b1de4495869d0c1a4a4c5c0849701a6233c8764923804e2d823bcc9230ef20f3c34e849310f241f453c8b7d0a7a476a3bcc9231f1a1de41ed8b3a8ef3248c268869d125a3e343bc8ac9151a24dc5578371003e2d6c164838506262d3249bc16302a2124c033811b016a02f422e87fa9247248c495c69d148624ac49b4a4388ba124c23a8473127924b652184690926125c23a892c9487124c24b845d125924ae34e849308f63a5a467c39f12551a7634e877908b605640a8812f010a124c22e88cf01ae1fa2467c45d0926125c1d080d7119d1a763bc845b02b205440978085149a29143bc845b02b2054409780851486125c34e8a5304d6295a529c497139727a41d0882e8d3b3d04355869d1d6a272c1d0886504d220924e5ca5304d2272a522c5c70ef2116c0ac8151025e02145224a4d8926125c5bc8a4c94f3034483881ca9303261c2308980931b11cc22e898c9487290c22d81590ef23f94522c497148a11742308a5794a60e844324a458926125c42f83a114ad217e42f847310d5290e22d90448cdb19b47b84779a0fa1de2517c2010ed925fe76488c1083a28d2491c45b209d1de63bc8493092e248c1cf8a2f08ba28aa491c77909262336521845d1471232e465847308ba291244ac8951252118449148cb947a118451b489588c611ec52247d18fa211d48d247d19246117448f4793923a0e7c49247798ef21e4a3dfc02700522a223dbc00714f11e4e1b0834916c91de624984971d8e41443bc8b4506da2a9a3bcc36706d22aea3b1c41b1e491d0e16282c3000e12ac172473f995e0734697473d88220e7c54b473b880a1cec1cf88d92142101c87888de8e77101446584070836233487888d28e731ce4449842913611ce620d841d11291cde0928e7e8e6b1f4407483fc8e630dcc84145218226170c748825f16f63ab47b141678a42059c31985f50c561d9a0b3c70702cd168e2bb85a28e5f0ecc33986750e5b39c431e863b042e2d02290d18501f218740eb82488497401412042498522080a0b3c16704924a3c29081ff049509260b3928f049214861d087be849309240b3861d012a03e429082690e5a1de43c98f41035a1aac3478edf25251cb61d081668a430a1c7cc87668493059c00b800d011209241d087628493060c0c2828701f209d413685c901ee005c25d8169068609241be845b0742189c930877884930ea41d087b682cf059c94781ff0e7d059e0b387370e761d0c39c928f0e7e09240b7872c84931cc439b861b0a421cd47cc8dd682cf1cdc39d87430e7203e430e872f02ce1cc4138816904921cf4355846f189225fc704473b8e7603e462a826b01b21cba62ac739049632dc39a8c550e5932de0bb86270e62148630e81ad0a420a3262ac0f902d209a455a874092ff1a3c0e88f808e23120c0848710911322244bf4ad580662b52623c7a3025d1c460bc8710976f0d0428085e695a733940e78d42954b05ec1358109090a04c24fcc0ab003927de23c8eb6906f05d46df47d187f62d2c2bd82108f972c4c8fb90ca89e3181c2fc85a089df01f405e449d89e2127427747c189be477a3dec40b0ada11741db8f2d0dcd1eee8bc828a854f0a9c90047a9854e479a19ac2a7066916ee15385ba821b0a9c0864663854e198a3d2c2a71f291e8e1538f928f3f0a9c8f8479d854e47fa3cdc2a71e711e66153917c8e070a9c3814555854e15523cbc2a71fa114b6153852c8f2b0a9c7944791854e3b4a3c6c2a71d8504de15381368f0f0a9c75e4785854e39b23c1c2a71cdd0076153801c89830a9c2604781830a0604662477f839e074c61a46d188c61b423beccb7039a310209ec13d06f51dee0ab925e8ee70ba43b8c43306391dbe01a8fb28edb2b4c41b4769885a47ba38dc1e50e351d9e76880f8841312fc104475d82164a1a2b9c57323c91d6631389f68e97015c7e443398a560ce2054c2a703ae187405446158c2a439a3a4c615220d1d1e8af92108e3713fc74a46a585d64492351c61b1549173e17e90e884b7151c5db42098afa08220c6c4e11c1d05b6055916a803312fc00c8f0909ba1eba09ec38109060d0a07cc5cf02da1cc407c83a10ef103e609e8fa301f105b6100813d831a04f40b6825b0d46173c3b98f410d561a743528fe502123ad43bf46a58d4a173e0c1861d0b9e0632351c13d04b6063407c861d097e00642588183001a121c2428e7907961a8c38d81ad19fa0f5467d471b81f204f424386a58f020e9c3bb46a38c3a1f043d28fdb0ef5096e0fe816d827a03e412d862d1d76493c0c6861d030a060c7ee816c831b18740eb86a30d4a063410146a581f218ac09e86a3030606147958771232e47e42438f9a8d4704f407c9183030a060c07c8f2b04021592335c2010f0116de1d3839f0f6d15c605186828acb1e6c1d3879082db187413e84bf096212ec25b823f0472) (ReplayFast.packedGroup 6 0x3cea224c34308920e02606cf291c2a0c3c6064f2985ee0be46174bbf8606462a365c4fb00a20e14365905e93fb073c5df42a1882227f2015c2a100553c9684691a09e2f2e6c0e98be49cbf074c6be4c7398e60d6472f4ec59ade07446754ec388723132129cec305063af41298ec49e2740148fb8b4a9d870a0c0e288790a063b0a529c28314a533de0e98ba494a703bc52986c8988b33dc0e981cf18893c4692e8d929e1f18ac2f14eed82b61a0a76fc57d04653b66126820f09721b1a76ac50709813876260820b0f2d2da65b490911e25170613185bd0b812d4626e8b5085e7353c6a68bd7210a353c6a682f317ad29be1a78e1c927729bc23d84611275366e91b86c88bf717ec6cd4ed38b7a098a765c5ff1d952d665ac88789da313942d0857903491e9603d87a49d7b140c75e4ecb8a0e15f22e1c5c32159169e31885a69d93213c047410b82160594061826296b7003c5ad4ec7899e3532762c1651d87089c2534ebf823e213c467800701153af612a81c4865f0cbc34149e59146279475ac17125113ace876923b11b13ac682e8e829d370fc42194e9787f20e240b24e958712233a73fc00505cd39be0bc812e9cdb17fc12882369cd718343fd4e4fa0620842715c0f317c931262eb8c489c1f40640a690ff09661fea704c57d094d376e12686c89baf375c18c4dd9896a3c226ebc31f085a45826dfc6290f7d1cd675687349b47033400e4d9b8b7a1302697ce9b0afe130268ad00b0871344e16c84e893bf0e844ef421b82e2086a2f7c175106e17bc5044d09a0ea0102682c915143a285c1dd8a1290bf217c22e846110c934060b887dc99fb0a9c27845c18b821302672c20b04c6170c1e24cb7873e214a645c3d5193531562a58c4b818a3c22624c5dd094d2fe6094817e97d73f9c5c54b819b360f6c6bf4b7f87b20f5c6fe492d8f820b922bec5810afa1302433c86712592df661781cf17852de6086845696ef0fc479a4b758972085242ccec110b12dce28084a690b30ea442c4b6f9ce616925b3c2a723712d962c98599094d2d8e6a68bd7061235725adc01501e12d66129816496ab09045a6c5950b3a129a1fcc03307f12d2602d80ae968b1e0c59442f1a18e376c60182f118191bd668486f51a262efa37ac2f105e62f0a28ac5150de92d06037806d0fe92c269398b091b452cfe5f280f31b252cf618c83f3063d2cee18c922d063d2cd602b927f0385022602a8088965b01548864b23831618e40b287850ff52c6e31485e2962f0e744164b1582aa3f8a588c5ff0bea1682587c12702420592001c3d901e6301c5fc86c10006194c5b04b0d85fa420234cc6991ec12c266d9830917d52bf63cf860895e306943fd810722752b862638fae95b7009c26d8aec87cb213c04543e3817602e40b2413f8dc61b7c36986d707c60f942f7813f08852b562688f8295932b2406b80d90fa52b263f280d30ff12b1e776902c957f1e1c2f0495d92ba442255dc0c301e1257635283a112b92ace1278114955f06dc8214aab95b601d2553c57722252a7e0e984f70be50ca627b832886a740b41a98654953715341084a97952e322c0e68d14952f073c0e98c4a938b14041a1444d889a1dea411c8230742271238ac71510512a3e1d6916c951b1bbc7a38f54866704341998064951311ec2308916950b043c085801c87f30fe47d24a8181ce033253dc797017909766ec825c94f305e43084a75816a2fda539c24d0ddd0ae626782b894e302a40f94a6d83c22dea018c031005a059252bc1551d8a3984295839494a7095c0b24a4d8a4e1a0c1c990fe9487017c0b24a3382f6041c132812c92d328cc4b2895b0a1625a2519d0b11402144c5134a11867e0cf428084548b4f15dc21685a6800b001456a47c1800a1f024c9c00524f524de00291f4919f001488548b3800a2dd244ac00521ad21e60028b3e90d300147154111800a044242dc00514e121560028a74909f00148a5454b800a152a392c0050e491fee0028e4e8f7f00148fe4791800a2b1a2d4c0050b511c6600290208a9b00142a64611800a21a2062c00501890b2e00282ca8c1b00147874609800a1e422fdc0051d65129e002861082cb00140b244978726273224ac00515aa0b921f0ca6d11290ee65bd8f46864f128c19342a590b628cc1d0884e82c719d431e903e82b3101c20e88b282a3284420888b081a312d42b0406b808a071a002c06b0c1a0a940688b6316ce0ee455f80050ff6058c0a884970c1202f442a40d180d61c6443c8005126e3c5c1f086bb0c7a2a7c25380d1092a3dd476c400581a224dc0358a4302b2125424b85fb1e6a001443c8609094e2aac38c8f171cd61ae435d8e710c7a18ec76c82910ef3085c7fc45fb80d62d62068c5fb01a118260358a9e8bf701ac2fd84950c12167c46d471980d62d22249c7791f2103465bf806b9486056430682a5160e21e4068806b119e0c141848a8e81a321e42648a430c1a0a942ef8159160e13442b1854915fa1efc53d406b81a221e42498a430c1a0a940ac8b071f1a132438c806b14e62acc0798c070ef33b2c4c9406b899229143bc8a9b0b122df45aa80f316ee3b8c0358fde948b074c1b591888e332a145538b3d168a03cc82187191325124e30682a50926290c2ef812b0919290e5408a43166a056424a8f6f1659290e43c84c90f7f)) (q (ReplayFast.packedGroup 6 0x38e2804c4151b393a4e27c81cf0f61363674982b4963f16e41364ae183f22dea4b5c96b0742202a4a7c94f0742201a1a7c34f163e0d9c842434f9afa36641a78d8c8d7b0ad435e8ae082d705d40b587d299db33b46be4f0593da101418f42c18582107420d88c69ae73c142754215842a40248a04b1f9af20d546b9454b8a960f124efcb1f13bd399600382e682b320ec1d08a0682a305640a845178a2e062259bcb3725190d1e1a38e651af94a368c48d76a50f46246b0488587462212942c8f101b225b28cfd19f18d50b868fb82e0a4f72cac10852798c8a3582939c4d1201949c671c81d31939496627c85f2a0af0a5c75e84a69fdb49648f541bf837e07ca7cecf9d111525ee4bd8814889b11340b24b298a7a1272170d0cb05c22ca427182349be740047f6868100da415a63fc1d318fd29062998a4097fb37cc611830117f937ce18783031be5386e1a88e1a99ff371c0e78cfe948302b40f949c580b22712433c8671481499e25387c10b0949867a3916e9d8b3b1462f4e67852e0a5475e8a7d226a399c253822d16b1497e5958214a4bb0af4041802092f70e844bd525ba49e157a928c057246f07948a152358e0615c2773cf410d5a1bac24c8ee6a45b031c13052019656084a8ffc6310c0547f662f81d31add47e61088ead246947d6381838e927b11d4239893c9bd30f5c1ec8de8a3e7327c0e98e3ca3e346646e851ef9906074c6ff51ed9d6e274a6fdceb713ad37be46880d3185932066e381d318e928b66e3853d1b89172e2e58a2c963f0ea41cc882c90cf0ea44334a2d963e37ec1b28c80933f14fc383914c9037267c40d485d9bde0e7c1d8885c937b037c4de473d873e28b239dd0d90e7a1cea12ac25504dd2e3e3618b8ea3cf036406b8876a3cb413429f51df8442093c0b251c39c92074c65651bb85aa0cb426048a58fba0e844524f3b82a63cea8dcc3931e69048e094812302c946961ce8978a0cf043422c47e38fc60ec483351a1824a047c0b24ecb8c0e3b2a83ecb2108653c7e109912110a937be43783a114b52e4e1cc89789657030c83e431587ee0fbc18a44e98a4a13a220bcdef1e3d104e209841686772dcc19d48b3972612e4595444d889a22ca8c5d15d0a923ebe06380c31f5e083a8c1cb73068143b687688d8a2ff18a42d04e459c8a38028bec8a5073e22a28bcc2a7091945b62b1916ba2421c925b9c4fd16e545861e090f0a2630eac4fd4ec1938a2c2c3df48d1a38644c41ce88d08a0313f42808b4c888b11141e34a319d8221341d08a309f83475c7e0515f8baa44928acc5590c111f8e3f5839f0fc5455628184ff16c9446e88d880e99231f841d888c492c30d941a58c90882f2584440841712cd449e8938b7a9c8b0f6c7224e098506382219ed14d067e0cf42df8b64a297121409a503784ae40dc10a5139865a0ba2893cfe71cf9246e23a8473123544962ff85f50b3d443e88789869e433c844b8511b8762260a889c4c900f1443642483b11471442e75b882ea21324bc1d087fca20f1c0c1ca50e98c020e524bbc80f074225da79dc14b0259000e18380029dc70f54771466381f2198a205c16f0815383e17e8f3a968b07b4707469f8d3e2d12813c621204d13be04e84eea0bf154482f50b7803e42da3b1c61f0ec5439e1008166a1c311141b784ad0682005425783ca8c1b062c306440b881647b286bc26524cd225614188948d0f44e45a541d183a21a1a2f9c1d30be5434620b91f295f705dc57d49df93be20aa863cffb16f618440938376868f0d741a38d8ca16328ac1d08848a1232dfc6fb5081a12242024e8c20102ce2742856cdf506c237c2224c44906f503362a480cca14b10640ac4edf8466446c3c2422f9dbe060411748a19142034c4814def87a60f6c6f7509186b60d846be508d8aa6433c377508586a23622840cd9906ba35e283ec0c702c92c661068b19041d3b563c183fe93a31e5476a492982e2228a29cc9d10a7122ce06288b28a7314e4239847512512b3656688af140e035448942a18542103421388c085430a844564d2f8aee48e2447cd2f094d21fe43f888f21c221c283ac16f048d41c631585e69c3b38740c28262819b151c066505f84a2083a82ec07b01020072828c34b17f5413e75b895094f309d453c826ea08b03b43d24887a24e221a81ec5b91e1d40c630085e6981f0bdc607502d82f2021405e502197de0c3c6e250198c420a3a805d29504e93fe68aa88ee9fd73f641e485c28c1b18e43064f53823e0f8a4acc53f0e0e2c2a4abc01f1d9125464ab887f12b23d4c4a84fe5821a114a7f1c0f9250a04c226ec3c909b93f861418785003a059406382369fbf11ec48a471d8c321c727eec0851fb72e1473748d791ae118446e4933842239323e8c9330fa13f463cc91669f672cf42194d1388660c7a4f3c57f09d127962bf8d1284e33adc4f289e6821f01943d1810f04e13ebe14081649f4b03e415385e29f3700146eb84949f2b073c6814f938c5614fc30091ba95132a248aa891a927b117449e4f8d89b6429431d4cb1839e32c27c1c4c915b53dd67ba830f060635ea7bdcceb039e35ba7bbc783003e2cf2252c5f709493dd65ed830117c50b061608a3a9ee312cc1744f6f8696324a7aac1cf03a6314279dc4c921013ce60e78bba9e5b047c12782709d872dec7614f298956) (ReplayFast.packedGroup 6 0x34c10083a7116d012e026804b1a31111e24492f11ec6111c7578ead0e36098a979c20121d94bc65b990bca5df2dec62652ed9d6e2552527c399149d3d362668f4d20854bae2d292390ac53e9e3e082e6873728541cd89fa943b40147d382e88ef7379450e8c4c889f1774149406180c2113c3bd4b2196421b22974c47508e623fa973d073166a12e47d752ad93ae24549568afe9a0f073c6834b6396c64b966a6835d1abd4b8e0c0803500394b860fb92c4a5bf33cc0e78d98a5bb456c89452db981640da4f4c9e9073e27ba6bccd8f1af1113e2278340a547128431f8309131d034625580d080bf017c12b818f2401454e9518402a24315249674b639d9a2d8c89050a39656428a894d1291fc1246630f9152922324641d38910a4f70d9c5b851d7a3ae2f4c1808bcca3af0c3c8d4c3031a9129be1b38a6ea24335348558bd6a16337fc1878c02a14749ec890898485df2a5c62682ef0c7d42560fe8274990708046415055838607140078f70994b325c0f98a4122a131ce639905499073b3c505436d86da320c655836719490db61b68dff06d2390a1b6c36d06d637e27aac15702aa3d527cdc02300393d56595915c9bcb263c25082fd152d2e4e64b81a896eb09345ba90f48b7f3f6477d81c90b7e11424c7cf551bc925ce4c783a712e528468d483a7172527ce0b28b2b1f35243e93d90ff24591d260bb8a108cd33adc24d86691d6e1d2448788ab212a27ca828cb7b232d314e0e78c529d2b1edc0928e95234141365438c0090573adc4154cfb839e33ea4a2ceb712892eae1ae8baa908f02544234e51a0a2300a4f2c52513c925f64be88168e6b2d2c39a4a61811a049c1f249e7804e0642112c9e7086609041128402905b20b41d890a2938308f421949a9938226a45304d01882e3ab41e28d451fd609ba54dc853216128460ba8d00930b394454d494981e6235a229ca1108a503ae3039005046e03ac8264947928e26144c380e31291040e0818130935326a47a051619022118440b458180a602ba088c581022135d61e98d74a22b18340d2503786260e426d1c7a31b453f8e794900d25413b5e0b98ed7016d214e1cc83a910a52d260f68b489f4b13243974fa188be11dc5324a0ba3ae282a7cdc05f206d25861b089609e3b0f6c78e40c98792032216ec0ab1f4106fe29782dc814b02940df4e8f84ce3a3a074c0e922c12d160aa8b4483e313fc0f8472b8e56059a3e3c16704021f1a08ec11d02cd1ece0b382010f651f0e0b382010f8519ae3358166821f003c0874e9f8c1e3e6a5b3c4b516cd38760aa8e1c96d312bc5b44af185022bc274bc1791fc52c8e0c08b22976f01645db4ce58c523e92305c60b1d2d03260648ce4927b24f474f4cb7a46e057a192c325076232da884c32f21d70b5c88a5077a1d641da3fbd10907621fdc884523da3b611d422e923ca5b306740f952d7834e290410152d5a46e129a912d225086548b6108922d041d4b4e3648432a5a30ec43f8415f82be129a790cf2107520e9c409416b82e205aa967c211041e031c77f41998332080a966c1a7200907c60f890fea59707ac10152c9863e4b1e8f48432a54717dc951419f833e03ac0b64c89834a06a210ccc89194a08645d352c58632406c0d452c396560832810c8db1b913066960902080e330640388ba4a5830c2c1868bf2820b0b54297838e80cb04140324a7594ea31ea95fc683072214bc1735261a4c21bba8a3d05f228e39aa95ec7030d054aee4fa812ea5733574338c30f17ad11b6568846c889b19c412043ed87de0fb422652b784460944253486f874e0ea4437511593f20e52728c281041920c608692a0884b109421388c6865f00744fc832e905b20b44184293852618d24f3c433222a090202dc05b0b1700bc057447f82f6198a236c9e7074e3942234c61f0b151196232891113f611a44ff446588ca284c236891488cb119423f8916a373085c1204fc1a3720c62505cfc1074e282a8b5d16b0ac13b1e64b8e8320350bce76382f2a56b0fac1e44a3187d63cd234cc6991f7d216642c8a309ca7092c2194c0182aa05340964bfd82a6093c11b4a9585fe2ff2416c39f076220b251fca27073e283a500c387063127e605389f893cf2b447298a008e7b1cf451f4869965621a23fbc39f0fed0b7616e89e68a372d1c28d8307060a2a5217fc30d05fe0c2c600423b847610e2959d005254a3a0a958c3010606304a07ec4db01f915462a88826a55f1e1411b4ecd899e3b32956ca19122a11bc5094e859d0a2d0a447c5f7111d4aae0848452a55316e449b52a796562a6a447c5ff0c0e223a952d16f1d221bba2a5c3c52242152a951c5ff0c0e182c4474faf9f5e08428c3c3b1080e10743f3509d831618e40938121006236360938121119d14666c685189bbb42748c38ddd05fa38020afc50304b2057c43452a18b761162645c62b1f32178a643cc8b190d36961ae834b1b494a7e1d089129ae7009c26d8d72964b208459284c0a53b1e1c2f14a4380b6290a83fc00b20fd3eb687f8b5896832d047d6529b886224b420146f5802202bc59542f185e2073c37a434f9d720d3a94cd2910b514a562789208a52308040b385230a4a33f2947c12309214a3650783a1108945063f883a111e503b679c8bf4806f03b401b50ad82ea49b201bc0ab006d4216856835b06ba))) (q (q (ReplayFast.packedGroup 6 0x1d044ea425d8b0e459c05890ef1d5a417c1268f85110e252c60485950b3a4a6a112c11d0b0e09d47ed916714f2028c04f814d04de2e1412e822521fa09c418f859d088d09c68b38a79029a320a12ec11d0b0e09d47ed916714f2028c04f822521fa1d0c189912504ba3ab48d3901c84bb08048b38a790146355c5eb80f31909094e20e91be844b08048b38a79014609bc05890ef049a3e14508416d80722ce208ec2751fb6116c8b38a790146027c04e814d04de2e1410080b1048239b43b3816d0e22113c1128a7b00420af41b7843913da24b408e8b4b1812252c126877a844b081454090050a9505b6100916704ea3f6c22d8a79014642cc642416987be4bc208ec26f1cda393450e92b917ae35740e38d4f099213cc0148b0d007e14f43258caf1c5239ec1a6903a803300640bc811d03ee02e40b4816d01f202e403d80810f0a2c3c2f44169817207dc0d381fd0032047403d8081010a05e4058812b04d23d4c7fd8169047a4b0c1128ecd25722f5c6a68253167a0c644e380c5082e408c0138cc484a7161c058825d07f2094c337425d97ae357476682f31a9e035c376425387e610c2112c0b904d205e4961812b044a094c2c380b121dd094e189912523d50896095811f010a05e49204169840209043c282210c3a159467481ad0eee0e9c335411d803205e40fe81f7017204740b4823d02db35149618faf020e16f4973826082d303e405c8201010a01ec040817904821e14587861102d235143779201082e12e4523869082d335148149200823b02e40fb81fd003201ec040808502f2080453c812b023a08f40b4816d030a3ab45958e850f06105c4e3874706322b141cd416d823a05a405c807b010a08040b68ebd223227345aa92ec82db09bc095811f017229e4100808501623b4c7eb825d0b863ae42d58601224a15c42028a1116c6353450590af06322cf40b782cd1a0246fc4d4851306b61c720b4c0b9010202140bc816d02d240a47d7416da08241ca0b4c58704de047c100808501623f5c12e85c31d721804892857114160c4c877411d84de02e453c807b0102021410082410f0a12dc25d84b1097e1d9c0b487a90c0215c482a874d215e16dc08e872b0f8e144c235401982da0064112823d0c5202e405d912f254e3512112c01901f205b40fe81a7017202ec1208d4525e62cac110822307c6213c1128083003a4b741298dc92566236a129c43305b610e2112cd450482088442780f700ce0804047801f044a2a5418f8dc91222297c50189191b620d6c57f4225844a044c24587d11b9d08962028241044608043779201044a10e421985e905a6116c75b90ae803305b400c81fd047a18a413685b903ee02e405d8253030a093c5958faf07c626142b9827100fa020c8de879b0f06001413d42718ae6101425784b9030a18a4100913b157617845b3842d07e6116c56291ed0e362442129c0bb017209b42dc862904a619bc2bb8271237a1722138c26d04e2007c2e4ca95063e05446ab425384da16e43148b4d223224342e4805504a6020c8de8ecd068a161c058875905d62f5c6ae8d4d1dee418c26d80230f0200723accecd01624ae45eb8d4d235a3e6c831425384da16e45a691190b8618a424585e0803305b40fe81a703ee02e405d826d0482477c120900504da16e472987590f3217dc3038f1b04a60dd41b98a95063e134c00c8eca8f3308dc86a81830f311d661368271003e0c7c7988d5684e3421c138466980ae2732138c08f00ae17220b6c1fd212a4bfc033816d03ee02e405d8b2b04e219a411e912523a63ebc961898509721484309907304c203dc3ac8a95063e45dc956475986ea372424c8dce8cd34bfc84a816d017202ec595827100fa0614041801d034e19a47b890208cd327b46e44271a5fe42540b680bb017207dc138823d0cd24b0a138c24104e208844ab4271863e2a54100915a82db425497f8185040209c403e80830eb208f42ce8595034e07dc05c80bb196e3ebc59592c3214616f400e803704c2054c0b684308eb309c4041807d25fe06141208e5d0442088c05c80bb22524bec1008435006e37ba138d09525fe29dc138823d041a07dc334c521091e0f846e74271840229dc202909525fe019c120822107c607dc05d8ec9003e46ac8ab8dd512d20c643ac827102260f843344271840218d41098a8b096a1f146d2853904e14c0625584af1c9d4bfe84a8d44a5fb069c72952ed863e282a887c3a725d9413e1d3896492a3413c4a892e9221d4bee2198f7185b63dc23a8c1790ea1469e6868ef307fd25c61d289709ff33fe44a5517ba34e074c8bd49539d6e254a4a5ceb71295453e250830f131d385e26f87c4981f385c1878c0e9c2f385c17c8c30a0ab08045084973958641524b7c201189a25cc50882d312de0d841b18ca092df220c4a690d112dd25c61d58970a1671a9c8a790ae938f00cc0784691947a25b44f08a3913421a444e34adf95be42ca97cc98f0622128297bcf3b10f23cec30852f384424bca97ad00501de4bce02f81649f0b379454b898f1f0a1282877cd4f17ae35748778f8589b200a401f84c91f090ee61dc85c2a5e32a5c4c785cf0941456e4b48dd4a17b15dc3374f718f06456a686c09f01463dc485e4a479a1a39845235163a4764bca7cec43322c610e268cc2011f390fbe1f78c4a8e37) (ReplayFast.packedGroup 6 0x23bc6628bd7088e2b6a151c35f016a2efa01ec2a3009a01d432a86570c6e193401e416389920ecc17e816291eb132417e8029204923ce0e98d5e91e315e48bf48ef834e34ea476c4cb06ba0c0c28c42c786e20b1a475c8eb186230141828c2691d723ac18383091c7d23ae70083111bed2286377900490e3129c4c98f9f026d20de202922b11b520ce70d8e388fe317dc92947c782e602da3e2c3ad10911ea601390248f3727b48b2479991b610cc746478199de073c6c24517899a145a3bdc167001600445438c468eef1d6c54382128ecf16e4861475ba57604d23acc2c3058a12ac732474da1261f723a1c4b3095a3e7c55f47419092035c3f0472b950e03c238dc19b04051bb665981cf19a51a66101869183ce06a2343c52d040519be1f7816482830504120466d96221782335c0f9208a398a170c2e115e9183e80981888b93080c2dec23f249d16de11581a48b573ab47ec8fc48b3f0c3c8534407831618e40c09158827f06ac0c581d8823b047447d859f25a10476100811d0eb6101c2db866b228223c415e813f10660cbc83f85c88b3f101c47a820111f604742db839f11e223cc09f80a308ba39a447c411d90e2167c08e88fa8b3f08042939140823b0ec43f8820111f604741cf85b711e623c405181fd11da167c47e842921a23adc47b82d3230216f22cfc20111f60e7c47981fd11da14ac297860f0eb623d420e859f00323adc3ce92e88b3f23b43ad8cfd0f9a23fa203c8ef023a0eb42cf413f8b6e23c4203832b11f216ac33588fb0c460ec43f892111fe221c416688f702e2104424d813f076e23d22d5c5b711e20cac47c836f06e223d42d5831324221fc41d888fb24124a4c47e88ff0b5a20da2d5c8f510e2107464e8e39184238dc05a853d0b55101e2b8838f0fe20b340ba83ad076223bc47d82d30cd623dc18988f52526101c47f926d0dc61b4c7b088eb10e20fa454988fc8cd708043f883ad11de08048a0831905a623dc10091410a4e07fc476920915f623f22e4c45b0a4e1d6c2de837986560de47dc8105057616ea2dec8f908ba23d22dbc3a7075216ae47d859f84021fc22b9c1c72015063e106820f002a063a2b2ce5f18c1152e61d8cd28a773f2496a41b989f206e2281c37b0a032dec62244bb82ee24a21b3c36714d511ae2fc903086d317b48b5436786ce44046fa427984f20254336436786d20d9c650444f894e088c49b43f987e6271a1cdc48702690d564b283b1101109c66678df31b5d09765bd85c284a7121c2f442258a06071a0b4c971209e256a021c3551bbd006600c80430449012e314912f25522c6a021c0430032094c02584871fb5012e0b48405003207f41368253034e07dc0219167040209c418f825d0bba12041b7804b23a619bc2b885770a961cea025c4050482012c46d425d857610142dc837d23d6097412088db040e0814741868706620f2a138c169080a010c00c81fd110e09c40a890bd13d905a60fe88a7003207f41cd804304da16e40fb82531d6e116c83d80b107020df48f58b7b189a0c4c0b484328737094c00c804303fa07dc5c28201073630b477a811d04e2240c48b8eb708ba245208ec11d11dd0e6e1368b8504020e6c13888a10b723adc22d837d23d63b0a1cdc39b239a3bd47fc439b87560e744aa89791d6e3bd44c54271a57241248a74253803207f40fb804322ce080412981791fb63eac134845b142232148578879094203cc75b4253803207f40d382710086459c100825307f210141d38399073621ec497841101463c1c49c439b880a459c100839b01463c1c86c43f98402113c1fc845b08d60e9c75b890a896f4bbc572446b840201bc657850f01a63adc45443f9889e09b42dc9167040202c412e85cb07f2412464290af189a0c4c7c290d125e1113e1008a1107f2116c88743f984da16e48b386c523d609742e5921120920c4c4b78e3a84a7010c00c81fd034e09c48b383f9080a094c0518f0712fd094e100825319090fe613685b904024a141fc8905124a21dc1cf8eb7123a116c36291eb1fe2249c868892087f30fe422d8eb701a6228a1fcc5b922ce1b148f5825d209231341cd8ff108650e6e10080d3190909c600c82f303fa080413889110736413c0378caf0a1e034c45b439b915a035c4fd4271a572412413842f382f2320a138d14f12e1097678d91eb208d010e00c8043044b1d446ea820120f6466c8b1411d875623ea025d2292009010e00c81f7034e07f48b38a7904ea09bc0a6809d013e028c08e823d044a010c7ed845b170a0dec09e84b30a020c7c24a825c808709d47ed8225023a161c22d811722ce29e4051809f029a024c13780b106de09c417582bd05e60b3487e8313224a474c2cf87670c2629ec1cd804b035609346ab8bd71aba13241fc8043088f14f46af4043893a1be4328841d00850fe610089e9051e1aac34783f90a76077477389b287f3080405889af15b60762025c2bd05760bac1a282010162141c105898f189a387478c84c921b2135429e84ed195e1be4025892a873729e4051826f04020e6c1268d572382107468c439b8ece09bc283820b1e3222244a9869912890bce2c38201016243bc1268f852382035c68c427184ea3f6c22d916714f2028c04f814d04de080412e9145095612cc25a82c91f5a002c4998211224a4ae42028dfb11a2)) (q (ReplayFast.packedGroup 6 0x53c3354a81829e2a02025c14f009532860a79146889f053c2274c9f829e3e9a64ec14f25e531860a791de98bb053c97a4369829e0da202fc14f00bd0fbe0a783ee98ab053c9614c4b829e3a52624c14f256d243e0a7890e93e7053c4f94c47829e32da0afc14f02bd0fb60a783ec987f053c9474869829e21a261dc14f1b192c3e0a78b0e87cb053c1f24c2d829e499a613c14f240130860a791829657053c5954123829e048a3d2c14f0f492fae0a791549723053c6254b8d829e46825b9c14f16e50cee0a7833a867b053c19e4b59829e2d625b2c14f1ea52d560a78c48969b053c73f4b47829e2d52496c14f12592cce0a78e6a9663053c5b24b1b829e2d3257ec14f15f900c60a7803087c7053c1f14495829e1252002c14f00091f060a787c09327053c4c948cf829e233a43cc14f10f121560a78854909f053c4274725829e1c923fdc14f0ff51e460a7879084b7053c12d4719829e1c622a6c14f0a9903160a780c48597053c1654609829e18223c6c14f0f19129e0a784a682cb053c0b24b17a32e41da579c14f18a91b46195848306f903ee07d86d092bf20ec4af8069122919be0a7866e95df2bbc58b871495df0eb438a4abd8f562ac48394ab7863a41a2532c31306ed24f649e846308ea11ec53246f5829e3c7c00a86f4945f4b3c79545fb8bfe17ea505ca2f14152ab667b8c24953b07f464880d7221903f626480fc9533045c06991e7117d2a4600582051dbd280e0a7916c884b10945014a7f8a023c9249cd1bb257922ce3d18fa89027406c7418f3483e33f9c5bd81f08dfb0dc490146b78dfa3dfc821468d86ba14f48364639839e2a0a302c3550756204a00cc14f003117f663d81d31ba9146e0a78938850b2194430850b10910a0e6d48a451b8d0a0649b91be84ff39cc18f41b39b364b8a0aecf890631053e0ae81b304fe1344834814e84ff0a04142827f1722074c0e78abd1ff62bba13fca9d17222e341d986750c7a18e426d867e82c319d431e853d20b105761758639031605740b0827f155a02c40d4828314f22ccc5988a7f0a7a3e0a141c283155a09fc120814f0c0a0a0428d8b1b156e47aa28dc14f0366007c302828102c217f413f84d1201e39e42f3902d04d9053e0a78aac86d70dbc45942a38ade11a20d9c1b30d6e0a8c5798b4715320dac0e98a4516e2146c1ed8a9d160e2a42263c4c70d190a8e0d98b47054618e25dfc5d30bb218325c7c3eb20712e1e317852896ff33ec6d74b6993f622b420e91ec96cf27e41c84b638a922d725adc4b9068111161f584449693103c89e4445888a00549074b39861241b208dcdcb023631da4dec0e113792c360bd812c87470e8c71883d31c592bde8488b7f07b638ea158c4c70561298659683e314c12b9677d8b7b15ee2faa55dc19715ee3bea549c30305692a36013830915b6143c8314a8b895a41a2540cc0125ed29ae11e905f16990b3e01482ce94bf0dd48414a4f86ca0c8a459d0e11cf2002400588b2864713344b58345195a134490e8e7305d6002c5d48a4f193e48340798c6b14be263c3d48c3f0646316a52fce7d05aa3c542a48c5a949f1344635859b1f9a316a508ca1104020e62523ca6d131d28fe39a8a8c890b12148b74a1d824e0fbc587496b92d60d2c1b08e2121e6403c713496b86ca3dba199c0170665259625c896a814b005c052404d899a01320abc15502ad042e140810a8027004c4b249e988e23e82112c2251eb92516239894493b3099c5c349a982923d524c5c02d1691043e004810e92f3137c74f46bd898a1af228cc4cb0a3125be13f90568f4b05e43d24333801e0cca4b5c4bf16d1259600390ea92af03e494e48a591e62292220c5ad08c211024a9d18918c1252e15391ea8663130419889d0928b05c420e926c9273290c0e34937874e293a499c35d06b6388a497cca907a6326a495d2af0481185e0fe846c828b185c0a24929a0a20dea493c3ab23490e7651f839d0756296a1f0c45b06fa0f82492c0f30f51248629e87b0923b1f7c1d888b692330ec44ec42a9a2660aa248bc62f23c924160e78cf890bb0e044ad446f864a11cc42e43a39c6238ea194c18920ca19cc1d18b8e809b0d640269043065213dc1ac81d30c1e11bc7a642cf809a02d416790968dfb0c3c342c4c90a7a0d9473a85f283731bf434281b8920702d485448318012016441848ff90160eb44ad432782aa053409742cf9cf61b0c0148385064e0b3a171cc9714820b8c65248fd8f06454a47dc60116862c2a118cf3504611cb635c872d0d7520367c3846b0c111e9e08387a6873325ac1d48399101907c61c781f107211eae0f081a88f4f462c13143c5a16a0dea064c3c5019212e487f44e596d613923afca69076221920abc15302ae2d621ddc7ab0f4e0eec3af48f9999e074c61c410d821a0f2a47bcd7d0a7a35ea28fc1d31ffe410a072c0e51ae1051628f850d028923ce100917c814b130429680a491df177c8bf488f96b6290a397c83b075227ea338c7b71b1a023232bc88f07f5195626890688c9b1dbc64b444784060a440d442fd91de33146ae8bd7061e009c17e8c5d016a23cc75342fd91de33145eb8d5d061e132469d84db1a8a0a4439782fd088e13ac85386f103ae39c41018fcb042e09043178d5f0a7e073c88c8ce8888f111c6ae42fd9aba19c40588d5d0992) (ReplayFast.packedGroup 6 0x84c107801501ce16a433281c90682121c54391970f361e64388c58322ea28421a0c4ad15ae00540738341026a0ddc54343418682121c7c3846b046a4a4c0cc4665873619942e98b15026a180419e85a9095a4a4c3884665867a0e6c2d484ad0cca11ac8388135162a1c4636390608ccb0cf41cd8549041e088c10980e7002a12b424385d9094e413458781c9232e3c842938a108b531524107817b0c5a08e414e458d8a4e02ba1cdc33d095a15242dc8711073605ec0fa8239121d0e6e3888f8f02d209042d4858d0376015c3d0813507363a0c57a845b080a10e41698eb713bd16a63888169067a090411184d1095a10cc46d85a90cca1dea2d4c5b91f1e41c40fc85a9090e41cc293872a8ef710cc3bd88a901ae27ba3bdc3ab07620c7c414466582d2236c2198f410d5e1c3c3138245152a0c7c6f08a1b076220f22c6c169067a16e4268877b090a41c42c68b3b06a916362dc848520e205a419e8711048208142a483cb198a088c7578749034e3e3c0d584d12296019c3328f410d5a1a2c0ea8f05048a3e7454a858d1b521a346654665905a3eec33247a18b72121483882028ccb11b47ce86648ef71c440b48241040a06147418af508720b4c16d801d1f1e0cf426884ad004241cc04381f910b11c462dc8f8f0e220cf2395cc8114211c46256924f0f5606a41019073260218ac1cd822b094e149c30ed1fd14210cf60b48fcc83db02e43d241698aae15640b485df0c1218743b3872b03da1e3c2e481790ef64374297833d0e222c2a3c7c20102ce1e520f6c16904d218740d185d50aae15640f6852513a107b62ac85570c3a1d9c0b485c90c1207b2395c5590aae1874303872b25d51dee7d580908eeb39cc00590388cdb48444d3461d8e5605a42ef85d5166218a467484a50f7e15dc30e90d90932205a30ec269200634d2304c1690c5217542ac85570c121d9c4d9872b166207dc3df8ce90aee075c30e879f023e04942ef81a90f561a440188507171a03c4725831f0ef60cb4420460982d2047c09285d50c52182459887bf166606a2304c16904d6155c2ac866d02ce1822336c16900ce1cac134826b010202142ac8e79152a0c7c336861d0f5a1dd43d9878f232a1e82395c1690baa09a42ab85590c52166c2c8899325221d9c2e4872b02f2020403d80b9023e309c53ec1a91dbe2cca3b3c1d70c3a14b2395c59b02d217544c992910b9207b62ef8fda8347079489a41698aae156431480f902d216e47c781a30b36164443892990a5a44642e481791501068e31481690ece121c7c78fd30b72068c02b8127246e2cc425387bf035215d48c581ed15e1068e0b48557020e16e407c8559161a3ef40d18b310a5a18263ca8202834705a40838fbd0c523e3c07c85592472488c3cf81bd0a7e17220b4c169034618246979239035215e4801872b232e1eac53e472b911234fa304c1690c5215642ab924f034604d42e980f910e214b43ca87510405068e67781690346493c07c855913661a641018199163e1c6c0ce880d080e121c58785770e55068e0b4855702f202e461381f70c1207dc03d808102f216440d18edf08d604840c646098c5248e47748f870af2048459941a381f21564314859110e218242e981a31d2d33be0b481a88cdb1e745054169847e33bc0b48beb0d8d05a64d9859b0ab2045c3368085200e46d418f816919fe03b40018b7e8cdb164c07c85570ab218a41018c410a5a19b458a4cef826a03e42ab8559090e174c598879d0a5a44d48cb8a1099d3176c2ea84a6998b121486286ee8cdb174c25345e58b721792302c6290cd90d5630283ad06a91cb626d872c94df16e488148179b3214f46cb472f8e5e1f161d287c4902317d43158e4c8adf1f542148171198a4264371913d0ade205c408811d01aa203a408c62d04d63aec408845d101d15be2b78a6e998b4264895880694df28244074a6b92ba08048e6491b92363f7c50c49b38c5e08040b385570ab220ce3ca853e8087010c41948d581461e947d5404394de010c6fa4833906637c22a5ca6b0a951036213840d11a926c63088c26935f46245ed49ad9f323a924d5c10704ca04c24d3cfe7040526861c28cb682db05b4562462583ae18924cdc23f23fd207e29387688e731ce4312881f07620e844d7920b134d265e55b831a8e7333144cb8cc513361ce44d88625103e0ea41d089a1134e149c9498afb1d6e26cc4d5846105a626b41959248998b26bc31283b1103d266e4cd8625075a207a4cbc1ff132d323e84681648c4b07dc31249098a7a1af2480ccfd15f9224e54c891e8c4b189410089af11260e9c4d0489399d2266c6628893121226ac2088eb708b63f740698900921308044d7842d191e0e7c4d34625998a08044d78625112605bc4d88cef19ee0a3435986e50e7243441cf89ab134e028c7b482d32302240448489ac99ef268410083a7135d33be4cd8ce984020eac4d74cc583fa07dc4cb4cb79ece00a48374ae595ca465a659c24d089d31060b382030a5a418258fc1e904050b3e1678c688bc317a458f85e095d31c0457445318a624b62535c35f06ba31020a7c14f14d529860a78a60943b053c50e4cad829e497a525c14f1495223e0a7888e901b053c4064671829e19c2521c14f148532a60a78ebe90e3053c4384657829e195a652c14f1ccd14ee0a7853a8cd7))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba427182308d372a048cb46878242020403d878507c519962e985d9094d17ee5b280e720b915be23988be8ac3166c00c452d90ee035c48f44c399d20954598445588aa3a045b585ba889f021c03f844e88f744540d4431b863613444cb4465805a1602227ca9100390dfe2ff8577193d0da66c98f110f610856741821486cf20542b7880486af149c195921b07d6492219ac0b518d10bbe100816704de17ec72642e18d3a11ec231886a846b1e8c4674223845a059210fc5bb08aa0efc19a4185968217ca0bec1a310aa00541cd8b2a822332748c540c7a3461e4a048c1fd00861524048817d0482397411080c7017602e40888c270c223f3495284c320f602c45bf91ab01da087c0c29023004e333a10fccb1151a3e520c2c3d51b81031e0be81f7018e2dec12082210446024410080431f3e146c0bc837b18fa0b040c28c8120f23e7421991750e55061608e896d1e5e2532063c043232e06142a48213018e3ef483d41858b722e14130417d808615242c98629047a05f2048c0430a923f3c3148593012205f610892cf002a311a088c0bb0172017c1f14091847a3f3a021c09100860c7c02180910a9227d42ef818509a204442b0817d1fde084475685ab21e2002c00a80111ce60f8c1be844f19d21e7c2ba9139063905f62a480a582fa1582021c5490122010c2ac80a502fb15e411e92ea814b010c0b480910a9227d47f79003049a087c11a80a502f908d683d83e31899087e02185590bbe17542a4821100160b2480185db002202447568fef21e2327c12689f51bd2472410f815107c60bba10fc5df0baa010c0488ead0a923fbc87890030ab2084400582c91bd247242ed8011193e093405282ef15821282021c0910a92010c801826713da15841208e8c8087010c6748223045606a20e4c295184d010e0218111014a07cc10f80910a9227d42ef8fcd095a0f24740823504260054227837f06ae07249428425189908d61268f3102fb313483d40438bb6010c10f80910bbe07dc0fe8f31040215244fa856106d21344470879b0442292c1f1904906ce313442e4043843e02442ed85df1e6215244fa85d5030a1f045a6915102f205f4381838709a22a541bb8729008611945b4421f8122177c2ed85d50a9206142c18e83169633a406586ef0f821d0c1e58f47070e087c10081f70a69087e2c18ce901222d2c74186ef0bbe152406583cb1e8e0e1c2ea85db125a003c8a6856109a202941c04091812210e42a4821f0bb6177c0488687030a19942ea84310b0633a4296870301de08042cd926f05c21f2c30680cb0d7a0f2a048c21f0cca15244fa809107c608a411081a88123087c2ef82010cca15244fa81850122084c9218e6f00160054008823502ba1c442ef85db08661d0c2c1869b19d11c460fd826c846b177c2ed85d50f7e1e7411a8dd706fa39ca048c21f04d2459c2ed85df040219942ea81850e221efc2cd879d24de07a4306809106fa1d6c64280d7126d1d6e1be872b990a034c3c947118bbe15240ae83130702172c13491e704d2177c2a4815d06260e042e588928d7b02447a346878ab210e210fc5df03e6087c2a48213002a044405285db0baa061434381c9095a13fc438468784da0e042e58291188a4a1210fc1110bbe02940f986650702172c133824d0b8e4a14622863f043e133c4c792a309420ad439689090ef9199680182671ffa19941268c4504d241ea332c5491fde27d41f180a4841f0fc46164111814a177c2a4818509a20444109820f2486002c00a85611ce608d41be411189a215240c281110f2a1344918433d835207e488a41118a920444005824d09a202942ea8185067a33a42b08e73026e164c283832d188a41da19ec54904ce13440c286868223152426885db030a20cc2a4826709a2061434385df0a92084426885db0baa06143df87431c1102962ed85d503e6152419e826720fe08442d481990406044433284d1014a4522332c1f3067a41fc1338549042216a40cc824d0406290404685df06ee0164420831f0a9208444fa85df0bb606a418c8c49171e3a0458545a98a9207cc83f8ab9011a27d42ef85db0baa06142528ce90f2a149c268837700b2256474085a906322e3c18f45a9925a2b142c6c4bd01b2034c45844bd90ea035c48a4341a53e1fd219ec54903e641fc10942358bb617543df879d1d8107ce2a4818502d20cf413585db0bbe09a49218213041e005400880e7046a07cc5c6834119d208ac25291d1097907ce19e8269046a152410980150bbe490c2ed8169030a07cc25ec743068507ce19e826b04d215242ef875b029a490c1098015046a113c77d820f19d208ac0f982030bb61c1a227c549030a12f458584d10e0508d619e854904d2084c10780e7002200542ef85db0baa09ac11a906b0446113c29d8341171a163462092d709a20dfc42c458d8a9206142e385370f2a149c268838106ae28444c7863f25461af4836877c868307ac2c692ca846b152419e8269041e084c0738011002a176c1358341171a16a4674823503d24b2c38380ae8b530cf413485490426005410780e706822e341cd8a870bbe061476584d106ed0e6e0f181c286830cf42a485df02d23e2c19e82690bbe176c0b48549041e084c07380150dde06142b0874303921e6c3cc8c450e210cf60b48549067a12b4268839b0dde) (ReplayFast.packedGroup 6 0xb044bf816d04021f841d0881f11790b0e2b788c882db08043f083ad1159026e00582c1014a07fc25d81f902da080404781a903160b0c62281ab03e20e544ef82890d561a3c04d884703b10b0e4b68a111106253438387cd0c5625d20b6c03900160b04052400b801605b40478039085a0b0c5c282ef242227c47d586070bf213c42688e730eea00240068c210f3a124422a42ef84020b1664280d705010b0e161800b02da10b4252862f241648247cc8b970a4a148c948866309a239cc3ba86090012267c22888cb03fe49141cc82ef24950b0e0b68039011e21647f38f2103e20e120b6d22324120b0c64885a502da488c90480a51c5603cc5f18bdd0a7a0f4451c42c380160c742d2816d24463ba40d481f71026406c2b88dbf0d7a459c5b1872682db2b5469787748017201490e84f100720b0c16284af001620540b6862f100e282a0b6d1fb1e1205b240ac40513f634543148631140a3cf44e94807a42211b2402d21d0b491efe02b91488f4b2e740e98bf48f171e2c32247a195d219da3c5c3d90149101e203917e8aeb15d45df917e8edb329c0e68d268eb327c40b38b668cc713442a4878e8c2f3adc4ee460b8012003c33146099ce62b54004914d203916260958125023e1d1c30b92410256049408f87470eda48140028b4d05ca182c5c6838707ee1e543ac858920c2006446a81690b321e2a2c4c609152a25a42c4908113f51db60958747224e0bd43ac876d0c1225a405284991b3118263048fec8edb04ac3b6915f0c1247aa3b6c12504de11b450580190172484430087a68eb30904840842501491d1e3ac82010e6212947cc805903fe1db40fc8b7b0e8e16644d9823d12b216ac726474783f22dec10084a500b207fc3b681a702ce157c2ed80430e8e25642e1826d010e24aa3b6cc1703951d6610087310dfa2bdc3ac86130c6618ac3178a95143220ec50b89d702ea448c1d486b313f61b941d08a070656284c23089ed22791d6610086fd0e622bdc54a870702b11d1e02c899e8e472ee45ec80e717911a4e172842d05d106ce86581b30559143e23692490ed9132e18484cb0d0239c435f86f1056a143c82c468792aa0804403437f8c52325c1bf840723f519be4b484310b11173630d87230b99191e2528c168c4b449c8cb459d99fe32041ba90528aa31fdc06a87e28a9f0cb48fa44ab8a92010c2b1443d8c8e1a4c0ee4369852239321a5c3b114490b1e21c81cb93da02965ef8d911b26471405281cb198e1adc63382c71b0e13ec678805703c235a40e1824d0c9a36045548640858f29b41639263166d02966c980a51b0e0c7c16386b718cd02966c984f70396331c746831d069614f41b484fb19e20b440f084b9203602946ca42c79d1a1bf41638d9117be0c7418f81a903ee00d480d8d930d6e319c05d80b90d7a361c27d8cf100ae19a40e188950461100e6bc8d8f1ae90f9617583e50eb22b421f2c2eb14150e5640e881a870b080c9328c44869301ec3c28b8c85271674149425189923e32106c20d0aa20842047c01f1ce6023a090c4a704a22152047c4ab011e401c2578453003e04841a483cb002a004474b808a8693023c80384ad1d723d9422984ab02422c5481b84af003e00e458a924d1ae235144d880bb20a621642528f990806270491641218956023c80384ad1d7212bc2298f65003e00e41f2815b206e0484723843d1422073c6944121823e04941f2815b0cde3ae41a4812107a60e5421e83851c3110f607382fc872b0f4c719438589f63472090c3611d720e5451b8a2b0a9e10f41c281211c15153e1b0896d039e346a1a4c4b11c6a38a421e8349146d12c61e98e348957023c01c808d0e8e0804245cc8501a6031a229c08f0916023c74384ad1d7212c42558e89003e39cc01c8127025612247c9912f14c20e3c0ad885900f61e0c2198ce50b72309c6a24395a0a6189483941219c0a13ec687408f803e00e40478e731d0e3a2425684b108a6049c090812b0a9e02e403d868707c628743c184330f4201ec19f8395003213c23d0cf63195a35122a7c08f003e153c0ad8a608f330ec45244285a21a0ea4142454f8dfa023c2298e89143a3d9481b854f2021114e046801f011e2cb4047801f1d0e29dc05d80b909623a2433784530062007402c927688a7007c7398792811f023c01c9007095e114c37e8fb71eae153e7cc885888a7042405c80bb00f619bc5a190e908a5023e00f9193011a023c89d8c0b017202ec02a8b791fca153c337477da20e114a1f2cb65024a0f923acc5271f321c6201cc7590efa489c71a831300711d6618983eb0eb11e5603185bf032d1e4e00c81a88efb0c4c9138f6505860b1401c84ab000e0b9c1f5877d0f261e545d18685a0863dfc34247958d6e326a3c9cc99183a1dfe0e9869c8efb0c4c1628007058612ac17383eb0072489c719830f183d1dee0d481f707eb3cd41fa88128eb726344c043e197160f823a1c32508463fa237ec01f0df91cde3bf877c8c1f13340e9860e8e573a8c1d9468d86021a321cdd111045d084e0bd89aa81cf093436380571db212e41cd821313ea309c00580e707c61cda394c30f134113ee27d81cf06962482388c92714d51af61b8801f00b200d427381811816022c0f687a3017634340fb8b228d3b02d426681891d5219e40008e9c89c7003c92242318d92)) (q (ReplayFast.packedGroup 6 0xbb22d3c8d90b4e3f744f788d908b61b460748eb68b4f034c49a442785a60cac7db4315885a029407488d882e308fc2d340e9880a05c485090d9084e28543b686d114d21f0c24c8315064a0a040fe831f205a27bc15e879701d2173453143158aee1bcc88e8ad506291db62d291d300321da419246d182d242f2313c19b0871179601380fc8b7b0c0c40a437f85d610d47988c0885830a640bf42a98c5249520e0c1d3125d066e2de81690c520704420846d090e179410191d10a663f9c0ce819b034e0dfa0e0c27f090e070213fcfa31415091e13f884912da1ed44fd82a914722a6c0ba852703fe27843138f410d661b9417782c10936116c3688a3b25263e6451e88cb0abe07e47ab824722e22dec51a880505af0b4c11a42c184fe1b4416042a984fe14dc8864235846a0c7213fc2ef04fe28ec0fe89e102da08043da89fb0f720a048688fab146a01ec04087830ed909fe3da89fb04020a041778fab01020aa400c859b04fd0aa63da89fb1f5605e405181fd13c205b41008a390f72002c18f8319080a10b416682d7146a417442d89b905523d823dac7b5075628e23dac2010f891b46886920b153518ce31987068c2f24146d0438f86e20e3a25fc62115fd0fa623090ac87832e9c6159259178102ae58c82fc814f02ac42281fd0852029a055c4290156029e2c380a70c2d02ae0ff84be814f286448d80ab108a28a445d89dd1e8210a435786b30da61b940538b57144502ae5148a19117602ac37486b51e8207f44ee40ab840205c430f841b0936087c1ce845d010a1b4451140a78c3e05c424d845b043e1ed41d883a1144e283c79f832b0156029c7db92ab0da20b3404383e9003a0f0450f4817840225c240ac35f1205201e1d683ab0fd520160e98c528fc3070c6ed901a821b0d9463740c582ca031408647d7899a46da3d7c8db01491eb610088a901a6242a191c32319551dee5d58b9e8ebf1d7c445476d9ed22e0c1698a5714951d7e06b89828ea71d7c2308a628d7b0a54101468995be260c56f89870a1625b2337c1f50e7119ae3f587ef0faa1f6c0a287d68c73369479146118522183e0bd8109026113a618982bb09d21302131c01f0f7e0224131433380ae14ea11ac08f063108c64ab812b157d08be0b38234838305a44d64181899235ca04ec181063e0c7415d82bd006a139c04e807d06e24b8c0fb80b9017603140d28813041248d204ec31d09ce00d418f82bd057606048b381f7034a08bc118877b1e6a204c0d98eb122de0e6c04e81c1066508be5c29167006a060405189390972082411780151e96081c7a1832e8c1337b412045a3834e11322c7ca7519a22fdc7c18dd28b1336b46648be90af7136c7d2440f881e37847938b488adf184462a452f8eda073c0e98c4e89e31d6c71d44bf8762289a123c177048d0a0e1418c7489772dec649445386ea114a1acc3590c1d12d611e88f087db133431c4017802e0fb223ec1e1194901865b980608667002419944758af62592161c26905850fd65bb83f488bf13442c741578292055a02fc15500bd004e008801288ab22344a84331823e312a194d0e706610be617c8328878f0494654410f802e043a064c0c9078d11460038f7087df487c7f143ed801e20c21e8c3ed15e5017e0a4805e875f2614115812086970d2c421439985c22a241d7893a870b37ac1ed8e2e85db1a0c3008f56843f0e6410083851416126422d8451021205e422a82ed2422087c1e891af0f6a1ebc23e87ac87a305e4002845b2482028c10088d508622e448428a950cde27ea10fc4b5095e12fc10f8b4c85db116c24c83850732114422a810902f249045058a4b0c0214bc5a18f5723c60fbc1df8431210a0bb41e843ef82f2282c0518a4b08b60fbc5c8866b01de282c2c48faa88ab04245058a4b02f2028c56b80c508aa43dc90885f90a5e11ac22f83ef172203bc2c48c8288bf12bc25f9221157d11561fb8dd923c511461cc820108a211e41d2891088a30e64100852d233a11d48984399941611b4293929307320eb41d483d1940a11cc4fd4399873211dc1d28844873321442398848870b0e641008385074a0eac4664399870a0e941d6884b08ba21221c2c38513fe11744fd438587520e9c22f883f0402288218bc069109a1434428428b81460b4c7a28f07062e302c8b3416d82da23141c2845511460a2c43e8eb70756321420288ad063a0b4c4bf428b851606ac22a88a3070a23240b688c51e820ec435687e1190a1a2c0bc80a3017a019c441850d03a90a2e2288179051605b4462839f1d9e22f2145c16d118a0e14464839902da2314145839f11790a2e03384550976228c1c288c902da23143a983d111220ec43f08179010201ec05188830d120a2c44e86ad0c221bac3c285b511863a442e1812b0b550f460fb8450873314344414385870a22b40b683ab11890e160b688c507a20e64463816d118a115445183850a5a3c0435986e50ec622fa22ac16d03fa32421c2c3850732231c57d88c105823d04357870f02da1d4c8138c85112e067c46a445182da32421ccc16d118a0e641e8c3b10fc10e6645f82ef02d218a41cc81fd11463adc22d845d1d42230a1ccc1690c5210144bf80190b450e160fe88a285df2a6429642c39fa608040f9903c82db07fc10087e1074222f42939293114605b41618eb682db) (ReplayFast.packedGroup 6 0x9a40f985e890bb2f9429e8be290ab080468c80d52381145629e849d098a1452333c2971a2919260bc80851ed22e1424a435b9bf20c3c5ff434986060c041ad8c2885f314041be42b98cce18ea093c0810691046e63a8dc70d6e2fba02fcdd117e60964266812700be31dc8cc8a4f10aa02d48218079036e306408d83e480bf19245f98ccd004e049c266805f031219e432882f906e2023c15c42f9899a19245f9805f031219dc3808ccd024e36e44b58e9905f236cc42e83130caa374a42ec4cd0c922fcc02f81890cf2194466680270573371460c8b6082370ae408d485598ee466434e48159ba22054093cdad2356049a40acdd103f2205427b84f91b722dec681481584b23744206853700be1ec2206ca4f0dfa25aa15cc36f1b71096612c82b9068a103400f8e731ba5103615c8259149e374215cc2b918ee374402f84cd17e602c42069065199a19260d38d6c881b096400f82eb1ef2374a15cc25917e602c403391f11ba2133434e8aab00f20bac6dc811b06de205212ccbf31b5a0c0c6e8812786ba462402fcf952332350402f8d6d1ba615240938ff307c5049e6b68dd3024e3cdc5f58f9e824f494402b81110532049c93e81c704062cc4206412782220a6492884cd03ae07846668259201e049c6d6907f06ba45745f988550c922a4a12cc0571b960d8412c8dad229213440f9902e84b3372c15783db05721ae4738885d06ee3bec12c8b3110aa090242eca8722ba21565f9821713cd21361ed927a90970294622908a9093316c0e98d5a82fb09340be48478086157a41ec38f158910369498aa282a34294206815090671c1c505425784ae21e2209c0a5188a104a418c05715464912416cb890cee1c048c483ed22d120965a986d31f99207e0b38b791eae2ae240ec31101e635ca40dcb7b22d1132e2659000885710ac2118f90887b210c422883b02ee106c239911684fb09f421e47158e0e1c5204bc095012e2662403c1f920350b3e5f08d83059e36223e5c80712391e5e18987968e8f1dbc79a443188661eba1fac31d07ea06a211dca8f251902ae10081590486282c87384a524123e645c385250a4602ac32182a704762a9c56a85470dde158c86f80d9068243e42418b7b07021d1c5698a6a847702ac12190e72412148c2928643054e2e1c0ff8a6b04de054421340ab88621f2c10081590156066c06c8340815708042cd928d02b2090c40d8aef047602aa40dc4051e791f2e21892090a46149412190e7252a33f43e5900303fe09bc69848179b863364766879323663ec42238537061e035c6b94815902e256a407cf31086e02920ddc1bb0a751f3e00c824101224b323e2c88f0a751f0e7418f1301de323a3dcc3cb0745013670f8e3b009a328a0fdc2010abe0ff40fd80a114f115fe64080f30f490ff62cc8a0287f73b1c1fd8e8307fa15fc0a987fa8f6b379454b84a1196e263a28bc4c51cea145a3cbc1a90eda139c79a8393034905160fe81448edb00d418e476b815231823a9c4d109551b4e90486630c851b465518beb157919368fb83930c991a8626d83111f490d8e350836506c63662350cc6d06c231a2337c1f7203518662538e1708ad057e0f2815e8c1f142c1d487ea8bf712e42a285491ed5169e9418e168117007c045447981f23e242a285490a86157c9578edd0481109e67f8ffb1901104607c801f11650c568a9843285db1fdc06987e284f303ec3b541ad982a39420a2c19f1592067c0708631101e08fc0fa926b249e1ce44128865028a0e9c22d885f064a0eac1238ee5065620ec7748a651f6d067e1d880e181c243b2074c431014903860cf8861035a29a413c89ef064a0ea41d68247142a23640708a5d01d23adc22d85a681c3067c43083a9048e0384192827913de06b453484111d6e116c2308b150eda298a13cc19f10c20ea412380e1035a2364074899b14d218640cf886102ea299c13c845b0906126c53186e10b5a1bac77c427994ce2364534819f1d6a183c3a941ad833e218419283a901c209e4123924f1eda121c4ec88d914c61d7c4e7825302d2299c0fa8739035a08e47ad89bf21321a8213cc19f10c20eb450a88d9064a27bc1018f4101d21abc36991e91fce29741668afb1ec2299c4df8169096903860cf8861075a28541d48247064a0384534826b090e09a48e882030bf6069c8f4843302d21812070c8d904f2067c4f780e910c20eb450a83a9048e0c9476d86d10d5e116c23086d314c6109c1958fb714ba0bb407087ce84f3067c43083ad142a0ea4123832504ca1d7c46c829108f219bc4e785af02f6067c430817504f203dc07f8a6309060c5409745fb833e0c9446c826b04d2474407481a70149169e230842714c511e646c80dd01be03844df8a5d0d92475416986f320fa11de2418426862b0c5423b845b02563ad48ff8a6688ef075c7fd89cf0f8611dc5318ee5065604142dd82bb06ed11de0d6846119e50c56123819f075221820cfc1fd08f21e5c4f78f4108ee1abc5348697033e05a425a8019137e0c547df8a5c833f27bc46c84790f2e169c12387c314ce42848968eb7137e24dc22d8fab033e17ec74b447788f2169c12388d908ee1b4223cc7b5126a169c123847921b227da23cc9350b4e091c23c92470b4e1e5c14582808f6b07f44f74797942a169c1d282468b4f07f42d3476d8656))) (q (q (ReplayFast.packedGroup 6 0x44402f814302e62fd429e875f0f4a007c02b90530f7e1bf41ba8b1517e2125c5fb81cd0d8e12e45f58f88839b09a423741858406084c7fd41118402017c0a18bf50a7a1d7c3d280b901762f640d3879302222f2a0b9cbf517d2017c3468bb3034e2f620a1c05f1776050c5f491ab17ea03b429e84f906ba14620a1cbf517763ce427c81431242017a0a1c36106ca2fc45ce900f17ed018e175868505d6019c2648bf5016a07345fa80b500ce465c0b9864b0d86050c1898db503e21ca47fb8dbb07be2b9431280630a0a0dbc1a183c90b7d050e0338bf502e6194c37d8185016a15fc0a185871baa13447e68d428287465c17584c924ae13b43f6814311f213543b681e1034a2cbc101418583b205cc781818483b3019c5fa80b505d613240e6d017219a36d418980f3023506160338bf5016a0bac6b781fd034e23e492b8779057105ce0338bf5016a0bac01f802711f2069c6b741599b9a12646e341438a6e127440a40b7900a1cfa055c0b7015618ac100808d15720dd40a187071f3224b45628094828702ac10080b7011a0dd455c862b0e0e4a4c6eb80b701560804046848102860dd4949862b0a521c1c18f820115721604582808d06ea134c83f81670866056414882c11f3a2cf42aa80a7156605920acc201011a0dd455c81ff09a61e3c10081671f3a06a42aa8e5704d9050e7cc8f0f1366050c05b8201015602341ba831e828702dc949925102863dec83d4143816e0804055808d08660dd459e862b0a522ae438385810582069c0b280f7016e0804055929324a20234315870706ea0d1422d806703fe050c08e897b097e253a0a1c53716fe03b49458b3900bd02de055862b0402121c09581f9016e050c383867102b2023c7d94159815604ac0a18f93063d050e055848704fd02de4d98c8a815702ac2359292815726b42ea862b0156080404680b7028608043db81f90f8220cc383831f078e0fcc17441438c5608d441940b781560f344d640ab815602dc949862b0e0e0804362846b0b5214943008095040207fc0a18ab904da2b741318ac48287021c092811f1ef2125456240b78c5607e410084a51f324a4c4d681ff0bce49442d480b700fe021c092811f14f902de805826d02a6098c11992c4815702dc315820101563e6494989ad03fe069c2f385a9048204fe80280eb81d61dc2055c095016e18ac38389ed087202ac9499151181102ae3158707015608044ae40ab83fe02dc21c89ed03f202ac100817f024a0b0c21340ab816e10e4315870703f2080405581550b022b6494940b793663e648f540ab8c561c1c21c87c30481029e03f817f109d025e1bb89c5070102560fc80ab0b9a080429b81df0d5e1acc35586ad0e1e197c34786eb012a025c09f816f02b2029c0c283e913da050c05b81728287050c05980f482e71a8c4e190750be215ac2b485110a12077427587891f6902de0e781cd0c2a03cc05b4159812a04fc100862b0e0e035c0ac413f812e04fc2e682010156077c35986e5106618ac0ec818502e64a5c39741d9908a0ea4502413f840202ac2e681df0d561a3c09f881910120614422862b05861c1c4119191107106162e3843c827f3e6405585cd074222bc2938ee5252622d47b980a6812f02ac45c80ab048a28a42e687cd142d025604a82010156173414381df0d661b9413a862b0e0e02ac1008341141a1d8c0ac409581561734143853700be04fc04a8f7b034e03b494584c90f65025610080ab0b9a077c356868b0d561a3c09f805f030a019c0d58b7b0a1e0754262809510323e0441c80970126484a04bc5cd040202ac0ef86ab0d1e20640bb884303ba17c458184290fbd02560d582010156173414381df0d561a3c359865f00be019c29b8173012e025405b87b303b1025e839911900ce18840498669012d18862e680ab133a188402f85371dae429c94981a715463342287c18520e64464055929303b72a8c6b8409983b2076c04a809909ae2bb20efd019051205cc421413f80be061403380ab0b9a0a1c100880912ce250c0b9862115c602543558ed70d1e077c0d4813f0a1d077e02f853709920ecc2bd867503be18f426b84ea8a1f080429b8d6f19d613e427d88ed1aca1bf46b041858b9a08040c29197101205cc055896715c61aac3478943012a14dc02f84c9031219d431e84eb20b2135c0ef41858a6e2dec287805f0e2a13244358857208647740c2486b80be13242e68287015614dc0d38b9d0f6630e20c2c2010a6e061238ac2010a6e317c6b78d6516822a7a287c7150a1d215e02f85cd050e02ac29b81a717ea333c3d9d1b91f191c560838f9904be17341618b7b0156080438a843d14ea2d8c1bd471596f6282c60092128a1f08045bd81c503862b0c25984ad0012003c172850f05920dea1f4c5cd0402202430d80ab22461acc3728f991102259c404841f14d644dc1f488ff1dca258a053ca29014e22ea2e6c0ab0b9a07fc4ee89db040220a42f789d68b9b07fc100862b0e2902ae3178833040214dc3d981ff0b1a1d2443588710c5e1c1c0fc80ab047605644ae8f99094a208c23985cd09062d0c7a783b914e63ab4297823d159e113a2e6c23b0b9a215a438c62f0e0e07fc1008aee90d708040cd862f0e0e0d04100862f0e0e03640ac42519c92338c1288c3290cb2dec8054861916e035c07042699fa6) (ReplayFast.packedGroup 6 0x2b1418c800b8402002c43040b18692077c1b0835a8147015c29d822707c502161008eb281030064003400b83fa080400588d113aa05bc77786b30dca0e7c505820101020e7403d81fd13aa244c5038acd1e5d020610088d1128a46c203dc4871fb901ce19084408017002c7d5858c80170804005918d0e9e3da40698760801707f41d3858d010a020403d821f23da101421282a103da15dc16f82ac800f01cc0058007013b0e940a14073874e002a003c00b068a001c11a8073013a0b4c218409d80160d1404e8201190a031c06a8936813b001c0058345046a05e40fb800700f602048c281a90172139c01a87a3164501ce003800b068a08d40398179010201ec0fb81a90172406c42d92e280e7002c1a2800700e6007c0478b6e80e7001c0058345046a07dc0d4901b0af2139c89d9185063e1a4c039809d054e23c204ec00b068a124484040738352002c1a281fd0a56101c24882750a7235aa003c007230a002400a8a7b02f2027400583451e4a34841b14007800e01cc00583450c3901ce00381f70146273400582011d8a01ca003c00b23b2001c04e8fab03ee028c4e680b10516212a058c1f7013a028c4e68fab0706002c1a280b100721ed483d409d83ee002c1a28a7f1421001e0058363035207dc8b380070e4e406c18e809d0192177c17e40c980160d1400682fc800f027400387530b49001e04e842d0792001c1b1800a800f06a40fb80070c5215d447785df24d206943038011075d001e00583450922001c2448fab162240445088e7d188902768b3800b068a4b8463e85cb063e0c642bc88ef085a343461f4073874e1d7a014c111061e0962012c2db03d9002e012809d0052032400581f703fa0804074840500e6116c0d98eb713a906ce22d840503fa3eac122407384020be403940e983ee029444380e922ce43c42008b8505f23c5c622830d0b1a05e4525848323c2146a064c09d058d00a604e8025003e00a43cd82c88053009404e802903fa002c05c902d216e007c7bc81b4813b00a40fb802503fa0bac04e801f017602e4064800b057613bc816837506e246140d481cb25b60c4c2168287036606d42c88597039a096c76f87c5222a3f9496f85d51279073614381a9040202c401881570f022ee4759839f196e34da0dac60504e906ce0d49185165612ac14286051e5a00c2064c09d0176009400f802903ee032405288db063a0b6416d82d3230a06a40d283f50ede08a442781b2819302e405d801f03ee02c4047831309de40b41318371230a27c41ef878316b20a1c5dc87810b9e402204ec2eb005207dc01281fd04022e1404e81b5188a2dec75e81a901920c4c0f8843303de07345a280bd02f2087417c84570fa20b3a10ec40508b609120e6c5831642129c22b85dd0c6903260fb81b5188a2dec04e80a511b62e0c100821d214102760d49185004a002c15e8b8522ce00a40fb81fd013a101421681b505f2311422d836f1d7a091487c81790f2240b424384ef10f203244728da2836b0bac05881cc805300940588029001606d4175822523fa07360e6907b18da367408b9112844b0aec07c81f703fa02e4042807d06ea072c20292db050e3dec83982250966203449e8244839702740d441b5804a06d432a8d70836b47f410080738e223eac83d4029805210e40e5802983ee00940d48029017602e403980a5063a223446d901b1ef603bc093ca5310f101ce01480b9017603e40fb808f0626021403e826325b63ddc1438f7b10f2294c4f98d3080530bac10080b123fa1d7c0e6888d10ba367405290cd06263612012c2011eea00943af918911ed009601280b903fa02ec0fb81a9236a3dd48c280b1036a01cc5dc8ced20c6008c01487810cde049c18a82b90a590c568c2812709ce020c03e8b23150a09b215cc0b101a642aa039c0b9017607dc0d4918502ae0b445ac86691ff600c42598073034a3f4450541b5817202ec0fb8f751ef639543348ffb028601ce0fb81a9258a294c86d40259eea07dc0fe8201016246d40d4818b0572140c2b28f17233e323483186c10d760004012865d0c7a01cc29e867f13c6268c26b81b480e702c46368a9900e50ae67ba81cd231235f2143c85502390a16277925d003909fe100873c84c71dc421b42459d6e229a10ec39f14a210748e740e982a203a20efd0b1060243220e6c2010ebe14f4635869d17c50426264881c801b04242488007a43a001c21687750b36165c084901f0912077c739800d0012023c2688563205e2dac39292a1238e07347d58d3901ae0a120efc1df021239cc0068009011e134490e80070b2e10b42cd87750912407c2b1902f16d61c9495091c7039a3eac437860f1a71001e08484d10ab61514794821d15464034739800d0012001c0478039203a0cfc7f38245160e4b4c64442459e7609120efc55f0b36002a084c1df16a604220efc08f0abe166c0ef410989a2023c09a84ab164e0c9c7ed8e73001a00240038039243a09142c88597085a1c9c3ba810918420e4442c8b871f3211ea084c10924421df2122c4d1201a2a8c18a41d983b208041d487d283bf12441b1800a83b30e9c43d41cd8c5e267a0dbc02f063905ce2868143812a2182088c173173a050c3d2811117ea017c26483b3036e07e45bd8bec82e7050c0b9811124a202ac9048bf709a208745e5411197b2)) (q (ReplayFast.packedGroup 6 0x922117c007045d13a600584e88acb001c58b4563800e283218bc007062d153e005854e8ac3001c3df4555800e16722a2c0070df9150e003894e87cb001c1f2453b800e1d0a170c00705c1113e005844e8a53001c2c04465800e11920f9c00703e514660038b1e8a2b002c480405b800e016a1aac00706a9144600386f48a1f001c57745098016252a282c00714bd0666003819888df001c2374503800e20aa27fc007229113be00588fc888f001c22343c7800e0f1a276c0070d3113ae003874c89cf002c95744d78016195a26ac0070e35130600385c8897f001c3a0437980160de225bc0070eed126600392d68663001c1984497800e1d2224ac0071535122e003897688f7001c965447980162de2236c00b2211115e0038f2088a3002c8334441800e214a21ec007223510de003898a8853001c4334425800e11b2197c00b065d108e003886e883b001c84e440b801627e2203c0070fc51006003918687fb001c83f416b800e05aa1fac00b16490fa60038c3a87c7002c2e043bb800e1eda1dcc00b25410e7600591f4872b001c1ca42a5800e0a921c1c00715710d8e00389ca8693002c8bc4341800e1fda192c00706490c86003910a862b002c76a42ff800e277a17cc00717f10bce0058afc85bf001c4ae4089800e022216cc00715910b3e003885e8593001c82942c7800e1cc215cc007119d0ab60039076854f002c78c42a1801616ea145c00b0f450a1e0038a86850b002c3cf4281800e474213fc00b0e0509e6003908884c7001c841425b800e2b4212cc00715f1089e0038840844b002c3c64137801604da10ec00b0f0d080e00587848403002c3c1408d800e0232057c007015d07f6003820282ff001c0bf41fb800e1f920fbc0070fd507b60038732803b002c00e41df800e1f520e6c0070fb5072e00584c0836b001c40141b3800e1fba0c1c007107505e6003882882cf001c422415d800e202207cc007107d03de003883881d3001c3fc40c7800e20ba05ec0070fcd02ee00387d88173001c3f640b1800e1fca051c0070ff9028600387d2813f001c3ff4091800e1fd2041c00710d9020600387dc80fb001c400407b800e202a014c0071069009600388508033001c3f4400b82ce001e003807b068a00647b2800b00fa02c40958028803301ec003834505e601f2003c00700fa1d44012807b068a0242003c02500f60d14048807d000e459c7d580190b3605a40c181fa804b0094074809f004a03a403d834500fa05e400382011f5602f464282810d4e284405080190846020421984b6804b03e40038083003201ec1a2807d079a08d40ae80250865027e03d8345000e00641e6808108660572041c75100f901ee0038083013e1584041809f000e01f40518f69205a02840ae807b0032001c100859909a2280a051c083013e01f40bc80911905027e03e81790872027c6418f6502b9027e4f684390016001c03e8c090c9201ec79480188107020c0038019013e166c05184d1063d027e03e81fd000e0064816809f1ed2020406887728147001c00c807d205a02847b4820102d20ff2041c07d000e080404180a3003207dc0b4859b0b32060c50140a3810601f40bc8ecf0123001c00c83cd0b360572041c1fd010601f40bc80071d9e00641e680859b5608d2041c007040242bc0b682470d4e102c13f80190103001c3e7855e80fb01f40038019010208041e680c702ba166c219907905a6122a03ec007003202041008345010602140fe827504da171c04885df017602e40fb81a7077201f40a980a317fa33a47fe824102ba161c2ab85591ef22adc85f82eb21e203dc3ce8c9509e61cec6a985151aa903de0fe88a7000e0064042808103fa09d42ef809104da07dc1dc807d04021d5c3118ab501ee019c57f8eb70eca10743a240a3800e0064040808503fa09d4048826d0bbe07dc1dc915700ce159c2c982410b06028c3aa83bb160609e43e440a3800e07f400c85930482160c051857d0866060e268815c8147001c040808503fa00642c9827500fa181c2b381f702ae17548ab82010a0e302c0d980a303062c0c47380d3127d060e0fe87ac8147001c0408607010a07dc03e8157003207f413a85d50a0e302c0d9832d073e028c47980d3120d028e00381fd0032164c2b39157160624c406988d280fb07dc0038019010a02040fe82750bb6024403e808320160f8c2b981830666028c3c184b309722fac2c2408583fa021404080b90176001c00c81a7036a031c2cd80f900fa020c219907907e211447f08ffc836b001c00c859b03690216040815d06ea017c0428158836b02041ba807d010611e2051c0a3000d03a614880068103001c040829101d209d2040c0810052002c02f806318f2021629e808481030204074815d16a6001a0aec31f02b906ce20282ff063e002a0b7c455127a1234297415d952a002a074cb8522ce001c00c81f703fa069c04880e902de3c341208029046e4014005854302ba06cc4b99196836708043af888d086628b20b7c0e903fa455c00380190122069c0fb8b8522ce08042ef886504820df411b85670c0e15c48578c850d4e10a458140e9800e006404881fd03ee2e1431485590b26155c07485df19d22194805853b09fe0df40c18009192a39cc06340e9800e00642cd802900be0214005853d063e03260318c78818f) (ReplayFast.packedGroup 6 0x7e45bd8039068a263c210809d236a069c29b8039070a0d14416409d80720d1429b8dff24b2342a01cc09d030a00e2220c8e510910e1666f85bd185d00e601c8385096110860fc807a881b2cc45514385931e07e40ff91f1094a0d364248323a1ea0b2c472407b8a6e32ac3d884f909ee12ec628403b83a62ea201cc09d0a6e050c191803902da00ec21082468077308c01d807b030a47ca01cc323007214dc0a1840d15290c8e29b83e502850616056805e807330bc29b814300720c3471e40398a6e050c6068c2f0a6e050c01c83031bfd02760c285590a6e02720c2c1850ab20d34038832303510d360c285590a8a25ac6ce432386460d94508834d148e38920c2c55921f6165c0d480710ab20c7c0c28a3103f23cd42328b3d08822c3c1c245978ab2023487d45598ab2026c7ba458b9af636745228c6a8ab3156404a8071233e28422acc09500e206a404d80ab0aaf049c86d41858a6e08d40a18557030a151417a45578a6e08d40a1808f1589153e29b8737131e2a5c75584c91ced139e02e857289af133455744c5898a1e840c4411d822204745ed8be709a212ac5e4411d97ca0abc08e87231e2d047626b8bdb023a21345f0411d97ce2f6c1ae8bdb0a9e04442ef84e70239153e5f1853d01c202ac5b884e7957a2ee208ecbdb07b62f8406c81110256047226bcbdb17363dd452244098abe191c29b814309ce157c5588b530c5e1c1c9048a9509a22b547bc9069231e135c0048c09248a4be420444e789ce18ac29b81430a531c1c16044e789ce14a40558537028614c63d2830f23e1139e0b4862b0a6e050c383929309ce117c4f6918f181114a60b4804303fe168a273ca95063e0252258c07114210aa60b486290bc109fe0b485a4838307042588e46809709fc0b4823d0096351213fc2a902d3155c2ac84e704fe05a4278450387620b62278c2d9076248ea13fc27f02d20b641d8929301c109fe2ac855704fe1e3c19244e78f1e4a4a0a2c1ff0289103e30f840e8987010c890442393d2232a012c42300490b261648ab0883b12b420e44638b26130a072c0e505f9083e10784a686530a84194431780de0c5a012c799004911560ff8a9c878f0f1c046441d8972153a1fcc12306f90f4685b86550bd10dae1b588e525710dae05b83619d6e0eb434343478bee1c1a190c2cf06410ce60bd924d045d048614b8120866b1eac0fe43278762118c07c4257923205e2128c1f31fa508de1d88182824f0c6411b831f100e03bc36481ff00e210140bf825704a203bc0fc8c4500b6049a12bc1ff02fe00d40fc82b904ae3cb47bd8251891621fc06a811c846f01c417581a9063e0c6459e8405146206a40ff8f9903f208dc0aa857308ca017422c8250846f46d40fc81a91f3208dc536901104a210748638403092909461a3837b11961224281833517c108de08b823723b231144a989af016a01e211bc41d171a2d0c7bd85430eb63ada0c0cb8d0705043e29b84a1131e060439b407180e20c9c93a920b0f5d01c619392752416236c193831f0a4e4a4c0388d3f16c63722038c52700264a4c25283270c660c7c0d382eb241609041b0821703f20c7416a92750a7e14dc1378243046e081411088e5040e3134087855f079201c46518d230dba0942087c275003a102c0918339021e072c19b84d109e108de2938811046e2dec77643619faa007c045854509fe007427383750d0608141de8b14864f0d8419384a52416149c189924906d648521b0d20b24490c9e9058361244a0c4c38492490a8a0c9a1b0cf990a4e4a4c9058361127a10cc1ab853886c31294905852706c210cc90a82d31f3a49240f885450a5d0d869058527252618cc22a435b86b61dec1b28c0286b70d7c3bd43339ab20d9462c42d7884a0b5c16240ad810a069c046812b015a09a4148828105890b260b48f9e815b0b240428293010a0924148808d0256049405682c486632e342988b3d05d102b62998499015a0e4c1e8879485930cc418f80850522007c164849905890cc60428424843f085c7fe408581560eec1488f99094a0214317920910661c1c19985251c9a08d46eb86930da502167cc808d025604940558291010a087c047801f01161514164805324260cc43d3826e8663007c2a282fb8afa0a1c8038495095e1ee210fc21f046a0214046812b03f202ac143831f0abe0bec1ad893307f20cc21adc2471f3a3c7217dc0ab0abe02340958dfd1c0602ac10f831f0abe02340958361048e3e7420b421f810a023409581f9050e025450583a50a4e3f5404582fb043e0d6a17dc0ab06020c0c5be8b7510624ae2042c4a5034e0bec0ad8053046e022c0738085012a45a41d281cf21620c041818b7c874b0e942c54085877607e417d852900a6022c04242fb852202ac1378f99011a04940fc8b8d18c203bc72680570cd2022c6898a0a830b25ac6178e1505f625ac71e4007800e06121b3c00706cd029e00380a68b1b001c3134269800e09a2206c0070819162e00388fe8b0b001c8b04583800e1f2a2c0c00712f515f6003881e8477001c11d4577800e25f22a8c0070aa10d2e003834a85db001c1764575800e48f2045c007011515ce003858a8583001c3524231800e0b020cdc0070335002e00582308733001c1cc40c5801603122b8c0070cd515a6003895e8acf001c35e4249800e)))) (q (q (q (ReplayFast.packedGroup 6 0xbac01e81f9000614dc1ad918920da12843d28bb511ca1d1a028c07500920c6418f91b500e20bac01e835d080a000c29b805120da2914088826f04ea01ec2af8bc680f707e45bd824d078a1d1c0d480ad172901d6024831f080a0c648da807105d600f40fc80030a6e300c3428b9f00a22ef483984b300ea0eec1748b3d078e044203ac1f916f600f408883c504e901460e78577142216042a1834502ee0fb43dd86ff0ad640aa024c1f9000614dc0a18301061e0144024835b173e42c454f85f317f613e440d404980a201242939209000614dc0a1830f061600f47cc81f900f60d1403a8095015602745d28c25153e3042055c3450a6e0dbc5bd832b1dfa0f0204ec37d091a0d5c217409580a2012429380030a6e050c187830b1f321c64556407b874a0f945564075800614dc0a1830f022201247cc8ee500a2000c29b8143061e0c2c01e807509420eb42c2836080f307445e3407580a201242939209000614dc0a1830b007a07e45bd8a4d06fa12b425c845b0aba0daa028c0490a4e4824001853702860c3c01e8f9903f23f54028807506e20dd400f84ff2426102c0aa814d026201e4545907280f309bc3ae8241023901d602480510a6e050c8d580030a6e050c18090b1061e0d140fc8075177a073c39583ec80eb3fec12691d680a314dc0a1852700a23f54001830103f20e9404591ab2162073c042916903521f845c940519faa2b1441e808a809314dc0a1803d009218bc028855f181d014602880030a6e050c187803d0222282c0fc827500fe021c08f81250ae61a7c0b2405180920b7c01e823b0a1e282c31785630c26000c29b8143061e0c2c0fc84a116f60df422d828f0d5e1ab438786eb2209012629b81430a7e0b0429280030a6e050c17b830f00924944076805105ca4514019818080a327f460640498a46000c29b814305ee0c3c03a8c0d03a62e8201ec4a503f2000c29b80ab0c564a4c16587070a4a00f40a1830f05ee01240288075152e44d492282c300123de489790491a9d01d629282e509c61282028c0030a6e050c1808ac50c7e138c17240498c5614a201ec62b0e0e00f4508803d05d64a4c292862b0e0e129416580ab1f3201240b49207096a4a44284804b05f2069c24a87c501ae043a024c2eb252602ac00180490586068c62281a70482132410b8046809300f43158707094a0b2c94980ab1f3207e40248c8b232e0bbc73e913518fa198c7b54049809200f4949851d0c561c1c0fc81a903160b641ca8acb05fd012600184c905d64a4c05581a70482085c0239049027d011e29b8046807b1294949862b007a05a490384b52522012c88f82310f8a41ec05580b6807b12949498f990c561c1c16580ab03f200f41be83811d4a41c4331845f00922c9c47d800f028206a41199114809321941368113247d00f625292931f320bac31582cb03f2116c240848702fe00f479b851b248a003c02481a70482088462e80ea8093091441b833c807b121c055803d188a41ea01ec62b0e0e02ac00181a70482085c22d8537007a1324023c7371f1a128201ec543111a3ada001c003008d00e6018808700fe0b447fd84b3034a2c8c227834708c9000e29b8039068a000c01e805f153e31ac02481cf19ea039c69b404989ee1ec201ec03d008f000c6ce403d807a2b840018039068a14dc20a84cd19ea1c141f6403d9b16000e01c83450a6e000c023837103f207fc01e8e2500be01247498d16807b017c01e80030072011c0ff8f9903f202ac1a2853700920ef41b4824300a234b4268882480a3073c1f68051037101267cc84a5015641cc88c8323081900f602381ff094a07e4055803d2232482402f83231062357201ecd2b000600e40238c2f034e337c01e8e431f320dc400f857d01560d1402482eb0d9638545328e3d00d70f5c4a440498006011c32a8e48808f00f401c8f5f00d601d401e803906fa01ac01e8039068a14dc0fc8b7b034e061405a81b503da01ec26690430be6147c1ee80790ce6128c27a8049008e349465a81191ce209f455080df1f9501ee6958cdf1d16009c24f87d706a62b1c6ad80bf04862db203ac98f03a62b84712406b80720d140358c9303f201ec5bd898e80d700f47af8038807b00f4001803906de0dd40358ba90076135c609406b80be000c01c81ff094a07e41ba806b069a263a035c03d099a000c01c81f906de0dd41a2853708421ec426b80b507ba13cc28f806b1a2d00f60018039034e0dbc1ba83451956389466f8c2f016a009c03a91f1007901d6617853700ea050c1868e3d160e392203ac00300720dbc7128c2f06ea32ac0d38cdf004e02d40ff84a503f20d14175803f0c9e196403a898f069a47c2001c09d0156000c04a81ff2176374204ac09d00060e14055803903f23e641bb81ff00b22dec6178303012a01c418c84e700be0ef413a8125023e042c04380050039000e0018385013a46d40558039068a14dc8c48b8916e20bac33b87011d32070c7228b530811070e1b992b08007027402f81cf070a46d405581f9038607fc5be8275022e000c68f8b531a59070e04e874b00ae02ac839914303860934206c40d1ab90e1604e8dff070a073c02f8d0b03f23fec1268d48870b46d43828dff236a00e41a2853715063a646858ae11bc5027601c809d06f5061601c83450a6e30bc92c8bc2813b) (ReplayFast.packedGroup 6 0x167c56d80b303b9005e00d8023094a012418f82bd062a0aec1ff8039034e2794017803d000600fc13a8063008215141ba8017127a056492584c51b6d010629b811b021230e201fc15b029601fc03282ab21b9008e024801b063a0b6c01c81a713ca0c7c0388f99094a07e41fb803f00820aec15e802307ea0a2c022804706de27442a386430281011e7cc804900360c7c01c81a713ca00fc02081f900e20c741fb802305760fd416d82bd0516011403b8047009d01de15e82bb0a8a01fc23a89d0809f04d401f4047807200f47cc8368808b2dec02d8045171a0fe2022cbc504be005477881c4808300fc024801b063a0fdc16d831f00e200f45088041097212bc1df90071cf212242118009248a14ba020c04900e207e41ca8a11092e01d400d831d063e00bc175803d000614dc0208009003e0afc03d855b054a132457180b70d5e1aac0d586970d1e02647c68a591ae501065088f9903f239e473984ad008202dc5bd805b248a00541e58479187e17f2020ce730a8a0fa417d403f8092006c18e83f700e200f40fc817f007e023450884910a7214bc02d851b10f2059425c90ce807f05fc024801b063a0fdc16d8039034e279418f8071007a07e415d82bd007e15cc23a80c4807f05fc00a80a7148600fc2a383bf0c8605ba01fc329079500e6024801b063a0c7c038803d094a07e460b81a910261d1c79a83f724e600e401182751ae100e6508809b1b42043430b802b80ae022a011c55322de2084153401b80360124038803d0352155c01181f90092006c015803d1f3212941898545003e114c047857d008200fc0d48abd1ff641cc5cb8107096612e42198039164204947278b34807f000c01f87810eb501067cc80230a8a007c229857d00920c4c015803d0006158449e803f9c22381c27d8d108057008c00d804905d6000c29b82cd09b200bc18c8545099240fc37886c30c823fd41ef8049063212943b892090c5e16843318d32804700bc00d804905d607e40018537099200ac0118163207e1bc436186410a023192011c02b0046006c631402b80060124011801b05d614dc05a877f1c1e3612011c049062601e200dc02b0046006c05592fc8057008c00d802f034e012417580030a6e132412082171f1a333c35b8c388047006c01781a7009200f40fc8241042e008c04e92fc80470bac001853709923e342af8cd08037012417580030a6e161c904859b093a1bec33d801b24a2008c1d98d071ba9008e904801b24a2012403a849705121aac34786b305d614dc0018587093a1bdc37d867b0df219442cd84c90a46147411e842d0c5e00bc0d3803d1f3212940fc826f04ea021485d8e4d0486045c03f80871fd63ab44ac83c514ca13a42a0820b003a008c1d980450e7209dc020803f137a02cc36d814703ba033c0278101036200ac709843f1c19011606b8040803700f405f827500920bac29b80030b0e127437c865100ea48240178071007a006c011800f008248dc02385770f9a122a00dc1f9009201e404982bd017e045c01e826f05760d1418982eb0a6e000c2c3849d0df2196c2169209080a030c094837d16f6006c7f5801d008a011c3ad80770431011e0248079062601d424b82890d5e1a5c00184c9034e0bac0238fbf0a9d030e03c8049057a0a2c03a90c1025d02fe02482eb0a6e166c0d3858e813b3e64038826f049e42ec0428275010e01fc09280bf048202743b884e718c102fe100824105720b6c18c907d0a8a15f2055c03d11ca09d413781a7009201c417584a50006090410b820700f21324189804720fa284441084e8813b021485d8a650ee10256024807103f21d1c12581a8812701240388495142200f47cc84a503f201ec00480151cf239cc2578643240e2e5c7848313047a07041088489203a0974137862480f74824038849514223e6491b914d232e39343319207079240740e04079809201c418f831900f2436c219891703524824007859b0a4648dc03d80b7142101ee224813d02fe25e203cc049063e0c648da802f00e20bac01e81f900060fac2168079034e01ec1bd8b7b0a6e157c1208217008e3e3466c848a80f701e40d38049063e10b48da849700ea00bc03882eb03f2000c29b8a11072a0a9457186ab0d1e090410b80471f1a06ac04c4079809200f409381a880eb0124038805186c6035c452402f822201d40288117009201c401e81f904de00bc508807b094100be01e826f048601d40288117005e01247cc83450576024c726902f175a01e46194093807a09bc03a8051022e07e403dcb7b049a2f545e78359173101d60fc8075223241cc7fd853f095a12e49178111049a2f5a03ac111005e15140288f9902563d5c01e8125003e019c024807103f239341378075057640bc9308ee106c62f9c03d822f171a06dc0498405092e0a24359865f0f8e0c8203dc07f01ba080411080c3138e125c18e8289080a1acc07a86e511ba235c9364075878e02b435881a880a300f413a8110805f0144024831900e20bac00185370b0e48246eb849d001e00cc01786fb246e19ec03a84a1076501d61c18b8d02210146024807105d600f4001853700ea014403d8095013a06a45da906d068a284404280ec813b069c08e4095863201c417581f9000614dc5bd907300ae06b48368bb5034e436c55887e11ae101ee024831900e2)) (q (ReplayFast.packedGroup 6 0x18b40bd8bb700c204ca019cced1a72242469b400b8062002c0db4031937609a477d400b8062002c0418533027e47a40858089062600ca044c5a5109500ce085800b206a31140804031810647a40b481f31fa63bec08584308017002c018854509a5002e00580318a8a020c8f4831f02d210ca005c0830a6604fc16a800b0c52151496440078062001c047837101160e4c0414031800e007c7bc80310522199a018c033011e0dc400383750116007c7bc803101122c54341408982f6022c2fc84df071a180c84d82390ade3512019c08f06e2001c1ba808b072600cc00f83fd070613fc044875908160cbc95f86070bf218041f981b5109e062c14c82951ad500ce00f8f79011e0dd41e886c504d63f5427f4007811e0c4c00381b700630dc41ba8b4f07222c5427f40078626023c15d8371003e001c1c78b4f1fce0e7416e81770236082489f40078166001c18981dd017e09ac0dc40078626001c14881dc800f023c15d8545003e0414019808f017e001c03f81b8800f06a40fa84ff02f6023c1ba81ed0062047c0038127249507b623284ff02f6023c1ba801f0516089419c8b2308660a5c2724105820a2d3c7f3839d05ba082464441dd81063f9c0dbc0dd01ae02fa0cec203171900ce0418fe7036e0c6411a87ab003e134401980891ef60336255900a806706a4089801f09a2020c0ce854503d21eac202807f051600740f6814b019a00cc0ee41ed8352044c00f807f003a0a2c08c84d1010606743d58411165608941f182c904de145421941dd824e3adc02841b781061eac30b4147828e32ca0cbc1b30a1a01ea0b9c17302c5059e0eb808282c7059c09bc3b10285034611b8142801f04dc0b48f9f01a20dcc24085df036e058c0ee8665001e0b9c1f889ed032d003e2ec85d3026e12040b48f9f036e058c00783730bbe00d401b842f1e62065a007c343001e24b20eec38720962b720b1c13706de0c7c0db816902c603ac74d866482c7177c2ec8137090206dc1b783730ba60c7c0b48163258e2e2a0b1c16902c614cc1c4872510c6083a0ecc3b102dd06de09b836f06e6177c0b4831908720c640cb841f1e621cd45724197990204d209bc5d90bbe065c75d808d032e05a47cf85d90bbe174c0ec833f036e1994392813709a2077406f810100260b4c8cb8c2d1df62aec1028021003906de0db81dd8c4a04020ecc3370189065e0b48f9f032e177c75c91970201000e001833483a3000c12b419f8006067a0e2c00309e1070e00182d6800f000c00341c18006160a0dcc0030aa106de00185a6836b000c30c41b180060d2a0d6c00305d9068e001857481c3000c070419980061a220c5c0030731061600185708303000c2b34177800609220b7c0030ebd058e001856482b3000c18b415380063aca012c0030049051e00182928283000c29d413f800619b209ec0030a3104d600183548263000c288412f80060662094c0031275049e001846e8237000c2234119800613b2089c00309a9043e00184c0821b000c56f410b80061262084c00308f50406001845681eb000c21e40eb8006385a06fc003084903760018406818b000c16240c380060d0205fc003064902ce00182ac815f000c14040ab80064282053c00303dd028e00191da813b000c86c409b8006467204cc0030bd90256001825a8127000c12c408b8006089a042c0030a69020e00181fc80f7000c0fb40798006227a03bc00314a901d600189ea80e3000c473406f8006028a035c00311bd0196001889a80c7000c43d405d800626d202dc0030105015e0018994809f000c471404980062642023c0031151011600189408083000c49f403f800623a201ec00314b500e600189b68067087428381ca805f2284741402b80ba02ba011c0ed062233fa00dc08d015a2e341f98b92800707fc0014017886e00c411191148007012400d831d005e0bac01e80030a6e00e40d38017004600ac01988db0482132410b8f8d187a1dfc66d4033a412245c0079236805701c40fc831d00b60c7c2b09073223212cc90486d111b60ba40198b8d1b91008e024801b063e00bc01e8f9903f200ac2a2801f00460234044837504ea15f401f907a8057005c24b80750092006c18f803d005631348cb88db1f321b4c726402b80e215dc30d828d1112122c35986e521c5008e00b803900ea012400d831d063e00bc038803d1f3207e42a2801f00460dd487c8041104e00ac3ad88891d6d01060fc804900360c740388039002e0c7c00f802300fe15cc5c680330406245c120403f84c200ae213806b2495008e7cc83bb1422021448b828b04c210a421340178072069c024801b063e00bc038803d094a000c29b802307fe054c0a58017142200ac01f8041010a007c098855502124a2a020c1a70036012401782eb189a03cc087403f84ea02348cb402b809201c400b8a110036129401183ff02a60c7c017803d1f3207e45bd8459005600fc1f0848f24e203cc0b681d912c201bc653403f83f22dec00b801b094a008c1ff814b02a600f47cc901d025d005e00d84a500460ffc0a58049063a0b6c01c849700ea0c7c01e8f9903f20af418a801703562dec02b837d08a21234305832305121aac34781a7005e012417580030a6e132401f80b50efe2b6c661403f800613240d3804900360c7401782eb0a6e0254904851d186e) (ReplayFast.packedGroup 6 0x9ca015c11f011a015427f8377001b29b40d3800d013a0dc47ba837325be33b41ed834505661aec31e811d236a402433e878100563dec03180611a72152402c804103910166021812f04ea00d6092918a805700d40f3838900550036536800d011a01f2006c1a700e20164303813d09fa13840f4808501d605ec9278e610ff60e2c0b280ef0abe48cc006827a80b302040d3807100b204640f3802d249e0a5c03d85ff222a15e42af407b812e01640a680710102069c08c82970e4a099425b81e7005a493c0ad823316d6069202cc081013a2e3402c812f07760a1c0e180f080b3020404e8b8d077607d414b80590bfe08b488a405981020a5c0d3924f00b2025c0388c21094e112c03d8ee90abd01ee03881a7249e01ec2af409d834e29b462240978102069c536812b188902060d38a6d1ef501ee2cd8169050e15140208b6d1a72100c0864071834e02046b88071025e01ea038c0810a8a02345368049063e01c203dc059050e0b1c03d408194da02da03ec1a7188901ee17e82110b562d6a039c297075e0bf202ec0df0656022a02bc06b02d9012600380730256010417e86ef082e047c0bd8049050e12dc1238fc709720d3a024c07300fe021c020924f05fa04ac00386ef082e01241018b8d028a015c0f3822b08ca10e48ba843080af0bf4020924f00e604ac00386ef082e01240a290cb086101260a2818f0c2e251a01cc05d0072015c071804880e7493c8ff807280f303b4027c0f301b901060208265009e07140a240638c2e2dc2027c063009e0104132826701ca185c83d4071826a070477581cf167d013e14880418082041c4cd804f00e208e40fa81a7053649fc756855f00f20a1c4c2911921ad01e610983752356205c06890d3017d01c602081f5020e49ac2fa826120e6266c02781da808307d402083fd1ae201c4318829d0292052c93f915d165e49bc0d08079223249f44c94079809635c47488f7d069224f46b540738abe35c2038c0411ae2018e027855e808307d411c852107fa08fc02780630082019600c8045876200fa020c16b01a6010403e809f05c24a22020c0d30082011475a81290a1a37548ae8d42808b0ec4022404187620102031c1d906cd013e31682670b723b742f1825104ce3a3c1c181f5009e3c2c0a4927f1dfe44648398665035212cc2db404f84ce17ec11c8a2f1f3e41ca023c29101d900fe0a98071007e020c0238eb701ba070404e80ab0a661da201fc063007e01ac0b680650c6201cc2d685af009e01e4241861124d501ce0708063007e00640ba80710e2e027420c8171028501c6031803f08e60382031c0dd0382019403880630166043a038c11702a50196070806500e101ae1d4801985b201ac0fa80b900d618c40e08019020206cc11f926b01420612035c1c1003204040d9806b0101006605c807b0c46006403981b302d2012c3148a6f04d607344d2808080e701cc2e3809680e700640fd80dd08c216b405c81c100f6188c23387210d5201cc05e8401076e1c7409c871e817302e403281fa814311cc0fd406b810601ac0fd4097832e077a035c07b08e63adc06e81c123d21002032c0a1027e019407f83b5012e02ec1d8806a8177028409f806501fe0ed404b81750ada103c1d48a09076211740b68103007d025e05e856d00f6106c2348713074e1b9436a816d0f7a0f9c081813b141206ca032c0a10836187c03280bd0176378438686951f7d019620d8097036a0194371870f0545025e0508587027e10c41d481c10482025c0b640ff827e106c30f80ff020a05d40da83b109362b5c22e804e820b028405e810515f60202082c0a1017a01ec07f8217027e161c219841b0c3e378438986d50f7a0064093855f036639041d1850b090605b207fc0a10dc61c3c07f83b1095202f207fc0a1095201aa050c0d90266028407f80dd03820b4c004921681ff028409f80ff04d212147e940ff814204fc1da841b020a062c1d880ff09d610ec75b810308e205b20c5c41b00f6011c1d48eb702da11740814105954a03fc0ba83b1009e01e422e89890db21b9a07fc587039a006407f845d0b62110c36b86df020a1b9a09fc0d90265028606c80a1027e037405081c105a6062c23b83a902d9062e20d80a1036a1b8c38782a300ca1ba435a81750c3e2c842f7828d047222aa050c1b303161b8437581b701ba070406c80a108ee05b42e881de836f01ec4e48018831706cc23980d9014201ec0c583b5083649b409c80dd03820e9c0b6847700321c7c7a889c88317161c06c841b0316019415187130dca06d403d81b30142038c84f81cd092e03740e083a7042628cc169816d06e6485a0dac17507624a5c01f406581760ec4032418b95ea3a0c21c82d301b904fe1d880628267018c1d880a0820703747b68102824f493c5528239113104160e08175092e05ac03d8097074e05b2081c0190762013a080c00921ed02ce004839280e710b4379921905a6056c1da80730721025e1358ae7090e094c2d980091f120dda042c1e90109023e80080271a110226643835f06ca380a030c53d01c1004e7f380b2801f161c594400b8abe0026005826b0c5a2a9400782530fe244bc19d8c210026002402c847e801f002c552826b02f6003c940846b0b6601840448545010e025c081846c8113012c7c4903480c309ac7c3846b154a))) (q (q (ReplayFast.packedGroup 6 0x8342af92e480131634004806900ce020c135845500ea001c31c407580d2020c135806d82f61a6a034c00d00120e4c06280678012121c1bb800706f900f601483b1007a00a4041800d086647a41d08074807b00a40418433080a03843e68f2f001a3adc1d0845d23d201dc0618101007900a601480d701c100a606b802901a6020c00684051d6e0e9c07480bf097e0e4c7a48009059d00a606380d30162020c00680290a1a086a014c02900120e4c02840018002019c034801880cf019c041800d080a01b403780b1018603a475b853300f501b60008083080a01b40cf852d10e60ec475b80c31e92028a03dc3a708b6068c1bc852c807742e475b4001800201b4034852d0076030c03cc083001a000c299839323d23f9c16a832d035210cc189908f05e500ee000806d00d214b40338083001a030c7f383130e150006041800d00020c4c7f38405018602fc0418fe71e5e0142000c0670106003417581d700060004580854b1f860d6a000c067010600348da800303520bac0eb8001007601e415a86b90d7639c431e81d3176a495c26d8779032501e60e98c028003019c041800d05d6075c001800123de3f0c3bf8cd28003020c00682eb236a418c00080d315d5018629e90a680bb000c1384031811e3342006c061001a00c402e917b23e501360268e4080bb00c4006805d061a00ea02ec30b001900c6030800d152a15141c9808a801b07d40a183b10006050c01881791e820e7c07b8a4103561ab4375868b03aa037c7a4800d01f216d40b1403182e6074401880df001b003480c86b30dca000c03c805d04d202bc045405d80ce003480c86b30dca01e41be915700f6050c02e8327097901ee0a1800d07621b9c0c14079801a116c24391570dce15a2018c0df011607440b9800314820e4c7a48031026e03e407d809080e7000c3d2808f11f1018e00188f880c340540064059837606f4142404998fe37d2016cd5503a6315a006c00303520034030808300b200b403c81e508c500360318405005a00342d2807900e6012203cc06100e20032031c00300c606a2039c06100b200b4472819b2091018e030800d00c601c6085809280c700b4030805901060794231807111ca09540314071805a018402c808303ca118c314819b0bc2175c82480639636355a030c05900b70a440124059801a306402c85310019016600391ab0019014e18483111a8d01265eb8d5d0622355a01dc03b185d00ce63881d31b5d008e0fa8291053200cc34d805f1ff646ac0038022805b00341d5802c80670104519402d875a016a00bc003131e006c39b400d836200940c380170056066c04181d7001a08f40b9802d0092006c6198bd50b3615240198c248093000c6718cc30b36152466d8033a3f20542016c26f0106356c72488e520be45744c78b31024a07ac486402b847e009600181a8802f005c0d88003035208fc04181d7001a09d42ef80251aba4124520808a804b06c404181d7001a050c29e82750bbe1324012801b186500960018ce28037020c0eb84db0329005e0d88003035208fc04181d7001a0aa413a400d8006012c02f811102e6333c92b85eb2001000e015801703c2069c0068d311ae2152400d80031f1224a200bc1e1034e00346988d710a92000c00d804b16ba24a2006c1e1010611f4126826704ca060414b8ebd0c1a055c3fd81a70036000c006837b06fa005c32682bb0626123459783ef01c9006e001801b005607840d3808308fa0994133824d1a720094289850d0a5a026c248815918b100ae0d380031889006e00181a723f9005e0f081f11d7a055c0418181014e0a5c00b896e800700ac016804900060104148847d00360a1c046826316da493c67692df1a720f6c0cc401b809200ac0018041005a00341e283770bbe09ca001c08303ce0124001802d001a00cc0468b8d00362cf47e0401b80360e5c5054033805a01240068033078a09b2019c049005a00341e2808303c2012401581e700b2170c016800d160a0dda001c003005a0c7a001c1a70066078400180411ff500ce0158049034e00cc774827f00a6046402c8e4c80a700cc0d381f5165e014a019c1a7006601040fa80531d62203a029c049052e0104016802b2006406c69c82f102e6493c2ea8383222900ce015802d0092069c006811900b234e46998bb919da0294183817306a2171c0194049834e00ac0248d3100822db480183fd16be496a024c08303c23dea016c00d000e00b4024808303c233fc1c980788093069c016804103ea3fec7bd402d834e00ac1e6802b000e00b40248053165e3f3c36487ae80a71344003901b156d01260fa802d803e00ac0068083022604bc34881e11ef2007c13c84d1000e0c6c0668797024a01fc112402b834e35c40d3802b0106078430b402b834e019c00681f500820a5c17e802b02aa056c016846500a63b4402a81a100c20e34295804909fe2b1418c84d307362c4c1dc843509ba3412024c2fd0256012451f873507460c741bf80d080c3069c17e81f5052e00ac02a822b005a3b44020854d00c201cc0658049042a10c2030c1a705fa07d414b82950056015411584a70a9a0684029800d011a0ff427f90e509a60a84246837680ab0104819402b85fa0a5414b804103ea00ac0b28229031a21a2015c2fd052a2cac0208055023e0454046802b0902) (ReplayFast.packedGroup 6 0x140a02bc057004a08f40058f9d1b85015e01281a7002a07d402b805b8076003202bc00b026a0bac023c6450b1100fe01f86451b6100ce7e6804b205d00560198015004a002c8bb854900ae3fbc0418299047e3e7c2af851b098501166d380d901ae36a47718dbc8067011400a8025034e011c04182991d5a002c088805b1352400c020812d050641ec0798033092623e202dcdc901e62d42022ca95002b009400580450b362d4c7cf805722ba130c00a81c680af011c0124055a0f601260008438808f08e40414045834e36c402f8cd10d1a375201fce591b6100960058025023a358402f830924f24a1c3c580d707aa0f6c1a288f51ace35ac8b984451ac5008629e8516801700fc021855f004200fc14880450016152411e859922ba417c8fc8011063e327c17a810b00c50086005803f004206a401a81f500aa2cbc4234021808e0a5c14a8021007e002c2a489f5035207d40be8ca1165e08a41158fcd02ca015c065831f0091015e090840b013101261fd8412808f002c18f803f008a002c6228a95038201740239188801700fc0218b530015011602188e4801700fc2a4800b008a3dd40248001231200d41a282950082098c25b808c80933dd402b4045804a002c7ba91d92311002e01f854913ea010c7ba804900ae00d414a8297008207d45b682730dde04c4143812b1eb20f140058a010089015e01281430762057201ac1a9008609d408c812f006901267ba858b0092000402b816e80933dd40a180570b1500fe024805b00c20a44073810b152a0c7c03140198032221401f405d80ba0472030c04900b602b41a2829101ce042c030806300d200048c44063828600248e540618092016c14880e700e1016e02d8d7f009206a4001864523120d141318b8080b735fc0308be68093016c18f805b05d6018c0248001034e019c76686452312379c03680d70f5101b61ed8cd91de63372033cc33148a2eb202dc06700c60a4400480490c8a016c8c4406780c60a44004804911d63774181835b16e24ad48d9404980c60a44033806905d6301470081a719aa15ec024806b810603cc0eb808e80d30bac1488c050002069c66a857b1c01019e03182910012018c7008c05034e335401380fd03ae05da031cbe71b4235fc6378a4500c30c246cf405d81e635da02dc5cb18fa3bcc04440578a7a35f2028c45f02d22b52023c34501bd01162c8899316e6171201bc23f006d00f6041860911b500ee000831e807333fc07980ec806f0c7446d82d302820372015cd451d5a370a014c2eb0012020c1c982c080471f5c0c4401d826a00260068082800b088405683bd04ea05dc102808701522e32000c003035200140048001011a0e0c003801d004618a402581690b2a01e42f08dd716a9000600e80050012020c00083131fce06b2000c025236a00a40028009003a00040bf82eb0b0e10b4314804b02d208f42ca87c5002e2eb2014c01d01064b1c20280c500760142002c029000a00ac01b80c900bd00de002800303522d4c6198037000600740d48b530052001404181d705d609bc6578d5f049a02d47e18736806f0074014803c805700a4002801d0106075c175802b007200dc01e4039800a000c0d48b53186500de8da8039003600dc2c3855f195d00e6001873711ca330a01bc08303ae02d47e1402b80be044402e8c7880530014001801d0106075c1758007236a00a402f81111b5e333c01b90008053000c00e8083000a06a4056802b19c609d41378cc300523ff2015c007000600740d482eb0106075c00291b5005637fc6178027006e392410f8190805702b41a2808303ae136c0158c03056a131c35c85871f2e0902015c0ad068a020c0eb900100361a042c386bf056a352c13a826f048200a61028125010e1daa002c0030352074c014800516a6310a002c01d010600140e984cd0052075c175802b173e01848f7402b805213340e9802b003a020c0eb82eb062600f429e859f20b21b3c5d04029839e13340158005000600740d4808303ae0bac00380390052342c0308bbc8073001c04180030dda07943a58147197900ae002800303a600ac61c8007199100ae088805f0992007404181d705d60182014c083005609d2002c0290006007404181d703a6073c0028039007a132c61a88e5186d00f6220898e8073017c2658062800b00a4001801d0352020c0eb800500be132c5a98cd0806f1a0435f82b5056e035c03540058052007413a801d000606a404182eb015a0d14015810b023e049426782b50d7618f435c8e71039e0abc0eb81dd078a00141988109006e32d45948587001632e201bc0270d1a06446738217029e0902014c003003a06a40418111039e00a413a802b16fa1a345d7402b815a021c03f92510e96078c0ce8b468053074c0018ba90d1a2e52011c01d005200f4022401d803a00ac219401d804600e4061803700de000c00e83a90a5900de01180390186000c1d3852d003b0b4c5a7841d006e06fc18c82bb057a072c27783c3003900e6032802301aa140c070402980520062011c1f50046016c036402383ea015c1a280411ff6001c0048003004a0a4411f8239008e008c5bf928b236a009c15a829f2152416c35c80d7019e18dc1d88003251600e415881af1f2a34aa02bc06700ae035c1234067850e01047fd800700120094148823f0472)) (q (ReplayFast.packedGroup 5 0x19e435f802b0af632f461b9189163a0cca015c0051a920db48c440298b3600142264013960e0e0404a401180160044807800700a2004c00c80230a7a306c07040138016004480780510a8a020c1c98007034e013c04181d7000a35546a98d51099a00a429e90a701c20f4c66b4011834e00440098025800a34fc6a081110622005c2bd808303ae15fc0394017800a32ea009c013034e001400b8019003e008c0129043173100962648160804700145ea401f800a2ec200bc0130022002c26881a7000a007400f8083030e00f42c381690b32005c02c826e803f007c0028c5b0efe356a00fc0050d4230dc35b8cc2803b001401680051aa615ec65f40138026004400a830b003300145e94015800a2f42009c011000a0c3c1868d528023002c0d380050b36394a006c0010011002e17e8005800a002c00681f500821bbc7fd8015002235c47bd900f0025004600a800d000a002c00380231b92004401b81c0802b003400280410dde07d40058007052a0a4414b811b1942000c5978e8321160292009c007023a02946b780f3099a062402f8d671ad619e406083cf0cc2036c08b8c0b098a3592002c0050016008c00940058016004c2688549001a010c7e78035000a16642c9808320be1d9c2534013802635c4009800b001a001c0d38dc90222017c00892c119a2059c04740138016003400385450106004c0d48003023a029407983930031004e0068083001614140738007003e069c0858015000a1b1453880cb00250056005800d0a0a039c08580071d5a004e1d180be801b007400a800d0522004a006c00d003b152400e800a80471344019401d96ba05a47c4400d801a005663d811100be1adc6ea400d8026069c3eb800d003a0bac00a8c31238638fc4928ce0802b004c0d3808303ae003400e8025047a088410b8015016e093482486cd03c600bc09188db0099005617580230ce639c400a402585d600ac05b816f004619e43288025016e008c3398e710a7a30cc8008ce2801b020c005801d00020032015c24d031d009671f8c311246338200ac0150d0a2eb431d8c42802b30cc31d8ce280272f9c6d08c6f0d6e367a008c0f3022100361898012801700540eb800b03ea00940d38057002200341758001005609042cc859302be2dfc67f83d916fe4a2c01c849301d900ae6e4811100be03cc018401180ae0094005801503ea3ab401f802b22ba00442a491b50482012c7fe85990b262dac8fc815f02160ba45848044807f002c012801503ea015c1208ead034e00fc2a48ffd0b32164c7f783ff02be0c7c02382e31611015e00a805b00ae0c7c09a4057804a05bc02b8b5303e6) (q (ReplayFast.packedGroup 4 0x4741878005000234e40d48003076619d431e800f000a0bf469c8003076619d431e855f0b8e0082000c1a7001600040fa82910532044400391b50026001469e8017004e002400680411ff62b4a006c0051a7a08fc34d919716f60154639857f20b50026013902501ae1912003c0051a8208fc00280170012001c0208ffb15a600144468d3e80130c3c11f8009009215fc0324009804e132481280d701e9000600581a70022003408880051a8246d400980051a7a005c2bd8009002a000469f401385d641e472d400d8022069c0068019003e008c3468028801b003405683450022069c00280131a92006c8c48f330d82194c6608005001200044918d52803700148d44013801a020c0eb80ad068a00440d38013003a006c8c4401d834e004404181d70026001465e857b003700ec0044013800a0bac18480090bca32f2006c011034e004c08880051a7a350400b8025061200342bd40138022002c0d38012802b020c0eb872d003610ac0474013800a00740118029002629145cc4013805200640098305002900a60028bcc803b0014014801d005600b4017806b109100be0028c3703a6330a016c02b236a062433c86511246062433c86bf000a301c65e402b800a0c1c1888d48803b00146a98053003900a68da8005160e004c01480010312) (ReplayFast.packedGroup 0 0x140008d370002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28707 : (runProg 6 (evenMask 217) (s28707,get4 s28707 0) p28707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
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
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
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
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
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
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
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
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h18 h26 h40 h48 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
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
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u25 := (R u26 (R u18 (R u10 Z1296 10) 18) 26)
  have u28 := (R u26 (R u18 (R u10 Z1302 10) 18) 26)
  have u30 := (R u26 (R u18 (R u10 Z1305 10) 18) 26)
  have u58 := (R u26 (R u18 (R u10 Z1308 10) 18) 26)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28707 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5758,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2240,(R (R Z6845 u68 68) u116 116),Z2240,Z2240⟩,⟨(R u127 Z3254 127),(R (R Z7767 u58 58) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z284,(R (R Z4942 u76 76) u86 86),Z284,Z284⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5988 u30 30) u68 68),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2382,Z6997,Z2382,Z2382⟩,Z3505⟩,⟨⟨Z643,(R Z5095 u106 106),Z643,Z643⟩,⟨(R u40 Z1830 40),(R Z6436 u25 25),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2743 113),(R Z7440 u30 30),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3813⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5398 u86 86) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6692 u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z3062 127),(R Z7655 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4302 u86 86)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z4811,(R (R (R Z87 u68 68) u74 74) u82 82),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1370,Z5780,Z1370,Z1370⟩,⟨Z2257,(R Z6874 u68 68),Z2257,Z2257⟩,⟨(R u63 Z3271 63),(R Z7812 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z5002 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6040,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2511 49),(R Z7029 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3593⟩,⟨⟨Z706,Z5159,Z706,Z706⟩,⟨Z1871,(R (R Z6484 u28 28) u116 116),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z7481 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3878⟩,⟨⟨(R u84 Z952 84),(R Z5474 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6722 u68 68),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z3119 u116 116),(R (R (R Z7687 u28 28) u58 58) u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4514⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z4865,(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5805,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2316 u47 47),(R Z6930 u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3322,(R (R Z7848 u58 58) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z5023 u76 76),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1757,Z6236,Z1757,Z1757⟩,⟨(R u113 Z2540 113),(R (R Z7329 u25 25) u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3641⟩,⟨⟨(R u15 Z732 15),Z5191,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1922,(R Z6558 u116 116),Z1922,Z1922⟩,⟨Z2912,(R (R (R Z7585 u25 25) u30 30) u116 116),Z2912,Z2912⟩,Z4044⟩,⟨⟨Z1069,(R Z5637 u106 106),Z1069,Z1069⟩,⟨Z2122,(R Z6789 u68 68),Z2122,Z2122⟩,⟨(R u127 Z3165 127),(R (R Z7721 u30 30) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4886 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1497,(R Z5842 u106 106),Z1497,Z1497⟩,⟨(R u48 Z2351 48),(R Z6972 u28 28),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3418⟩,⟨⟨(R u15 Z519 15),(R Z5045 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1812,(R Z6304 u28 28),Z1812,Z1812⟩,⟨(R u113 Z2633 113),(R (R Z7396 u58 58) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3759⟩,⟨⟨(R u79 Z754 79),(R Z5376 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1938 40),(R Z6618 u116 116),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7633 u28 28) u30 30),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4150⟩,⟨⟨(R u88 Z1156 88),(R Z5718 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2191,(R (R Z6825 u28 28) u68 68),Z2191,Z2191⟩,⟨(R Z3224 u118 118),Z7744,(R Z3224 u118 118),(R Z3224 u118 118)⟩,(R Z4742 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4789 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1277,Z5763,Z1277,Z1277⟩,⟨Z2244,(R Z6851 u68 68),Z2244,Z2244⟩,⟨(R u127 Z3258 127),(R Z7775 u58 58),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4946 u76 76) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5996 u68 68),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R (R Z2395 u106 106) u112 112),Z7005,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3527⟩,⟨⟨(R u79 Z648 79),(R Z5141 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1834,(R (R Z6444 u25 25) u118 118),Z1834,Z1834⟩,⟨Z2762,Z7444,Z2762,Z2762⟩,Z3830⟩,⟨⟨(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20),(R Z5406 u86 86),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20),(R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20)⟩,⟨Z2016,(R (R Z6702 u116 116) u118 118),Z2016,Z2016⟩,⟨(R (R Z3093 u28 28) u58 58),(R Z7663 u28 28),(R (R Z3093 u28 28) u58 58),(R (R Z3093 u28 28) u58 58)⟩,Z4331⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4849,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z5788,Z1381,Z1381⟩,⟨(R u48 Z2261 48),(R (R Z6878 u68 68) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u127 Z3291 127),(R (R Z7817 u58 58) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z5009 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6066,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z7033 u58 58),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3613⟩,⟨⟨Z713,Z5164,Z713,Z713⟩,⟨Z1896,(R Z6512 u30 30),Z1896,Z1896⟩,⟨(R u127 Z2841 127),(R Z7485 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3886⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z5486,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z6728 u68 68) u116 116),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R Z3123 u116 116),(R Z7692 u30 30),(R Z3123 u116 116),(R Z3123 u116 116)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4869 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1470 u25 25) u30 30),Z5815,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨Z2330,Z6936,Z2330,Z2330⟩,⟨Z3328,(R (R (R Z7852 u58 58) u116 116) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z450 65),(R Z5028 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1762 u106 106),(R Z6252 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z7343 u30 30),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3661⟩,⟨⟨(R u79 Z742 79),(R (R Z5356 u86 86) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1926 40),(R Z6568 u58 58),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2947 113),(R (R Z7594 u25 25) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4060 u76 76) u86 86)⟩,⟨⟨(R Z1074 u86 86),Z5678,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2133 u106 106),(R (R (R Z6806 u25 25) u28 28) u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3198 u58 58),(R (R Z7726 u30 30) u58 58),(R Z3198 u58 58),(R Z3198 u58 58)⟩,Z4702⟩⟩,⟨⟨⟨Z261,Z4896,Z261,Z261⟩,⟨Z1536,(R Z5851 u106 106),Z1536,Z1536⟩,⟨Z2355,(R Z6978 u28 28),Z2355,Z2355⟩,Z3452⟩,⟨⟨(R u79 Z551 79),(R Z5055 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1817,Z6334,Z1817,Z1817⟩,⟨(R Z2645 u116 116),(R (R Z7422 u25 25) u58 58),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3764⟩,⟨⟨(R u15 Z761 15),(R Z5381 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1942,Z6656,Z1942,Z1942⟩,⟨(R u63 Z3019 63),(R (R Z7638 u28 28) u30 30),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4178⟩,⟨⟨(R u88 Z1162 88),(R Z5725 u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u47 47),(R (R Z6829 u30 30) u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3228 u118 118),Z7755,(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4794 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1285 u90 90),(R Z5768 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u48 Z2249 48),(R Z6858 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3263 127),(R Z7792 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4957 u76 76),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1643 88),(R Z6014 u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2400 u106 106) u112 112),Z7012,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3538⟩,⟨⟨(R u79 Z659 79),Z5148,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1838,(R Z6456 u28 28),Z1838,Z1838⟩,⟨Z2771,Z7457,Z2771,Z2771⟩,Z3861⟩,⟨⟨(R (R Z938 u17 17) u20 20),Z5440,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z6710 u58 58) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3100,(R (R Z7679 u28 28) u116 116),Z3100,Z3100⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4856,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,Z5793,Z1389,Z1389⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z6882 u58 58) u68 68) u116 116),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3297 127),(R Z7839 u58 58),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z353,(R (R Z5014 u76 76) u106 106),Z353,Z353⟩,⟨Z1733,Z6082,Z1733,Z1733⟩,⟨(R u113 Z2529 113),(R Z7296 u30 30),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3617⟩,⟨⟨(R Z720 u74 74),Z5170,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1905,(R (R Z6522 u30 30) u116 116),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R (R (R Z7567 u25 25) u28 28) u30 30),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R Z3986 u86 86)⟩,⟨⟨Z1027,(R Z5492 u106 106),Z1027,Z1027⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z6766 u25 25) u68 68),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3140 63),(R (R Z7696 u30 30) u58 58),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1480,(R Z5821 u106 106),Z1480,Z1480⟩,⟨Z2342,(R Z6943 u116 116),Z2342,Z2342⟩,Z3357⟩,⟨⟨(R u26 (R u10 Z469 10) 26),(R Z5033 u76 76),(R u26 (R u10 Z469 10) 26),(R u26 (R u10 Z469 10) 26)⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u113 Z2575 113),(R (R Z7352 u30 30) u58 58),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3713⟩,⟨⟨(R u79 Z746 79),(R (R Z5366 u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1930,Z6588,Z1930,Z1930⟩,⟨(R u113 Z2956 113),(R Z7623 u25 25),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4084 u76 76)⟩,⟨⟨Z1086,Z5705,Z1086,Z1086⟩,⟨(R u10 Z2140 10),(R (R Z6813 u25 25) u68 68),(R u10 Z2140 10),(R u10 Z2140 10)⟩,⟨(R (R Z3203 u30 30) u58 58),(R (R (R Z7730 u30 30) u116 116) u118 118),(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩,Z4726⟩⟩,⟨⟨⟨(R Z268 u2 2),(R (R Z4905 u76 76) u86 86),(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R Z1550 u86 86),(R Z5954 u68 68),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u48 Z2359 48),(R Z6982 u30 30),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨(R Z562 u76 76),(R Z5079 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1821,(R (R Z6404 u25 25) u28 28),Z1821,Z1821⟩,⟨(R Z2673 u20 20),(R Z7429 u28 28),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3793⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5387 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1957,(R Z6670 u58 58),Z1957,Z1957⟩,⟨(R u63 Z3037 63),(R (R (R Z7642 u28 28) u30 30) u58 58),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4266 u86 86)⟩,⟨⟨Z1171,Z5745,Z1171,Z1171⟩,⟨Z2223,(R (R Z6835 u30 30) u68 68),Z2223,Z2223⟩,⟨(R u63 Z3241 63),Z7759,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4752 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4803,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z5773 u106 106),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u48 Z2253 48),(R Z6869 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7807 u58 58),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4986 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u88 Z1649 88),(R (R Z6022 u68 68) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7024 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3578⟩,⟨⟨Z686,Z5154,Z686,Z686⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6472 u28 28),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2776,(R Z7466 u118 118),Z2776,Z2776⟩,Z3868⟩,⟨⟨(R u84 Z948 84),Z5465,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z6718 u25 25) u68 68),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z3110,(R (R Z7683 u28 28) u118 118),Z3110,Z3110⟩,Z4494⟩⟩,⟨⟨⟨Z146,Z4860,Z146,Z146⟩,⟨(R u84 Z1425 84),(R Z5799 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z6921 u30 30),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3318,(R Z7844 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u88 Z382 88),(R Z5019 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1737 u2 2),(R Z6092 u116 116),(R Z1737 u2 2),(R Z1737 u2 2)⟩,⟨(R u113 Z2534 113),(R Z7306 u58 58),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632⟩,⟨⟨(R u15 Z726 15),Z5180,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1913,Z6536,Z1913,Z1913⟩,⟨Z2860,(R (R (R Z7576 u25 25) u28 28) u118 118),Z2860,Z2860⟩,Z4018⟩,⟨⟨(R Z1048 u17 17),(R Z5618 u106 106),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2086,(R (R Z6781 u28 28) u68 68),Z2086,Z2086⟩,⟨(R u127 Z3154 127),(R (R Z7709 u30 30) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4594 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4880,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1491,Z5835,Z1491,Z1491⟩,⟨Z2347,(R Z6967 u25 25),Z2347,Z2347⟩,Z3375⟩,⟨⟨(R u26 (R u10 Z478 10) 26),(R (R Z5039 u76 76) u106 106),(R u26 (R u10 Z478 10) 26),(R u26 (R u10 Z478 10) 26)⟩,⟨Z1799,(R Z6288 u118 118),Z1799,Z1799⟩,⟨(R u49 Z2597 49),(R Z7387 u58 58),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3735⟩,⟨⟨(R u79 Z750 79),(R Z5372 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1934,(R Z6600 u58 58),Z1934,Z1934⟩,⟨Z3002,(R (R Z7628 u25 25) u118 118),Z3002,Z3002⟩,(R Z4118 u76 76)⟩,⟨⟨(R Z1150 u24 24),Z5714,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u10 Z2151 10),(R (R (R Z6818 u28 28) u30 30) u68 68),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3215,(R Z7738 u116 116),Z3215,Z3215⟩,(R Z4738 u76 76)⟩⟩,⟨⟨⟨(R Z273 u2 2),(R (R Z4914 u76 76) u106 106),(R Z273 u2 2),(R Z273 u2 2)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5978 u25 25) u68 68),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 Z2363 48),(R (R Z6990 u30 30) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),(R Z5083 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1825 40),(R Z6416 u25 25),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2707 49),(R (R Z7433 u28 28) u58 58),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3799⟩,⟨⟨(R u79 Z786 79),(R Z5394 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1972 u104 104),(R Z6680 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3051 127),(R Z7648 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4282 u86 86)⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5753,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2235,(R Z6839 u68 68),Z2235,Z2235⟩,⟨(R u127 Z3250 127),(R Z7763 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4761 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4784 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5759,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2241,(R (R Z6846 u68 68) u118 118),Z2241,Z2241⟩,⟨(R u127 Z3255 127),(R (R Z7768 u58 58) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z286,(R (R Z4943 u76 76) u86 86),Z286,Z286⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5990 u68 68),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2383,(R Z6998 u116 116),Z2383,Z2383⟩,Z3506⟩,⟨⟨(R u79 Z645 79),Z5138,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 Z1831 40),(R (R Z6438 u25 25) u116 116),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2744 113),(R (R Z7441 u30 30) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3816⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5400 u86 86) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z6696 u118 118),Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z7656 u28 28),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨Z88,Z4839,Z88,Z88⟩,⟨Z1371,Z5782,Z1371,Z1371⟩,⟨Z2258,(R (R Z6875 u68 68) u116 116),Z2258,Z2258⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7813 u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z335 79),(R Z5003 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6042,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z7030 u58 58),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3594⟩,⟨⟨Z707,Z5160,Z707,Z707⟩,⟨Z1887,(R (R Z6488 u28 28) u118 118),Z1887,Z1887⟩,⟨(R u127 Z2834 127),(R Z7482 u58 58),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3879⟩,⟨⟨(R u84 Z953 84),Z5478,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 Z2040 40),(R Z6725 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3120,(R Z7688 u30 30),Z3120,Z3120⟩,Z4522⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u20 20),Z4866,(R (R Z167 u2 2) u20 20),(R (R Z167 u2 2) u20 20)⟩,⟨Z1447,Z5808,Z1447,Z1447⟩,⟨(R Z2318 u47 47),(R Z6931 u58 58),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3325,(R (R Z7849 u116 116) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z446 65),(R Z5024 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1759 u106 106),(R Z6242 u25 25),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2541,(R (R Z7330 u25 25) u118 118),Z2541,Z2541⟩,Z3642⟩,⟨⟨(R u15 Z735 15),(R Z5317 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1923,(R Z6560 u116 116),Z1923,Z1923⟩,⟨(R u113 Z2940 113),(R (R (R Z7586 u25 25) u30 30) u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4046⟩,⟨⟨(R Z1070 u86 86),Z5650,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2125,(R (R Z6790 u68 68) u116 116),Z2125,Z2125⟩,⟨(R u127 Z3166 127),(R (R Z7722 u30 30) u58 58),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4662 u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4887 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1499,(R Z5844 u106 106),Z1499,Z1499⟩,⟨(R u48 Z2352 48),(R Z6973 u28 28),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3420⟩,⟨⟨(R u15 Z524 15),(R Z5048 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1813,Z6314,Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R (R Z7397 u58 58) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3760⟩,⟨⟨(R u79 Z755 79),(R Z5377 u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1939 40),(R Z6620 u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z7634 u28 28) u30 30),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4158⟩,⟨⟨(R u88 Z1158 88),Z5722,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2210 u47 47),(R (R (R Z6826 u28 28) u68 68) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3225 u118 118),(R Z7745 u116 116),(R Z3225 u118 118),(R Z3225 u118 118)⟩,(R Z4743 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4790 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1280,Z5765,Z1280,Z1280⟩,⟨Z2245,(R (R Z6853 u68 68) u116 116),Z2245,Z2245⟩,⟨(R u127 Z3259 127),(R Z7784 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4949 u76 76) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1629 u28 28) u30 30),(R Z6000 u68 68),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7007 u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3528⟩,⟨⟨(R u79 Z656 79),Z5145,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1835 40),(R (R Z6446 u25 25) u58 58),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2767,(R Z7450 u116 116),Z2767,Z2767⟩,Z3854⟩,⟨⟨Z917,(R Z5409 u86 86),Z917,Z917⟩,⟨Z2019,(R (R Z6704 u116 116) u118 118),Z2019,Z2019⟩,⟨(R (R Z3094 u28 28) u58 58),(R (R Z7664 u28 28) u116 116),(R (R Z3094 u28 28) u58 58),(R (R Z3094 u28 28) u58 58)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4850,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R Z5789 u106 106),Z1382,Z1382⟩,⟨Z2262,(R (R Z6879 u68 68) u118 118),Z2262,Z2262⟩,⟨(R u127 Z3292 127),(R Z7835 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z5011 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6068,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),(R (R Z7034 u116 116) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3614⟩,⟨⟨Z717,(R Z5165 u106 106),Z717,Z717⟩,⟨Z1899,(R Z6514 u30 30),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R Z7486 u116 116) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z3911 u86 86)⟩,⟨⟨Z1023,(R Z5488 u106 106),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z6729 u68 68) u118 118),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3124,(R Z7693 u30 30),Z3124,Z3124⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4871,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1471 u30 30),(R Z5817 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2338,Z6937,Z2338,Z2338⟩,Z3351⟩,⟨⟨(R u65 Z452 65),(R (R Z5029 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1763 u106 106),Z6256,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2547 49),(R Z7348 u30 30),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3663⟩,⟨⟨(R u79 Z743 79),(R Z5363 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1927 40),Z6572,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2952 113),(R (R Z7595 u25 25) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1075,(R Z5680 u106 106),Z1075,Z1075⟩,⟨(R Z2134 u106 106),(R (R (R Z6807 u25 25) u30 30) u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3199 u30 30) u58 58),(R (R Z7727 u30 30) u116 116),(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩,Z4706⟩⟩,⟨⟨⟨Z262,Z4897,Z262,Z262⟩,⟨Z1542,Z5860,Z1542,Z1542⟩,⟨Z2356,(R (R Z6979 u28 28) u116 116),Z2356,Z2356⟩,Z3456⟩,⟨⟨(R u79 Z555 79),(R Z5075 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1818,Z6336,Z1818,Z1818⟩,⟨(R Z2670 u20 20),(R (R Z7423 u28 28) u30 30),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3765⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5382 u86 86),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1943,Z6660,Z1943,Z1943⟩,⟨(R u63 Z3023 63),(R (R Z7639 u28 28) u30 30),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4182⟩,⟨⟨(R u88 Z1165 88),Z5729,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2217,(R (R Z6830 u30 30) u68 68),Z2217,Z2217⟩,⟨(R Z3229 u118 118),(R Z7756 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R Z4748 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4796 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1286 u90 90),(R Z5769 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2250,(R (R Z6860 u68 68) u116 116),Z2250,Z2250⟩,⟨Z3264,(R Z7793 u58 58),Z3264,Z3264⟩⟩,⟨⟨Z300,(R (R Z4959 u76 76) u106 106),Z300,Z300⟩,⟨Z1645,(R Z6016 u68 68),Z1645,Z1645⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7013 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3540⟩,⟨⟨(R u79 Z660 79),Z5149,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1846,(R Z6458 u28 28),Z1846,Z1846⟩,⟨Z2773,(R Z7458 u116 116),Z2773,Z2773⟩,Z3863⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R Z5447 u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R Z2027 u104 104),(R (R Z6712 u58 58) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3101,(R (R Z7680 u28 28) u118 118),Z3101,Z3101⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4857,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1390,Z5794,Z1390,Z1390⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z6883 u58 58) u68 68) u118 118),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3299 127),(R (R Z7841 u58 58) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z5015 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1734 u2 2),Z6084,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u113 Z2530 113),Z7297,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3618⟩,⟨⟨Z721,(R Z5173 u106 106),Z721,Z721⟩,⟨Z1906,(R (R Z6526 u30 30) u118 118),Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R (R Z7570 u25 25) u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R Z3987 u86 86)⟩,⟨⟨Z1032,(R Z5493 u106 106),Z1032,Z1032⟩,⟨(R u40 Z2053 40),(R (R Z6768 u30 30) u68 68),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3151 127),(R (R Z7702 u30 30) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4578⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4876 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1481,(R Z5822 u106 106),Z1481,Z1481⟩,⟨Z2343,(R Z6945 u58 58),Z2343,Z2343⟩,Z3359⟩,⟨⟨(R u26 (R u10 Z471 10) 26),(R Z5034 u76 76),(R u26 (R u10 Z471 10) 26),(R u26 (R u10 Z471 10) 26)⟩,⟨Z1796,Z6276,Z1796,Z1796⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7360 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R Z5367 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1931,(R Z6590 u116 116),Z1931,Z1931⟩,⟨(R u113 Z2958 113),(R (R Z7624 u25 25) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4086 u76 76)⟩,⟨⟨(R u18 Z1095 18),Z5708,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R u10 Z2143 10),(R (R (R Z6815 u25 25) u68 68) u116 116),(R u10 Z2143 10),(R u10 Z2143 10)⟩,⟨Z3209,(R (R (R Z7731 u30 30) u58 58) u116 116),Z3209,Z3209⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R Z269 u2 2),(R Z4910 u76 76),(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5956 u68 68),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 Z2360 48),(R Z6984 u30 30),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488⟩,⟨⟨(R u10 Z580 10),(R Z5080 u86 86),(R u10 Z580 10),(R u10 Z580 10)⟩,⟨Z1822,(R (R Z6406 u25 25) u30 30),Z1822,Z1822⟩,⟨Z2700,(R Z7430 u28 28),Z2700,Z2700⟩,Z3794⟩,⟨⟨(R u15 Z766 15),(R Z5388 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1959,(R Z6672 u58 58),Z1959,Z1959⟩,⟨(R u127 Z3045 127),(R Z7644 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4270 u86 86)⟩,⟨⟨Z1181,Z5746,Z1181,Z1181⟩,⟨Z2224,(R (R (R Z6836 u30 30) u68 68) u116 116),Z2224,Z2224⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7760 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩,Z4757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4804,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1364 u25 25) u28 28),Z5776,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R u48 Z2254 48),(R Z6870 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3268 63),Z7808,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4988 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 Z1650 88),(R (R Z6024 u68 68) u118 118),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7026 u58 58),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3579⟩,⟨⟨(R u10 Z689 10),Z5156,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6474 u28 28),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2778,(R Z7467 u58 58),Z2778,Z2778⟩,Z3873⟩,⟨⟨(R u84 Z949 84),(R Z5466 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u40 Z2033 40),(R (R Z6719 u28 28) u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3113,(R (R Z7684 u28 28) u58 58),Z3113,Z3113⟩,Z4502⟩⟩,⟨⟨⟨Z159,(R Z4861 u106 106),Z159,Z159⟩,⟨Z1427,(R Z5800 u106 106),Z1427,Z1427⟩,⟨Z2295,Z6922,Z2295,Z2295⟩,⟨Z3319,(R Z7845 u58 58),Z3319,Z3319⟩⟩,⟨⟨(R u88 Z393 88),(R Z5020 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1750,(R Z6096 u118 118),Z1750,Z1750⟩,⟨(R u113 Z2536 113),(R (R Z7321 u25 25) u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3633⟩,⟨⟨(R u15 Z727 15),Z5184,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1918,Z6548,Z1918,Z1918⟩,⟨(R u40 Z2865 40),(R (R (R Z7577 u25 25) u28 28) u58 58),(R u40 Z2865 40),(R u40 Z2865 40)⟩,(R Z4022 u106 106)⟩,⟨⟨Z1063,(R Z5625 u106 106),Z1063,Z1063⟩,⟨Z2095,(R (R Z6782 u30 30) u68 68),Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R (R Z7710 u30 30) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1494,Z5836,Z1494,Z1494⟩,⟨Z2348,(R (R Z6968 u25 25) u116 116),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R u10 (R Z481 u2 2) 10),(R (R Z5040 u76 76) u106 106),(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1800,(R Z6290 u58 58),Z1800,Z1800⟩,⟨(R u49 Z2598 49),(R Z7390 u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3739⟩,⟨⟨(R u79 Z751 79),(R Z5373 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1935 40),Z6608,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z3012 u106 106),(R (R (R Z7630 u25 25) u116 116) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4126 u86 86)⟩,⟨⟨(R Z1151 u24 24),Z5715,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u10 Z2154 10),(R (R Z6819 u28 28) u68 68),(R u10 Z2154 10),(R u10 Z2154 10)⟩,⟨Z3216,(R Z7739 u118 118),Z3216,Z3216⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z275,(R Z4918 u76 76),Z275,Z275⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5980 u25 25) u68 68),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 Z2364 48),(R (R Z6991 u30 30) u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),(R Z5085 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1827,(R Z6418 u25 25),Z1827,Z1827⟩,⟨(R u49 Z2719 49),(R Z7434 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3800⟩,⟨⟨(R u79 Z787 79),(R Z5395 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6682 u118 118),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z3056 127),(R (R Z7649 u28 28) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨(R u88 Z1216 88),(R Z5754 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2236,(R Z6840 u68 68),Z2236,Z2236⟩,⟨(R u127 Z3251 127),(R Z7764 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u17 17),(R Z4786 u86 86),(R (R (R u1 Z18 1) u2 2) u17 17),(R (R (R u1 Z18 1) u2 2) u17 17)⟩,⟨Z1273,Z5760,Z1273,Z1273⟩,⟨Z2242,(R (R Z6847 u58 58) u68 68),Z2242,Z2242⟩,⟨(R u127 Z3256 127),Z7770,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z288,(R (R Z4944 u76 76) u86 86),Z288,Z288⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5992 u68 68),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2384,(R Z6999 u118 118),Z2384,Z2384⟩,Z3517⟩,⟨⟨(R u79 Z646 79),Z5139,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1832,(R (R Z6440 u25 25) u116 116),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R (R Z7442 u30 30) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3817⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5401 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1978 40),(R Z6698 u58 58),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3068,(R (R Z7658 u28 28) u118 118),Z3068,Z3068⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4842 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,Z5786,Z1375,Z1375⟩,⟨(R u48 Z2259 48),(R (R Z6876 u68 68) u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3273 63),(R (R Z7815 u116 116) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z5004 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6050 u25 25),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z7031 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3595⟩,⟨⟨Z711,Z5162,Z711,Z711⟩,⟨Z1891,(R Z6500 u30 30),Z1891,Z1891⟩,⟨(R u127 Z2837 127),(R Z7483 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3881⟩,⟨⟨Z969,Z5479,Z969,Z969⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6726 u68 68),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R Z3121 u116 116),(R Z7689 u30 30),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨Z194,Z4867,Z194,Z194⟩,⟨(R (R Z1468 u25 25) u30 30),Z5810,(R (R Z1468 u25 25) u30 30),(R (R Z1468 u25 25) u30 30)⟩,⟨Z2326,(R Z6934 u28 28),Z2326,Z2326⟩,⟨Z3326,(R (R Z7850 u58 58) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z447 65),(R Z5026 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1760 u106 106),(R Z6244 u25 25),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2542 49),(R (R Z7331 u25 25) u58 58),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3644⟩,⟨⟨(R u15 Z738 15),(R Z5341 u86 86),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1924,(R Z6564 u118 118),Z1924,Z1924⟩,⟨(R u113 Z2943 113),(R (R (R Z7587 u25 25) u30 30) u58 58),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4050 u76 76)⟩,⟨⟨(R Z1071 u86 86),Z5664,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2130 u106 106),(R (R Z6791 u68 68) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3175,(R (R Z7724 u30 30) u116 116),Z3175,Z3175⟩,(R Z4666 u106 106)⟩⟩,⟨⟨⟨Z244,(R Z4888 u106 106),Z244,Z244⟩,⟨Z1529,(R Z5846 u106 106),Z1529,Z1529⟩,⟨Z2353,(R Z6974 u28 28),Z2353,Z2353⟩,Z3437⟩,⟨⟨(R u15 Z531 15),(R Z5050 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1814,Z6318,Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R (R Z7412 u25 25) u30 30),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3762⟩,⟨⟨(R u79 Z757 79),(R Z5379 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1940 40),(R Z6624 u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R (R Z3017 u90 90) u106 106),(R (R Z7635 u28 28) u30 30),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4162 u106 106)⟩,⟨⟨(R u88 Z1159 88),Z5723,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2211 u47 47),(R (R (R Z6827 u28 28) u68 68) u118 118),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3226,(R Z7746 u118 118),Z3226,Z3226⟩,(R (R Z4744 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4791 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),Z5766,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u48 Z2247 48),(R (R Z6854 u68 68) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3260 127),(R Z7786 u58 58),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4950 u76 76) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6008 u68 68),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7008 u58 58),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3531⟩,⟨⟨(R u79 Z657 79),Z5146,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1836 40),(R (R Z6448 u25 25) u58 58),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2768,(R Z7451 u118 118),Z2768,Z2768⟩,Z3858⟩,⟨⟨Z934,(R Z5411 u86 86),Z934,Z934⟩,⟨Z2022,(R (R Z6706 u58 58) u116 116),Z2022,Z2022⟩,⟨(R (R Z3095 u28 28) u58 58),(R (R Z7665 u28 28) u118 118),(R (R Z3095 u28 28) u58 58),(R (R Z3095 u28 28) u58 58)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4851,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,Z5790,Z1387,Z1387⟩,⟨Z2276,(R (R Z6880 u58 58) u68 68),Z2276,Z2276⟩,⟨(R u127 Z3294 127),(R Z7836 u58 58),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z5012 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6070,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),(R (R Z7035 u58 58) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3615⟩,⟨⟨(R Z718 u74 74),Z5167,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1900,(R Z6516 u30 30),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R Z7487 u58 58) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R Z3974 u76 76)⟩,⟨⟨Z1025,(R Z5489 u106 106),Z1025,Z1025⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z6730 u58 58) u68 68),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u63 Z3127 63),(R (R Z7694 u30 30) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4873,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1478,(R Z5818 u106 106),Z1478,Z1478⟩,⟨Z2340,Z6941,Z2340,Z2340⟩,Z3352⟩,⟨⟨(R Z455 u74 74),(R Z5030 u76 76),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1765,Z6260,Z1765,Z1765⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7350 u30 30) u116 116),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3694⟩,⟨⟨(R u79 Z744 79),(R Z5364 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1928 40),Z6580,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2953 113),(R (R Z7596 u25 25) u58 58),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4078 u76 76)⟩,⟨⟨(R u18 Z1082 18),Z5685,(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2135,(R (R Z6808 u25 25) u68 68),Z2135,Z2135⟩,⟨(R (R Z3200 u30 30) u58 58),(R (R Z7728 u30 30) u118 118),(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩,Z4722⟩⟩,⟨⟨⟨Z263,Z4901,Z263,Z263⟩,⟨(R (R Z1547 u86 86) u90 90),Z5866,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2357,(R (R Z6980 u28 28) u118 118),Z2357,Z2357⟩,Z3462⟩,⟨⟨(R u79 Z556 79),(R Z5077 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u40 Z1819 40),(R Z6338 u116 116),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2671 u20 20),(R Z7424 u28 28),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3767⟩,⟨⟨(R u15 Z763 15),(R (R Z5383 u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1944,(R Z6664 u116 116),Z1944,Z1944⟩,⟨(R u63 Z3024 63),(R (R (R Z7640 u28 28) u30 30) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4186⟩,⟨⟨Z1167,Z5730,Z1167,Z1167⟩,⟨Z2218,(R (R Z6831 u30 30) u68 68),Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R Z7757 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4797 u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1287,(R Z5771 u106 106),Z1287,Z1287⟩,⟨Z2251,(R (R Z6861 u68 68) u118 118),Z2251,Z2251⟩,⟨(R u63 Z3265 63),(R (R Z7794 u116 116) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4964 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1646 88),(R (R Z6018 u68 68) u116 116),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7014 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3572⟩,⟨⟨Z669,(R Z5150 u106 106),Z669,Z669⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6460 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2774,(R Z7459 u118 118),Z2774,Z2774⟩,Z3864⟩,⟨⟨(R (R Z940 u17 17) u20 20),Z5451,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z2028 u104 104),(R Z6715 u68 68),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3107,(R (R Z7681 u28 28) u58 58),Z3107,Z3107⟩,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z5796 u106 106),Z1392,Z1392⟩,⟨(R (R Z2292 u76 76) u106 106),Z6917,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3316 u112 112),(R (R Z7842 u58 58) u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u40 Z366 40),(R Z5016 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1735 u2 2),Z6088,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R u113 Z2531 113),(R Z7304 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3619⟩,⟨⟨(R Z722 u74 74),(R Z5175 u106 106),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1911,(R (R Z6532 u30 30) u58 58),Z1911,Z1911⟩,⟨Z2855,(R (R Z7573 u25 25) u28 28),Z2855,Z2855⟩,Z4002⟩,⟨⟨Z1038,Z5506,Z1038,Z1038⟩,⟨Z2083,(R (R Z6777 u68 68) u118 118),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R (R Z7703 u30 30) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4586⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4877,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1482,Z5829,Z1482,Z1482⟩,⟨Z2344,(R (R Z6960 u25 25) u30 30),Z2344,Z2344⟩,Z3372⟩,⟨⟨(R u10 Z472 10),(R (R Z5036 u76 76) u106 106),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1797,Z6280,Z1797,Z1797⟩,⟨Z2594,(R Z7361 u58 58),Z2594,Z2594⟩,Z3722⟩,⟨⟨(R u79 Z748 79),(R Z5370 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1932,(R Z6596 u118 118),Z1932,Z1932⟩,⟨Z2961,(R (R Z7625 u25 25) u118 118),Z2961,Z2961⟩,(R (R Z4094 u76 76) u106 106)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),Z5709,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R u10 Z2145 10),(R (R (R Z6816 u25 25) u68 68) u118 118),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3210,(R (R (R Z7732 u30 30) u58 58) u118 118),Z3210,Z3210⟩,(R (R Z4735 u76 76) u86 86)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4911 u76 76),(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5968 u68 68),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 Z2361 48),(R Z6987 u30 30),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3489⟩,⟨⟨(R Z590 u28 28),(R (R Z5081 u86 86) u106 106),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u40 Z1823 40),(R Z6410 u25 25),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2701 49),(R (R Z7431 u28 28) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3795⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5389 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1968,Z6674,Z1968,Z1968⟩,⟨(R u127 Z3049 127),(R Z7646 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4274 u86 86)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5750,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2229,(R (R (R Z6837 u30 30) u68 68) u118 118),Z2229,Z2229⟩,⟨(R u127 Z3248 127),(R Z7761 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1366 u28 28),Z5777,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u48 Z2255 48),(R (R Z6871 u68 68) u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3269 63),(R Z7810 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4993 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1655,(R (R Z6026 u58 58) u68 68),Z1655,Z1655⟩,⟨(R u49 Z2509 49),Z7027,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3589⟩,⟨⟨(R Z695 u30 30),Z5157,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6476 u28 28),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2806,(R Z7478 u58 58),Z2806,Z2806⟩,Z3874⟩,⟨⟨(R u84 Z950 84),Z5471,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R (R Z6720 u30 30) u68 68),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z3116,(R (R (R Z7685 u28 28) u116 116) u118 118),Z3116,Z3116⟩,Z4506⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z4862,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨(R u84 Z1429 84),(R Z5801 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2300,Z6927,Z2300,Z2300⟩,⟨Z3320,(R (R Z7846 u116 116) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5021 u76 76),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1751,(R Z6098 u58 58),Z1751,Z1751⟩,⟨(R u113 Z2537 113),(R Z7322 u25 25),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3635⟩,⟨⟨(R u15 Z728 15),Z5186,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,Z6552,Z1919,Z1919⟩,⟨(R u40 Z2871 40),(R (R Z7578 u25 25) u30 30),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z4030⟩,⟨⟨Z1064,(R Z5632 u106 106),Z1064,Z1064⟩,⟨Z2109,(R Z6783 u68 68),Z2109,Z2109⟩,⟨(R u127 Z3163 127),(R Z7718 u30 30),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4622 u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4882,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1495,(R Z5840 u106 106),Z1495,Z1495⟩,⟨(R u48 Z2349 48),(R (R Z6970 u25 25) u58 58),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3380⟩,⟨⟨Z512,(R (R Z5041 u76 76) u106 106),Z512,Z512⟩,⟨Z1808,(R Z6292 u58 58),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R Z7394 u58 58),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3756⟩,⟨⟨(R u79 Z752 79),(R Z5374 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1936 40),Z6610,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z3013 u90 90),(R (R (R Z7631 u25 25) u58 58) u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4142⟩,⟨⟨(R Z1153 u24 24),Z5716,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2157 u58 58),(R (R Z6823 u28 28) u68 68),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3219,(R Z7740 u58 58),Z3219,Z3219⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨Z277,(R Z4920 u76 76),Z277,Z277⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5982 u28 28) u68 68),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2365,Z6993,Z2365,Z2365⟩,Z3498⟩,⟨⟨(R u15 Z630 15),(R Z5086 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1828,(R Z6432 u25 25),Z1828,Z1828⟩,⟨(R u113 Z2738 113),(R Z7438 u30 30),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3810⟩,⟨⟨(R u79 Z792 79),(R Z5396 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6684 u118 118),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z3057 127),(R (R Z7650 u28 28) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4290 u86 86)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z5755,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2237,(R Z6843 u68 68),Z2237,Z2237⟩,⟨(R u127 Z3252 127),(R Z7765 u58 58),(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4788 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1274,(R Z5761 u106 106),Z1274,Z1274⟩,⟨(R u48 Z2243 48),(R Z6850 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3257 127),Z7772,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z291,(R (R (R Z4945 u76 76) u86 86) u106 106),Z291,Z291⟩,⟨Z1606,(R Z5994 u68 68),Z1606,Z1606⟩,⟨Z2394,(R Z7000 u58 58),Z2394,Z2394⟩,Z3524⟩,⟨⟨(R u79 Z647 79),Z5140,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1833,(R (R Z6442 u25 25) u118 118),Z1833,Z1833⟩,⟨(R Z2750 u118 118),(R (R Z7443 u30 30) u58 58),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3823⟩,⟨⟨(R u26 (R u18 Z882 18) 26),(R (R Z5402 u86 86) u106 106),(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨Z2015,(R Z6700 u58 58),Z2015,Z2015⟩,⟨Z3071,(R Z7662 u28 28),Z3071,Z3071⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1377,Z5787,Z1377,Z1377⟩,⟨(R u48 Z2260 48),(R (R Z6877 u58 58) u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7816 u58 58) u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5005 u76 76) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6064,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2516 49),(R Z7032 u118 118),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3596⟩,⟨⟨Z712,Z5163,Z712,Z712⟩,⟨Z1894,(R Z6504 u30 30),Z1894,Z1894⟩,⟨(R u127 Z2840 127),(R Z7484 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3885⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5481 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6727 u68 68),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R Z3122 u116 116),(R Z7691 u30 30),(R Z3122 u116 116),(R Z3122 u116 116)⟩,Z4534⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4868,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1469 u25 25) u30 30),Z5814,(R (R Z1469 u25 25) u30 30),(R (R Z1469 u25 25) u30 30)⟩,⟨Z2327,(R Z6935 u30 30),Z2327,Z2327⟩,⟨Z3327,(R (R Z7851 u58 58) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z449 65),(R Z5027 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1761,(R Z6248 u28 28),Z1761,Z1761⟩,⟨(R u49 Z2544 49),(R Z7338 u28 28),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3651⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5345 u86 86) u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1925 40),(R Z6566 u58 58),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2946 113),(R Z7592 u25 25),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R Z1072 u86 86),(R Z5673 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2131 u106 106),(R (R Z6792 u58 58) u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3177,(R (R Z7725 u30 30) u118 118),Z3177,Z3177⟩,Z4698⟩⟩,⟨⟨⟨Z247,Z4892,Z247,Z247⟩,⟨Z1530,(R Z5850 u106 106),Z1530,Z1530⟩,⟨Z2354,(R Z6977 u28 28),Z2354,Z2354⟩,Z3446⟩,⟨⟨(R u79 Z550 79),(R Z5054 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1815,Z6330,Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R (R Z7420 u25 25) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3763⟩,⟨⟨(R u15 Z760 15),(R Z5380 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1941,(R Z6628 u58 58),Z1941,Z1941⟩,⟨Z3018,(R (R Z7637 u28 28) u30 30),Z3018,Z3018⟩,Z4170⟩,⟨⟨(R u88 Z1161 88),Z5724,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2212 u47 47),(R (R (R Z6828 u28 28) u58 58) u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3227 u118 118),(R Z7747 u58 58),(R Z3227 u118 118),(R Z3227 u118 118)⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4792 u86 86) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1283 u90 90),Z5767,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u48 Z2248 48),(R (R Z6855 u58 58) u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3261 127),(R Z7788 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4951 u76 76) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z6012 u68 68),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R Z2398 u112 112),Z7011,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),Z5147,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 Z1837 40),(R (R Z6452 u28 28) u30 30),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2769,Z7455,Z2769,Z2769⟩,Z3860⟩,⟨⟨Z936,(R Z5415 u86 86),Z936,Z936⟩,⟨(R Z2024 u104 104),(R (R Z6708 u58 58) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3097 u28 28) u58 58),(R Z7674 u28 28),(R (R Z3097 u28 28) u58 58),(R (R Z3097 u28 28) u58 58)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4852 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,Z5791,Z1388,Z1388⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R (R Z6881 u68 68) u116 116) u118 118),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3295 127),(R Z7837 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z349,(R Z5013 u76 76),Z349,Z349⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u113 Z2527 113),(R (R Z7036 u58 58) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3616⟩,⟨⟨(R Z719 u74 74),Z5169,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1901,(R Z6520 u30 30),Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R (R Z7488 u58 58) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3978⟩,⟨⟨Z1026,(R Z5491 u106 106),Z1026,Z1026⟩,⟨(R u40 Z2049 40),(R Z6764 u68 68),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u63 Z3128 63),(R (R Z7695 u30 30) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4874,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1479,(R Z5820 u106 106),Z1479,Z1479⟩,⟨Z2341,Z6942,Z2341,Z2341⟩,Z3353⟩,⟨⟨(R u26 (R u10 Z462 10) 26),(R Z5031 u76 76),(R u26 (R u10 Z462 10) 26),(R u26 (R u10 Z462 10) 26)⟩,⟨Z1788,Z6264,Z1788,Z1788⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7351 u30 30) u118 118),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3697⟩,⟨⟨(R u79 Z745 79),(R Z5365 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1929,Z6584,Z1929,Z1929⟩,⟨(R u113 Z2955 113),(R (R Z7604 u25 25) u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4082 u76 76)⟩,⟨⟨(R u18 Z1083 18),(R Z5690 u106 106),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2137,(R (R Z6810 u25 25) u68 68),Z2137,Z2137⟩,⟨(R Z3201 u30 30),(R (R Z7729 u30 30) u58 58),(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4724⟩⟩,⟨⟨⟨Z267,Z4902,Z267,Z267⟩,⟨(R (R Z1548 u86 86) u90 90),Z5867,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2358,(R (R Z6981 u28 28) u58 58),Z2358,Z2358⟩,Z3464⟩,⟨⟨(R u79 Z557 79),(R Z5078 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1820,(R Z6346 u58 58),Z1820,Z1820⟩,⟨(R Z2672 u20 20),(R Z7425 u28 28),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3773⟩,⟨⟨(R u15 Z764 15),(R Z5384 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1955,(R Z6668 u118 118),Z1955,Z1955⟩,⟨(R u63 Z3025 63),(R (R (R Z7641 u28 28) u30 30) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4262 u86 86)⟩,⟨⟨Z1168,(R Z5735 u106 106),Z1168,Z1168⟩,⟨Z2219,(R (R Z6834 u30 30) u68 68),Z2219,Z2219⟩,⟨(R u63 Z3237 63),(R Z7758 u58 58),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4750 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4798 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1341,(R Z5772 u106 106),Z1341,Z1341⟩,⟨Z2252,(R (R Z6862 u58 58) u68 68),Z2252,Z2252⟩,⟨(R u63 Z3266 63),(R (R Z7795 u58 58) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4982 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1647 88),(R (R Z6020 u68 68) u116 116),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7015 u58 58),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3575⟩,⟨⟨Z671,Z5152,Z671,Z671⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6464 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2775,(R Z7465 u116 116),Z2775,Z2775⟩,Z3866⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z5457 u106 106),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2029,(R Z6716 u68 68),Z2029,Z2029⟩,⟨Z3109,(R (R Z7682 u28 28) u116 116),Z3109,Z3109⟩,Z4490⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4859,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1393,(R Z5797 u106 106),Z1393,Z1393⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6919 u25 25),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3317,(R Z7843 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z374 u24 24),(R Z5018 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1736 u2 2),(R Z6090 u116 116),(R Z1736 u2 2),(R Z1736 u2 2)⟩,⟨(R u113 Z2533 113),(R Z7305 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3620⟩,⟨⟨(R Z723 u74 74),(R Z5177 u106 106),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1912,Z6534,Z1912,Z1912⟩,⟨Z2859,(R (R (R Z7575 u25 25) u28 28) u116 116),Z2859,Z2859⟩,Z4006⟩,⟨⟨(R Z1046 u17 17),Z5507,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2084,(R (R Z6778 u58 58) u68 68),Z2084,Z2084⟩,⟨(R u127 Z3153 127),(R Z7708 u30 30),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1490,Z5831,Z1490,Z1490⟩,⟨Z2345,(R Z6966 u25 25),Z2345,Z2345⟩,Z3373⟩,⟨⟨(R u26 (R u10 Z475 10) 26),(R (R Z5037 u76 76) u106 106),(R u26 (R u10 Z475 10) 26),(R u26 (R u10 Z475 10) 26)⟩,⟨Z1798,(R Z6284 u116 116),Z1798,Z1798⟩,⟨(R u49 Z2595 49),Z7383,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3733⟩,⟨⟨(R u79 Z749 79),(R Z5371 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1933,(R Z6598 u58 58),Z1933,Z1933⟩,⟨Z2992,(R (R Z7626 u25 25) u58 58),Z2992,Z2992⟩,(R Z4110 u76 76)⟩,⟨⟨Z1129,(R Z5710 u106 106),Z1129,Z1129⟩,⟨(R u10 Z2149 10),(R (R (R Z6817 u25 25) u58 58) u68 68),(R u10 Z2149 10),(R u10 Z2149 10)⟩,⟨Z3213,Z7736,Z3213,Z3213⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4912 u76 76),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5970 u68 68),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 Z2362 48),(R (R Z6989 u30 30) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491⟩,⟨⟨Z618,(R Z5082 u86 86),Z618,Z618⟩,⟨(R u40 Z1824 40),(R Z6414 u25 25),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2706 49),(R (R Z7432 u28 28) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3797⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5390 u86 86) u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6676,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3050 127),(R Z7647 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4278 u86 86)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5751,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2230,(R (R (R Z6838 u30 30) u58 58) u68 68),Z2230,Z2230⟩,⟨(R u127 Z3249 127),(R Z7762 u58 58),(R u127 Z3249 127),(R u127 Z3249 127)⟩,Z4760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4806 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1369,Z5778,Z1369,Z1369⟩,⟨Z2256,(R (R Z6873 u58 58) u68 68),Z2256,Z2256⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7811 u58 58),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4999 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6028 u58 58) u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2510 49),(R Z7028 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3591⟩,⟨⟨Z705,(R Z5158 u106 106),Z705,Z705⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6480 u28 28),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z7480 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R u84 Z951 84),Z5473,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6721 u68 68),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z3118 u116 116),(R (R (R Z7686 u28 28) u58 58) u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,Z4510⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4863,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u84 Z1438 84),Z5804,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2302,(R Z6929 u116 116),Z2302,Z2302⟩,⟨Z3321,(R (R Z7847 u58 58) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z406,(R (R Z5022 u76 76) u106 106),Z406,Z406⟩,⟨Z1754,(R Z6100 u58 58),Z1754,Z1754⟩,⟨(R u113 Z2538 113),(R Z7327 u25 25),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩,⟨⟨(R u15 Z731 15),Z5190,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1920,Z6556,Z1920,Z1920⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z7583 u25 25) u30 30),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z4038⟩,⟨⟨Z1065,(R Z5635 u106 106),Z1065,Z1065⟩,⟨Z2121,(R Z6784 u68 68),Z2121,Z2121⟩,⟨(R u127 Z3164 127),(R Z7719 u30 30),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4638⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4884 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1496,(R Z5841 u106 106),Z1496,Z1496⟩,⟨(R u48 Z2350 48),(R (R Z6971 u28 28) u30 30),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3397⟩,⟨⟨(R u15 Z518 15),(R Z5044 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1809,(R Z6298 u25 25),Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R (R Z7395 u116 116) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3758⟩,⟨⟨(R u79 Z753 79),(R (R Z5375 u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1937 40),Z6616,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R (R Z7632 u25 25) u58 58) u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4146⟩,⟨⟨(R Z1154 u24 24),Z5717,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R (R Z6824 u28 28) u68 68),Z2189,Z2189⟩,⟨Z3222,Z7743,Z3222,Z3222⟩,(R Z4741 u76 76)⟩⟩,⟨⟨⟨Z282,(R (R Z4941 u76 76) u86 86),Z282,Z282⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5986 u30 30) u68 68),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2366,Z6996,Z2366,Z2366⟩,Z3500⟩,⟨⟨(R u15 Z634 15),(R Z5087 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1829 40),(R Z6434 u25 25),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2739 113),(R Z7439 u30 30),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3811⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5397 u86 86) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1975 u118 118),(R Z6688 u58 58),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z3061 127),(R (R Z7651 u28 28) u58 58),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4294 u86 86)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5756,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2238,(R Z6844 u68 68),Z2238,Z2238⟩,⟨(R u127 Z3253 127),(R (R Z7766 u116 116) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28707 ok28707)
