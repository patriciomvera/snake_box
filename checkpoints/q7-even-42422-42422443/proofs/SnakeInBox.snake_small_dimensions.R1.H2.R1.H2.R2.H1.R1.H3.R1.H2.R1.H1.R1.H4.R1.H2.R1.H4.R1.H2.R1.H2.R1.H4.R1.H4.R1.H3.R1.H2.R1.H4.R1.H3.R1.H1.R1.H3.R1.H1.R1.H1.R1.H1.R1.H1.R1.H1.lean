import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s26087 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9297861653864642740240) (lf 90117) (lf 90117)) (node (lf 30239321546759) (lf 112163609378880) (lf 30239321546759) (lf 30239321546759)) (node (lf 999912930287337614) (lf 101166210285606) (lf 999912930287337614) (lf 999912930287337614)) (lf 140754200477880)) (node (node (lf 9597722763) (lf 109964048203800) (lf 9597722763) (lf 9597722763)) (node (lf 133602810945683) (lf 9932890132) (lf 133602810945683) (lf 133602810945683)) (node (lf 191323345494106) (lf 828755794488393770) (lf 191323345494106) (lf 191323345494106)) (lf 17248952513)) (node (node (lf 5570256915) (lf 136349911810076) (lf 5570256915) (lf 5570256915)) (node (lf 35737953443865) (lf 122606955724842) (lf 35737953443865) (lf 35737953443865)) (lf 66528037642281) (lf 3293509)) (node (node (lf 15944730714125) (lf 900822192135553076) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 9127526408) (lf 178125514752004) (lf 178125514752004)) (lf 16040911023) (lf 878307490117713936))) (node (node (node (lf 1204363) (lf 112163608985616) (lf 1204363) (lf 1204363)) (node (lf 1333122668064743432) (lf 9298276011418640646208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 14698569875) (lf 11409457194) (lf 14698569875) (lf 14698569875)) (lf 16846119099)) (node (node (lf 1206980094170578948) (lf 14362001432) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286613) (lf 12819300408) (lf 33538930286613) (lf 33538930286613)) (node (lf 1827031) (lf 1044936275599589432) (lf 1827031) (lf 1827031)) (lf 3326229)) (node (node (lf 10182836931263069331460) (lf 864793387331960872) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 94905178124558541550665754) (lf 122608834625596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1925227) (lf 3277145)) (node (node (lf 121506840682637) (lf 113261777895476) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393151111) (lf 97865930522636) (lf 118211393151111) (lf 118211393151111)) (lf 17248952557) (lf 11678277678))) (node (node (node (lf 1105927) (lf 864776894657298456) (lf 1105927) (lf 1105927)) (node (lf 15839084684) (lf 14631403610) (lf 15839084684) (lf 15839084684)) (node (lf 135804116164759) (lf 129754720993336) (lf 135804116164759) (lf 135804116164759)) (lf 1153060609606910172)) (node (node (lf 7526974222789667537028) (lf 6862999529118679597084) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93696104730989123407855638) (lf 14966997074) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1990891) (lf 3506473)) (node (node (lf 12282159251) (lf 138551887888424) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 1004423676470984774) (lf 68723570860061) (lf 68723570860061)) (lf 68727060930667) (lf 3260781)) (node (node (lf 1564833) (lf 1117002670965456950) (lf 1564833) (lf 1564833)) (node (lf 12175328513094792527882) (lf 8560117989505461846028) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 68727597867061) (lf 927848738507571264))) (node (node (node (lf 22541129293829) (lf 864790088797028376) (lf 22541129293829) (lf 22541129293829)) (node (lf 1433745) (lf 138555109113976) (lf 1433745) (lf 1433745)) (node (lf 104576584825608357357895706) (lf 13288276038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023615)) (node (node (lf 1187857) (lf 9297996768450533867548) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1826932) (lf 35737953558581) (lf 35737953558581)) (lf 7047274567) (lf 3440955)) (node (node (lf 1269787) (lf 112163609231406) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 1044956066809110620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 139104127590605) (lf 3424633)) (node (node (lf 2214797329) (lf 9298023806540972556346) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 747678906567671828) (lf 121509793849485) (lf 121509793849485)) (lf 16577781975) (lf 14631067738)))) (node (node (node (node (lf 90119) (lf 95667175669776) (lf 90119) (lf 90119)) (node (lf 127005338427527) (lf 13691781184) (lf 127005338427527) (lf 127005338427527)) (node (lf 7583948817) (lf 11140792358) (lf 7583948817) (lf 7583948817)) (lf 2056315)) (node (node (lf 11476787339) (lf 1135012667535654936) (lf 11476787339) (lf 11476787339)) (node (lf 6863008549520194945170) (lf 1004400583371014164) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832853149) (lf 909820588183748650) (lf 14832853149) (lf 14832853149)) (lf 3219847)) (node (node (lf 12013707411) (lf 11677319208) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 122607492431922) (lf 106115288719541) (lf 106115288719541)) (lf 132506789404873) (lf 3162443)) (node (node (lf 51131384569877) (lf 9297996781644673400884) (lf 51131384569877) (lf 51131384569877)) (node (lf 1630279) (lf 9127755784) (lf 1630279) (lf 1630279)) (lf 62129856946281) (lf 1597464))) (node (node (node (lf 7158066364012550996100) (lf 1135017066924834832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 138552156946556) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832787605) (lf 11946098738) (lf 14832787605) (lf 14832787605)) (lf 68727329366109)) (node (node (lf 112709673787531) (lf 16912449560) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 778300) (lf 101716973740181) (lf 101716973740181)) (node (lf 876647) (lf 1044936275599753272) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 99516339626117) (lf 1135009369000722472) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001260109979) (lf 14966227004) (lf 138001260109979) (lf 138001260109979)) (lf 7181262891) (lf 3490139)) (node (node (lf 990879889489084564) (lf 136351522422836) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8486430125394151096454) (lf 108861046964236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986913395) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 1134992876326060056) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852390) (lf 1117024662674407536) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951382) (lf 13556596796) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 115457138689183988937637950)) (node (node (lf 5301739535) (lf 98966515908636) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 14765514844) (lf 135802102669491) (lf 135802102669491)) (lf 1990819) (lf 3359023)) (node (node (lf 14429905047) (lf 14362001448) (lf 14429905047) (lf 14429905047)) (node (lf 68723570810909) (lf 122609103437898) (lf 68723570810909) (lf 68723570810909)) (lf 1639378441399517284) (lf 3408241)) (node (node (lf 1564827) (lf 117659958689846) (lf 1564827) (lf 1564827)) (node (lf 113813212455051) (lf 891789696731480076) (lf 113813212455051) (lf 113813212455051)) (lf 13724936101522781798452) (lf 1080971125838446656))) (node (node (node (lf 110510650499205) (lf 1116991671687872536) (lf 110510650499205) (lf 110510650499205)) (node (lf 1974465) (lf 12818907144) (lf 1974465) (lf 1974465)) (node (lf 138003542139083) (lf 15570108504) (lf 138003542139083) (lf 138003542139083)) (lf 2105473)) (node (node (lf 1140957193) (lf 8855301932278463594524) (lf 1140957193) (lf 1140957193)) (node (lf 35737953558569) (lf 122606687060006) (lf 35737953558569) (lf 35737953558569)) (lf 16577798375) (lf 3326269)) (node (node (lf 6107389979) (lf 1080976072432812078) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 127556167565416) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 12953329821) (lf 13691732026) (lf 12953329821) (lf 12953329821)) (node (lf 120960038027404) (lf 801722101559345172) (lf 120960038027404) (lf 120960038027404)) (lf 2039929) (lf 16644333688)))) (node (node (node (node (lf 1138821) (lf 918834389205827600) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 113262583201856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 11141021734) (lf 1728595) (lf 1728595)) (lf 16980599027)) (node (node (lf 13624500363) (lf 1638424) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273685835922) (lf 1044916484390510612) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832738461) (lf 97864319991858) (lf 14832738461) (lf 14832738461)) (lf 3326211)) (node (node (lf 12013756563) (lf 112162266054696) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 1062972119552196658) (lf 105565532897460) (lf 105565532897460)) (lf 136904835899593) (lf 3211601)) (node (node (lf 85837127663781805736280076) (lf 9150449850652492824628) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736550504384708614) (lf 801715508247674888) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7584194665) (lf 864780749122306076))) (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 16107765872) (lf 15772016811) (lf 15772016811)) (node (lf 1802388) (lf 12348522552) (lf 1802388) (lf 1802388)) (lf 114852675792889672658419772)) (node (node (lf 9731940485) (lf 864776894657396764) (lf 9731940485) (lf 9731940485)) (node (lf 12148162708) (lf 1826884) (lf 12148162708) (lf 12148162708)) (node (lf 1892581) (lf 8707908139066776682552) (lf 1892581) (lf 1892581)) (lf 3359007)) (node (node (lf 810733704834072708) (lf 1116998268757737512) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 14965997636) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15906726059) (lf 3514795)) (node (node (lf 270363) (lf 102266795671606) (lf 270363) (lf 270363)) (node (lf 15570903238) (lf 129751768203276) (lf 15570903238) (lf 15570903238)) (lf 8255332403) (lf 13087719478))) (node (node (node (lf 11208351879) (lf 13422100504) (lf 11208351879) (lf 11208351879)) (node (lf 11745452199) (lf 136353267253326) (lf 11745452199) (lf 11745452199)) (node (lf 189124053770326) (lf 15570108476) (lf 189124053770326) (lf 189124053770326)) (lf 2105567)) (node (node (lf 11745239183) (lf 100066027552796) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 15570108511) (lf 100617327796375) (lf 100617327796375)) (lf 7852597349) (lf 3227955)) (node (node (lf 48932092846101) (lf 16912449576) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 1062972121699680338) (lf 516155) (lf 516155)) (lf 139104127639757) (lf 3539313)) (node (node (lf 1826967) (lf 138550679928886) (lf 1826967) (lf 1826967)) (node (lf 129207314800843) (lf 101165002326036) (lf 129207314800843) (lf 129207314800843)) (lf 8121147447) (lf 113263389466702))) (node (node (node (lf 109960827576452) (lf 112162400288792) (lf 109960827576452) (lf 109960827576452)) (node (lf 32439284441139) (lf 12818939916) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407790235) (lf 14764900444) (lf 138003407790235) (lf 138003407790235)) (lf 8658034801)) (node (node (lf 9731940489) (lf 13423050780) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136297) (lf 122606687289382) (lf 66524279136297) (lf 66524279136297)) (lf 16040911015) (lf 3440961)) (node (node (lf 14698127515) (lf 131953073193006) (lf 14698127515) (lf 14698127515)) (node (lf 565315) (lf 91268592222216) (lf 565315) (lf 565315)) (lf 7449731119) (lf 3359103)) (node (node (lf 319523) (lf 9298086856935755857978) (lf 319523) (lf 319523)) (node (lf 129757137707148) (lf 8707691946493453205524) (lf 129757137707148) (lf 129757137707148)) (lf 66528305946681) (lf 1135043453861691459)))) (node (node (node (node (lf 1138823) (lf 900825488254566416) (lf 1138823) (lf 1138823)) (node (lf 57727112241161) (lf 131954281152576) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698602707) (lf 11409063978) (lf 14698602707) (lf 14698602707)) (lf 16846315739)) (node (node (lf 9887580933094851559428) (lf 1671192) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864371) (lf 12819185706) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 1044936275599523896) (lf 778331) (lf 778331)) (lf 3326221)) (node (node (lf 29139004497941) (lf 112162400288808) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261812) (lf 105015709204536) (lf 136352328261812) (lf 136352328261812)) (lf 1080992019110461640) (lf 3293523)) (node (node (lf 121506572230805) (lf 1080973873812209716) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 945830696323792904) (lf 127008023060679) (lf 127008023060679)) (lf 132507192107241) (lf 1134996726765027356))) (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 13826097230) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215052822) (lf 115461069619256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141304224653533)) (node (node (lf 10537246853) (lf 1116978477548240924) (lf 10537246853) (lf 10537246853)) (node (lf 30239992635415) (lf 13556768842) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 127551134302268) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 3691192343) (lf 119860189937704) (lf 3691192343) (lf 3691192343)) (node (lf 35738222026781) (lf 945864779774967878) (lf 35738222026781) (lf 35738222026781)) (lf 16846250155) (lf 3309929)) (node (node (lf 86441664369572614215221262) (lf 9150449851752004452406) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127556839325832) (lf 6789167508031340363788) (lf 127556839325832) (lf 127556839325832)) (lf 16846315731) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 136347495235608) (lf 13356032135) (lf 13356032135)) (node (lf 16040452239) (lf 138552827412566) (lf 16040452239) (lf 16040452239)) (node (lf 1794139) (lf 720964) (lf 1794139) (lf 1794139)) (lf 2056415)) (node (node (lf 11745222791) (lf 7600896313666168111132) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 15838576735) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7852564549) (lf 3473719)) (node (node (lf 84628054252200188107210772) (lf 100067235512366) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 127550328922200) (lf 1564859) (lf 1564859)) (lf 16175177957) (lf 3309941)) (node (node (lf 1318945) (lf 8043645209526441345082) (lf 1318945) (lf 1318945)) (node (lf 8634004080183119200394) (lf 9932832788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16712130775) (lf 13825761358))) (node (node (node (lf 2885787659) (lf 864793387331960856) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 860288693293219852) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 6567806593440074252326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050865)) (node (node (lf 1204243) (lf 1117004868243882012) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 860288695306485802) (lf 66524816023605) (lf 66524816023605)) (lf 9076870068535266164902) (lf 3178821)) (node (node (lf 14698111115) (lf 900819993112264756) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 9127297032) (lf 1630403) (lf 1630403)) (lf 16175194287) (lf 3539327)) (node (node (lf 1400995) (lf 131953878499386) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 891794094777991188) (lf 113813078204559) (lf 113813078204559)) (lf 136905775456441) (lf 6862891436130552741904))))) (node (node (node (node (node (lf 155653) (lf 109960826781712) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 13423345728) (lf 56628540153895) (lf 56628540153895)) (node (lf 1071978770998050958) (lf 11140562982) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 136905708339384)) (node (node (lf 10403029131) (lf 112163071459352) (lf 10403029131) (lf 10403029131)) (node (lf 102816619585683) (lf 14966489108) (lf 102816619585683) (lf 102816619585683)) (node (lf 191323345494044) (lf 7453313361573549899818) (lf 191323345494044) (lf 191323345494044)) (lf 1157563659344281792)) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023593) (lf 1004423674591936554) (lf 66524816023593) (lf 66524816023593)) (lf 13282196226605860044900) (lf 3342661)) (node (node (lf 18143888187405) (lf 918836590645035060) (lf 18143888187405) (lf 18143888187405)) (node (lf 1459221259480481796) (lf 120955406614536) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040714415) (lf 10939924496))) (node (node (node (lf 1335435) (lf 981894679593959440) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1671368) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 101167015591986) (lf 16309182611) (lf 16309182611)) (lf 9298289549712696230074)) (node (node (lf 1206980094371930116) (lf 14630469656) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 64325524332597) (lf 14966784056) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827023) (lf 1062950674377506872) (lf 1827023) (lf 1827023)) (lf 3408153)) (node (node (lf 99516339626131) (lf 109963645501480) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 122609640030268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449976939) (lf 3391835)) (node (node (lf 121506572181645) (lf 117659824472116) (lf 121506572181645) (lf 121506572181645)) (node (lf 127008023044231) (lf 101164465455116) (lf 127008023044231) (lf 127008023044231)) (lf 17248952553) (lf 13087653934))) (node (node (node (lf 2617319431) (lf 109961631989784) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 16107798640) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 12348981304) (lf 135804116066455) (lf 135804116066455)) (lf 139105000063196)) (node (node (lf 1171471) (lf 7084360458003596869660) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407757334) (lf 1564760) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1925315) (lf 3162411)) (node (node (lf 14429642899) (lf 1671208) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 122608835002438) (lf 35738221977629) (lf 35738221977629)) (lf 13429788193594314408036) (lf 3309933)) (node (node (lf 1826977) (lf 13691699254) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 8707691942095406694412) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13724936103172250681444) (lf 981890282822516800))) (node (node (node (lf 22541666230281) (lf 109963242799128) (lf 22541666230281) (lf 22541666230281)) (node (lf 1974447) (lf 9298276037806919712880) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 13556711498) (lf 121510733439179) (lf 121510733439179)) (lf 1958111)) (node (node (lf 9346855575561) (lf 900825489059872796) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339772813353) (lf 1004396186532397094) (lf 31339772813353) (lf 31339772813353)) (lf 7047274535) (lf 3506491)) (node (node (lf 1946378259) (lf 981894681607225390) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705601592) (lf 1062970465587028060) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16980484325) (lf 3449251)) (node (node (lf 4362346521) (lf 112163609329722) (lf 4362346521) (lf 4362346521)) (node (lf 130305886871693) (lf 6789167512429386874900) (lf 130305886871693) (lf 130305886871693)) (lf 16577781943) (lf 14631329882)))) (node (node (node (node (lf 155659) (lf 900818891184701456) (lf 155659) (lf 155659)) (node (lf 819750800901554310) (lf 1080976073640771648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 22549217296) (lf 120957419880486) (lf 22549217296) (lf 22549217296)) (lf 8389615707)) (node (node (lf 13624270987) (lf 13691846680) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273753084066) (lf 122605479165972) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 139103053766861) (lf 828760191998033970) (lf 139103053766861) (lf 139103053766861)) (lf 3252619)) (node (node (lf 14161191059) (lf 819754091852234792) (lf 14161191059) (lf 14161191059)) (node (lf 136901614297269) (lf 1004411580500721714) (lf 136901614297269) (lf 136901614297269)) (lf 136904835915977) (lf 3195211)) (node (node (lf 51131384569869) (lf 900825490670485556) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 8560036922513145774088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7584211053) (lf 89620666974236))) (node (node (node (lf 1089541) (lf 963882480107700240) (lf 1089541) (lf 1089541)) (node (lf 10994736881380117200906) (lf 13826064462) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1802450) (lf 120958225186866) (lf 1802450) (lf 1802450)) (lf 68727329366077)) (node (node (lf 10537246859) (lf 1117024657037197336) (lf 10537246859) (lf 10537246859)) (node (lf 12349513906) (lf 1826876) (lf 12349513906) (lf 12349513906)) (node (lf 942183) (lf 1062950674377670712) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 10537312389) (lf 109964048203816) (lf 10537312389) (lf 10537312389)) (node (lf 138001260044443) (lf 122608834625604) (lf 138001260044443) (lf 138001260044443)) (lf 16040960235) (lf 3539291)) (node (node (lf 990879889489084556) (lf 138550545711156) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8486466154191170060422) (lf 111060070252556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8255348851) (lf 864791194952532022))) (node (node (node (lf 10134560903) (lf 98959536488472) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594852366) (lf 1135039061183922288) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1108007568553853078) (lf 14093533244) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2105595)) (node (node (lf 5301985295) (lf 8855247889082935050268) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 14764728412) (lf 101717107859607) (lf 101717107859607)) (lf 8929278100447367282850) (lf 3440943)) (node (node (lf 963870385950048390) (lf 14630469672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11658630518499585720348) (lf 122609640079442) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 1639378441600868452) (lf 3441009)) (node (node (lf 1826971) (lf 119858981978166) (lf 1826971) (lf 1826971)) (node (lf 129207314784459) (lf 909804095509397516) (lf 129207314784459) (lf 129207314784459)) (lf 13724936103172250566708) (lf 1135012670153392192))) (node (node (node (lf 79174032212100) (lf 837769590141796376) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974417) (lf 9127583752) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 15838576728) (lf 121510733373595) (lf 121510733373595)) (lf 8658067577)) (node (node (lf 10035172900632860393480) (lf 9150449837458353291292) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35737953558553) (lf 122606687125542) (lf 35737953558553) (lf 35737953558553)) (lf 15638257863) (lf 3350935)) (node (node (lf 10537361555) (lf 113261375242286) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 129757338304620) (lf 12953526433) (lf 12953526433)) (lf 1957999) (lf 3391869)) (node (node (lf 12953329809) (lf 1080976073238118458) (lf 12953329809) (lf 12953329809)) (node (lf 129756131049612) (lf 828743699323617300) (lf 129756131049612) (lf 129756131049612)) (lf 70926621122649) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 100065222246416) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 117660629778496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12470512453668972421186) (lf 97867943788586) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16980599019)) (node (node (lf 7453250302387237781643) (lf 136352864600088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 122605479559188) (lf 1482805) (lf 1482805)) (node (lf 16980353181) (lf 101159633649720) (lf 16980353181) (lf 16980353181)) (lf 3211529)) (node (node (lf 14161240211) (lf 12080021544) (lf 14161240211) (lf 14161240211)) (node (lf 1116998273120780468) (lf 122607492825138) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 136905372803273) (lf 3244369)) (node (node (lf 85837127663780156267462668) (lf 9298023803242437673012) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 118211393167559) (lf 828737102253850632) (lf 118211393167559) (lf 118211393167559)) (lf 8657969261) (lf 10940022812))) (node (node (node (lf 1409392645) (lf 119856431841296) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 16644636792) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 12348588088) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 10537279629) (lf 109961632088092) (lf 10537279629) (lf 10537279629)) (node (lf 12349513876) (lf 13289119814) (lf 12349513876) (lf 12349513876)) (node (lf 1925349) (lf 1062950674914705464) (lf 1925349) (lf 1925349)) (lf 3408159)) (node (node (lf 1237015) (lf 1135012667535654952) (lf 1237015) (lf 1237015)) (node (lf 1126004372998013082) (lf 122610311200836) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16040943819) (lf 3162467)) (node (node (lf 270359) (lf 900825490804703286) (lf 270359) (lf 270359)) (node (lf 13490503816) (lf 9396191244) (lf 13490503816) (lf 13490503816)) (lf 7718199347) (lf 864793393975787578))) (node (node (node (lf 13355835527) (lf 13690535960) (lf 13355835527) (lf 13355835527)) (node (lf 16040452267) (lf 138552290541646) (lf 16040452267) (lf 16040452267)) (node (lf 189121973370904) (lf 15838576700) (lf 189121973370904) (lf 189121973370904)) (lf 2105535)) (node (node (lf 13892722831) (lf 7084387479601361141788) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 15571083368) (lf 135801968418983) (lf 135801968418983)) (lf 7047258181) (lf 3309875)) (node (node (lf 48930482233353) (lf 1135043453861691432) (lf 48930482233353) (lf 48930482233353)) (node (lf 516151) (lf 122609640308818) (lf 516151) (lf 516151)) (lf 16980484331) (lf 3178869)) (node (node (lf 1564815) (lf 9298276005921082507318) (lf 1564815) (lf 1564815)) (node (lf 120410416439435) (lf 9932603412) (lf 120410416439435) (lf 120410416439435)) (lf 7986667575) (lf 1671203))) (node (node (node (lf 1138699) (lf 12214255640) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 9396019212) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029675210) (lf 129757942218856) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 8658034753)) (node (node (lf 10805715085) (lf 1135017067730141212) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 1004423674323501094) (lf 66524279136281) (lf 66524279136281)) (lf 16577781959) (lf 3506497)) (node (node (lf 12550627475) (lf 136351119769646) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 93467615510536) (lf 581699) (lf 581699)) (lf 16175194347) (lf 3383707)) (node (node (lf 352291) (lf 117660227125306) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 828743703081713684) (lf 1695823) (lf 1695823)) (lf 66527500640313) (lf 702640708586242064)))) (node (node (node (node (lf 1204359) (lf 918839886764048400) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 136352327729216) (lf 57728185999369) (lf 57728185999369)) (node (lf 16309215443) (lf 111062083518506) (lf 16309215443) (lf 16309215443)) (lf 16846315707)) (node (node (lf 9887580933094851559428) (lf 131955086458904) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834773) (lf 14966669354) (lf 33538661834773) (lf 33538661834773)) (node (lf 778327) (lf 1062950674377441336) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 10182836931263069331474) (lf 12214255656) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1531963) (lf 1044940129259290680) (lf 1531963) (lf 1531963)) (lf 1117020816129425608) (lf 3359063)) (node (node (lf 121506572230797) (lf 1135017069340753972) (lf 121506572230797) (lf 121506572230797)) (node (lf 118210990497927) (lf 81373255860236) (lf 118210990497927) (lf 118210990497927)) (lf 16175194349) (lf 105564055535656))) (node (node (node (lf 10000343173) (lf 85764591550488) (lf 10000343173) (lf 10000343173)) (node (lf 1400973) (lf 1117005970976735310) (lf 1400973) (lf 1400973)) (node (lf 103367511432038389123694614) (lf 12348751928) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153060609606910172)) (node (node (lf 112710479093893) (lf 1134992876326158364) (lf 112710479093893) (lf 112710479093893)) (node (lf 65424633159703) (lf 14966931530) (lf 65424633159703) (lf 65424633159703)) (lf 1990887) (lf 3375401)) (node (node (lf 5838675991) (lf 1638440) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311931) (lf 1004418178912763974) (lf 68723839311931) (lf 68723839311931)) (lf 15772246187) (lf 3178861)) (node (node (lf 1319067) (lf 9298023804341949300790) (lf 1319067) (lf 1319067)) (node (lf 15570903176) (lf 765688907030675468) (lf 15570903176) (lf 15570903176)) (lf 16846315699) (lf 1080966176089964602))) (node (node (node (lf 7305658333200028598407) (lf 138546786926616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 136354072559706) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133398278219) (lf 15570108484) (lf 51133398278219) (lf 51133398278219)) (lf 2056383)) (node (node (lf 13892706439) (lf 102265050841116) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651826838) (lf 15839518828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906709733) (lf 3522871)) (node (node (lf 84628054252196339615170568) (lf 102266258800686) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564855) (lf 129757338239064) (lf 1564855) (lf 1564855)) (lf 139104396091597) (lf 3342709)) (node (node (lf 2214830105) (lf 105565599039546) (lf 2214830105) (lf 2214830105)) (node (lf 8634058123378647646346) (lf 127553281785876) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16712130743) (lf 13826023502))) (node (node (node (lf 5033271307) (lf 12482723864) (lf 5033271307) (lf 5033271307)) (node (lf 133602945179827) (lf 1004418175020449804) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956382669815962) (lf 7453250308979743342630) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249050817)) (node (node (lf 1543675923) (lf 1135019266753396764) (lf 1543675923) (lf 1543675923)) (node (lf 31339638497305) (lf 122606955495466) (lf 31339638497305) (lf 31339638497305)) (lf 1908841) (lf 3195205)) (node (node (lf 14698373275) (lf 100067638165556) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 9127362568) (lf 1663171) (lf 1663171)) (lf 16040943823) (lf 1335363)) (node (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 909808493555908628) (lf 131405532717199) (lf 131405532717199)) (lf 141303956185273) (lf 7084252365015470014480))))) (node (node (node (node (node (lf 286725) (lf 9664004112) (lf 286725) (lf 286725)) (node (lf 100617059360903) (lf 1117002671636545600) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 11140628518) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 1153058410315186360)) (node (node (lf 11476770955) (lf 12885426200) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 1004393986301149204) (lf 133603213631667) (lf 133603213631667)) (node (lf 14832853197) (lf 8560118005998136262698) (lf 14832853197) (lf 14832853197)) (lf 3162371)) (node (node (lf 10134659219) (lf 9298239962830412316700) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023577) (lf 122606955954218) (lf 66524816023577) (lf 66524816023577)) (lf 13282196222757368004648) (lf 3162439)) (node (node (lf 33537050976269) (lf 102266661453876) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 127552476479496) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8855513644349823500462) (lf 98966985670680))) (node (node (node (lf 1597579) (lf 13422952464) (lf 1597579) (lf 1597579)) (node (lf 32438747488267) (lf 131955087179888) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 11945869362) (lf 133605092909203) (lf 133605092909203)) (lf 2072701)) (node (node (lf 86321394720907) (lf 16107044888) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325255864341) (lf 516156) (lf 64325255864341) (lf 64325255864341)) (node (lf 876645) (lf 101162854940728) (lf 876645) (lf 876645)) (lf 3424537)) (node (node (lf 10537312403) (lf 112162668757032) (lf 10537312403) (lf 10537312403)) (node (lf 102816351084699) (lf 129749620613180) (lf 102816351084699) (lf 102816351084699)) (lf 7315742795) (lf 3440987)) (node (node (lf 720662262378037388) (lf 119858847760436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8486466157489772093634) (lf 9395732492) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1153054011731837160) (lf 819754099167117364))) (node (node (node (lf 2617368583) (lf 10469212184) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 16644669560) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553951430) (lf 557116) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140754468831452)) (node (node (lf 1140973575) (lf 900818891990007836) (lf 1140973575) (lf 1140973575)) (node (lf 101717107957927) (lf 778328) (lf 101717107957927) (lf 101717107957927)) (lf 1925283) (lf 3244331)) (node (node (lf 12282159239) (lf 136353133035560) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311925) (lf 1004418179181199434) (lf 68723839311925) (lf 68723839311925)) (lf 1639371844329750628) (lf 3342701)) (node (node (lf 1269911) (lf 1117004869988712502) (lf 1269911) (lf 1269911)) (node (lf 120410416455883) (lf 828739305035202572) (lf 120410416455883) (lf 120410416455883)) (lf 13724936103172250681396) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 112162266054680) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12953444497) (lf 1826879) (lf 12953444497) (lf 12953444497)) (node (lf 138003542139091) (lf 13556940874) (lf 138003542139091) (lf 138003542139091)) (lf 1958079)) (node (node (lf 1140973581) (lf 918839887569354780) (lf 1140973581) (lf 1140973581)) (node (lf 31339772813337) (lf 801731999512805414) (lf 31339772813337) (lf 31339772813337)) (lf 6912794663) (lf 3522875)) (node (node (lf 3959660571) (lf 13423198254) (lf 3959660571) (lf 3959660571)) (node (lf 96718788228421268288241696) (lf 122610311397468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 15906676941) (lf 3506553)) (node (node (lf 4362346513) (lf 13423296570) (lf 4362346513) (lf 4362346513)) (node (lf 130306960629901) (lf 765693305077186580) (lf 130306960629901) (lf 130306960629901)) (lf 16577650871) (lf 16107462768)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965710602256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 1117004870659801152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 184725470298128) (lf 127554489745446) (lf 184725470298128) (lf 184725470298128)) (lf 8389615675)) (node (node (lf 11476885643) (lf 117661166649368) (lf 11476885643) (lf 11476885643)) (node (lf 8929043885775664726162) (lf 1004411578487455764) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733389981) (lf 828760192534904882) (lf 121510733389981) (lf 121510733389981)) (lf 3285391)) (node (node (lf 12013723795) (lf 864790088797028392) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 1004413779524010034) (lf 136902151184567) (lf 136902151184567)) (lf 136905372803301) (lf 3293515)) (node (node (lf 85835946946058649289785356) (lf 918839889179967540) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 8560054936911655288840) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 7584211049) (lf 819744752848519196))) (node (node (node (lf 872488965) (lf 13691387920) (lf 872488965) (lf 872488965)) (node (lf 12550791339) (lf 14362935382) (lf 12550791339) (lf 12550791339)) (node (lf 1720468) (lf 127555295051826) (lf 1720468) (lf 1720468)) (lf 68727329235005)) (node (node (lf 112710479093899) (lf 1135043453861691416) (lf 112710479093899) (lf 112710479093899)) (node (lf 101167217918100) (lf 1564740) (lf 101167217918100) (lf 101167217918100)) (node (lf 942187) (lf 8707854095871248138296) (lf 942187) (lf 942187)) (lf 3490077)) (node (node (lf 12147990677) (lf 112163071459368) (lf 12147990677) (lf 12147990677)) (node (lf 855786745484361882) (lf 122609103093828) (lf 855786745484361882) (lf 855786745484361882)) (lf 16846266603) (lf 3277149)) (node (node (lf 990878240020267148) (lf 9298239976024551850036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486466157489704943750) (lf 9395961868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7852679251) (lf 981884785264377910))) (node (node (node (lf 11208302727) (lf 100059182333976) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594819598) (lf 117661569302606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798001593970114710) (lf 720956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591)) (node (node (lf 9731956875) (lf 9297969746852769595420) (lf 9731956875) (lf 9731956875)) (node (lf 135802102669479) (lf 14967079004) (lf 135802102669479) (lf 135802102669479)) (lf 1876069) (lf 3457327)) (node (node (lf 48929945346057) (lf 16107044904) (lf 48929945346057) (lf 48929945346057)) (node (lf 11658900736126696767540) (lf 1004423677276291154) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 139104396091627) (lf 3482023)) (node (node (lf 1237135) (lf 131953610063926) (lf 1237135) (lf 1237135)) (node (lf 120410282221707) (lf 91269397528596) (lf 120410282221707) (lf 120410282221707)) (lf 2023543) (lf 1638563))) (node (node (node (lf 109960357789828) (lf 864791188308672536) (lf 109960357789828) (lf 109960357789828)) (node (lf 131954281660560) (lf 14966390792) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407855819) (lf 950360) (lf 138003407855819) (lf 138003407855819)) (lf 8658067569)) (node (node (lf 9731956877) (lf 9298023790048298139676) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023607) (lf 1004413778718703654) (lf 66524816023607) (lf 66524816023607)) (lf 15638257831) (lf 3375425)) (node (node (lf 10537361547) (lf 117659421818926) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 76974940848136) (lf 17248559289) (lf 17248559289)) (lf 7584211023) (lf 3416479)) (node (node (lf 105563922071696) (lf 1117004870257147962) (lf 105563922071696) (lf 105563922071696)) (node (lf 1062970472097464460) (lf 828743699860488212) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528306077785) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 7084387473004291375120) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 119859653066816) (lf 31338833174537) (lf 31338833174537)) (node (lf 12470512451469747699730) (lf 101166478721066) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980599003)) (node (node (lf 1155085) (lf 138551887888408) (lf 1155085) (lf 1155085)) (node (lf 33538930286643) (lf 12819152934) (lf 33538930286643) (lf 33538930286643)) (node (lf 1135028616763637916) (lf 101160975827000) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178765)) (node (node (lf 14161436819) (lf 864791188308672552) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475188) (lf 105015708975160) (lf 136351858475188) (lf 136351858475188)) (lf 9150666052579048063176) (lf 3162451)) (node (node (lf 85837127663781805736230924) (lf 112163609280564) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 127007486189767) (lf 828737102790721544) (lf 127007486189767) (lf 127007486189767)) (lf 8657969257) (lf 13087506460))) (node (node (node (lf 4630618117) (lf 131951059927056) (lf 4630618117) (lf 4630618117)) (node (lf 15772115115) (lf 16913072252) (lf 15772115115) (lf 15772115115)) (node (lf 48934106587207) (lf 108863999754296) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672121417788)) (node (node (lf 112710479126669) (lf 112160655343644) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499191) (lf 14966898758) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 127550328864828) (lf 1990885) (lf 1990885)) (lf 3440927)) (node (node (lf 1677910035) (lf 13691846696) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 129757338239044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16040943787) (lf 3309923)) (node (node (lf 221199) (lf 918839889314185270) (lf 221199) (lf 221199)) (node (lf 127556839325832) (lf 6789149493632830849036) (lf 127556839325832) (lf 127556839325832)) (lf 16577880275) (lf 112162669617210))) (node (node (node (lf 11208417415) (lf 119852807553048) (lf 11208417415) (lf 11208417415)) (node (lf 11745419407) (lf 119861129461846) (lf 11745419407) (lf 11745419407)) (node (lf 1549304248486510616) (lf 950332) (lf 1549304248486510616) (lf 1549304248486510616)) (lf 2056439)) (node (node (lf 11745222795) (lf 900822190524940316) (lf 11745222795) (lf 11745222795)) (node (lf 7010591510958326464662) (lf 15838576703) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7852630117) (lf 3359031)) (node (node (lf 48932092846089) (lf 98967723868206) (lf 48932092846089) (lf 48932092846089)) (node (lf 516143) (lf 122610311200856) (lf 516143) (lf 516143)) (lf 15906726093) (lf 3228021)) (node (node (lf 1826959) (lf 900825491073138746) (lf 1826959) (lf 1826959)) (node (lf 8634058124478226456770) (lf 9932668948) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16712130803) (lf 1671331))) (node (node (node (lf 1006739467) (lf 1116992771199516696) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 14966423564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191345281055680184474) (lf 15570206824) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8657969217)) (node (node (lf 10805715081) (lf 13691486236) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542185) (lf 122606687518758) (lf 35737953542185) (lf 35737953542185)) (lf 16577781927) (lf 3522881)) (node (node (lf 14698111123) (lf 138550143057966) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 97865662087176) (lf 614467) (lf 614467)) (lf 16175194343) (lf 3408255)) (node (node (lf 417827) (lf 8855419042361449857082) (lf 417827) (lf 417827)) (node (lf 5302214727) (lf 81368424349716) (lf 5302214727) (lf 5302214727)) (lf 113643749955258445950943288) (lf 112159849906192)))) (node (node (node (node (lf 1335431) (lf 105562780467216) (lf 1335431) (lf 1335431)) (node (lf 1333122668064743462) (lf 138551351017536) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 14430134419) (lf 11409227818) (lf 14430134419) (lf 14430134419)) (lf 16846250203)) (node (node (lf 1206973497100812292) (lf 136353133035544) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64325524299827) (lf 12819251250) (lf 64325524299827) (lf 64325524299827)) (node (lf 778319) (lf 101162854875192) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 10182836929063844724740) (lf 1116992771199516712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33539064487979) (lf 105015709433912) (lf 33539064487979) (lf 33539064487979)) (lf 1117024664621465800) (lf 3490135)) (node (node (lf 88521223348365) (lf 13691682868) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007083520135) (lf 91268860657676) (lf 127007083520135) (lf 127007083520135)) (lf 16175194345) (lf 119857706909736))) (node (node (node (lf 10000375941) (lf 819740897712504856) (lf 10000375941) (lf 10000375941)) (node (lf 1941675) (lf 14362968150) (lf 1941675) (lf 1941675)) (node (lf 135804116164807) (lf 120958627840056) (lf 135804116164807) (lf 135804116164807)) (lf 140754468946156)) (node (node (lf 13758472325) (lf 900815593455075356) (lf 13758472325) (lf 13758472325)) (node (lf 93694038668630720082395158) (lf 14094426194) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1892547) (lf 3424553)) (node (node (lf 5838659591) (lf 131954818023464) (lf 5838659591) (lf 5838659591)) (node (lf 33539064504349) (lf 122608834773062) (lf 33539064504349) (lf 33539064504349)) (lf 9224444023324234301610) (lf 3195245)) (node (node (lf 1319063) (lf 963880283634581558) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 828739301813977100) (lf 1663051) (lf 1663051)) (lf 16309182643) (lf 1135009371618508858))) (node (node (node (lf 1122313) (lf 11677319192) (lf 1122313) (lf 1122313)) (node (lf 8781505959233624260750) (lf 136355548954736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033349713947) (lf 15838576708) (lf 50033349713947) (lf 50033349713947)) (lf 2023663)) (node (node (lf 13892968591) (lf 8855274910680699322396) (lf 13892968591) (lf 13892968591)) (node (lf 9076653868811560468630) (lf 1564788) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15839592677) (lf 3359035)) (node (node (lf 84628054252200188107210760) (lf 900825490267832366) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 12818743384) (lf 1564847) (lf 1564847)) (lf 16980517101) (lf 3252619)) (node (node (lf 2214830097) (lf 8855301948771138011194) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 129752305074196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880279) (lf 14362632278))) (node (node (node (lf 2885804043) (lf 1116994970222805016) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 1044912086343999500) (lf 102816485367955) (lf 102816485367955)) (node (lf 1810525) (lf 828753595465138214) (lf 1810525) (lf 1810525)) (lf 17249018097)) (node (node (lf 3422724115) (lf 9298086840443081441308) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119913) (lf 122606955561002) (lf 66524279119913) (lf 66524279119913)) (lf 66528037642343) (lf 3227973)) (node (node (lf 8043618171440365453450) (lf 9150404814656219037748) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 111059801817096) (lf 1728707) (lf 1728707)) (lf 16040943791) (lf 810737552788455440)) (node (node (lf 1368103) (lf 9298239979323086733370) (lf 1368103) (lf 1368103)) (node (lf 131405532684431) (lf 93469628776486) (lf 131405532684431) (lf 131405532684431)) (lf 140754200477928) (lf 900805697044971536))))) (node (node (node (node (node (lf 548869) (lf 900815592649768976) (lf 548869) (lf 548869)) (node (lf 127005875364007) (lf 1135017070146060352) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 111061815083046) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140754200363192)) (node (node (lf 13624254603) (lf 1116998268757737496) (lf 13624254603) (lf 13624254603)) (node (lf 133603213598867) (lf 1004396185324437524) (lf 133603213598867) (lf 133603213598867)) (node (lf 16980353243) (lf 8707691958588081111082) (lf 16980353243) (lf 16980353243)) (lf 3187075)) (node (node (lf 10403094675) (lf 9298275991627431346204) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 122607492366386) (lf 66524279021593) (lf 66524279021593)) (lf 136905372803303) (lf 3211591)) (node (node (lf 51129237020685) (lf 8855274923874838855732) (lf 51129237020685) (lf 51129237020685)) (node (lf 1459221259480481796) (lf 129751499767816) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 1974385) (lf 1335320))) (node (node (node (lf 1335443) (lf 1117002668415320080) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318601250) (lf 136353133691000) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056095482002) (lf 11945934898) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 70926889558125)) (node (node (lf 9731940491) (lf 16643981336) (lf 9731940491) (lf 9731940491)) (node (lf 64325524299797) (lf 1564732) (lf 64325524299797) (lf 64325524299797)) (node (lf 942181) (lf 909828285704781880) (lf 942181) (lf 942181)) (lf 3490073)) (node (node (lf 12147925139) (lf 12482723880) (lf 12147925139) (lf 12147925139)) (node (lf 138001260109995) (lf 129757338239036) (lf 138001260109995) (lf 138001260109995)) (lf 7315742763) (lf 3473755)) (node (node (lf 8117288054694580748428) (lf 131953475846196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7896134315035445444742) (lf 9395798028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1990771) (lf 864790095440904244))) (node (node (node (lf 4765048839) (lf 1116978477548142616) (lf 4765048839) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 16913105020) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 999917328870719638) (lf 13288128572) (lf 999917328870719638) (lf 999917328870719638)) (lf 974959)) (node (node (lf 3154255887) (lf 918833290499489820) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 1826904) (lf 101717107957911) (lf 101717107957911)) (lf 1990851) (lf 3309867)) (node (node (lf 14429642887) (lf 13825065000) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1062972121162809418) (lf 68723839311901) (lf 68723839311901)) (lf 1639378441600868458) (lf 3285391)) (node (node (lf 1269903) (lf 1135019268498227254) (lf 1269903) (lf 1269903)) (node (lf 129206509478091) (lf 76970377838604) (lf 129206509478091) (lf 129206509478091)) (lf 13724918087124272316468) (lf 1080969474624847936))) (node (node (node (lf 110510650499207) (lf 12080021528) (lf 110510650499207) (lf 110510650499207)) (node (lf 1581201) (lf 122608834625599) (lf 1581201) (lf 1581201)) (node (lf 121510733439131) (lf 14093582418) (lf 121510733439131) (lf 121510733439131)) (lf 9445859000902036996286)) (node (node (lf 1140973577) (lf 105563585773596) (lf 1140973577) (lf 1140973577)) (node (lf 66524279136309) (lf 1004400584578973734) (lf 66524279136309) (lf 66524279136309)) (lf 16040927463) (lf 3309885)) (node (node (lf 6107144219) (lf 13691633710) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601568) (lf 1062977062656868447) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16980484301) (lf 3187075)) (node (node (lf 10805813393) (lf 1135017069743407162) (lf 10805813393) (lf 10805813393)) (node (lf 129757137707210) (lf 6789203541226405904404) (lf 129757137707210) (lf 129757137707210)) (lf 9150697582724241866934) (lf 16107724912)))) (node (node (node (node (lf 1106053) (lf 900819990696345616) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 1135019269169315904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 22549495824) (lf 129753513033766) (lf 22549495824) (lf 22549495824)) (lf 8255135803)) (node (node (lf 13624369291) (lf 119860189937688) (lf 13624369291) (lf 13624369291)) (node (lf 8929061900174174208146) (lf 1004418175557320724) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16980353229) (lf 828760195756130354) (lf 16980353229) (lf 16980353229)) (lf 3318163)) (node (node (lf 14161207443) (lf 109963242799144) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184565) (lf 1004418177570586674) (lf 136902151184565) (lf 136902151184565)) (lf 132506789388489) (lf 3342667)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736546106338197510) (lf 7748434226463977652232) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 70926084186217) (lf 837759151358033948))) (node (node (node (lf 1409359877) (lf 1117004867438575632) (lf 1409359877) (lf 1409359877)) (node (lf 11745452171) (lf 14631370842) (lf 11745452171) (lf 11745452171)) (node (lf 14765670548) (lf 11946328114) (lf 14765670548) (lf 14765670548)) (lf 68726792364093)) (node (node (lf 13758472331) (lf 837755296490520604) (lf 13758472331) (lf 13758472331)) (node (lf 101167217918100) (lf 778308) (lf 101167217918100) (lf 101167217918100)) (node (lf 106994141370981130044981282) (lf 990893080876646456) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522845)) (node (node (lf 12147925125) (lf 12885426216) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998078634) (lf 122609640030276) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15906726091) (lf 3318163)) (node (node (lf 990879889489035404) (lf 7084387493895012302902) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 128106595147913) (lf 127552744914956) (lf 128106595147913) (lf 128106595147913)) (lf 7852679219) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 105557411561496) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 119860592590926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526426882073) (lf 14764703804) (lf 66526426882073) (lf 66526426882073)) (lf 2105583)) (node (node (lf 9731956871) (lf 7084369465202851627036) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669463) (lf 15570821224) (lf 135802102669463) (lf 135802102669463)) (lf 7315726437) (lf 3162419)) (node (node (lf 48929945329673) (lf 16643981352) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 1044950569250971730) (lf 532543) (lf 532543)) (lf 16175177963) (lf 3506545)) (node (node (lf 1564823) (lf 136351656640566) (lf 1564823) (lf 1564823)) (node (lf 129206375243915) (lf 97866467393556) (lf 129206375243915) (lf 129206375243915)) (lf 8121147479) (lf 1638595))) (node (node (node (lf 109960827576454) (lf 109963377033240) (lf 109960827576454) (lf 109960827576454)) (node (lf 1466419) (lf 1044909887320743944) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 127558113624156) (lf 120410684874907) (lf 120410684874907)) (lf 8658067521)) (node (node (lf 9731956873) (lf 112163609083932) (lf 9731956873) (lf 9731956873)) (node (lf 31339772715033) (lf 1004418176765280294) (lf 31339772715033) (lf 31339772715033)) (lf 16040911047) (lf 3408193)) (node (node (lf 12550643867) (lf 119858445107246) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 81372987424776) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7584210991) (lf 3539325)) (node (node (lf 1335331) (lf 1135019268766662714) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 8560117993903508357140) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 66528306077753) (lf 16913031292)))) (node (node (node (node (lf 1597573) (lf 9297996761853464100880) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 9298140903429819285568) (lf 57728185999399) (lf 57728185999399)) (node (lf 12470512453668770955282) (lf 11408998442) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 16980598971)) (node (node (lf 15944059559947) (lf 113263388508184) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339638579221) (lf 14966636582) (lf 31339638579221) (lf 31339638579221)) (node (lf 1826911) (lf 990893079265771576) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 1220629) (lf 109963377033256) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 909832140437930040) (lf 136352328261814) (lf 136352328261814)) (lf 1117024664621465828) (lf 3277139)) (node (node (lf 86322065875085) (lf 13423247412) (lf 86322065875085) (lf 86322065875085)) (node (lf 113812943986823) (lf 74771354583048) (lf 113812943986823) (lf 113812943986823)) (lf 13577380161132323242088) (lf 1080953531236483100))) (node (node (node (lf 4630683653) (lf 136349106503696) (lf 4630683653) (lf 4630683653)) (node (lf 15771984011) (lf 963883583645859918) (lf 15771984011) (lf 15771984011)) (node (lf 48934106587159) (lf 111063023042616) (lf 48934106587159) (lf 48934106587159)) (lf 139105067180253)) (node (node (lf 13758505101) (lf 10469310492) (lf 13758505101) (lf 13758505101)) (node (lf 31339772796967) (lf 13557555274) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876131) (lf 7785349180) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 1677910023) (lf 113263120072744) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026805) (lf 14966227012) (lf 35738222026805) (lf 35738222026805)) (lf 16846250187) (lf 3211625)) (node (node (lf 188431) (lf 105565330604086) (lf 188431) (lf 188431)) (node (lf 127556839325832) (lf 747674508521160716) (lf 127556839325832) (lf 127556839325832)) (lf 16577880243) (lf 981886984287633466))) (node (node (node (lf 13355901063) (lf 327704) (lf 13355901063) (lf 13355901063)) (node (lf 16040452263) (lf 131955757547606) (lf 16040452263) (lf 16040452263)) (node (lf 189124053770264) (lf 13556596804) (lf 189124053770264) (lf 189124053770264)) (lf 2056431)) (node (node (lf 13892706443) (lf 918836589034422300) (lf 13892706443) (lf 13892706443)) (node (lf 9076653869361651925158) (lf 15839256684) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315693637) (lf 3424567)) (node (node (lf 84626873552489231146975240) (lf 900819992709611566) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1581247) (lf 127556167467096) (lf 1581247) (lf 1581247)) (lf 139104396091621) (lf 3277173)) (node (node (lf 8191210140627507527822) (lf 918839889582620730) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8043708269824413548682) (lf 108861583835156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791) (lf 1671363))) (node (node (node (lf 1812045835) (lf 1135007169977434136) (lf 1812045835) (lf 1812045835)) (node (lf 102816619602099) (lf 1004400582834143244) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 15838642284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050873)) (node (node (lf 720655664502898824) (lf 1080976071224852508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953542169) (lf 1004400584847409194) (lf 35737953542169) (lf 35737953542169)) (lf 15503777959) (lf 3547567)) (node (node (lf 12550627467) (lf 7084369478396991160372) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 101164197019656) (lf 680003) (lf 680003)) (lf 16175194319) (lf 3506559)) (node (node (lf 1368227) (lf 9150566947541339553850) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 81371645575188) (lf 131405532717255) (lf 131405532717255)) (lf 113643749955258445145505848) (lf 9663873040)))) (node (node (node (node (lf 1597575) (lf 9298023783451228373008) (lf 1597575) (lf 1597575)) (node (lf 10920940896786378440712) (lf 9298239982621621616704) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16309248211) (lf 127554758180906) (lf 16309248211) (lf 16309248211)) (lf 16846250171)) (node (node (lf 1206980094371930122) (lf 13825064984) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64324987412501) (lf 14966734898) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827035) (lf 101160975892536) (lf 1827035) (lf 1827035)) (lf 3293461)) (node (node (lf 10182836931262867980292) (lf 1135007169977434152) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 33539064422427) (lf 14965833788) (lf 33539064422427) (lf 33539064422427)) (lf 1117024664621449416) (lf 3211609)) (node (node (lf 121506840682645) (lf 1135019268364009524) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023109831) (lf 93467883945996) (lf 127008023109831) (lf 127008023109831)) (lf 16175177961) (lf 1335336))) (node (node (node (lf 81373256810629) (lf 837755296490422296) (lf 81373256810629) (lf 81373256810629)) (node (lf 1941645) (lf 1080981572004216918) (lf 1941645) (lf 1941645)) (node (lf 118211661586583) (lf 127555697705016) (lf 118211661586583) (lf 118211661586583)) (lf 140754468946140)) (node (node (lf 13758603405) (lf 95667980976156) (lf 13758603405) (lf 13758603405)) (node (lf 93696104730989123407855654) (lf 14093639762) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1892515) (lf 3457321)) (node (node (lf 5838921751) (lf 136352864600104) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 990900776048754758) (lf 68723570860085) (lf 68723570860085)) (lf 1941613) (lf 3244397)) (node (node (lf 1319055) (lf 13423263798) (lf 1319055) (lf 1319055)) (node (lf 12175328519692063694914) (lf 828739303156154380) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1126035163082014898) (lf 112163072270400))) (node (node (node (lf 22541129293831) (lf 819754091852234776) (lf 22541129293831) (lf 22541129293831)) (node (lf 1581231) (lf 138554572243056) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357961242) (lf 950340) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2023647)) (node (node (lf 7600842263877932630150) (lf 9150422815860589019164) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 950367) (lf 1515577) (lf 1515577)) (lf 7986815079) (lf 3391803)) (node (node (lf 84628054252200188107194376) (lf 105564793733166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 14966227032) (lf 1581121) (lf 1581121)) (lf 16175177933) (lf 3375481)) (node (node (lf 4362346525) (lf 9150449853951027707962) (lf 4362346525) (lf 4362346525)) (node (lf 130306960629963) (lf 9933062164) (lf 130306960629963) (lf 130306960629963)) (lf 16577880247) (lf 14362894422))) (node (node (node (lf 5033517067) (lf 1135009369000722456) (lf 5033517067) (lf 5033517067)) (node (lf 133603213615283) (lf 12819005460) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725718605853) (lf 828755793951522858) (lf 68725718605853) (lf 68725718605853)) (lf 17249018049)) (node (node (lf 5570207763) (lf 131951865233436) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 1004418177033715754) (lf 66524279119897) (lf 66524279119897)) (lf 62129454243881) (lf 3260741)) (node (node (lf 1286173) (lf 7084387492795500675124) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 115457848393736) (lf 178127595151426) (lf 178127595151426)) (lf 16040911055) (lf 864780748316999696)) (node (node (lf 30239724216359) (lf 9298276008120105762874) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998051014) (lf 97867675353126) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1153058410315186360) (lf 85771570872336))))))
set_option maxRecDepth 524288 in
private def p26087 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x346e27b8d1a9a9714a46a54d3b81b234ea68cc37b1a310f5e1bd83d69a4316f46904d0b86f6342a673c37119cd34261a88d089a230dec688439186e60e4212ec35d04b9101e251840688e7127c23943dd86f60f721eac37b07a933360fd8ccc8803128c20043ff89460ffa202c4a308090b5e1ad82d685b70d6c16d42dd86b60b7219ac35906690cbe1ac832e865b0d64196421183ee0842106c1f70419084e0fb8212851307ec144428d83f60a32213c37d084d082e0fb820a87570de41d5444d89421132225c4a108951126250844885ab0d6c16a42d986b60b62148c1fb05210a2e0fd828a851f07ec147423983f208e21d6c37907590ea61bc83a8874b0de41d243a786f20e9a1ecc37b07b10f6e1bd83da888b128422244478942111a23dc49f08f511de24f847688eb127c23a4479893e11e2662c37b198935fe1bc8d7e99c7128467141af83f606ba675c35b19d5152e0fb854a8ec700ec6b181308d4b1d8c3524d95999e084427683b6841f13dc10746b38d6606e26c9c037070d35166a283869b2303fc1c246bd8ec61af238ec7310e391b5e3b186d69b1f08b41964d8d82de06926c5c5c71b130e1c6c3c7010eb1361607e83849b071b2435d4d818d3e1d626bfc05909ee0eb2308c1fb0c2e18441484d7d81b203540144cc782ee331a6accd7d1ab2214417589169ab30c046ac483d86020ba441e4d7d910226cc177892a9af705e406681d69af3136c28d46af8dee1aba6bbc617065d15d6276851a8ae715d42b984ca8ec31d8c3b042ed9aee35e442782ed109935e618282f3122935de18382f1060621b26bac4ed0a2d35ce0268d65807601aa1c2c371006e04746a28384937326e46b24d7182da02ac0d24d6f8cf2157431e4d6d894217841cc844a904f224c03188269ad70ce443e4d6986f614ec2654d67914e253c031883686630d6419849b993720c04175891c937324c417789b89acb21d442c82e9110d007e00b801f00d5358e00d806a9ac301341084d5f89ea13c43334d5d845a0cba139c1f504e527b630b833091f3283447c833913d9356e29381f319ed0dbe33d836e9ab321bc17488809aaf0b6c0a2806c9aab07dc276820c9aa7031c126433386b20cca6a8c3590c2e0cca4bec16f0355026603c8527013225f46654d4f8b0215f42654ccb83e601e41154991889e28ca4bec70b0d2921a66658869132225dc182897c93230bac179899090d3332c434885f05da21826a6c6550c961812347c3750a521a3c6a54383806a0e0a6a5c1f300fe08aa343c4d70a4e0dc40f98079006a1a1a380c72f0e011a7e397869e9a93168c2ce86669a8f0c1c2e3418786e2061c6738d011a8b1c0c350c6eb0d41350e25c84bb0c45350625984b50c45333e27b8cce9a7f195c32c839307fd34f626d84ed0c2534ee32d86570412097269cc67b0c8134de2b78355018e092a69ac76b0eda1d22699c66f06c9191605f80b30156191402880289a630dc41c1c4d7070533ee26a8cfa9a5f184c33b86669a5b0de425184a1075934ae2fc85fb0ccd34a603f82288d9f1d9c3674d2781a603da692cc33042a3012691cc5d09aa317a690c115084d0b061a982c08c0f181c37d4d1f80620e0a68ec37900a603741d6420f83ee016412b820e9a370b1466743d7810e0f5a68cc17102da0f5a68bc6ed0d931dcc36441c18382074c07b46ab8eda1aaa309c6130c22132a68ac5330b09344e0fb820e9a23021c1ec4ccf83ee333a687c35706dd34362b781ff0499100e25180dd0805342e04383da9a13183c0b483209a0f0d6430f85730ccd341624f83590c42199a681c50b0bf906be2de8115051906b60d681bb035d33de2578cf70a91340614f80fd023d26d618082ef13690e46272804707211a4e04684bf097a12e411c81730051181e3b486928c07181c326860299ff18a42a4473f81d20272345c6fd0b221a2c39f854499fb1c1437c437f86e20dfa67dc62b0a9133e62578cf78e761d9c3994cf58a4a15121c3c371070d33ce293854499e30e0c2a48cef8dfa33b63ae873e99d318ac2e446c399d21b0a346c68d0eae1722343c22b0d861a1c37c838699d717940a482d88e131c24674c7670df1339e26c8037070d339607f811e99c717940a484488d3b1d1c34e4ce18812151266fc13b0b9e05742fb87658d4e1cc43b2407186a604e42e882c30bee1b543b9875e80df01c4007806e99b70dec66d454b89da0b2c02a82108a8f152c252854699bb32f40984cdb8a7602441ec4cd9800a000c66c4cbd820e04140eb44038b06100a322c197033a02ac0eb81051979190e321864b0c8932f60fb80c10052065c0ce8cbc99b316bc1394cd78946100a39bc7670e111c1634387048e171d9c36147078e0e1c2a38bc0050002149c114470d8d1a1c5a344c6890e6d1c1e34487068d1f0f04363868f0e19335636886c58eba1b12669c143028e00a2668c145028200a2667c05904210d9e1a78366999b0aa4084828c9997332c66682ff05ce21b2666cccb13720b944434ccb85f20b8417b8874999306f40e281aa998b05b40b883da998706fc0e381aa998333046618cc518a9331e329864b04660cca660ccc105460a546174cc585323092661cc311983310c14e8c22997f32642c88c9a997b01540eb438186e20e0265dccbb197a00b45cd4cbd96de32ee017803316d9) (q (ReplayFast.packedGroup 6 0x399a747c35906b60d74105801b052212ec106421386b20d6c1ae828b051212ec00d8212810b021411c4e8d80f20272745c7050df20e1a744c35906ba3a1e29d809104713a1629384ae9d072d7451e4e818d3e047a73fc52906e92da6149831096bb2914227889896af113c4184b1d893a032c0dc4b1b89ee01641094b1996322c6c5ae85ef16ad2c6e2f985f116d12c6658c8b1b0bda2c7273ec35b06ba355273dc5130bf9342e2978d0a9cf300640604e7788c6342a73ac04f075539ce2f685c69ce30d641ad8e6f822a16f41484d818a5e15a26a3c5af01fa360413986d30d9e1a7c3a9811d9a8e04726c0c2ef05e204746c085c69cdb0ce44c44ccb80f20282466c31d1187149c66548c19186230419d88cc9cd716cc08184149cd31d1c2e34e679cbe0c4a732c5af0b8d398e73182e905de2182731c84b05d62432730c35b06ae0c4272fc6530cc217f272ec35b06ba396e026820a9303396c4c5833b1301396e19f834513a9396636a86ec9caf28c4515840910493956212844c9b9f16ec6e74e538c1a18d2728c1c508f5022e045808107d5393e05a81e70355393633b86009c97033406780288ea31d441b4432182ca18341904e498bc60b721cec39d0a160ec2723c5d3027e0b0a370c6d70dc1147e0b283410a3e3712722c5d105e617d2721c2f31c8304e42e882c2932322444c88a2c9c7f0524226410f8226043c0eb4e3d883211124fac60d0c1627d271dc1e3068a19bc17b83649c730d640b781d69bcf036c2bb8de69c3f05bc19940bb892202ec70f802894a3297441b840914a138de2c180dd080938d66c385c29b47035c6d14e13827e384a719c0ad07920fa2718c14b03ad381e1498e1919811b7e36f86ee9a2f345c125451f9c0e064228ec51d0962147a6eec16f1bb938be11683329c5b10642244e2b8d621a940ab4e298232076c0c74e278c1618d2712ce07031d388e0a082d49c4307f413782dc9c3f05ac09281a69c3b06d41904e1b84e2342270ac13f1c29386608482889c2f05242254e1589360d442e9827105821b6e36d86489c27174c1604e11803604c2707c13f0ba6340a706c28f05b1382e0e38cd693ef183430589f69c131dbc0c84e078d5a1b8a702c6eb0dc5380e20c8ce29c0300d41c38dff813a37f634c87029bf306b466181ab1bf203da6fdc0bf12f937e601d80671bb537de30f8235066537d601d8d33005137ce01d8df19a6601aa6f7c6a50de20da26f6c117082210b221bc6eb02ce182c0dc843708bd37ae1cb84009bd31aac0c84de7872e10126f2c3930761378e1b381911bc31ab43794ddf891e0fc26eec22d1aa10c8e0b283229bb705ac0b6802886470d041914dd982e206aa6ebc16b024a06a26eac64d0caa19026e9c239048137462ee86669b9f16dc3334dcd8ae2092a6cbccc5080d0fbe6cb83ee9b97187c1994dc982ca0ce40c84daf868e36ba6e3c65d04b937160b283238c1a0c8a6e1c66f06ce370631a87570ddd02ee05d812b034d1cf6344873c9b7f08c429e4dbd99a20b6a6ddc559099536e605880a7005136de20c847a9b6b00f4060476f8d5e1dba6d9c04d1a2536c62768d1282bb04ec0ae4daf8cde0d9a6d6c17108f136ae27b83aa9b53071c07b4da782ce11fc6d2c60b08c1368e1e480929b430f142014d9f82f6188423c4d9d872610026cdc65d0895366633a83668ea31a6c37946f58dea1d426cac6850df1363e35386f29b17099c0374d7b8ae209326aec4ed1ac11c3638686fe9aaf182c22f4d53823e002c0504d3d816a069a35bc7010d6d34ce024804b03ad34a62758d1f89b6145a681c1b90e65340626c8d8a99ff136c6ba4cf188fa10c266fc5770b4926e61c9844a8ef304542de828e8c8b00f4322477786e233c23bac1f71b291dce1ad8d568ee3113c66f407185e601c23b6c4d519fd1dae1ac8d8e8ed3127c6bd468f80fe1a3a3b3c3551aa51d761ae8d5c85db0bb44dc474d83ee34f2398c34f1a651cbe1b88d1e830f00dc0c347298a5234a237bc0371a010f062eb8d02871719dc31f4369869e0da2125c3550495089e0f98226845707cc115422983e608a21b9c37307150b0e1a982c2849b0d54126424786aa091a1bac37507810afe1a982be857b0d4c15e424f86aa093a124c355049109d60fa827486cb0d3c1b24363869e0d8a1b0c34f06c110561bb8414871b0dcc1c6438f86e60e3a209c3770825118624c84608d6b1bdc35a46f58dee1bd2372c6f70dc91b6e37b86da83731cc40dc46ad8e621ab2375c7310e511a6e398869a8d4f1cc4353400d8dd60032374c6eb0dd11a6637586988d2f1cbc34b47198e5e1c62366c74d0d991afe3a686be8eaf1db43b547238eda1c8a36fc76d0dbd1ae63b986b88d231dcc348471b8ee61c6a36ec7730db91b563b986d48e8f1d1c3ab472d8e8e1cb2390c7470e411c4e3ae87128e3f1da438f47118ed21c42257c767095d1a163b386848e2b1d9c38a46498ef2192239ac7750c911cce3bb86488d731dc432444af8e6612ba35bc735095d06e635b81b88d6b1ae40dc46b18d6a06e2348c6b103710036348800c8d0b1a140064d9787e20f6a190c35106410c8e1a8832288bf126422f443b893610ea21cc49b08710f0e1ba83c2877f0dd41df441786ee105a6bbc3591aed0dbe1ab836e9ac307dc6b04d6983f235a24f6c35913d9) (ReplayFast.packedGroup 6 0x10a459785ad166d13865988ec116020dc426781f30a4e0e0c37c84af09c61384578445b95a63b04596845b15fa00d458184cf070e1bfc3a386b7160a18a42e146b78b4e2d4c57f85ad0fe1116e5698ec10d6e169c5a9845b0fe32ca45b246b7965a2b4c26786590ca2197c31d85fd0fe21adc5748af28fe3149c0f984cf15d62ccc59b86290fe233da35bc3710a4e07cc35b445b8a4e07cc2678b3506e2116c5798b4d0b5a1ade35b8382966b149c0f984cf165e2bac59983770c5216b467b4b2d9d822b4c59685ed16022cc45aa845b86e2116c6778382965b2d945698ec1165113f629381f3099e0dc41c386f90dfa12bc67684fd0a892ca62678b37160a00d429387770c5e2ca2593c5ad0b8d299601081308e331c0c34c8e8c8d171a2c1c346c5812a09021e1c109026100361fa8046800f0cf438c400587862a0c569800d0d8a133c0028abb0a4a2b8455887770c562aaa002c035165a00d43628525000e001456984cf08522bac5978b370b5a33dc3158b1e8d8b1b1401a8b348d8b2d1c03d842916a22b4c3628b3516d62d6c38186ff09a616b42f686990e8e02842e385c306922c9a362cad3166a11762698386801b2b4c062800d027b134c55840c5806a2ac2006c3c315062d243818b430df22ac437f87470e2a2b4c34c8371085211f424b8a9f15c22b045328abb03ea040c2d986c500f61174006841501420274062813d03ba1a4456386a90bda063c14e85c696930e1c5584b4395a63af411e84a109462ac45708ac115762a6c1b884d3006a16b41c381f30a521be42578b2b89c6138454b8d7f15692a4e6fe8386951b07d425785af15250f0e1e18430950b128425184e309c22a146bf8a8c95d7128425184e309c22bac6bf8b2a87872ac45668ad315c20f0c2f68ac69643010c074806487872ba41e14af18942128c5788d7f16792c4e01d8af5809a01b2574c4d30956138c2708af5006a128425183870dfe1d1c2e1862d15d235fc5904af58942128c57a8d7f16850f0e01a84d306e2128424f8ce116920e1c37c8737078610ac1be8d21162607d425785250a522dac11e8b0496a7128424f8eb28787128424f84ad0b4e0f0c7598b5299c300d426983870dfe1d1c670842a9b8b04241474ce189a6128424f810b084e169c2e18b418c5a2aaa579c4a10946138c2708af31afe2d02553c37107061be439b852514fe1bf467687030d3200d42678ce1154d16c60c580a089cb0f7c75643d787c20f5a023c04709ca0e3a022c5af0d4213641b8829f0dee03f42e485c703b6059c2d8827504e611fc22f834102721c9439586d70dca1ad472180451b893b26250849f089e2952763c3070ee11a3634686fe9d8b3af42154ec38982109a760c49f09463afe048853b07b93af6250849f1d613aee32c86510c7d3ae642288a308fe22a275bc12d03511c7e38f86fa9d6b032c2b88d1686c719d41b147398e721c041bf4eb38216109a53dc44f134529de53d8a771d630df46904eaf84ce0c62756c49f09463aae29783d49d5318840bd83329d4f0d1c1a0887899b313643a987590d9e1c0466c83869d3b135c74e45b18b62183413a4dab80b236aa6d4c67d0c09141626985f3042e14125abc1bb1b5120de5ab88369d4b13447394ea389da29c273bc2511a250f0e03d83c29cd313ac1d44e3f8cfa17f46f1c65d0b4933e667c8a9c9b1312ec1084d0b8a5e0f62564c53b07b52af603a81b8954f01ec04e410186ee040403b8684953b16442a24a7f80f614941ba4a71858a08424c4c6170c791db62f28e3e8eab0e941d6804f07751d06119817706591c661a085c88da7077c6f146c5820616cc20b42b7801609d2042c989155a29c415b80851cc22a82042caa7153a0a4c7348a7f15ba13642d786c515321db40428ad70a421d52368c7470e811b1656e85af09b20a4c55386c50006040c55e86d11b121722368c62d08522b22362c31d0b5e09d436986d10d9e1c6436287530b9218ac3168ad71592352c55b8d0b08b2118c20b8abc9cd3045c1584ce987c239da03ec67306d101160f8807d008a0032561c4d915b90ade54e8213056e2b7416f865306b6198456186010be2273a4c4cadd14e23aac7388abd1d4a29c44c48293155a3a8c7348a7f1d4e33a45534ea39d5613040428a990a4e39c455e85ad05262a9c3aac62b0b921d546768cfa931339c41ac835b0512386407c89888a933a8c3a1854893132b7455e8aad14fe2a9c75489891d5708fc56b4ea98cb6194c740c23f0c79262601b835906ae0a9c3158ce91312264c3ac83391d013a9e75187589d4b2b7426c8aac9d471c046734ea1897612d428d4e9f802600840604e9d870e33bc2a24ce98b5a33a2042c35906ba021274dc5ef0b8d342e1f18d0a8edb0d641ae85310109116e293876c8787116c1e14e9981d23a3274bc0b704d91c1e38383749d2b0d7454ac357038209b2109ca951cfa084a567c4c10471181e54e8e711579019601883870c0e0192361c6c3070d084e1098acf09a62ab2109c21315291ac636b86b09d2712e42b44e9182061a12734c35906b6399e08482909cbb1d940ac421384262ab472e8e629a2314bc6884e6386b60d5c1768317154139762f48e5d14d23a3c0188a9d070e2b7437f85af1cd10a56731890a84270a4c1098a9d052a399c5504295852a2a9a733c35b06ae))) (q (q (ReplayFast.packedGroup 6 0x387a716c22d04fe35da22fc60b02ce11fc22f476f8ede18d2140c6570cba00a47a782810562042c2df49ff9c5a1252483c1751e49237e483833b068e237a483c907067227fa690c4ef1a41207e3fc881e9e5f1994331853504723cbc04481d69eb7121c31d4f59867e275a40ac12d03591fee0968ee88ff31fe43fd8341102923b619e833f11d93d5e06480c712d53d5676589909ea700e40604f51869227ea3fcc33b068e1fe27a7c52b1e9b158c2654f379e6e00a27a5c55d02bd3c3613b8f0d06613d261d0805a9e8f12142d84ee18cba3b844fb4f45889e25b27a1c10b08553d061cb805a9cf3003c73c4f3f8a4e1dda79ec12303493cee13b87409e7309ec1554f378cca198c0868d0c9e6b08cc0494f338cea0d92798c77908593cbe0468c8e9e4712fc262858493e30de479147c791ce276c1a08a1c8f770ce44f847978f8e1e5c19c87ba9e5b195c327863f08520ac2795c6570c9e121c31f48d586762352794ca5d114a113c52b4f2789de0eb2792c42108f53c8e1bd84bd1e43034c2004f1f863a1a3a78ec6731431033e067805a9e3710742244f198cca198c66e4c8f8a6a08e2645cafb1321287e067814500b51b6e25886da93bb0a6c64748e9943e23a41a089dc97d732745f5829f191526f609d813913793b2e76a8eca91c30cdc1a1834511c13c5e44281db11cd3c5600c82388db712cc2c244c788fe2902261c49b0db5108e32b865d098e16fc2118028897b12f42614f138a660f62788c0830102075a787c00f0022037a786c1c505b13c2e1be842a99970df46654f0982923b4c16e4f079da60ac2782c71d0de539762e7813b1cba17da781c04b02953c0620f817c8ecb12243b24eff890e05f23aac75507613bf60ff8e469df7193c32e8e7a9df3139c28c4ef7897613042c24ef585ee26a258ec16516393bce16c82d7028a344a777c6570cba0a1477782dc9de3106c22444c389861612777c1c506693bb601e81309dd709dc1984ee9892206b2773c1f703f60b5a772c4e70a2d3b8e3328663033204a472581d69c4b0c841a081651c493b861c98eac93ef15fc4fb4ae984fe0cc23b2c41f15d105663b281589dbf16f416e4edd8cae197476dc41b0b7d3b6620d8ed7889211140a383a89dab0df41bc84449da707ec1be85bd09953b461538c6c9d9f16f42164ecd829e2f32765ccd308953ab620d84449d37106c6714e9981be075a3b7c76f031d3a1624883f08db7182c36d4e778042006c06f4e6982920b7272ac64f0cba17f2721c04f08011b6e1a985d30db6391a70bc277056129ee0f38a7a9bf3124c31f4dc984ee27b46d7c1c505b90b0609c82c08873173c21c4d93997a052a6a3c6650cc6197416e832503ad34861c985849a1b04440eb4caf8c5e18ac657441581fe1052681c14905b533e60ef83470e6106ce39186ee836304640ab419582e629ea0c9c193036206520afc6570c9e18f20adc15f0366056a67bc055042133863bc82dc999710740144b6b80b2344a5b2c485083210aa5afc011003201b25adc5d10272340a5aac04d00960b72017c02f16f52d36084828c8147043c213409f8146000404f4b4b875e013c7344b4983ce06925a3c5af1a012d0e02783a8966f03f41394b35896a12c41628a7100360a42322c1f70c892cce1528d468eef135c3bb4b038bba2c0a268c4d11d352a762678a9c951f139c5474b3189a6364a282c4e30a092cb601a8386963b0d5458e4b2b86aa34323dec5dd1ca90c861a083208f33077c6d7438386e20e0a394c1f30e511e463c88b2b0f7a0ce43cc4b2b86760d1c3c747918f661f2c1a08790965301e42938228963f13641c34b0588c60f6a581c4c9098e334c014839b08952c060f38df895fb0f2406b840095f7179470b4af389ce13a43334af189da39da160c5d105812bae1168ea895d305c423b43a780ae0e9a547c52b09b6132a546c4ef07512a2e02981d69513079c06781d6950f0c2c1064a859b9e0a3a53dc4a301a6075a0acc1e302b11fce0ef81e503c61fca4fbc57b0995230e32786570c751fc633b85fc8ebf07a4687471b83be3722139c5af04e51ade21a8e6a8d171c6c3af4649807219220c4cacd03122aaa324c04d0b8703c4035411f8672047a2d8c4270859163e162828d003629c22c4c4a109462caa2a0c4a109fb29ec43344e5893e128c04383dc89c32a3c7588a8889bf1be41bf445b8e0a0e42062c1f3099e3a12002cad3093e128c0028ec108b6139429783dd00e6031426f8b0315fa117457d87030d3216c226fc4df093e128c29783dd003200445698ab108ba1c0c34c8e8d01c201ac53644df89ca025456981d50386072c02e80f71d321a64381845d166603a458f81ab03161ffa22dc45b15b600145698ec1150e149c54284cf06f6128424f8a8b085a0dc41c18d210df22a34544445b95a62b6c26780051d82116c21486b709be2bf45758b2f03e6149c1bb8cf889bf2b4c0028adb08b61adc27084df099e00d41c386fb0d121bfc3a38ec1160a17b42e1868b0952150428144df95a62b6c2678035000a116c1c386fd19da1c0c34c86f90e160dc435b847d0ca2125c32f849f03e601e429384fd118602743bb8ccb0a8a12bc2fe8351063627dc0b2834103ba16242c784df031e1abc32446b7895a1adc345c4cf006a1a2a270c42909c22d2c2d68b5e8d6f) (ReplayFast.packedGroup 6 0x3842668ffc9fff0e1c386841295b3136c56c4ffd893a102c389837e882716b424c849b08253fee0268af09ff312647fa4ff7810e00a27fac62909013fce040808719ad0efe24e84990a4a0efa7f8c14f08a5150e31584d50a85268620489a09fdf0d6c2ed86669b77153c6dd4ec783c2018c7634ac981222b227f5c0591fd53fb628685070995202e431806310153fae27b83a89fd31784225451b897212cc28d4e059c0a0c8a7f3c8b300c6210a7f2c5b90b6a199a226c5dd0cce16e42264fe389da0842410c88b1042018c49a440f881e1c4e38986fc9fc3144c2d24fdf824a04ac6be4fdd824604a46be4d7b819635ea2b8c5711fb707fc3b34fd9831e1aac37783609faf175c2ea84ca9e9b154c7a645f78b9e113c2fb4fd58bb217f27e9c39313723f460e684049f9f144c6d444398276113c21c4fcd8a161444309463b8cee18ea7e5c3931c6d3f2601183da9f8f17642254e1585c238527e2c52f07b93f0e27986669f7b26047de4fc183ee09726e3cdc705b93efe0f283669f7b281c19b89e680a70eac0298cd69f7706fc0e380b316923cf40948e4a87ab14dc1ea4faf8c9619543004fab8a12143c3094ce182922bec67187bd19c1048628685070c25046e249864280070484001811a9f3f13ac1d785189ec3136c25c852d1a56145a457c33b115d3c261bc8f0893f70c041748872924322c449983411241241619d89048f8f27ec3e34f55946a280c1a388f09e73134c5964f3784663eba78ec53f1ec13bc62ee8ef09d5b19c478e42c185e60b02681c5dd1d592dae0188b1e8ecb18643b249f18bca340a3dec4f716d510de0a187bc8503126421b40d182be03441408fab1e723e7c7b4855d1e562d7c32e80ef01ea09847da89f105660aac01d8f370ee6013c1768f5518753e7e32b864f0c7a3e162cc8f849e9f14045184f398cae193c79c863c9e1313bc2654a0d9f3e3d3c7848a0c9e9f0c0c183888299df33bc1bf4f398aba0a047be85631dca159c2958fab04c20aac4f881fb076213bc6908f4f1e720bb47dbce8318751c6638c83869e5b085c6054f0986022272140c26b050137e6009801b00d927ae233817c85030a040af49e3843e22d635e86f08cc7198c45a4925941627ac19c88f68cc7249419c892c85030a044f1858304ce03447da857f0ac6159c32e8f850fe214ac5af8317151a198c7db4a8d9e12338a4f1cdf913c619741408f850fe20344546826719160c5a4f1c65d05023e143f88267062e159c11e8fad189a2804477833913c538b67168d4e9e57005400e806c951b013c546428184ce0a02718c94f1292113c42b479789ce1612140c0d10ac61e5c772830b075e139c295826113e2161479085670a560a0401186639e560f6a140c0d30ac6034403480670cca198c1408021011e3b8407a8e308f2f19743f883171e5a1e5a7dcc39315f53cb632e87f10ace14ac79683b10ace0e4c7414f2d8cba1fc47dc8afb1d051e5e32e87f1062e0ec46fc865d01a214ac2b18fb90b063ed46e483790cae1e5c4fb827b1e5a16fa3cbc65d0fe21fa43cf8c69189a14043cb4fb989de295a7dbc57f1cea3c826c7cd8f06c13ed60268f929f67023c237817c88b7116c37c4faf82ee0cca068c26b01a13e9618188a69ed706145ed4e81867227a25c1cfa51705034632b864f0c7a034472cc56714450346068815e9c8f13c41064a5784c21612068c65d1f5e1fc427384fb1efa0c2c16f86570ace14ac29f8f6b04ce3a042b58f6716ae0984068823d0666161478b89b914121bd44e6897113f2295c47f81ff0672391c72c83608deb1bd47b849b7936e0bbc44249c9827204ec4e44f6f9ede286a7b5c6570c9e3dac31e4fb1925624fc18288509ed73dac2b389349ed73dac7be8faf8ac63b941dd4fad84ee35da7b5c93b04ce3a0432b864f0ad63dac27d863d0a7e08f45ab80d106663c5c497894d1f0236627b5c6570c9e18f432e87f104c227c42b1852b04ce3a047b58fad0b0a13bc1dc4fad9ece19742bf831705ba09ec0fd84ca9ed7083c1dc4f238b5e00d46804c838a4a149c641491990a624b417589189dc731045c38215181d12f67ce8b8681a3079c7b38b5701ee349c5a481ab01a212f47918ee28deb1bd47b54e7f80fe39fa7d5c1eb06dd3ea610a8c109f4f2ebc10c8b9c9f4b31bc10c8c0a9f47081418b4f999f320c5a7d0c4d918e93e7e4298945060a24b27cecc0f043231ca740c6570c9e3a025a3c031168d3e6e1598f99858a0ac27cbcf97170a2dc410b8b769f2f3e5c10d821518193e5e6008219187d3e5626b84d318e53e4e2788d129f2300c46804f8f8ac6057a5c7c5ad0b5e2e3a7c6cc5b180a08645bd4f8b8b5a17227c4cb7918a208646014f878a0228ca7c2c4e71f07136c28c4f81925e22dc19c89269eff2804180888a983f307c10c8bfc9efb193c32e86009ef70fdc68a4f3783f63cda7bcc0371a013d8626b8d229e2f3d8478b4ee382463b8a7bbc1e311211c6e478871b13c93dd60f187869ee7195c32e85be9ee319d41b44f6f9426113c4424df98cae193c6fc4f6d825a0aca7b5c6750b2d3da6327865d0bfd10061e284009b3319d42cb86f51b313d9e0de81cd01ed3d9632b864f0c7d3d8e1bc83b29ec3078c0ef884493f727ec19d834711b527ee4fd833912053d7e05b83ea9ebb04542164f25845a)) (q (ReplayFast.packedGroup 6 0x12443eb47b180fa1e023b6c37906fa1db43d850418bb61802736c1df02ce063a36fc6df064133d60e5866699ab176c16b4a7f82060c7413a8cd51a9523862048cf48e130fd4596870914fd1f460b7832c8d2b39b447044a586f231841bd8c6307ea31647b180e120821f4405b8bad006a01ec04e86950d321cdc38184a506e93d8e00f8f62a09709dc16b82d50caa4002824c2191811411e6268c29053a31b27b1cf630f9d41163848380a087195431e504186f20dec790503f891e0f9a81ec51307611e061308780a07706ec68750398fd619c43f35037897a2e0c3178f88a06b07a41b7478184be1e02819c6710a023b1a3c0c2630f011f2613b82aa8f83176476a4781a0621f043e484090f0140c62c1837906f60374203502f8aee0ffa816c2771c1529be2898a6e9cdb0d1c46048e191822384736470d8e1a105a67cc6df19f10a6e14d8bdf053a2f3a14dc29b054e30ba389c6390c6e199a206c713081940ae13b83189e6b05dc79a50298676394a813c48b07b9409604783dc9ceb13cc2ec8e74a04711b4217491585ee0b9448a50218a5614b43334e999e223a62486c2ff1219407e1cc8a8d8bca2a3280ec5650aaa132a80dc637086127f62ed8e4c8c0b19dc3024905960a0f7c21848e987be10aa46ec8e9120a23741a389fc920b0ce448250199c2604546714f1b8bb23c6a7cacf95202f31742678c5aa02b31a42f78c6c9fff19fc7ff40d586ba035404781d693c30d244f05013828611224c4c67b131140461d684b907b9344624a84630859241e483849487c70f8c6884e9b86f20e6474d84ca884b0de41cc814308921094265500f987e17b4621500d84861ef215bc31d056e08aa734c3df1b01129625283869c3708b412e4d458a120ec269acd350b2d000e6a280029c27179473446e1867e09c470d86e11c253b867708d7ea00b0144802500b84862ca2804c53708d20f6a469c0c9093a1bc437986a50d3606e40ab818101d51ac609c86b10581230646088e111da234a6e8c4a11ba1401e6e782909f1f12d42b44e2d9f1e38b2582c431160a10b2802c4ed200709546895001838a0cc269cc66f02ce11fc3694ae98bbe0b6c16e827b06312afe1ef8402857f186c574424f8c2e34e2032c04309a601920dbc1ff057a0afc0db8647049d1b6633f8abe8d7f1afc36c4fff861a176c3024ffd9cea2aa24a2c94513520c1c488494585f60bfc4a24def85520c620adc15b03c637ba7dac65d1f6a0b6a6fec52f07b5364e6c981d6813737f404d4ff983f209027fbc3e91f8a0fc27d0c4d31f413fc626d8fd30ad12a4e549809e9fa712e425985169fa312fc25b85169f93131425b85689f8307e47e04ee199c6333a728cafb0f7a27c2686c35b02823434705c5db05b1382613c82d482b319cc09d81590bed37066ed81a499d300cc0c280a08e8b1a643a28cfa99cf0d641ad82a905112d9e0f181e50fed2d8e7a6863c96c30dfc6c384d0890300642404b5996a610aa5a7cdff0e5d1cfe39787030d321cfa59fc5d9088916061ae85810ccd2ce60f380b30355156e2ad85a4964b13ac1d2417582f205d256fc0391fed18ce704863295b323c44cb811911212afe186875e94e70f141f34a4f82f61884198457f89d639d223ac5d9137111ce2bf839f080910861ef8ac487f30d1c6cc41d38c9e19347e9404188e60fe423a849b008210841c981d28843010423a847309361f840e9cabf0855010623983f908ea010424b849b06fa293c1d984190fba108420f89f707fe10141e9846f08c606fc0e98df50861293e1be847307f211d4020849b07260e543ee8619083e27dc26583d119ae071c55f84788f9b193c1ff417582ea00a2239c49d0936293423a84190856121451c43f9893a28ac23a83f90832126c51643f988ea126c1fc8473078a28f2239c47508e6126c55f83f988ea1f841fc865d0cae0fdc728844887f30fe423a81cd19ae0f1451143f98fc20e7c1bc84750082112432a85dd07f2335c1e887cd09950fe60e383f908f51f862238445039a1974202447589321f8424e8a4f093629543f1847500822b645398ee11fa2111a56cc499145d2b460f38d26959737041b24ac59f92132a23ac499145e12643f0849d149e126c52a837d008229cc7708405039a29047f489b90cba17741ff83c7099511ce23984750cae382a55fc4851479186630c861d09952ae62bb8cd6955f13645964aa981a61012548c4e90bba132a540c2510f7929f613087bc94e7127424c849b14aa0e4c5274a6f8cfa3f52535c4ab0a05137e2148446808301045574481802201aa209c3930765010656f8041099a2b1424d85ed06fe0efe38f845080832b7c020841309b6137c2408a6b0df61c4437c87370966133424e80311ffe2b441df840b01d229cc55f8ce91571137e266872f14d5120637f872d09023fe4565448189322d8c240862d1649104e2668a6f08262d843978ffd0dfe03a43968a7d1ff208fc5b34413899a00c47ff8b4f093610a454883870dfe1c847f88b588083010456f438d809e0ec2020cad1099a127424d84df0082013c1bf86f90dfe1c1438a872d071a104c7fc8b39167e10a454044df899a137c38a841320023594540cad10e6e0efc2598ab9157e2a0467380370e061bfc35086990e5a3fe45658ce914e62aa40c282a71aa52b4656c8ad0a003) (ReplayFast.packedGroup 6 0x17c6bb8ed503f2017c1348271002a09140fd8d770f4207dc3d9879b063a07fc5ff427183be00540fd81f900be35dc3dc87930f5e1f1419e87a9061209c20efc01503f607e402f8d771da9005600a87af0f4207dc1b3879e802b00543e287930faa07ec0fb8e130fba126c0ef81f900be35dc3dc81650f42159c1208095016e1e0c06384210de63efc1b0867305be33543f4442180be1e841aa81fb03ee1ab40dc819102660b7423e8dd4802b007400a8fe104ce09a40358fd11ec61e7a138c1fb0555091612282690f3e09140fd81f900be35dc00e801504ce1ee43c987e51f820cf43d487d900d609c43f48fd10a022e32138c7a103f612dc0fb84bf03f22e2c60f85170fb23f8421081ff18f209c43be80630f0910863c6833d0f49091612287c4844b08943df4245848a2e2c19c8792844b089402f424583f607e402f8d770f7108962b3878a83df11fc714405f8842017c0f787ed06761ee20f7c7d10f2212dc26281f90f961ecc19f87a703de0904112826b0ff615a2112c7a104861dfc136405f8fa2017c3e241ef817e1efa02fc7ed00be089402f87930fa219bc12286ef0eae07bc3cf847d03f607dc66481ad0c620b5416e85db0c6b04b418c46318f4207dc3d7836783fe300a122cf7506cd07be337805f084207e40f786350a7e0904112c793017e1f520f7c7d10f42090c305860d0f6e1e3c0b887b519b21234727826c80bf108402f81650f71017e3e887ed00be1bcc0f7405f8fa21fb402f86dd0dda07be3cc87c480bf1f44210817f0f221fb43e2805f0f7101865f78c2480bf1e64377875706420c8c3d082250c1a077c337869b0d5a07bc0fc879f0ef61f5412286310a7e090404a80b7031a1e0c07e80c701d6017c03086850df234c462242458d8a1f540bf8027002a18a412287a917de04c45e9424583be1e840fd81f905620aac08b818d012a09042af90310fca07fc1228d990f5e140418587e88f3b19b469a478b8f42090c0fc8e9704811dfe2af87be8d8b1e6437787570cde05940fc90290d8a1b4a210c7ed03f607e4196816f0f261e843e881fb03f20cb40b7879d0f1636bc3d581ff0f820c6c0fb83470efe1eb412087c308422ff46038b9d1a961efc3638697180a00d43d0824303ee07e42af826d01c23a3404e807b18f5108600b84c9096e131425f84208f8707e41a387c10f8611fc3d081fb065a05bc3c58daf0f5607fc0fb8c0a8f5b08fc0fb8c0e8eff1f043e883470f8611fc3bf81f703f22ff23bfc7d103f214fc12087c1063607dc6058c0509ae1eb46038d4b0f7e1a3c3858f5f0e7623843bf47ad802e132425b84c5097e0f8456247ab8f560d1c3c6478b8f360d1c3c5479d8fa21e843d6903103fe1e723d6c1fb03f20cb40b7832f0c1236bc3e087ab0f5a34e43c6479d83f607e4196816f065e18243e0879b0f3a1e2c69cc1df08fe34e43628dc2a06307dc60147d184ce1f427f0c1fb03ee3f826d7c1fb03ee07e4197832d0caa36ba713c1bd1a1d34d669a8e269ff302fc6ecc1e91bb11b1629f86c49fc30c3466a4b8b83f2305a595c1ff1656360c10f47d18f061e7c3c3806304d21fb47e087d10f521f643f4879f0f06007400a87e50cda01ac3c381e11fa22e2a3e8c1fb03f20cfc1a487b90fa21e4a5c5c1f71f2e0b7c3d081fb0a021dc45c587dd03fe384c3d74fc18f063f0400e801500d62de27e0c79f00c61e1a7d3c21518113d8e0fb8f889e43123c32147d983f60c3c15547a18f42098c3ec4f138cfa3f822adc6790ab53b563c983390f711f6678987a11daa1f943ec84090f053c4e13087a09e173e9c5b64efd839a097276ac0dd0b063f0273dc491025a10c2716c1711fed336605f855f1ff12fbe14f8c549733159c05f8ff89723078403181568f8305ec3e04b8f83f607e46bb457d8afa09725adc7890c06176c1884b338caa193481d833094ff005c71649938b063c4a3f9c5af19b2171a3f7c03709b22cca345c0170caa3f343f845f78bee1a2c21c47eb8346021c6da47e7946a23c423f8a2e8fc7175c27c47df868a23ea3edc49508611f5e00b861b0c3e3fb22d9cb8f172216cc5cc47cf8682264a3e0c1fb03f2188419a41d383a6337a3d8c7f306c11e8e26d85688f2b2fbc2c88bf08f1319f473d47818cfe1d7a3b6c5db05b51d3e30b8d6e8e3f08ec70f46b98caa18fa2e6c1e31ee11296247842e88f70bec18389a886f31a043af428183760cca00bc017094900961718efc802f005c785401f868e34e200bc0170f9e0de414083b30166007a00bc3790502005c3e783b3016e007a00bc3790502009400b80c10f9e03c41d943f98b6629fa1bec45706f71c7c1c042818f9e0a0482787d685030de43f3828107621f3a140c3f90f460d5427d87d706fa0de41bd83eb1ec63c843ed80cb05021d3c23d428188fa1e243ca848f090a076c3f782810fc511ee29f847b0b2e19b424787ee87f31f5c1bd878107d614fc23d84fb0f12123c3ca81e307f21fba23dc56d0ade1f6c81887a286fb1f7c3ca83791daa19741bd837d088e07340e2865508f61db42e687c102fe413424a87890f9e413c81c87eb03b60de41bd840706a60bcc3f187db0fce1fbc24c81670ada182c5ad86b901961bb43d887a2a09f0de41bd83b10b3e0faa826c48f0fad38ee1a38e291bc238ea3cad04d0f291f363e68d0ea09b)))) (q (q (q (ReplayFast.packedGroup 6 0xdc569845d0dfe1d1c0e1843b1d492a7e54f8ae095472bb47608ae2953f070c558843b1ef217a42508e31158d299e5338ab10dfe1d1c38186f90d9e00dc0e18b3d1bda2cec75e8b0b0b5e2a5c0228ec91ef129b60268db08d6f12ec25a85188bef1bc42f5c6bd0441001e5368ac7000e070c570843b0be22bda1ebc13d159a127c25183d68a831be439b8e7f04762a6a003cac714da2b8458881c3000e15044d444e184be0832081c3b309d6145a003caa3161e0aa408b84e1038604b45608a9f15622aac081803116d6340426c86f90dfe17b42f586cf0e2a1d1c13a86b71cd6001c2fb8844964709441204b0f885a04f456684291d7a0ac2584c4b50a2d13860e184a1093e129c2d385af0b5a2c3c270814f1646109c07c838516112c8e587842c89c3128424f84e0961f04f4566842905522c3a560c13d159a2b042148a82962317a45884b0796463af45834b1183862b8421d8af79f222ac254bc4d9166103162d680c48ca336c41318d7488b73ac421641d59d7a2bda0e1cae115562d44149813d159a0a9c54f8a830212070c0028a7503463bb20e1cab1054e2a0c5a88a9f1682116c37c870503aa2a5c27682c51d46358400781c288b713645a88a9f052604f45668b6b14da00ec1e181a3165a29d20eacac70ca2128c22d81c31696075222dc00f1622075622d8ab483870a9c5418b51153e0a4c09e8acd0786068c2488a7514da07540e180f701d220b2328c65115812d065a08aa296a32aac14e8ae0968b003c7084b4195c20a8c5554b31853e3612588c4a1094627a2586c151070927a627583ac91e709ac03748d58b3e147238fc71f05f60bd4440471f90a20bdc495471d9d622cea32fc03b0261196627685188ca32b8475e8a9f053a2aaa307c4ad0eed162676183dc8adb167c68f4003806e000a272c25d04d9116e21a839082d32a5c56d8ab5156229d45608ac7070610d422d413d8ada04f427284db02d211f42cf80b70c1e2d6425d85a70a2e17a45588a75006a1622307c47d1d8916265708ab1153e2aac14e8d008adb139409e84db0c1e33c42b68589071211f45ac83b3097614622b6c16908fa127c251803b0ada01aa307c4e50b3e04f22c4cab509ca04f40b4847d093e128c2758d2d0adb006411f8ff689cb15b423e816907e22d6426084e4887716b42d7843b158115b60b4847d07cd10be250849f161a3ac45a241898942127c5888eb116a1061e2e484ad19f504f6569818703122a0c09e858915c22d042178ab106e208ec11f8a9b1ab62b6a217c5a70b5a2d4c560418995622b8423e8117085e2cc475e8703153e1a840c486f6830f11f45708ab114ea001408b8187085e10ee75e8a9e86c7235447941d1961a0fd458541cb8e3a10ea0b4c47d0cb2070c0e5816913d20744603871f0355074632c86510396354411e864082d3307c4ce81d102d220b20e8c49f1482183c2518a39094228f40e8865f04d609841338a4312ce28244a1856d01960cdc33a82f51c2a0d8c4e186ed0d921b741268e211a1105a62518a390192127c520816906a2307c4ce84a1147a125c63d82691412250c19b81e505ea0d8437981b90276226263dc4a318f328e42048a42983f11f40e181cb1d763adc603c49f17fb291c520847f11e92d665ac843096032c044d54b2f92a217044a74b098b5a16bc5978ebd16112fbe0648dcc91c711a481148d591aa238a41fcea7107e0cec4204b3386122ccc78682d90c96389a5ccc67f1c4e382a2b0c5510ac21efa5c6c0391be12e2e5468b638f7a2bea15bc5af09aa18ac29385c90ea61c2c36782b696b73aa414847ed8fda050c2234b01919211fc4d24ae58bb218020f7c16703dd2b1620c8446951712340b88ac480af015c54546218a22142c265417b82f618847754adf883e10aa562c1e71a792a461478cc0951f144c5ad49f781b600a2476c0b901561e3a470c40910091fb62228afb0bba0a3225fc2631d0d016e25f84ed09d6016c01447e989de3f0a00bc01720391f9600b8f4c8fbb005c56f47d9802e2d8a30cc0170c311f5600b8a9082eb005c0ba47d1802e37023e5c0171fbd1f1600b8dda8f87005c7dd47c1802e3f32090c01702411efe00b8fd68f73005c7ee47b7802e36f23dac0171f551ece00b8fec8f5f005c6dd47ad802e27da3d5c01716011ea600b8a8e8f4f005c72540bb802e02ea3d2c0171a9d1e7e00b8df48f37005c6dc4573802e15ca322c0170c891d3600b874c8f27005c6974613802e184a3c8c01719a11e3e00b8cd28053005c01444cb802e132a3c6c4911bf51e2e2ed8ce089fb13f44d4478787be3aaa34ec5b908ca109a08ec2a50e8e1a7408e473d8e7a140a3c2c1fb03ee0c2c66a47838aee3c4a3bfc371165a00d46ca477d983e2dca3bdc03507011c2628985d91b511bbe0e48cf48d8b135c384469586be1a52342c6151eb509c62ea82708c630c2c81644b78282382224cc5d50fe1108e0848ce68843005c12187a11af9011624c804486cf3d1c218431f8992108a138c4bb1db1091619b88ec82d705ac79e405f81b63d0200ac7d5002a2e6402f40d381a6335a112c06301d5077e1348316802b07ec0fc805f1aee1e841aa81f7048a005413881df04ce1ee43c9879f0f060c7c18e81dd067a07fc06387a915ca1f643f486b10f0d077e1b381df04490d9e00a81fb03f2) (ReplayFast.packedGroup 6 0x13a42f34849907e2122678c6790c79339e10082b0912b16ec155488f912a2204421801f111d33960f087fe99bb073466b4b038a7a132a21bc41d088d10965818425086d336620f849499a7187c30d862099a321747a289728cd719ac52f4b3789b23c7463b4335866a186c59b4cc586e210b2051c0a301fd02ee06680ba96a313ac7f4416986b203fc0b48b50997b19840e7844a9973049c0144cb78caa32da50bc7bf0bf9276650b8e5313b132de29e8b0e960f00645834cb58792335a64cc005075532562e1820a98f72c3c07f4b3386ba03fc2f28b32983f19dc15c4c0785d6247a5c6c1c304212d660ee88048fdb06bc3f64b538a5a2d4630d84ca968337442f084ca967b0e6427c4b3b8c4603fa59bc61f09952cce1ae84a11a392cc62318ebe89173afc24583f096232efc2f68bc0961f178c2ef84ca906f20dc3fb4b0b8a6e03fa583c02102952bfe6a080fe95ef08046664af38b76188a577c0150c262b82576caed15de32e42f88cb495df17bc2f98cb68bff1efc2ff4aed993a32642f68c9495cf2b8432a86048f6b005433c87b50c792b8e0fe821304020b4c24b84ca95c319dc31e4adb8342066c07e4ad39f320c62566c27d00512b1e0a580fc850f0a1c2654ac18f7e060255ecae9062d1ea677b87a895770a9462a4ab5821200a2558c0f301da03f2319c1670c1618ca555c0491c852a8e30c89e2953f023c07e4a9b8f7e2a5e06881809513024c0144a85846a14f234bc0330d3e1a5c6a94a83821a052a28ac76d05b613a428a4417895a148420b845907b929de3c7844694eb0c941204a6784020a32329c6530cc21802238c47113c529562ce8ef893c714dc1ee47ef84d20c4a3f4c1ff0cde0ba43ebc9e306d11e7e30c847886570cac11c47938c2a05f2051c61901451dc61ac87d701fd02a63d38029084e02a43a6c1750e7f0f34049471d82ee1c4e0b9802887b7023c1ed46f789b639a2030c06117a51b3e3ea8eca8d4309dc59946879ad214c41f5466787323512322c7a50c4f108412e45c380aa014407e45b5838e3464662857b0809164e018873e8b1700ec09e45818c2e18fa2a0c08d01f9147e0f48d8c895f1d343d1405781fa1f1409e4005800a015a254c0051be1128e0028b8c894300143f440d5800a035224fc0051d31125e0029020889b0014389443b800a364a217c005200d1056002858087af0014686438f800a11321bac00515090dce0028f1086e300147f24351800a3d8215cc0051fdd09d60028a8884e700145794203800a3522100c0051b9d07ce0028e38821f001408741d7800a1e7a0eac0051be507460028d32838700146af4189800a19120c1c0051a550606002879282d30014683413d800a337208ec005197903fe002866681fb00140eb40a3800a3f9405140a18f7e1802038c0390b850116002819719b9002600280570751001e25d85b51b660b72002c4a3027a2b340038ab10012011404a8035000a2d2c038853f15062ad421486c51a622aec0b486f91d8229b4385900b153501c656d84a3000e0024022800516962ac401a813d159a127c3c38ab5158e2b0455d8381086a01ec1fa86f90e0a1cdc1b984a906e9011653a8ab1008a1364570404595620114569800906fe1bfc3a38ac103862b1c57085ad1ce50116251800716960f5c5588ab515760dfc1fa854080132b846f680091562136401b83870df21cdc38284a3000e10ec5a5813d159a127c038804503122c2c3c3842f023a00340ea8ffb15cd011655884d9006e0e1c37f87470e061a8437c86cf087613ec54f800700ba070c250849f0b5e2a5c07e87ef04e61bdc7bc85c906a6076c33580450ee22952038c7370e0a128c003843b169604f456684a1093e09bc758818916761e1c217811d001a07547fd8aee80132ac426c8037070e1be439b84a3000e10ec5a584a1093e028407f800903e6149c038811d07ae29da08ec4a1093e10bc73f81d107ea1c72038cab109b200dc1c386ff0e8e1be43678703087613ec54f8371038616bc54b80fd04e63de42e484af06a619ac10180451d9201c2004c0a11562136401b83870dfe1d1c38186a10df21b3c0e1813d001216bc54b80fd0dee09d42e481db0a3d002607f8ab109b200dc1c386ff0e8e1be439b87050946001c21d8b4b03860754760842f0a4a04742e484ab14ce0fd41ba8009071d047610080ff9562136401b83870dfe1d1c38186a10df21c5421d84fb153e001c02e81c301fe16b46728f8b1b22047420a8f7903b6189c3b840a181420d440c082b90c4e060c10042b99562136401b83870dfe1d1c0e1860f0b9108063158b06830307c455884d9006e0e1c37f87470e061a8437c86cf153e070c24b85af152e03f413986f7057209d42e481db06a608040c083230efe2af4371435181420d420c1cab109b200dc1c387030d421be438a86ff087613ec54f800700ba070c07f85ad19ca364420a8f79023a060c3b843519562136401b83870df21b3c251800708762d2c0e18ded14ce1b145518d5d056a2cdc2178ec103ab075457f40a19562136401b83870dfa33b438186990df21b3c382870b0946001c21d8b4b022e070c25084970a4e01e43438cf316521ddc1a8860d0b16164c050809d0486031c0c18181081229b45268e0f14ce10b459b80471d7a2b9a22ec59119e510ee5638ae11562)) (q (ReplayFast.packedGroup 6 0x2c2e2998b0a93431eb4554498b876240443aa8469094124c64d389a1101924360f38d8c8e3f388438f8e2713150c166a48cfb121a0c1477a490d921a24c27dfcc1f06213eee15c8b8c9e731b844ad4181802a06026ffcdff1e713ec6085865e9ebb04247ae4fab99b210b27d2c2f110bd3e6647c84910cbd3a4e1ad85db092d366e2588e92871f366c1c74f8f8ac617fa7bfcf410f4532f665e8b4098f70d6c63d4a8982d61f145444f7586020ba443b449989321f927b1c5631b993d862a98b0f1eb703442264921924224ca7a6c3251e8f2b3c1484f45897212cc2608686939f120476548a7914e0bbc4e74f41897212cc28c4af596be2bd43db4f3d9d9e0d9a78dcf7f1269178e44c8a090602250a281c5e30bca2c3c1e383ac895712ac2814f13875e2aa2788c38d00d53bde25a8ef8973700d45cd4c7998f220b2775c16f1bc53b663088ae09dab195432585fc9d8b3b147434ec98cba195c2df87ac8d2f061434b4cfd99fa011a762ca4f1d7d2cc61f58b3107e12c2625d8b0893ab10b42188367084e121c3d149b5868e275248cc9b512312b7e2428adf002d3b064a88acb125d3af60fc81151cde08cc014494792ea0d044ad48e1929a23844a34a278f5a1012512c935144e14045124719806a1c62236c46d08ca0fa275dc3f51f613ade13b83311bdf195469a415b948a282444c8ead02b523de47b8a4b068e282a6b1c4c11f1d1fd63fa882f089e20aa47cc0131ac5198e47c89250a02198a6eac2b104f20d9a6e7c42d056204545ad84269afb120401d806b0f6e37bc5aa4b8f837a06923b8c67d0ee11176267845c856f0a7415b47d1802a1f423d4c3af1b9d16662cc87a8895f14b425740078b7a001a53fcb8f14fd056618281588c37186c6ea466b8ce219aa2c0c67b0b012e661868b988fd70f843f5457f8b7635f22abc3af0afd050e0a18f1a8a9b155c2a68eab802a132a0e1c1fd03853a9e27a80fe91a707844694ea586023f62707c49b1c1d2d8626c8b60969f00c45a749058a5e2412358c3530d613a8e80f8afa9527134c5494159889e0562670c5e519c10d4629583508f5700543d54e998342066c251428799d6081c769417382e60a1a74bcc7f1936149c6774e739d523ac2735ce4309820d9a729c2351da528165028c1c8ae700542b94e4f9cde10b2725c42d08621224213446b88d60faa721c3eb07ba345e24283f0936b26d468b4e1596aa356a708ce111c2a0d141a388c898570a746154e399c7222144c782fb125d38e671c82f705ea215a71cc8670602244a713c30110c5346668c8e2691630c144584d199a320c041838a1a9c4f24bc4a7830510ad388638f890e9c2b263c1a488e69c23240c50e83431355382624a846708591ede77387b69beb194c5604287802a0a1c1994ccb9c623b2c224839b199537ce08880fc92530c0441f89289bab09fc1974d1791060ba443843659a2e0d92603c0150f4d22ee4598941068e24aa457c8bb115d24ce499888892530c046ea887e9243301c42d48bb92420d1c19c8928915f22ec45788b099f3280c7aa8cf89bc336541974cf9946a1f9c565c66f1595064e6f08192864728d44788a0319f223c419189e49be3244c4a88349116d37b624a842913c318642df497f810a339a143c235050e0cc23e7c7cf12fd091612289e096071e3c22449e78672279a2b9c573160533c6342817c92bb24ac4ae81ff136504860908cf09bc7023411c469d8d3a10c2462c8c513160d1c4cd4ddb88ca10b26eac3391091374613783209b9f29b44f8857e96832d0407f4dcd8f7e1fc22bcc5791c8d370e28784ca9b831ef41da4dbd8f7a3e5a6ddc61501fd36e65c0904918d102d60f380b501ed36be72780b516ad08565bc82151805086e6188c5104362de2549c035152534966188c03042e3142541c1c5150610ec1584a6984262a8410a8a6899df135c67785448e871d0c380872f16ed2e566928b949b5310dc6818029079e132a6ccc1fd041a070e10981c29a5f19f42ce85f90ee1238e07f837111c634ba5b1cb631c25220632586570b490fd61fa88810606224a6cac27f050a0c426c9c015035606b401d87c49b232c3c69a477b838a024c3c8409b806a026c3bd4179838a05e42dd82dc9b0b1f1421d4d7d865204441484d618aae15342d0859f0bfd357e199817314ce0cba6aec4e30a0505e60bc81770c45356e1ad8791005203f408882dc9aa72c1c07e43db9d523aaa0bac17507b526ee1588d8d052124ce49982ef137502ee05a81e703823d9c5ab80f704ea02ea175c857125e0bac48d4d4f83fe21ca563c1d1158d352e1dc8c8a871f0e3c7f484ca8a07134c2814b9b806e2e6a6a4c47b1a920bd417e88869a9335244d44437828610da59ec5e11679301610b8c049a930c1c18188609a8b0d6407e48559076216c427801f10a935063268de29a7b00a469cc11d021e10b269ac2db20560b72207c40f16591ce63c883168a071ce4281446b87ba11ac1f8440d881a34c2699c307060223aa502cc0918c200346314707873600a2294c2a905b90fd6183830114090036294807f07ea1c1c0064d2f8a6e188a696c015005134ae1ad84cb161e08047794b8b86b617945c5853901fd34667d288849a1b02340144d079322322c7f58e1299f7212c42782f910b133d6634821b17011a7634e842c8bcf) (ReplayFast.packedGroup 6 0xd1c3dd418184c205d400a83b104d60d4431085f90a16144403480f501de14ac2b48181152e3c6476787688a5709ac0ba83b1002a0d443108d030bf217ec27d806900ce03d40778d3900523c5c29f82df00ba159c57e859901fe14ac1b8860919a6045c2c5842b061611f456381610f8e3b042c28f1714322874336876f11cd16162fb8360859f0b3c4c688c7068e267a0caca091132078c6c7815682eb06541d781751c7e16141368ed511d63c94027806b007235943aa83110bb6262c54082409317013c03580390a9a3cc416e48eb875e05d43aa8585009e01ac01c81951c7e09b46b28e551daa0c4460f8241045a3cc4136804f00d600e4120822d04460184027806b007226741f8847d085a345c2088e048fbf31742c88c5a8b0b09843de80f50eaa0c44027806901de03c40ba8195002a09047138bef00e602441f585850ed301844ce458581c2162c0bf85848eab05d40ca804f06161d546b283af1c7e013c035803904da23e412082b1045a3b3c148475582ea03d407780f1032a0ebc76a806906161374027801504820a6c0148237011a1efc56380fd073210fc26585bf0cc70aa4767429b823a0434158419582ea0a6c18885db075e17f40ca8069009e03d400a80ef04c21ef47138cc7047a03c43318431085a1de403082dd133a0f7c3bd4663832a01a414d831102ea013c07a801501de09843de8e2700e603c4070858b00ae05fc3d582c7092216164ce843d174a026c622443d887a026c245cc5f053a309a21ecbb3053a2e8214dc175002a0ebc14d83d18aa63d8a14dc195075e05d4034830b01ea03bc027829b05520ebc034804f01de03d414d8293025a0ebc76a823d065e03c42f487c7184a31145d28f2318a90a6e76a8015056204340148f371c9d06561d7848111f2013c6b28195087a09b41e8848b0621018614d80608917122c25d839906cd122e2aa8565002a3a6c3aa890508050f4663c839307a2100a21ec175032a2a3a167c2cf141e0d2447242cf86861f7a0cac23d009e35940ba83af0616333c0ca826d1caa0ac476a842d04ba39bc0e38332832b005433e854f0ab2285a0bdcba518a2311401a8dfe82f3237c4754175887a0c6418b83af009e0b7c02e8d0d02ea05e426e801502f603c407780f500d209841208bef16c606541f58e870a0637220cac585056105ee18c8015075e137418b804f04da01ac6b28039048208c40bd84cb059e0e5424583ea82f709ec158417982ea10f418b804f02f203c407780f500d2098400a824117de05ec1f58ec51d0e02443c88195005105ee18b801504822fbc5b1831905be01740bd8585822e056e741815a82f71f440bd452b9a723bd20bcc43d0d060ebc0ba8d0d06320c5c027801504da12040358d6500720904118825319ce05e416783eb07e2262c1ca83d389ba132a167c01509ba132c1ca8c7882f313747514175887a343418c8317009e08fc11e8015166603bc07a806902ea15942b38555161e3a8c3418d5b1e7605e40e2877b1b460f341d68d43094105e618b8b0f15d20b74784817882eb2ccc07a8015047a08fc1d7843d1a1a0c6418b804f02ea154c2b18fad161e3a8c7ad8d931d0631343318c6882eb2ccc130806901ea03bc00a823d047e0ebc21e8d0d06320c5c02786831b3605d432e852b1ab616141fb877b15120b743b482a90fb505d66cd8069002a05e45b1875501a614bc6c08175056203f4196811d03ae0b3c1e98afe82f30b1c08682c901fa00a424b817901fd2cce11e843d1a1a0c5c027826d166615942aa8ea31fbe005418b8b0f009e359447c81cd1e7a0b72599c04f1aca10f41368015047a343418b8b330aa6158c5878ea31fb23f7e12e8fdd8b063c9a7ecc26d04b211342184b3384da08f411f8b3304ba160c63c4b339b361a0c13681c7037e073412c8b331a3a069432a89ff0861343618c8317009e1ef41308d651f352fbe163810d1a1a03f25c7c277200234d221ec43d009e09ac03580390abe0fac1318d6506320c5c158824104ee3a1a333ccef18a515360e28b8e82f71f6c0bd854c887b098c027826b00d600e46b288f909020c6418b83af086210b433382b1058e3b3c1648277087a1a746b7854d9d06153221ec43d1e9627fa333c431085a09ac00a82df09120ac476782c904ee3ac433383930f5e09044408223191e03fc504866916ce0da437686c9105a259c5f78a388a9b1f1c626443d8cce10f44ff86790a9a16927ebc26b1eb63dfa710c4311c4210b27e6c419158d3f0e310823505213f062b38f209e5338c4763cf29106e10245288a4d113e19c47634e278bb6356a23bc61908ed388e1ad810d1c45242e32e8cb6909726a471389a912160bcc4254fa59a8603fa6f9c029021b04346f94f13887e0ec24e9c2ef13a53bde01c8197033a12a2427c94510a50b8642682e1109d38164d289ab119226140b38e051aad3bd666283669d871a741b38ef70305389e1838fa4922b0bec48a488391062194180898c960b10b42188b0508c63b0a6a2c111021a351414549999352243c28089989c43119c2134dbb8ef210aa51fc2e310e9247623d82e51239226e44d8a3f089e29221e8cb05085a13041e8842690db0bec17a82e310d9001e00384268a6714cc29b81831fa5363626d8f851f3e2aa26a4c6031efa3c4a441c2fb05ea220a67dc67b1b75))) (q (q (ReplayFast.packedGroup 6 0x3f20f9ce871ebe288a0bdce1700de03c46fc8b5f085a10c4233817d0ff6288a099c17b014601bc13080f501de03c46fc8b5f1e5604cc18885db057a00ec2c58b130f2207cc70a828f159e090215ec133062205ec051806f04c203d407780f11bf22d7c216847308321e2c5b1890d057911ce051806f02f603c46fc8b5f144609ac1b38e6b1d86395425d8ffc857b0b1c07e8a7502f904ce0bd80a300de03d46fc8b5f1e560c2c09981d702c2288c5af8df900de03c408b80f504c2226c7e0806f01e20fc423e8f1711e2280c4488f551d4a24ea099c17b014637e42c280a316be37e403780f101ea09840bd830b113603bc099842d086212547048fcc8267028c0bd830b05be01bc7af83bd01e2345c2168b5f1bf203d4130889b1e2e03bc795805d04820ac43e88b310a7609bc7678eb101fa11cc09984cb09ba13ec15e8f5506c21bc437986bd0dd608844a088b31b4e24e215ec92b1366257410f86bf0579226e096889b04811f463e88240913706943e8cf4d056116163e882b082f7028c037826b16be16140278e7500da00ec44d890502f6366c7bf8b431caa034a0bdc04f00da00ec037843104d639d444d823d01e203842b284911f3e05ea462c8c514060d0c478417b9eaa305c5d2807902f5226e2b18f9f0fe11f8e4c08fbd13351616051806f01ea03bc6fc8b5f1e5616142ed830b0fc600ec2c581d7162606640b78dbb1c291f8e0518585061608f444d8ea9085a1de43f1489b8146161457d830b085a3ac43f1c061132d161611e853f014601bc07a80f104d637e45af8f2b05be0c442c286b71f0a17e40c186090fc63b2c01d82b113762d6c30885d88fc71824037826b1b1a1adc7a080f501de37e45af8ac70afe11c4158812d0fc63f5c3d1842b0c2a109a3f1c06f0a7e03c42b383e9090a176678b8cf88b0b028c03782611cb60c4411e8b5f1e563b5472a87e30b0a176459f8ecb1f8e00ec0e282b1066639ba2c2c311014601bc11e80f501de37e45af8f2b158e1614154812d065e05f43aacadf144516161588ecf1c4105d630d817c82b722bc46e850111bd028e0518319151e05d40ad826d0b0a028c18c83110bb623e41d885110a161d5412088f9007201c4324842116aa15f4769842b085a3a645a247558bf6176c00a822d0462094c1ba8621198a2d546b2458581460c6454780a306321d540ad80150a1605d41368e37090216146858adf1f89161605183190eaa14441a8815b002a142c26585fb02ea09b471b823f073a161444bcd65087a2d122c2cecf00c224c21cec3e90f461f0431f40a382ea028c1ce8afb062d0f6601c86490c4d0e76051815b11f2120400a81750616176459f8a6f1d963f1c136803b00723c4c288850b0bf60f64120839d05610f661a88f068147056c47c8481002a028c18b83d90eaa167c284850f0b3a161401c80710c921e446f38ae9099608ec44d8649007223e424080151afa3bdc65b80c10fd60f2c2c4842a8b0b056c1ec87550b3e1614536850f0a12028c18b88f902ea226c18b80151afa09042ef8b0f0a761a1c741889691371a7410182c90561161613183d981460c5c0ad88f9090205d413687551fa62c244c583d9007208ec4758dd51c9603021ecc26d1c6e120451b83d9112e1fd42c28409113528de2408e429317028c3aa8b091fa6056c136831711f208f44ea88eb91f2120400a803b1ae60aa43c884211b8d225e62c8c6318d631843628bac8f5f15747a585a48147028c0cac5130cfa005477d83c10b4a1e242ea87ae8147225c0ad88f90902005413680a30cee0ac46b2819503da075c345863f0eba3bfa0cac015087a190c31f823d0ac634ec30940a382b609b444b819511f2120400a81750762144428585fb0bf223a4158803b084223ac096842b1b6a07b41208253014523ae28585110902005421e8db51bda09041188620912f056c0ba889691d3125c3d1489791f20054154830b1d9e0ec47e18dce8fa30c2c76c4195832a0aa40ad88f91e790e767e18253040106560ba903d02b60ac40ca8175073a3bdc3fd469394be20e42048a52873b09b46b2804911f2120400a81ed03ae10ac1ce83b10a2217ec2fc80a30cae1e943ae8f00832b05d40ad82b1087a40f40ca443d8076067c0cc84a8832b09b401d88f9090200540f684a9090a05f41d88cd30eb9060669c836682b701a403380f501de005444b815b06320c442ed8bef0d2603f43c8809102b60c44034801501ea03bc03388970632176c5f7869301fa1e440398133030203c407082df00ba23a40bf87d1022e3a144ce843d03291a4e0e282dd04a21a4c6d948e980ce225c07780f500d200540ad831117de162c030818101e2231e1f5899c853717f41b8862082b703d4077889700d2019c00a829b0052023407e817503020b7c463831717de0524158809104d603c41f5811700ba056a463c015053600a404680fd06162a0c00a8029046e340c31083b0912f06043b7c0f10481060611e806900ce005407a80ef01e206043e8811d00521eac3e2817501260ec41ef852f04d6124c3d14181847a05d40c0831715f61dba3ddcc47182e300c0068c488edf01a4033801501de03d40c0831905360c5c078826b05be01743aa856d1fa62c2427484ed13aa045c15482dd0ef6056c05488e88eab05d41d84585947628dc22788968a57) (ReplayFast.packedGroup 6 0xcfc4fc866d0b2d2b3618a80a304be396c037836d090200542b285550f7e159c11e84310bfa10b44828491075e06bc03084690f762b0e4d588c90682261255bc6550cba19845a04ab39a8a0a3254cce37199e160a4d6c5831cad261e18480a29197232c4d68341130d1b8643988a1115221ec37088a295130c0c4234a8394123a0447a449f8342066c24f4793841a070c30b81fd042608341058c950386006400d87928533071c1964297852e0a9414c8be8852f2fdc14b8c908013001407e800901ae00a22a0c0890a8126be0848374919f0bbc46743ab8756326400c817c82d308fc0b4462d995e32cc3168cac90d721ac18082ef135d21ae43c82e910d52a0619386228ee319f400a877106e9051e0a38a80912b22542814a8181b63d22537c0351d39294e2938e9c928b294c1dd47af8cf21eba3bdc1cd0ef521961cc8b531681213e4a2884f10ca0bf444e493f927e0faa534c29d054e2f9a52dc125032e00140144a538b3e05a2425c0bf1d091e260ee87f685cf0b9c3c4884a947f11fc52d4a3b80622dda29dc53b01222a8c5a0493f9a2e3afa436cc35182a30040068c368fd305a42cf83bb0e85190679b8acd065d05a632081690fd2098c49f826910d9190661d81690fd2098c49f89790c82264249fc67d1ed2353415c8d98927b098c3de49379d3e3bb246fc2911cde404a444c67d1ed2169243fcf97126921b63208eba90bf02e405587b68fd305a432087439f2e24ea320c1690775151e1b980c08a8b00543098d6e8a6f335414a417982f20c1c41f45038556399c15942e785ce212a1e5c087046e14f2170c0590f6d05ce20d842c82d305a4511817302d224ec00a850d0b4602841348a6905c2140c6ac85db16150b8600a850d0a0e168c05085210b3a098c2c383cb127e14dc529417382d209a4131893b02e63aec61d8991086625e451f417384c61ef41348587121a3b8c4c88e5116ca0bb449f8b950a4e305411d83eb17463afc01a83f302e6103214ac85f05c20a52281c5070a1a168c1e5405380a62c921e5c3eb047629bc300417381d22dda0b4c51304d205a45068169128605a413183b30f7a144c13484fb02e60ecc3de826b0b0e3b8c4868b951746151c74184d71ca2259c50489c3081e2d9c07487e882e7161c11d8a3a82d3098c1d987bd0a12144c287859d0b4609a4135801502d20fc41f380bd017e02bc0f6817305da0c141ad8d2b0f6e12dc82583cb10da140a0b9c16907e202bc05f823b017a0f9c13183b30f7a1424289850f0b4609a400a8587147630ec718841307362a8c01488df0c8205cc457416984c60ecc3de85090a26143c2ce85a304d200540b482ed1a5613042a286870481151605e823b015e0f8465b87b682d3123c2a285090a26143c2ce85a30e860fac1208263002a3a1c6b481690bba38c461d474384d208ec05f83e10e8621264578c308e8700541ac81690caa15cc100832e8a8f3b8c5ca854709ae1d0a2a2c5870b461674287851304c60ecc3de893707d614242a2483f907e2124444833910fd237e74b8c928a8b0ecc13180150b0e3b8c534890d17462e5478e8b2d0dfa33b467985450a42132c1008c151d0e293c75f82ab19820e4c27e417991be05e249bc23b07c23b8c5ca8c8319dd24ce00d85c2924324cc7ba89209007200c49b8409127921c617888708c4714e431143a59fd60e9244dc89b187529be32a85d50ae529762758c9894b338dc72b4a538572355251fcee3172a135c5bb8c01186a00c4745839094773b8c49f8a378a4e305249fcee319de2e52486c90d18750e9e58782da874b27c41d283a709e60b6a2c1c583127d245e48b885093830bbc18389c0944333d461d493f81ba097248bc91705e624fa4e2c2ef138927ae1038ae293c714e4101499b80c620b24c5c36f03763542449c86f05e2224a4c0c019003627ac00245c3803205f42e1437b86f61152298cef31aa90a06298867f1a1e3a4c140842e92ef134c26b8cb092733b3c310491d95c219547264915821a0a42436c17d000921863de83b28b970bc443945c594c2113c52c44a78b96129c2e24859825e32e2426cb1117890bfe247843085cf0bfc42c82e710990bfe17f891c85c32454170485f90da24e443082e910bd24e618082ef12ed218e2e18db09067333c67b8fc689eb11fc41942e390c624e417182fb10dd111e6718ccf088a111c27a8cf692f3394410587bd041a051c7f4495d89d6146249cc85105ca245a486cfa7170123ae088833290c725e443182ef121d226e62682a318d91f46086828e83d707ac33f8d0e8f1311ec17e8a3e8dcf1eb41ff46978d2e1b9c1a546c5976206145ee46bf973a06145e6415b915e23740ad850102f1118e2168463086116167b883691d5a2972239cf59141d0cde19b834513dd11a6669832e82f305e44ef83411441028e051835b062e199423980f108d2090474480d31cbe2d2c556808515662b5c3628ab688d3028c1ad831708e608f40708469014511ce330835d00de1e241364469955a2b0c55680850e322a62233ced515c10af61b38b0482f7162c0eb84911c5904ce1f883eb08d2278a051c13306320c5c051806f01ea03bc5af8f2b02f600ec1548b130e7238547098ae91c92193432a87d9025a26447aa8c4c82f704cc18c82b1014604cc18b8319058e01bc07780f502f6)) (q (ReplayFast.packedGroup 6 0x83410584bb00a20f0220aceaf102a15542b28529000e0c6412f8e570dc210546dc893a8dc31ef43708c8b133231a244fca311f0e24ea40ac52914451fc646287e7189d0a6600a83c5144e0a646a147c5881228423c9c7f7113e102445244f98ade1cca24cc4d90b250f461a4833d13dd05ae0b589ba81af035c4fb40d1861e09b202bc057002a154c2b180d10f7e001c11f8e9509323d9c1e886b714aa14645a88183089a406c30a8eb308550f4600a83d0893308fc0038e9500ae00542a9856301a21efc3f888030d6e29540c1844d20361854215810b084e3f1c0e683c1944e395a1c7c015167204ac3e24057802a154c2b180d10f7e19dc2f485670c4a001c11e823f0a7e0b7c34583c1071612643f2849309f6169c1d98e95140e2b042b5805704ce3d9c54b8de11e2e0c4416e8f5d1d9e04c40158581124a1bd44c688e5067a275a02bc057047e08f400385630aa6034433b83c1002a1a2c1c584930fca0ecc74a8ac10f7e0c3c185838f0cc613e40f6826d15d226047ee4057847e08f400386250ac6159c2a980d10cee0f0400a868b0716121c24987e50766281c74a8ac100ae31e235ccb450759015e2d385e9002a0fcc1cb83930b060fdc1fe826d06d60c3469c899d0296256c02b80fd002200ac0be831b0e1e2bfc35c470f98ca1a3c61046b998ae1a3c60c4581988a2bfc62a4529800e1f0a27cc6631db50e3e2a98563002a0d6430d8d771aa21f9415481c509420e3c6e744159322322c1cf8a8c8757159c7b289f319f60e541ff840501ae37f2068c0070f8603441338e5701a214a4184825f06da0dac00387c30a3a08fc74a85530ace158c00a84f9092618dc3c983ab126a36e44c887e11682106c3d643ab8c6e124c243823f000e3a542a98563002a08f420a87e50c36198c158812708520eac55b85be89f30c7440a8f65085610c44f9879319f613e40858371073e109a294c0d104ce001c3e18e5701a2097c00387c30a3a159c2948935062a352c4ca86e11b7114a611f80071d2a034429486370926121c12f836d06d61f0c2a98563002a08f43de84150fca0c5463d8a8d1dde0ff469c83aa8a53097c1b6831d1eca10ac218858119f6042c1b8842719c20c52068c0070f8614742b380150d7203447578317159a10c41548d07144a31a2068c23f1ece09842a98563002a3abc18b80d1161e2b3455484310f7a14a235cc0070f86005411e826d1cae160c71b8ccf040e0b2c6d58ef10fc90c7632686b880ff2b3c56b807f1cfe1a3c387831d0d322f3c6748ba0882b13cc250841515290fe61fc8c4c960b30846178f1f18c9122e2458c4495ff2c7c26c8e3492bb30b45ff821916e9200e26d895c833f160c4014199833e066407e44af89d6347426d82571afe281c66b83df095d2ba62b1844d1ee63c223e1c3bb1a520eca0e0cf6703822d5c0f387c301f92b8e5bc89b1180631440328c4495af2e7c0748b72959f2df40748baa959b0d6c2b18f60955f024c3c74a07999e083c63d49f984e6347a4f9c0150ac6184c31f49e78b76387a194c0fd06521f424eac79105b9164e03c8592936303a45d244399e0a10e2407c86f00c6203a401cf891005240e4f38a068e9719343a548cb81d22f1a2bfce8f0afd191613e86448e97195432e8b408dc31ef416283b71916411a34bc6e1189d15fe1068c950afe070a2f5c1131f6517865c48c750432304224bcb89053a2dd21fccc67183a318c1fc8c2888e33e84596400782ea001a006cc491cfe305a003c0a304be0dac24088f9001a261c1ad8015047e11c401d865f03aa1e4421e897d02e210ac670800688e30034051830d04be23e4037847114da136c5848fd31d462752238c431085a0034051830d04be0db447c806f130e017416f83b10f7a11c43b4836d06b608f411f82c91d9e1de424b851f1d52109c24a85631d4511c61d88431085a0d6c00a823d0aca155424884851d363ac434e8061065e26a448984fd0bd631321a5cd8b01450036006817584ce028a012c175084d0036012874b002a08f4051806f09020d5c1b5836d04be396c006803b1aca07540278049076213ec26d856d06a22c2413986cf144e11c41a5400d81460dac47c806f004a003400a823d047e0ac421684311d9e39bc6e789bb16b612543f28d51038a35b2006c0a304be396c1af848111f201bc012823d047e15942aa800c86973ca4502400d85260054158842d120a3cf47698e6f08660e642f0831b1d9600ac3dd800d07021be438187050dd20d2c35f839117ae1a5c5d4400d9196003434bc1850d2d00365f08be517f600345fc48cb97962edc5e4800d17751d2e18780a28cd70d443d145eb8762159c33580150a7e232c2808931072a005c662856b0b2e17ac3a548db80f632221cec903067e236a012c06f062a028c1b6836b06ae23e400a823f004a26c432f8d6503aa10f402785b507620d441ce49b1804a26744adc42d035e0182012c0a304be396c037831506d60d5c24088f900ba08fc29f82df0ace2b3408b865f1aca3e640ea897d009e012c0248dd902c20ec47e38ff709f60fcc202856b004a2034020897b10ce256c4aa4025804a2e9462a8c45188e300c67e8aae804b010401246e1985631c2012c6e1004a27444ba883912b70d4c09c80c703c238aa012c9f9067e1d2c4ad89f3124e26c436b802493f3) (ReplayFast.packedGroup 6 0xb4a308c12f000e0aac08480150c2208f4401861b14fe19043f282090c4d200e2818b0905a730ec8078a44841f2d4c199419f86b6083c16882d304aa067a14bc29717d52006660824515da26a23fcc42104d91fc67da8c7a898f31347688bd887570c7433d835707550ffe690844487ab131c52343ab9eca33ec4f9863f07fe0eac1ea407f80fe3e221ffc3ff18f11f9e1cc84448fc7207c3fc8817067220023e7cd1d1afe09723dcc26d0f3b100c63c43ff872a0ffa0b6c16d01251d5e663802884b7096c10547559eba3cf23a4c5b908891cfe06b84048e1f0d6414446f78052035c65a46f59c320f0c0f4878c8dc309dc6f7832e8d7324cc68946958856164c213468f864e26ba2eccbf5029e2e5a0acc81b105e056441543bf833a296a142c285077d165e66983308b273d0c21845818f720cfa1cec42b0ef2411a19ec39d067a3d4229fca3f14c10fe621f835087a30f441fc452982523612257c2a9149d12660d5897d1bc511c6018803716dd11b605580b90051041e01e8eed0786041c196441590ba018c48443bf8e8227521b1c49303590d466b6841b002d0cfe0e381bf03490c8e0d7842c853b3d7416e4299858e0b240cfc3290dde03f206ac363120626d418d834106c501fe2f0829d092e2ffc10c8c2c80af314462685ed18a9009659e8426800f001c06a823f1d2a067c1a880570cd617e426d8025061a0c3c12f836d04ce0dac11e807f10061adc52a85190306395c00a8afd0dce0a645a6890480ff005428583b30c422b7c2d38415067e0efc49883f306461bdc2368ecf00fe2032236c93107e617a400a8ac3063611a41e1802b0e1e11b46808c18877f0cfc00a83b309b6256c5a283bf0b3227a4349886506920e721dfc95b076600541f983230dee0efc70c831b0e1e11b45cf8c1915ae306c5b984d900f62d3a236c68f17562df424c8c56877f122c58284d9053a2e8424b859318250cfe00a86210b4e17a462a833f077d105600a849107d206ac1919024877f2de47c888cb10190cfe4ad8b45067d0d8637c873700190cfe1d985e9189a0cfc4f48433188a2e9401a83bf07010cfe1d9801507e60c8c37b8c45174a003401a9044864710ac1f483f70535067e003802504ce03541dd823f047a015c74a836b06da097c187830d033e11c400a83230aca155450b4323932a3b5472a8d5f13ca0cfc514419f999e325472383b5038e1b82012c23f000e3a5406a8057002a08f40cf84db0cd60d441918361004a3d9c5ab80bb082a200c35b8a550a3223140678fc703060c2c6e78ccd024e04bc19687a700521cfc6a144158bf2005431084150c361f1a20ac31105ba3654122c52911821a541224025802a001c06a823f1d2a067c191823d04da160c72b826d06c2005400380d5047e3a540cf832306a2015c335823d0a160ecc3108adf004a39ec2488311198610ac66485bd1b8d009600a86210b0617e4708866303da0ac4093812f0c4e195c76e8f270b7e0064012800486c3005400380d5047e3a540cf80570cd6136c29f82df06c202ec20a8a55030618242ec848508da10aa20ac007047e3a5402b819f0cd600541b080bb01aa3d9c1918c5506a217e42fd84db09f617a429f850b0c422b7c2d38415095d0d86003801501aa08fc74a819f06460d4402b866b0bf2136c11e826d0b06395c28583610c4112be78b85a705be0c4416e82011eba3b4c6ca8ecf0ad604c4215802b08fa16042578a190cda165c3ce87490eae2762257cacb0dea27d21b0c5a70bd209b462a8361082b0a4c5bc839f9f2231121b0c36109220c442158cc91dbd0d862c1893107660c4420a8ea30d723b3a191c3510bf6136c32c83b30c421ef410783c107260dc4257842a833f035402b8007047a08fc0cf832306c22d5c00a83bb0eaa1f8c76a833286c30eec1cf4323833e08fc11e800700ae035400a83bb06462d5c1b083110eab07047aa436186160b1419687e28647001c1dd819f047a015c06a826d1daa0d84667832286c30c2c162832f0fc50c8e1308a58833f08fc11e800700ae035400a819f04da0c8c18881c106c23e2457143619e2e39541dd82df03fa1ef45548a0306c21bb436489651af628aa191c3bb064611c67c4893a86470b7c1628b57065a03841dd8ba5188a288c7d08b2d006a11c438183df0d323a346d78322833f001c1dd80d500ae005411e82611caa067c3e7830b040e08143f3842b08621d54085812b0052288c7198e568fcf288c55f8e568eab0eec00a87550fe11f3e136819f199e0954370c4051cad11c65d28c45006a2e9462284710e061a6404e8e8d11b514a634a87cf1181105670986b900c10fe647d833f11ad0f066678e9b1afd0e7e4d6826c81ab08fc00380d5102a1054294851d0aca015c1fc826704be0f0472b893b0ff600542b28db913222d943f38b8307be1b8400b839f0dcd1b863318ef11dba33721fcc31701ab005440a85550aca2c3c20a8309047e1fec294851d00ae001c11e80d504c23d9c5ab83f905ba34d415486e111762b8a370cf0b1f12056c7b5836287f30c2416287bd065a322c626815b18d1035620a83090a5208f413689ad082a205411f87fb061207b413680570d060d6c1498529002a08f416282cb040e3e6c12b8205002e049c0978371005203542018d0707f11056294851d082a0c521e0c015199e))))) (q (q (q (ReplayFast.packedGroup 6 0x21c1f083f9154600a421581ed065e17ac002446592160b740e68145157227a2142c29d025e049c09682a9004a0054120826904c6205405185130a12143c2d1859d07660c5c2a2893d08ca35a474385df050911960128269062e0d6c131824117160fac24f842b1d060dc42328426893f00941f5826904c60c5c1208b8b1d061254232cc4d149e1f1a14ec26304d210b42188587004a005405183bb0766144c284850f0b46167449e83170a8a0d6c70b8cc5099614843dc809505620b2416388e304060a742328d3f0736127c3e288af10aa313433385d88f8b1f145bd82d318891f166778c5305a62e1a3dcc269062e0d6c15882410592278a3cec09506b60054043879d12fe0ac426582c916151e760968db4883b008420e8b028ef72bec3f6429d86b603fc34e814105391d46269837e8e9320743e28a188e1f1c3c53347418102037a24ec00f003623aa24dc3d10e9232f20f2c49b093a2932075c1e50ea203aa389c32d0e821c4a30dc20d1c8e350c75345ff928e22fa044c2391bc602246a945c3824a06222d0c49519b227822cdc77b1231153e4f483b288f3157c00342d3907e018c3f14025804a0b4c134800685a70094003859f0503028c1dd419f8cae11e2012c19f0b3e0b4c012419f833e009411e80150c06144428582b30556167c7be8653025a04bc09382810aaa005c0508adf0c3609ec33f81ed04da189c2e18fe28503005401286030a22142c7be86530ab20acc0938faf0b3e0aac2b482810a9d15662a98ac08a9f180c2cf826d002a14442858f7d0f3a14bc6fa8d8085fb27ec4db4025804a0bf42af819e85fb0bf401285650aaa0f0600a83958cfe028217ec0250abe067c00a80250aca15542af826d0ace08f43018f7d1f5e142c3108adf05fa10c421585bd19820cbc1ca82451602313a1caccc10b26005409583f912610bf600a83df0922100c17e83b30ec6241217ec7cf07823bf47784025847e08f417e85a10ab2098c2ae854f04d2166c2cf8024859f1f9c47d8cc106b20802012c815004906b61ca8a26804b00542ff82a31352009457681ad059d009600a85ff054626a45768025092a3aa41224025802a17fc15189a91632122400a83bb076210b466288f90f7a009217ec01505fa1ee433f89250aa6158c050492585fa1ee433f8d631efa3ebc15c89008f730bf400a87b90aa6158c33b80a0920323ec4ce47b985fa180c2888d810f71207e66783b28eaf0a0c3ab477b8ef61db2401c2a31b8a33023f9c5530c723e3a23dc4c108f501160e480448fcf381c1514581802a16023ecc0bf1dd11f360468f4c81b7036c6f5425b80a2096a343c35719f518ce0fd8ab4884b12d4212447b89721a1a1f2c47f0c6501160dd804486bb0d4c707435189b21fca143c0150fb1082614389f0833f08f411f819f0aca15541048015086210ac003859306a204bc1558ed30b7a20546ba8ee509d213ac1fc83b309023fdc3db881e86a3067c0038209085610c411e823f002a0d44480889b06ba244a104c19f092208241f283df002a15542b2823d000e11ec159812f102a10a409384fb0a2e35d477284e907f21f9c27588cb076628142408f031d8e332a23dc8030546244c1ae84fd0f9a24121aecc3b08f6219a104c19f07be09b420180070aca15542b383e5002a12442428683124a0acc155820906ba20545848502924b200c482c2a31261009601284ca87f323ac37b435186a20fe40de81cd039e33242c583b2920313f466085bd1ce6371229fc53f1201240e15183c3198123ee1518b4d1981232e3bd83a686bb0d7413d88cb161e412c3d28b3a91d70e5c39f4645838a07345574209802a09b411e8109025e10842b2827f0c8a3cd400b820910b1191613f864491cb004453248db8256049401448d7851a23ac14547cd9b3a0e4c0df87cc9197095c4f548c182122d344f3828890cb02f401f482f81ae335a415c94f12360bcc42b419f800e067a40dc4bb0bbe3bca0cfc81b05fa04b40cf481b85660bf600382fc831307f4109818885fb26740cf82fd1ac620046608dc502de08f46e587a310292006151899c8fe3267c4c6833b13050a8e3f882a115762f4a150c2a305422f7a3f8cc310757310c1538bd085fb001c4ce82fd0756067c6ee8cc11c0e1de444d8ce31d050f463268ab68757067c11f836285fb067c81a826c833f067c12f823d047e2004522899d07563fc40038d9b12860bf440d8db3174634941e88ea9092a30f40c588f4875720044ce8943047a067c12f83570cf6154c2b1800706de0eac66081bb037a18dc6a889f91036005447c87f10511200600388011fe20b4a40fcea90a05206e6de83b6902b0ec41dd804f1ac920060cf836f037a08f44c585630566097c4008655112a0b6c6ba8d731b8120060cf867b06ae27e4169c2b3025e3c441dd42079aa20a420cfc26d047a001c0cf82b3040e330444d8c790b063a0c7dc81af088d081e159899c833f09b41698207000e20546b186831fe2200457584950856164c7d8842703da0edc675819f13e120066e28800902b081c40a4817845a3712169c20705a620562b188038ec6040e08183ba85a7001c6b18b4d19822672103c26d05a6346400382ab04ee081c308c7c71861081e1698007055609ec0848015025e158c3f287a5040e08f431342d384da0bb400386111fe2) (q (ReplayFast.packedGroup 6 0x7dc08682d1153e00a22a7c15b187d14de38e8d5089cb099c272452983b62c72292c52506020c1c4ef452590fa0c0c43c44e59a320b7c011860284f709ec40d44c584c21ef40e1c0230761066632a864d0386066223dc64d05921c3a237c67f061a410204ec0730139118e1158ae6889b08ac23344418e9611121f7c2930ef10fa6135800687af14742ba87e8879f00947c143cd94761dda1c7ca6913ba2fca18ec49306390d8e00a88ed0a990c7632182ff9cb2009405984930f550866765841d0e0d046e5b3836880b7016c11f811a835b08ec272405b80b6136c08d405b85ee124c1b18cc3199204ac09281ad00460e3c00c805b0c26145a0d6c493035a046c18e82191c9906b62498cc305ee005428e8517161200946ef81ad18f108ae00a822a85ef157408d42d78aba190a14fc06f0fd10a6633c85a481cb06d4072819084cb30f47968c6e846f403c2f985f118e907965a38c2483930a6455941a7896a12c42c741778b5a002c000870d070d03161bb80c4800b09ac002413f85de2caa065c54f077502a609983eb1a2a03fa011c023075e0d2c0548023075e2d2c2ab83a100da00ec015826b0a3a17a47cf84cd0d6e03d40778ae50cfe0acc14a8ab318660e1c37f87471886308c5e8829f1cc902a601182610f51023618680a28047099c135808d004613ec02e85251486250c50485f71ee1023601180f104d60b7c04684db047a032c0548fc91efe3604034826704c229b42cd40a984ce008c06580a90bb62462054c2df1c99023601180cb004602342ed80a8811b098453682df0046180433f8919011a03d400a865301de0f5c3b681c500960b5c13d876f056600ec0eb806d046e1882065c267141902a613389188133394471184630b610236441892d10a60bdc4884023811a03d407780f104d605dc0d381c900460fac26d8015013214745848fd319fe15b4772806900ce13a4226800704ce08f409f82b315661eec389824481330054078802307d602341358099000e026e15982a3132d026607a80f100460fac0d38177011a1584077826b00d2019c28580991a7200a40038261047a3cd453681eb056609143dd409989b6154456083ef0b320994051402383ca05dc04685611d7e026c01180990152032a115c7c115c102a6033806901ea03bc21687551a7211bc0548ac71732028c130881a819715840f2809b013202341358b091fa60f7401083668047131401183dc813709ac0654099802a02647e3804b00d214442858da881332bec2b081e51d7e07241ef8177011a03d4077826b1fa640941ee80fd00e60f3422082ff04ce09ac7e980f101c2028c34182ed0136026418d88e309ce295a04cc22b17da324c5de8c810066026204dcbf119362f0c0c2809a8457135c1bf86f90e061c2c34c822b18fe2ee46748be28457149c11543cd811a10b20f2c4850393023421841a7811a158407a80f1151612441f481a7011e3fda0d5c537060905ee7be8ee482ef023407a80f106ae072405181a502ed0236078817b011a0d5c05187fb02ef0d641ad83571f82194c17687c716290236133808c81972d7c7a083dc8137328c04d8bc2811b05ec2b0808d002a03d4078826114da028c077811d007609ac82580cb0a3a3f4c0338029027e3a1c1e6824109b6159c2cc856d161e1a0c7d2413f9ebe136c11e88ca819700ec3b68cd50bb61e4413d87730c423df47d78511079e11ec2aa853c811b191400a80a301ea03bc08e817b0076045c0788ac7011a356403380290a52023c0bb8f1707d23f0423e892105560bac137886b1c4a20f4473408d8c8a15840f28161002a098453680a30076045c02e808d0052019c501813f035622447bb80cb1c550236046808f10d9191600a80f104c229b4051803b0ac203bc07089f10cca090426d85550d9e1f54039801916be1d3422584450c8a1e1c20d862105da30c46198c3d1746062c04d4665847a2cc41f5809114ed05ee2b080f501de03c400a866502f60d5c1ad8e61052a2a820bdc11d02f519960788b5f11ca12443d5456195fa15840ba80ef080a01a407a80670cca09ac6a48fd11a79211642288a90dbe21ea3a2c951124e22dc36fc6df0f3115861a580ef080a09ac7be851c8a4b28240f1889887df19dc2b08600813b31045d18c43186630dc61880350a4a1d1404e42cd88fa0fbc5fe42198aba001a06fc04901bd06ae1a9834f13650666166820c8253086476640cb9456032c4b2412383ce06ac0918129033124164f68a4f092921be1cd886e91a3079c5ab81a4911b2e140a78bda89df13bc7bd486f8f1e033a430c201150203fa09fc9bd111a04fc4374199980e066242acc690b2231aa377c61715c10cae04686ef0a720caa3f6cb371a4501660fb80590051083e00a820e8db71b6c77c4613802a184c1c547c5931233c23dcc49716f1152626a85488f3b125434a47898c9a410a346c4d90d1902660c280988ccf12d452a4113822611be047846f0b1111fe4e888d108fe272a2f5c79b01ed0a765b3829d03c220722efc47f129517660ed87888a8b29b44304005800a09a45478318893f34141648a4e88e713cc1d64337866e11ca232c5a316150a765b38884850b018c4694005804a005414e82a9025a049c097828504d2098c11d80a3102a0ecc28985090a1e168c2ce893d062e0d6c5b184650f3a) (ReplayFast.packedGroup 6 0x23411d810908f615d429a80f51a4e09b418681af199a131435b80db07fa0ffc21d4313810a0aa4084847b03f2163c18982c70a82158c2b685970a3a2c247e98dc5064e0c9407f81d701fa0ff43cb4597810a167434782028ac70aa475785a306da2c2440b826c86270aa42b1836d0625163e1b583188aeb02142ce87708adb02141168253135d0236042802301463594046836b098a07421fec3fd0765158e666841d0b3a2c222b0cf33148512b601d854c854f0a9c31584ac8abb266c4a1455789ae1b0c394453184ae36c2029c57700a640ba27cc03d07e1134e1aa84f8846f08dc80a8c3a86b708b411a8796810b398c042865286af09ac3f4851300dd02165568085006a0d6c1ab8e61062e0a4c2f48add1a0216b42d78606881b39f4431407589da14c2033c0f1004603846198ba3006a157426987030d32019c01a80e11882155c20683f300e915760118c3e89a70e1c2698c3e8ab3013458980011ac912a6051836b095115260318890867723f419d88d889ab1b4425341878c5613540c344ad8a5e12b42a4406b800201aa2a7c5af0a771a3458f45379fce1ff2297c4d50b92361c1c1451985963252272c7bd1b620ed204ec015092a1a2c04e8ae0814b02940cb8791156109362b7824c843f0bbc0ff821e89b30c2c3b64423838a06f40e6810d058e354414444178982105a20ec42315ed0dde00a853683930ddc0e440f58a6a03d20bbc4d902ed0fa6009841c803b00741f443298cb60ca2271c001076501160e3804480f3159c03c447b8cba11ea264c0512005131608887cc891b008c03744738c623ada234c29312b511960fc853a877f00f41df445d802a19021acc3591abd10961af8928882f132421243e9801e23aa1d4c0150b2d0ca62dd832880a713ac02943a5802a11a219bc3370fe10bfe2468ff881a70f140694247817e0fc20aec0251445052e10a8c3080f3288c01280ef00f2288c01282ff04ce00042b18553047a098400a8dcd06320c5c7d68a8307721ef47c4894280f3288c03c802504c2000430189431f2e28844bc8e8280f3288c077802480ef142c54d4075800205741a58075074a2bea03ac3a904c2396c000826b04ce224420b834b144602dc0ae843300460384501830107d21bb436486f303c60d3c0208ba31866117401a8c41029630d4698807500ee01e437c81b90e0a04e41c8824712ad0ea61308e5b0002099c5018891082e0c045af834b144602dc01180e1009e0ea425c8ba31c8611766198a230ace28d46928347152630fa20bc001127505762728267014605721efcf3314610576000826b04ce280c011805d1122078c51683df02ba1a9437883e98b9a28c21efc60313210f6e2888602875b11f41f68bfc873328cc3398a0285e70bcc33a866f14950bce505866d141d0bc627685450a31084e232853283eb0a4c18c41cf83fa084c73c805100aa2b6a0e4c1f51d21070e45888b8830b061442d891f05e6254a0c2c18513a622b20c2c30705e221da0bdc62d193a325c3148c9a82db0ff41d8410f980a30ca07ac2530f2d01965bb8c3f1866019460040ef847e09ac00380ef0cee00542a9856709b60004135823d19fe2c2407a83a716ae35443f38503133903d60008f6681df027400a85530ace136c00089f30c7e13b430b80f5112a03ba07acf67074d03be3f3899c813b18e42b180150aa60fa4050809d0c6e08fc000826b1d2a27e41dc409d87d2005404c826b09b613ac0bd8d1f0ca6156204cc3bb000305d400040938d7e300a034c201039100062728023187e13940788ba3000213940708c33006a134c1c387030d32019e11e8e8d1829000607884e51746139404980f501de019c034802301c202640fc809d000201cc03d802902da25dc1c387030d32027c0e1811d021e32fc0c28794821f03d40778023013207e404e8073005201ec0e1810f0002002c4bb83870dfa33b437c871501c230dc61f8c4118722a7420683f3082d070e7448b1682db1394619409d81c2052c619409981c202640a58ca3191a3204650845d0e761c2c4668c928133038403c8c851902321c2698591081d024e26284e501e203d4077806700d2008c07081fb012602642ae809d00e600a40868a7900f22be204ec09d02da052c5e08591178505b665185911941027604e814b194632046508c7d193e405c652845d09c617b439e414b92ee380204ecbc1176a2ef44268d5c8133024c27280f101ea03bc033806901c2026404e8661039e39c4224409d83f6043404e80288133008c07884e5012602641f586031d0502665df8ca91956329c5538c9e8127070c0fd84c509ca03c407a80ef00ce01a4011809904c2099c11e8aa1021a00a479a816d012607140a580d30cba193c32b8f691f6a0a241cc8f5b0c7d0e66135854f1861052e0a589f108e60b6a0a5c9151cde12ec2db84490759026607a80ef004603c427281c300d2019c2ae8aa103f60434014808f01fa0f6c1ef84c504c2099c2b285671b2614bc10784bb0732052c8258131013114be42487c71a490f6e07a80ef09ca01a4033855d154207ec0868029011e14bc135826707b615a418e8d5108872a0c61843db804603d427284c5038603bc03480670aba2a8408681fb0052023c07e84b51876180c74189f10726110c1ed88de8abb07ec74480911be5155e2c88c408aa3))) (q (q (ReplayFast.packedGroup 6 0x209451583e3137d136618a83b319150dc636c8370887f0ecc4cb40ad833a065c0968015007a03f4056871486e3023446040ad8db206740cb80fd085e068c2158371015a2c1c21f84018766288a1f1c0630ae10dc633f819d032e03f421781a31bae005401e83bf0f1e0ecc13383e304ce10ac33f83710b3a1adc21384d90802288a26cc59d04be1b6a1b8c42b002a19840c1840506e218743d98e5687c706740cb842f0766068c72a8ed50bfa13643308dad07c6350472b4715862a1c4e05587908c3f116c15846078482001e07a80068bcf12840b786068b1713042f3858a8bbb0f241f545198c3e2a120f7c34903dd0e3e0e2851885430a841c743ab85420eaa20bc5dd082d00d630f80348d1b144c24643e98cea1a32170c00f05c1009e01383e8803b006c00e4045807a01122d0c4bb0b410e76149839c8e1f19ec3e246e18d421b82239c6a108e501de28880768e1b003c43743ff8cba0ffa2c2c35f0b0918de31b8c4083570b7c0d540e583ba0392091c12316910f6e1ed80a08e0f005438946e7852623ea368c30505da0b5613b82d4842f310c10b8c7482f305e445746c7816e377a361c80b121d07460e8806a8d7f0a945ee453984820fdc6bc45358a6a14e40c143d789b60f5a35cc93b12860f6c7a280a08c7b14246e14245848a08b4120449d8c7a344201ac235065d00b601a8b7b005a2e9a047c015093a01aa019cb9b174e00cc5ea408b8116023c07e46b58bb61eda359c99118751ac63de8e4708091a466ac8c3089b339542024407878e1b9a036c04f080d01ae035806c896f097c11c83f6884b3b2441743358eda0a52168c64d0caa197470f837483b3076421288ae855b13640a284b70f363d9a108c14f16ed04162a584ed00aa0844358810505a20ab46d8825f15e21a440e281f7066a0ab44cb43358a2210c44fe8335070612444ce46b18a96015434884ed042205241688105055a13f461d4383848a30c2082c0551b6207dc0de81cd0a960414276821105a20e0c01e846d055604f234acd0118651a46276805504220b442a58cc087072e8c1288c15048613b41308263079e310459486c70e020e0c619468f85260c52017c037005d1a1633b86848d1b19cc3378a62885f03c4217426585260994151410d85660ac408682c7052119ae3de8b828ccb3efc18c464785262a42303c4a102e2181a2b8c5711b06087a317c3eb11e90b0e0ff87670c8e0b0a01ac03500622db217ec2fd05d5167e00a81210c0a35843c44121802a167c09045439bd218ba10bc21718210b8600c82e089ab18ac26a85428cc310ac1b886948cb701443a044f3861233821d1c4f307460fa4014465392f23e5a203c049080d126e260849a8c8b02e401f44f58ffe13d441c46418d921b7470e824c85070084141823880cb3e5c03241fb83f61d5a269c2430f421e92020c04109a518fe02086b08c5f010435941b9808206e2256c0410d210e2e02086b486f3010439a435780821cca173cd4d07150996034806083831eb439f4185830a070416f848104ca1e041ab826c84cb0b7c506884f04ca0de40f48d0f20963f4c326823910be09020c2c185038201bc173826903090b9e16f82db941a24642ed8fce84cb18fc1838870830b0704136863705be07a4687864d038212040c287b705b6217c256418583820b7c6928781206a0b9c0c2862f04ca10f4159463f938a22720e0c2670c7e07040008f1a8c7f070400083f503820b7c000863f0bb62bd401d80f11dd118fe0e080011ab1070613381c11106005405d41c1816600540e04425907e1094467463984763bac0d2462d8c5a2e8a087c10f18b518de6398217181d18b65d78217173902965ed803718b5021604280a4884702142114519810a146203bc08500ed12a604284a88aa302142a84213810a084a0c0c085030115060428540815302140544441810a1102091c085024501a604280688c37021444b4607810a186a044c0850111151e04285468b93021435c43bf810a0efa2ddc0850cd516c604289ae8b5b021456d4009810a0022232c08508c9166e04288e88b3302143e8443d810a10f22cbc08514b9163e0428d38821b02140864533810a14ca2c5c085161515b60428fba8537021414d4563810a339a2afc0851989128e0428b8c8943021464a449f810a2ac221dc0850b1510be04284a2883b0214250413d810a04f21fec08508750fee042842e86eb02141ba4373810a0dca1b8c08506e109d6042827484e702141394203810a080a100c0850401075e04281d683ab02140ea41d1810a07420c1c08503050476042811c81ff021407f40fd810a03f21fbc02504810d9632f8763000237e2189c0850a8208e2179c7bd1f262aa20ecc921068221ac45740f584d600942af8a22811b021411e8313083a057c08482a908f615d407a85350ad617ec2b68117044607e416f808d03b206ec0de836b04da29ec1e188e5191e365431088c518aa314c17984f9090a11f45018a3511e21cc433786f30d5a063c73681b506ca258a179c8c512c228a4445899514020bcc477862906ca06d471d408d82120aa423d83130aea107407a85fb0ada02341fe83f707f60ecc24f86b71999107604285fb0552060c4d786170839127e16382c51a8e3cba20ec0850552042423d841d135e127c43043fd810a0c4c15485fb0ada) (ReplayFast.packedGroup 6 0x14642b981ed0c3205f421741a78af6335a0c7c8a900c620e2098c33d1585032e66b80ca82233d145414105837a07340a085ea819b2a0c62640758486022202ac269014500be0178bd4809b1e4c1838a50801f003c06684db1e41003e0268111001d013625a804d00b601d414787791b8a015203ac04d096a200c26d815f0f12063c03a826304c204146678e37126104461288261034e136c120805b1e4224dc3b44055894a0442007c4b5009a136c0af8789031e13b402d8db11aaa006c02a828f05b2003c2e486150cc9003e26d8789096a01346d8801b051e12cc00c82390482003c0af818f00b603cc098826d00c2143c4cb418f89da016c12f86871b6235542e4801b00aa0dac70640cd819a0aac0c7825f03530c246aa418f819a0aac2a582b100b6136c321804d0966063c0d48251048200f4173854683530e0c00c81cf1ba5063e2768261150e0a1a082c4b5096607dc16c81050e3e188418240cd809a2cd426d87891c9a0334134825f035103360268b35096a016c08880cd051e3e6c0c7828784d609840d4c5450a39063e02684db096606a40c7824104c63c5457841a989b6190c0af805b1b6a39e47f98db104c60efc09f83b308523b82088c4db0026008400d8db115e209840608240809b1d3c26d898909da12d4143861715c20f8c11d8d51065e044428e8cc700b6151413081a9017a0ddc02c804d076506a67a98e791b6a1dd45388f9b054606a21f1c51d031e09842a242878c2e0a1a1dfc1ab0a390e2e18c83050d650a7e135829e86df15bc7ed424f849e001c1b74225818e08921c1c26d1b623e4c14c43419bb638246888db685d7364418b42e786d607b2167c86705de25ea160c2cf0dce199c7b442bb8bb233920d5c91d0cee0aec0d58f82857700543f982e68543071c0dd811d02220ac214bc0250899025e04b877e84fb071c6cb405184160144358421f8d02337a104c7bd199e36ac1048ce281e303c401c89ce840b090c72841e390822a2441d413f9132008c63c8a23075e38dc02e84fb1286078c4e1813905de20b409f8969043e1aec36486d5058504fe4b380c7027d078e0118a2318f20ebc71b826d1286226457d846f148a3a0c1838c3b130e0dac4ce81e3098d01a61b5806883c735945a281d50b6a2aaa0d5c5d70c01068e01281a2832f078c21c807c81ef003c00c82050f6d009603b802481df23c46ac8a03146a0d1c61840cd8a060a2a04ec293100501de04c80ef00ee09ac23c85ba80ef09ac04e84e91a3e027403b801509b61efc2ea85db0aaa240204ec261013a155405b8077000200b45ab8f6704ce005426d823d04d61f0c2a285e90a1618840cb876d041e169c3f3869518850276135807909b606ac73480770002099c00a823d0ad2358c2cd852d0d0602740f380b311a23d9c5ab80f704ea033446d409d813a241c7548647133906ae0d5855504fa01dc03c8267040d09f605987aa840f178c0ecce11186106ae000807904d61e8c05b8b571b5e0984133807709b608f42188b4504fa36c419681ab070501de26d8001047a09ac0ec8553002a01dc15982ab02122c2467f823f1ece2d5c1d3820684fb138c21584eb1da5076600a826b09b6099c000823d04c20ecc3e1854509d60ab411f8f6716ae048c10786110002076410a82ea849b01e43c441a98cf6263c33b867b0c9e192c33283051876193427e80271352244c18e8f170cf2189433481a917a204c432f802b0b0a1bc435e86d70ec2219c4d38501049a07f410e424d93e22e544bd82c10a9e39120d4cc3b0cee26a433c8867029e269c7b885010bed063e276826d04a214e20b8c2a1052d05960b2854281cb07a40b88dd900fe06a2047c03b011d01062c3802511c20cd44a580251e42009442583bf116e059c5ac88050b0e238400a89510cda182c1f180e50682249c12f86a11212246c1aa856f018e0d744a483930fc2104422f87270e561bac366804081cb254433683e30c16212c45b83350bbe059c13e83bd1b4e1c9c39586eb0d9a1abc372818f01ca045c158826f1a12249c12f86a11212246c1aa80418082093415d838a84fb212c45b83350bbe059c1f580db012a02bc05e827d10b2064449386a90dba374415843e3909622dc19a89510bbe059c4898df107c60fac20180db012a02bc05e890903220f940148355018e1aa459784ad08de050c4e4885687c7059c1de8da70e561abc714885684fb036c014885904fa0ac21dfc02510960f8c1de83e7125e22dc24283bf12950f8e012884b0b0e238449788b7066a252c0d98fc112a106ce3cc81b31b4d0efe1f583e7012a123c00f8950866b121453941a3891e1a2c31d419d8a260e720cbc33506090216406806310cd01fe00a81a3032e067401e812d1bae01fc04280b306320c441ce87f90e2603f21cec23f1c7d02b61d98e56810b01fc09683190bf20c4401e819d0346375c00a8197010a02ac2e1879113aa03f42ba87cb04d901fe0ce81a31bae04b400a8197007a10bc05680810f96035c3d383bf0cb60e741dc893b132e395c6dc807f0d02136423d85fc873b0054056803d033a068c6eb87a701ae04b41ce826912610e7600a80ad01020efc0ce81a3032e10bc1f183b3073a37ec51143e389f600540568081077e00f40ce81a31bae1e9c06b87cb025a065c21784d90db20ecc49d889112ca)) (q (ReplayFast.packedGroup 6 0x2bbc2ea8007096a3d7c0dd40e780022d5c15f84bb04c2099c7b3812304d609ec10680e7048201dc03c8f831f2e22bc34840e78002098413d8b57057e099c7b38123047a3a1c7af8a83123230c2033c0191c85008e2ed82e11dce000453e81050ed900060ba80230c0600040ba80668003099c0008eba810b245c4e0889280533114626802916f20214073800718620ea42468c510ea21bfc37d87210d12115c2828151180615645e940e787ba0216012808500522de40008c4f189a311462984d706fe1be437f87050e42114407383f10c92300c0898c51075e311c62a8643008e18a41f98a610a261a4a089c5911ab9039e6268c4f18a62d742268a470c523152042c08500522de40008c4d188a113c1d480e71862001c62988f909ae0dfc37c8705022609a4521813f029b16446284113802a0fc41f386490fba300c0278391188d039e1d480a31861021644c802916f200046268c45004a314c1f883e709ae00e41bf86f90dfe1c14390845708a610cc1d486491862300c03584a9009e311c21a804718960fcc0894029810a2264622805d072a313c6268031010a0df40738c5307021bfc396802908b23fd462a40e78bd203d43e14029988a313401883810dfe1c840428453086601741ca83b3002a0f9c1f880870862164c21584f900520e5c2c4408580ba0e541dd8c4f188a313401883810df61c4437f872d154a054c0a78155029a30c40038c5318aa190c3148ff5090611640b38a4707e20f9c04a8087031a1aa425680e7081600141f98084872b313c626839502aa30c400383d718a50e566228c4d00620df41ca83dd98a6313c1ebcc550c8618a451a43a98be231521cac5e900ba001c61885f307ae31421c7cc51099e02544d8840e86e3053c5e9435581ea212c13488f31eda0d5418288f306aa3db4131826b09023edc4008e510076105c480435581ea144c444434181ea3502199c0f519bd0cae315852e86470d0424a431f9d52387c24a41e381ea09020e1c1e31a66070a16cc38f065603f2160c0d51a4a0b02166c93d13e10b06459892312821b7c495429b917e25bc0d9897480a31ff440c88290366208a010ce3700a10046010801105b109ce13a8b44842b29d407e41eb88fa267444c88f5023239b42438a408377198c2d041a78bf617e429a829a82e709ac4488a0312ca28c45158eb50b9904c62e288a881b70c447b382dc81370b141b5836d0afd02262b38a82810b14cc1ee400d810a0224006809a8113021412f8025011219fc68781bb075200340b882b10a221e0400a8faf1efa10c41ca80db0a7a12741f0824081b73a1c11d88c68113022406d846f1cdd036e006842c81130214288850b0cfe343c0dd800d002a334c1998e530859021613380070112090418781eb001a144c1868469126207ac2898015010a1884299800d061a0c3c234800706d608ac0d3857b1226071c28c842f133a1f64433880d00c604c45bc4085801a0c3418781eb0a2611a4003808904be10c4115867f02e6036c48980bf027e3b3c042820081b73eac05e80af07c2036c2af8ecf063d05ce260867f0f2e157a044c00d061a11a411d81eb0a26005429a8621001a097c003822b0a2217e427d830f061a001c16f836b086218e423e867f002a10b42af8ecf02e6107c20885b901120cc42d0816107d613bc1d9805d122626ac11086c10dd6355c4d241eb861e0c34006832304ce0c3c00681eb00c2123400386c304032e245bc8b8716ea0adc5b941eb84ce12341878007001a08ec03086c316f22e1c5c48b7b16da0a9c5b741bf9dc628d4315816597123ea4621410b80fe3bb2006c00d061e0aac084810b047611bc18782690556059435b867f1a1e06ec1488faf0665059633f8d0f037600541ed84c11bee11bc148410b801a0c3c0f5867f1a1e06ec15581091efa11bc1fd8df7002a08043108faf04e609a41e78ae10666097c6aa806f002a042c0a186b91dc6203c51a889105de18ac6214143829624ea085c06f12763b8c51a8b890c5608545c9400d828619fc3c08ae51a1e06fc5a28267001a1d8c16081651dda042c21f842b1efa27a43f58cd6858300944cb4165828619fc0068015048226747a283db132d050e00680070286212c4ce4143800e099c00682cd061a0dac12f8143048214d42fc867f133a239411c83f11c8610a44cb80150a220ea4764832a8287001c04a803d00fe24dc776823b027a3c840a18593020e030c23e895511920d544338985026227242ec8164801b003433f8015059a1e046878b45037606f41b8825f1bee36c41ed876d05810dc670c85b10a621db2166c10906e23bb40038045811a0902006ccc10916001c3f6826704be0dac1f2822b059a00f4022807f1dda08ec09e83a9168a164c3a0837f0fd60fcc37c873702620032166c3e51982001c115851106d6097c13482670bf2005412085350c42109447284b719a6293c16685bf08521a5a212c0151d0a04ac09284990eca31e4564842908490f965cc8cc104be35541338007091a24ec5118891109633040038f2107ca300c3dc880f00c607fc40343e5892e14dc031834910510f8e4c984ee877f0094425404d809a23821c1c39b07650b661178626851f0064008806a850f02bc2ee41f788fe3d5c31f41cf84d623e424080150b3a0f9c1f58071009601242d6823b04d2) (ReplayFast.packedGroup 6 0x38409081d881c3038404c8077127d008e18282950046138a070c00103f22d5c7b380b50226081c0f3827511a2150446d40b5803208ec0a18a09016a038404c807700020ecc05988f5000229f44a18b95182a3b8c6188527068e0f32070c0b5013201dc0008261077615140704121800202cc56840b58226026409086030002142c2f180b71ece098417e812300461db43188e0b15f6132413780b502aa054c3a24155910a284450e89db11ce284c4af8321027614a4371415386022112091c7850246144401189a08247098413d412182862832089c099022604840918143816e0062091c07708c62832090c3050cee410414a4113813201dc363831d1e2e02641358113133a290c5048f710de61ab418e88f5068601dc0f586428227006400a809900ee118c05880a718763a0c126821881330264088c0b71445026600a81110132288a088c12104c20444359826b0a3a0004329893a8223044451185671bbd0446091826102223554301411180322314000814281c32e8c00080e10fda04440894123824200041308b571ece09ac2ed876d0246181400786588247382c137876d024618c446281fd02a61b2456c896517a235ec13982f31455054e78b826b0dda0f7c50141239e2e035450181fd04d628c433a83690dda28d41358a3113ca1b7430683210c8222f2090c0190e3d04767e08a82822b005410c4111982a1c645ca40ef9dc60594315814a81cf0474085406f800201ba069c015022a16f40e040cf8e460de2032c36b00c90336128819904da0c241b5836d04b6391c16c40bb84d21ebc07a87b502423aec1cc874f05ee0b5c23e809504d602ec500811b0de61ab438d40bb891e0b5a054c2f505f2253a04cc001017502261e2819f01a501e60038f9700e7009449d40658612128200cc0011ece2d5c091826101120194003824100e629f403c84b1096613241068d13058a006411c83310cae1014099840080f3000453e8007002a26841d9824104d6099c32c807914460fac7a283f11eaa02448134079800231445bc8c53174a16441c78c4480e7019400380890002099c03c809900e63e2412080011ece2d5c091801509ba132c6fb811080e701cc003824104c2005429a862103e60054003824100e614d431085fb0bf20264185822305be000413082671ece2d5c09182330dde288c13583eb07e202a41de847d078a3c5c1358a2f14060a6c0668a5f036623fa066cf710ade1bcc37686eb0d92092c12481b503fe36944e8409980e6001c120800104c2099c7b38b57024609ac00a80990bf217ec29a8621126a0fac1de8e87012224bc45b86ef015225441e281b312950266135894d00e6001c04f800704ce00047b38b570246005404c8df707a502660038467115d01ce0038241000209841338f6716ae048c135831708e63a1c0398099129a3e04003809f98a21644629407384c20904743826704d6038428b8fd3099a08e47af8073150631147008ba4813300045ab8f67062e11cc00381231f120fac541407980ca01e425c84b1000e099c0008f6716ae048c1358015013e12f47858f891b72026454188f511320bac0c58467170623dc48285910552223204cc0011f1202647e08f54813f026449d407980ca001c120800104c2099c7b38b57024613ac03c8e87013e288c2858fe91d06033204fc00707d501e627384eb00023d9c06784b90962099c00a82eb0466060c193885905610196044826700023d9c5ab8123002a019425884b900f213b41d38503013e01dc11e8d5101dd027e044807900ca12c425c801500023d9c27683a70a0613ac06782b3048208cc42c407980ca01e404f826b00023e5c4a684b1097200547b383a704ce2d5c09180991ab224d465f8fc11175027e0008a7d013e0edc49d409f80023d9c5ab806500f209042788a7d1552048c10d83b904ce3d54111826104ce2b9c75d817280f300041338f6716ae048c03b80790002039a032c089000209ac00a809f00ca01dc00b8f8310fd0196032860300ca000400a809f055a02241338b570a061bbc6fb86210002356461881bf1275027e0328089000209847b3826b002a083468986310032027c120823909660bc430140e792763d5410d409f80ee005c51140658112000413082671ece2d5c09180e1002a027c03b823d0fca005c6bc8065126a035410d40659af20cb413b820d05da019204fc089000209845ab801501ce37dc265809f0f92083204fc4cd04ce00047b380e105261b440a98ee3174630c45ca82b3165a310c38186ff0c561a643a3809f1f16062c61c84291879054e266811380022e8c5bb8c01164230ca073c00104c2090474382671ece2d5c0918f5f141a110a044c00104c2099c7b38b57024609ac25d84b5057e039c089827b041a054c17685171f2e25340448241197e3a1c1f68a82811300047cb8c31011222ba0a9c4bb00020984089827b041a039c5ab82bf096a13041338f67024609ac00a82ab0c2609bc769847702a601dc7c182c082a7098413382411d0e0fb41d689191879044e073800116ae0afc25a84c1097609841338f670246005400382411d0e08e43cf83ed0032344c55e8aef075a04165418c4e81cf00045ab82bf098212ec13082671ece039c0038241047200646898abd097600041308b57057e039c00382411ece3a1c25a8123002a)))) (q (q (q (ReplayFast.packedGroup 6 0x368c072411b847a160a00dc0250036001c66089968037073c0d3801b051a074c012811a83a712ec270411b834e006c003828d096a03d40e786590c06046c0e781a700360a342db84b509760a240d7877b08922c6c0e28251041d073e0d3801b051a12ec07a8007039e0a6c30141cf834e006c14684bb000e00940378d790e85046e43486b2803700940e7801b034e082c08d80f5045a067a0e7c23d0212001c012806f034e073c01281a701ea001c28e86b71f5e235a0e7cf9705c6214461d821117a1069e012815d01ea001c2b281a70cb214544f881c5037a07342cb88d51efa101409041a7800e180c0d3815d0aca15540378007041201cc6458a20834f001c0378742833f2a640904021999e00820bcc2bf1bee3aaa0b0cf9b1aa9043608680fc82370a24145801b1b11023e3bd8754806b098c4bc87e90b460ebc287859d05ba0be401580350e120d5428480f508620c8c0e7846507c20c8201ac2631ca2143c384802b01ea023c0cc81d7051e0ebc1aa803b04d2012c0f3819f1e2e036c1768ac5085207440b0817d006a05ec137832d187a3ae40fb853e811f098c4bc87e8805703d40478263034e15dc2d2866903a6087c14c8783003a161c1a183b106aa01ac038893d005605e47b781bb026238c4668810f0c5a18dc0638a5314de148c12586c90dda046c3cc81c282f303d44408d410aee0a6461d81791899069e04780f5043e0a02047c005034e023c21841a78a1e023c07a87830aee007418281d7051e0ebc1aa80710b4640bc2af82bd034e0c8c8048d6e860b19443f4417985da0c147868178868715dc00e87e904c61392047c0050aee023c4a241a785f20f1c1f5408b87d6022c23540cd84ae0382017c471005d000600080cc80a30004028415d8002057200ac015034d063e000818e865b000441c404d80020132194c0010d8503c600a80f08577000415d42e780020b9a0d1c015034501060008040815b00040564321800214e217cc0150c790bde00a840685eb000425b42f3800239da050c01501410bc600084f485d700541d142dd802a126a16cc0010ab90b5e00a846c85a700041fb42c1800212a2156c0010a6d034600080d0835b00040d642a1802a275214ec01508810a6e00083ce8237000408d40df8002037a14ac0010c3509fe000829c84f700041694275802a236a139c0010e9109b600a83da84d700541fc4267800220520acc00102b10986000854684b7005439f424d802a1bda06bc01501ad092600a83d08473005442c4219800224da004c0150011081e000843c83f3000441041f38002209a0f6c0010fc507ae0008c7883cf005453b41d9800224c20ebc00111f1075600087f48383005439c41bf802a34ba0ddc001106d06d600a8cd2833f00543674199800235920cbc0150c41064e00a88ec831b00043f5418b80021ec20bac0151d35005e00a801682e7005430c4155802a1efa0a9c0011e1d050e0008e788247000474f41218002395a089c00114a1044600a81d6820b00040ea40f38002359a076c0150f21039600a878e8183000406040e1800209b206dc00103d902de000880c816b000440440b380022092058c0011061029e0008834813300044084089800220b2022c001102500a600087f68047000440e401989120392000c0190166006405b8045005209ac28e82610a8a006400a802304ce00a418c80450162029c39c849f05421e6c135851d062e0b7c0008a1f0e1a0e245048899148a065c51e404580320054011826700520c5c18c8045000202dc05880a704761ce40448f890dc22a0a044c26100021ef404c4029803202dc05380e1016a008c18580db199e02c4133800104d6005407986570112288c0768029020a2a0c386835b08b903b600c80b704d6022444c88f504ce282401180b501e603b478b809505be000423e811115062de4626814f03261582088c65706b60c7a082c019016e09ac51180a701b60f8c076802915060d6c1d2827f1b3e1e72044c019016e029c05a80db04d603cc1f18657002a03b404483970f36241c2c940f3803202dc05a802301b613ac076801501e6060c1338a230a22334c30c8bfd020903ce0118183092a18642888a2281db008c003822b144502d6011800708ce011401180e10616006405a81110476098405b826700022a0c47a8ea907aa125433540e181c2008c00c80ed016203cc09e82670622029c00a8791093e176c05b800705ba0ca45708e09086104460008f89199e02d206dc00107660222022c019016e250a00cc2670046036c0008015011203840228f67000e006408840458046000406d8f67000e006418c83110bf2011416e411186320c442fc82dd048214d449c40e181c2022206dc0010776022205ac00101330ed4044c26b14620224011826705be288c05b826102e6088c30340898222000456880b500460b7c1338f1714063dc437686dd0de61ab44788891000e098404c829302323abc18885db01121a1451786ef1cda27943c5847d1a12230c1378aa91b56036a044c0010222008c133809915a223c444882df1e2e280c7b886f30d5a2d5c51a81ef145e022451140998222026205ac8f104ce280c1a180998032265a044c485011101de5b189908047099c01180b3016e02d408982068047008c04c80770481038653e84e2804702d408980990046) (ReplayFast.packedGroup 6 0x94620417d8bd220ac18385ca826b10cc3aa4041808204d20aec2a509a217bc535405380c6014a0adc5350195053e118857c8293090c04140cd970a16445c34005800a03320a1c005033d00060028000827f0014518413d800a227a026c005009904de002813e826b00144a640ad800a02b2089c00507d1034600280d0822300140d6410d800a1e5a081c00504e503d600283fe81db00142c240eb800a056a074c0050d6d038600281ea81bf00140ec40d3800a2c22065c0051fa503260028f4e8183001446e40bb800a044a053c0051ae90246002851c810700140704081800a22aa03ec0051399019e00288a480a700140534039800a269a01ac005143100ce0028970805700145244027829e210a010c31b1cdd007e002800d01c1004e01080bd002e288c00984870c85004e01080bd007a004c15988008027001401080bd007a004c0d58027096a10b4213801f062e3ee40f5401f802e057c010803d002606ac33d898904be007c27982b10629009e0028021007206ac08140218056009c249848f01a6267400b815f0056009c249848f0182020411d814306ee048c115802105660aac21480330196288a019c005088e338c0d6867b07f500ae0138493091e030404180810286005c01581a70f1210a40af82e704c200cc1fe8445144600141c981ea8067001418482cb035900ae0138493091e08ec01582b1004e124c247823b0056009c247876880570304041808102860ddc00b81ab05ce098421182c7021a0c5c0af867b0ac5009e00b86428043005c790831d028601aa004c0db02790016134807d01ea0084004802b032a001468c83bb04ce028c1478e430066148405d400584d20084002826300fa03d4010800907d6345c01380db128a01f4010800901ea377c01a85130a12009c015828f03ae36cc2d18e4301be16242c5842d0076044421d80ed05aa05f2013c07d001203d4742402180a6009c1318021053d014e033802700a60244359406784d2019a048c1490bca112c01382cc80cf014c75d4055991633d2028c0550979009e013805303bd008603e800901ea083410580210972019a013c02701220c2403e800901ea0fc41f58ddf1a2e12441de893b00a2018c074888e804f02444c38b810122261c029807d001203d464589910bca009c1f580c91a0e15dc1e483a1049a08e401f40c98122261c184807d001203d413b8f2116f21fec06a40a18d7e31da048c091127a014c134806f06321fa2048c053012209a457d838a812301bc4cb809100a61fbc03e80a10af224ec0ae855b04361a0451a83451405028604880530fde1d0a048c0530fde3a84373899680ab18ac2f0405383621674029868d01421fa2029c053030601f400480f502660fac0488054814319f4131823c80a719f403e833301ea00241f58053037e12fc02a40538cfa01f4199850d15ca02841e38052812f0b6444c4089866e083a03eca23000a09a40d0802b033a002407a8a09069e078c02e83550c5e3c5c0c98899039e30cc4bb81e70e122914339807d147202243e980c911a603ac09b8135012d079e04481cf1132064c0f183551e2e03d4004819d0c5e0684015894314120d3c51c8a3d02760a1403e81e71489064e0d081e300ba064c4a184fb14120d5478b8513148a17dc03e41e3928a06820e7c2db034309a40378f1b03f22dda0cec19d0056288a0cec00919b6078a0c9c68d141905ce06d81d0817703d42c38c331d3a310202ac1e300130024037819d017603d402a8173006a09a468c8c3b026230c4621862b188105ce0048169871a01c202ac055001300240028168803f0fec1848374801309a4004816905be007c0fe817309f624ec501827f0cde1f5c2a480b282e702ec51a401f84d2007a090c07f0786073a00fc121144605a400485f90a0e143410181730176025405f8a2f146a007c501412182d20c6418b81211e7609dc158803d0476070403c4121801205a418c83170176048428d82c904f20aa41018af31c061a72090c319062e384c158899100fe035462640ab9506083a004c39d04d205a4004823f058a0c64055807f056102ae0908169001208ec11f82c507760cbc05d80d504c601dc626400981760eec0b480f5047e09a4090834106322e3c51a893b1f1236e481b80d51322352c0cd8193034202e4055901905d6002211fc1df02d1007e00f88f0847b41046aa423581b61542115c0870181087e1498b44843318ac098421185263bb2104c40d0f6d046608c8bd306ca2de20e7c8e5054106ae104859f039e06aa107c1f916f108260038f21052e288a0aac2b901fe0d6411a815483ef105405a41e781ea2222029c02b00a5076e012822a839f009423141b181ea38fa00dc4b30035069e03f821882bb03d42d2412181ea220208dc44f1cb9034e149890280f318c4370407383b606c200dc4c105ed005e00d807302ba08f411f80250aaa1594037824903a601e400b841b1de2069c76b4079804a01bc11f801b01a601e40ae81d300e608f407a84f71fd2069c09040d382ba006c012806f03a615942aa823f047a01cc07a81cf023613ac14e80d30241046e012801706423bc40d3827080e70094037811b02ba001c2aa8565078223544c88a2100e5046e07a811b01c1074e09788648237009407a81211c6e36ac08d41cf800e0aac00d41a7838a)) (q (ReplayFast.packedGroup 6 0x2de208cc3010606051200ec25f05523d742168ecf1cde2bac717801d084e071468d8fc6822313140bc8f46820b034c00880e881fb173c2fa40f7804603860f680c10812012206dc06f064e0c9407f80fd02da094c0a981d0819f01bc01281d70cbe099c7428136818f01bc051803703ae0ebc00680d300c21dec1b340c382fa229a05ac2df0046020c088830306020ba432e8f7d01ee21d2059c1ff181101064a1804112750286111822d1a6e005a047c25f002d022e1848036806701bc44880b31276018c1808b76802f242400b81ab12ea21740418017016a018c0478081061e0c341b58967035619fc0198fd512b200dc041896d01160bfc3c68f3912dd022e01b808b117d023e17789590106005c0198ffe8117022c08c4017802e25ca019c017003e25ca00bc1f712ca031c0198671011e217405a8307206625b47dc8393014221742f480cb010635544ac831506a6174421b8017018604bc12d40c392b202d40f0842d019e0ac420c88bf0186059c4b740c3872609bc31f80c30809033e1c9843703d239ec13e81a5026e051c16b40178cba03d44dc8411038a06f400b83630726197471e896f0ad622fc20981371f8225d430580cf08bd005e32b8017025a0aa40828b7902be0cc42ff40c7806602d4204896a811f379401985010bd23344634408b92ea0d2445f401b804a004400d8125006e034c3738cc104820b442e1885e80b304dc1038246803704ac008813501a637145a6819502de1d7c0f4864d045a08cc1044011803600441d940498a560cea00ec0830326071c7174011826a007400680831f5e3c947be80a5004a0424024801100b20a242ed808a80b33db400e404983122c8a00ec0a5026a3df47d7800d0106006c012801d168a01245918ccf0ada00f40fd86330ef23fcc7704049810606ac01280110c6600f4122814b0082250a00ec0a5026a04247be800d010600940978421003a016411c825d02220e5c49f8048803b029409781351efa3ebc00680830a161444012822f0022090400e8833079605d2045c1091eda09d41708288809306ac024801b04be3df40528025164600440458239072e0382045c2450296250a024c01b0765007600d83b301063df42858d1d0f9e335c12e8a99003a08d200dc3af026e006c024808f018d0126012884b06c9006e159803b0a220ebc09b801b1efa00942ac81990096012473d800d0106036c0b98111029e022a00dc01b1c6e0f040414145910e211c45686df10f90046008808282832de42d9813b96f62e245b6832b170d01460288f88820714040f940dd83e6253a039c023015200dc09682df014900d600b8d168047280c08181410046005c0bd80dd006e221471c806301420c4401a8a1d14123ee4509813b00e61a8c35581ef066a285201ac1ab00690376011817b01ba018c44240dd81ba028417e8fb9028903760a0817f01b6028c504801703a60a1c1d98397010634b406e858e828b00d400b82df1efa282400e828704721d5406341419406239c1df8a08814f05040a282d70a99003e00780a6832b08b40414035806a008c50d817b0206280c442903314263f2c04141939c36020a0c3c123006e3bb422d8060830314440cb84d31b7d05ee4968041125505c630f803682bb39ec01b41519646020a034c36d00d104d61558cc1006d03e6096803681bf08e401b40d99a6e01f2063c2af02e200da05ec2b1006d02de0068602814b0a8c15980368073036416b8580806f00dc01c40a1808e2dda040cb77008e01ba01bc0b701be02042018955018e15bc01b89a9132e02944d180a1133a005c0d1833507d626ac1f389a50cda182c24888c903ba059c1ae897b017a0a1c1868fff0a8a1ad2040c0371352028433f80df132e267405b83c7078a269404087250e4e1bac35286d70d9a03e44d181a304da26ac16f830d0cda182c43389c912f6244c1a985d305862e441ab8955022e15ac06e855f06d6060207cc0b701be020439386cd132e3f2c7dc895512260dbc4bd408181be26741e289a5077a00dc4d48997035626ac6d380808143265c4ce83bf002e26744cb80df066a269401b89a9034626ac4c78675119206cc0b383bd0141029623a81cd1b3900de01b80b681030efc464403781be265c2f4808107263ee41d98867062a00da050c35f002e0f9c1f5903f08fa025470886d28103268c4339033122501ae19483490559013e0068090806f011c01b82cf122500de02382e5008e21cc17d891a8057011c0128603046e00dc14981710142013c2c8802b085a1d540d78fb9017500de1d88389004a08dc301804713520abc01b8c5917aa1f7c0a88080806f01ac01b8bdf17ba16442558b60806f01ac7ca8037070e1bfc39080a518da31dc0a8859108aa04d401540a5806e0e1c37d86890dfe1c843a38b270b8e05742d485ab10aa16442c68595161a054456a835701f6072c22a406b9f2a31a462d8bdb18ea02945868f7902a20dec07c85a708660d9c522404f97b60a9463a4047986601ac5e88037004a310426b83870df21c140bd8ba300e219240278c01186a30c402383f307560acc06f417b804a01ac6208c3317a2310c1538c3080d730cc012819309ae0dfc37f86fd0e8e33b40358c43030e30c2035c03b00d6013c147855918760a4c1b28295063a33040bd842b035e1dec35a81308327) (ReplayFast.packedGroup 6 0x1d5475e8147127d005601280030056023c0998041011600144c488f51132024c00581ff0d8a02644e380630c562e22001c0a3005600940018149002a01fc3038151011a01ac00b85f901f22da409582a0802f005431a8002802b00ac00180170bf2007400f8015007a04845b44015803e0074015801703b617a4011814900060b7c0128241005a054c046809b16f2314c62a8c451806062c5d28c25002a060c5b581f100861bcc2d78c4b0c121be43758aff03920404314817700f6118200fc01d0056005c2858003004a0544264803d00110076015801703b617a401181490006020c00e801f0476036c1d280e1005d007e00b80410056076c2f48149004a0904032815b032e169c00f827b0275007e5bc839f18a9007603b881e802f07d40a4801f00060c5c00b8083004a021c03380c5003a08ec00980f7015a2de462281c10062014200ec0030056052400f8317002e0094120806b01060c5c7098023022e13ec03380df03820a8402f8789127e007444c8b791362056200fc02b00460b7c27d81fd001e3c5c0208113116a0872001c02b0292000c03081f50bf601a2001c0290056000c05e81490c8a0c5c069809f014e0b2401c80250862392c2d6811500d60902001c02b009217ec0018061003e01a601585111d9e059c09e81b502a901260fa8003800600a6068802b017a01dc288850b0bf20094216800501aa3b4c0da821302d5000e18b802b019e010478b80250fda008c1a782df09f610c423e80ed0de21bcc35e82210006047413d40038d5a2f4c0058c45009200a4001816301f6064407181b880932f4c1c28c4480570094024802b00f20eec01d8069008e023c3af80410ab20a3c3268135025e1edc075815c80f300ac1dd810700560eec01280790ab2010469286371f2a08dc10b862b094e1d64380837f021d00ae034802b0775030e7588ea907dd02c6061804080a7014c0204069804a01e202bc11b0161012602480250002180a024c02500ad00261498008806f0a4c0344017802e012401b4005800a00da099c243026600da096c12d002d05ae0c0801680370a4c00d41698526061a063c293018d00e601b8039002d0486149812082cf0a4c79840898526022200fc243003d0586591801682bf090c0b0803682ab0a4c0aa41438286005a073c29301cd042e149810a82a7005c1498244829f090c179414d84860a0a0a2c293034d04f62698016825f090c0c24129848618e2093c243062504963e4803681a3090c0688036821b090c086411f895e00da088c2430a89041e149836481eb090c07a40eb85261bd206ec293020d036e2c1801681ab198c01b40cf9c2e00da066c24316c503260b58036818b108400b40c184863ed205ac293078502b66e3801681530a4c6e2409f84f200da04dc253002d021e093803681070aa401b4077861600da035c22f002d019e097803680cb08b400b40578002008c04180410776011c03981c300ae09441168d250672149202bc1d70082020c16983d90c9201c412c80b480a7014c0334051810e015a013c0a90045000603c834b004e0c7404d8079146a009c000804106d60db4186825f0bce0142000c079146a026c12f800105260c54020809b00f201440328077208d009e013806b00f2123c511406b8136009c0d5836b00f20004149824f00820c5412f84f3132231a45c080c901b9009e04d836d00f200041498a35013e0c340208027168a014476a84a2804f01e451a813f00020a4c013814d00d6033204fc079000228d404f813d18a1027e1a488f0804f2e1c6358c5317ba0d24013409b800201e404d831d146a008c1a2884b041d026e04f81ab0135027e0fa8000813701e409f80010526231404f407987760004149828100f2075c04d810b019d026e1b5809b085e066c218409b8a3e153419f836d06d6097c1208f2f04c901e61dd800105260d941dd816907760a041b6836b00020904149806108d20b2479882c701b501a610a859880cb026c12a825700d1015e6298c170aae3122024c277045a01e40e2876a80030004020400b824a3132000c0010016362c12f836d0092099c01b89871b16075c14782b109ba3d1c0888327083a0ec2024c0010016362c0b482408017028c00040059c9e0ac2000c037000a0aa4005823b000212f4785895d00a217842d7852f1f1900760f680d50182102402f8048801700dc00282a9001612f47c4877d12ba0adc2f0400b806e002c12f830900ca1ef472381c7080a02b2005c005006e090403f82a90106002c2f481ab1daa1d7400e802f988a2de40f28c548017001401b8241007a01fc1548317028a0ad4383802f0026002a017c057188a31541a88c24800b00dc002823b000212f465d80510bc23e34010c60f0a75007613d80cd0181002e13d80eb17090016002800b16f1001601b802f056209040108083018a0b140028ad31daa0072062cf8d1f3a014479f877c804300dc158825f061e0c2400b809b0251002e01b82b1170e2e145c08b6f17122dcc2f6862b0a4e135425384ff0ea61d643ad870b018a1a7c3748b7f0016090c041835f061200841a6400b8a4e005c11482270e2e097c005811f004504a66dc80510bc2004c0948c0d111a07fc43b4129825217b445640f78106160c07b41459f46020a099c1a9010504b66d081328227044c1b4412586e2))) (q (q (ReplayFast.packedGroup 5 0x226c373809d0082042410289890422087c098824115e203ba006c041001e023c0068003002a00ac0088025076604440b2890d009a17c41cb8a45050e037a006c003004a0032007c003001e011c01580111a31003e00780130029003e007802b00060044012800d0046010403982ed03860c040a58303024a35aa007c0150056000c0088025001e008c0208149026a058413785c3001a0bb40928118801b30cc51d800c802b000c0524013800600ac09a8011004a008c0138105029231046188c3301520d1451d8065146e1dda006cc311882310c3158020800700ac001800d0056004c065800300ba0b7c27d8025002a045c01d85590582023c02c828f03ae010438781070442022c36086bb003a1a9c34d86c90576055c09c8045044a025412082f5014201f200ac02b002604dc0638013000600ac0458041017a09bc27d82df00ba088435d86c90daa005c0388095004a005404780d303ae0a444c4801d0d821a6c09b83af0fb210c43aa82bb01e20f84112865d00da011405d81ff1c81005e001808f05be00941208223036e03640224013800600ac0068012802b057c047401380060dac04780250fda005400b8019047600f403f80e70216037405a814f0b261ee4245801307e60634397833d06c1006600b868f0006010400a8019011e00ac16f84fb004a0904111808d0f72411c066805301e606ec69b86711e42018c365818f11421d842e080fc8033005400b802b0006023c0128145048202343dc904700821a3c44c80cd00c6075200bc0250056000c00a8083003208ec00b8201015e01fc01e808f02660104045801301be007400f806316ca03941cd84df05e201140ff8c0a803f007c0318b81170e2e2410c8b78803f06ec0598044803b353c4548c0f180618ac60840178056000c04781330082022c00b4019802a03e40128003048200ac0478133002a010404580d301960dac27d808700ce005c7e0801907e210a407a826b127d0066041811705be01d408f8eb3028203cc029818f0ce215bc00c82bb00c6015a00cc8a310e6353c26188a0802f005c0ff89c2802f025c5b84015802a000c015806101a6032c1b5836d011e1a3c16382c9002e08ec1b9801302ce007475488650172006200ec42d022a030a00cc43113fe05a200bc02b004a090401f8037029a049c06b8327021a03fa00ac02b0006023c04580d301960dac00a805b0c8a04a46b880c9017e022c00c8431000a05c418f86550229005605e8015002e21940578f5d0eaa0e0c6964017802a08ec0158003017a022c069802502460a445ad89890fb500560158003011e00540128241007e04cc05e808b085a) (ReplayFast.packedGroup 3 0x1fc01e8121200a0022006c0070002000c04881ab009e0014051814901d2090404d80650112060c01a86228017001c0008003012206ac02780050146008c51a834500162242002c0070002000c027814901d202440d58005001a01fc120809b00d601940c18623025a288a006c0070002000c0488077009e052400680070002000c04881ab009e028c0a480e90482026c03281830c4600d403280030155003611d8142800b001c0008003012201dc0278149000a01940a140038056000c008800f001a011c04780b103ae04dc052803b0332012c060826b0099003600a800d000600ac00d8105001e0044012808f1982)) (q (ReplayFast.packedGroup 1 0x2447cb800707ea0214047900d00a9001e09f8091008202040818c3e800b000405b8003004600cc000c0070002000c04885f9009e00145b4800b001a) (ReplayFast.packedGroup 0 0x82000c0378001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26087 : (runProg 6 (evenMask 217) (s26087,get4 s26087 0) p26087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26087 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4767,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z925,(R (R Z5708 u36 36) u38 38),Z925,Z925⟩,⟨(R Z2025 u104 104),(R (R Z7176 u18 18) u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u65 Z221 65),(R (R Z5002 u36 36) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1271,(R (R Z6103 u18 18) u82 82),Z1271,Z1271⟩,⟨(R (R (R Z2369 u38 38) u42 42) u48 48),(R Z7424 u98 98),(R (R (R Z2369 u38 38) u42 42) u48 48),(R (R (R Z2369 u38 38) u42 42) u48 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5188 u48 48) u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1411,(R Z6332 u108 108),Z1411,Z1411⟩,Z2665,Z3639⟩,⟨⟨Z676,(R Z5522 u36 36),Z676,Z676⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z6759 u18 18) u82 82) u108 108),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z2850 127),Z4008⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4859 u36 36) u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z5752,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u106 Z2116 106),(R (R (R Z7201 u18 18) u82 82) u122 122),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z5043 u48 48) u76 76) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1300,(R (R Z6186 u18 18) u82 82),Z1300,Z1300⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7649 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3420⟩,⟨⟨(R Z485 u42 42),(R Z5247 u84 84),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1470,(R Z6500 u94 94),Z1470,Z1470⟩,Z2700,Z3729⟩,⟨⟨Z712,(R (R Z5562 u48 48) u112 112),Z712,Z712⟩,⟨Z1809,(R (R Z6904 u18 18) u82 82),Z1809,Z1809⟩,(R u88 Z2900 88),(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4910 u76 76),Z88,Z88⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R (R Z5807 u38 38) u48 48) u112 112),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2231,(R (R Z7236 u18 18) u82 82),Z2231,Z2231⟩,(R Z3227 u94 94)⟩,⟨⟨Z295,Z5103,Z295,Z295⟩,⟨Z1364,(R (R Z6212 u18 18) u82 82),Z1364,Z1364⟩,(R u113 Z2534 113),Z3514⟩,⟨⟨(R u79 Z550 79),(R (R Z5276 u36 36) u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z6588,Z1510,Z1510⟩,Z2755,Z3814⟩,⟨⟨(R u79 Z745 79),(R Z5615 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1894 u38 38),Z6979,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2978,Z4524⟩⟩,⟨⟨⟨Z153,(R Z4968 u76 76),Z153,Z153⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5871 u48 48) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2319,(R (R (R Z7260 u18 18) u82 82) u108 108),Z2319,Z2319⟩,(R u127 Z3259 127)⟩,⟨⟨Z353,Z5137,Z353,Z353⟩,⟨Z1395,(R (R (R Z6232 u18 18) u82 82) u122 122),Z1395,Z1395⟩,(R u49 Z2597 49),Z3593⟩,⟨⟨Z618,(R (R Z5464 u36 36) u38 38),Z618,Z618⟩,⟨(R Z1627 u24 24),Z6691,(R Z1627 u24 24),(R Z1627 u24 24)⟩,Z2796,Z3860⟩,⟨⟨(R u15 Z763 15),Z5662,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,(R Z7058 u98 98),Z1959,Z1959⟩,(R u127 Z3061 127),(R (R Z4694 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4809 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z962,(R (R (R Z5721 u38 38) u48 48) u112 112),Z962,Z962⟩,⟨(R u40 Z2040 40),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3124⟩,⟨⟨(R u65 Z232 65),(R Z5011 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1282,Z6120,Z1282,Z1282⟩,⟨(R u106 Z2381 106),(R Z7436 u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3320⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5218 u48 48) u84 84) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,(R Z6412 u98 98),Z1421,Z1421⟩,Z2679,Z3661⟩,⟨⟨Z690,Z5531,Z690,Z690⟩,⟨Z1765,(R (R (R Z6763 u18 18) u82 82) u122 122),Z1765,Z1765⟩,Z2860,(R (R (R Z4108 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4867 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R (R Z5760 u36 36) u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2169 106),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3194⟩,⟨⟨Z277,(R (R (R Z5053 u48 48) u76 76) u112 112),Z277,Z277⟩,⟨Z1317,(R (R (R Z6191 u18 18) u82 82) u94 94),Z1317,Z1317⟩,⟨(R u49 Z2514 49),(R Z7679 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨Z502,(R Z5257 u84 84),Z502,Z502⟩,⟨Z1492,(R (R Z6532 u94 94) u122 122),Z1492,Z1492⟩,(R u49 Z2719 49),Z3739⟩,⟨⟨(R Z720 u94 94),(R (R Z5582 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1814,(R (R Z6908 u18 18) u82 82),Z1814,Z1814⟩,(R u49 Z2914 49),(R (R Z4406 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4920 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1151 u24 24),(R Z5814 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2238 u108 108),(R (R (R Z7240 u18 18) u82 82) u94 94),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z5111 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1371,(R (R Z6218 u18 18) u82 82),Z1371,Z1371⟩,(R u113 Z2538 113),Z3536⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1519,(R Z6628 u122 122),Z1519,Z1519⟩,(R (R Z2778 u22 22) u38 38),Z3827⟩,⟨⟨(R u79 Z749 79),(R (R Z5639 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1901,(R Z6992 u98 98),Z1901,Z1901⟩,(R Z2990 u42 42),Z4544⟩⟩,⟨⟨⟨Z180,(R Z4977 u76 76),Z180,Z180⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5962 u18 18) u82 82),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2329,(R (R (R Z7284 u18 18) u82 82) u108 108),Z2329,Z2329⟩,Z3264⟩,⟨⟨(R u40 Z366 40),Z5145,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1399,(R Z6252 u94 94),Z1399,Z1399⟩,(R u113 Z2622 113),Z3604⟩,⟨⟨(R u15 Z634 15),(R Z5478 u38 38),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z6706 u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2800,Z3868⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5676 u38 38) u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z7096 u94 94),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,Z3071,(R (R Z4714 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4829 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R (R Z5728 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R (R (R Z7187 u18 18) u82 82) u122 122),Z2083,Z2083⟩,(R u127 Z3151 127)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1287,Z6159,Z1287,Z1287⟩,⟨(R u106 Z2392 106),(R (R Z7587 u94 94) u122 122),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3327⟩,⟨⟨(R u65 Z449 65),(R (R Z5226 u38 38) u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6444,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2687,Z3690⟩,⟨⟨Z695,Z5540,Z695,Z695⟩,⟨(R Z1789 u36 36),(R Z6817 u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u40 Z2871 40),Z4146⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4890 u48 48) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5783 u36 36) u48 48) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R Z7227 u18 18) u82 82) u94 94),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,Z3199⟩,⟨⟨(R u86 Z285 86),(R Z5062 u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z6196 u18 18) u82 82) u98 98),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2525 113),Z7685,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3460⟩,⟨⟨(R Z506 u76 76),(R Z5266 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1496 u94 94),(R (R Z6552 u98 98) u108 108),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u113 Z2733 113),Z3763⟩,⟨⟨(R u15 Z726 15),(R (R Z5594 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6915 u18 18) u82 82),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R u49 Z2930 49),(R (R Z4456 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1156 88),(R (R Z5833 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z7245 u18 18) u82 82) u94 94),(R (R (R Z2263 u36 36) u42 42) u48 48),(R (R (R Z2263 u36 36) u42 42) u48 48)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5123 u48 48) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,(R (R Z6223 u18 18) u82 82),Z1381,Z1381⟩,(R u49 Z2543 49),Z3557⟩,⟨⟨Z581,(R (R (R Z5309 u48 48) u84 84) u112 112),Z581,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6668,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2787,Z3832⟩,⟨⟨(R u79 Z753 79),(R (R Z5649 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1911,(R (R Z7041 u18 18) u82 82),Z1911,Z1911⟩,(R u63 Z3025 63),(R Z4592 u38 38)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4982 u38 38) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1236,(R (R Z6034 u18 18) u82 82),Z1236,Z1236⟩,⟨Z2341,(R (R (R Z7289 u18 18) u82 82) u122 122),Z2341,Z2341⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1403,(R Z6276 u108 108),Z1403,Z1403⟩,(R u113 Z2633 113),Z3616⟩,⟨⟨(R u79 Z648 79),(R (R Z5503 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6748 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u63 Z2826 63),Z3880⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5686,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1976 u98 98) u104 104),Z7116,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,Z3087,Z4731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4849 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z980,(R (R Z5747 u48 48) u112 112),Z980,Z980⟩,⟨(R u106 Z2110 106),(R (R (R Z7192 u18 18) u82 82) u98 98),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R Z268 u22 22),(R (R (R (R Z5025 u38 38) u48 48) u76 76) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1292,(R (R Z6174 u18 18) u82 82),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7640 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3380⟩,⟨⟨Z471,(R (R Z5238 u38 38) u84 84),Z471,Z471⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z6474 u108 108),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R Z2696 u84 84),Z3704⟩,⟨⟨Z704,(R Z5548 u36 36),Z704,Z704⟩,⟨Z1799,(R Z6873 u122 122),Z1799,Z1799⟩,Z2886,Z4186⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4900 u48 48) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R (R (R Z5792 u38 38) u48 48) u112 112),Z1075,Z1075⟩,⟨Z2214,(R (R Z7232 u18 18) u82 82),Z2214,Z2214⟩,Z3217⟩,⟨⟨(R u86 Z290 86),(R Z5071 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1355,(R (R Z6203 u18 18) u82 82),Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R (R Z7731 u94 94) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467⟩,⟨⟨(R u15 Z518 15),(R (R Z5272 u36 36) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1503,Z6579,Z1503,Z1503⟩,(R u113 Z2744 113),Z3799⟩,⟨⟨(R u15 Z741 15),Z5606,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6934,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u113 Z2955 113),(R (R Z4498 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4935 u76 76) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1165 88),(R (R Z5859 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2295,(R (R (R (R Z7252 u18 18) u82 82) u98 98) u108 108),Z2295,Z2295⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z343 79),Z5130,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1390,(R (R Z6227 u18 18) u82 82),Z1390,Z1390⟩,(R u49 Z2549 49),Z3577⟩,⟨⟨Z588,(R (R Z5439 u48 48) u112 112),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6679 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u86 Z2792 86),Z3848⟩,⟨⟨Z758,Z5658,Z758,Z758⟩,⟨Z1920,(R (R (R Z7048 u18 18) u82 82) u108 108),Z1920,Z1920⟩,(R u127 Z3050 127),(R (R Z4634 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4991 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1264,Z6054,Z1264,Z1264⟩,⟨Z2345,Z7294,Z2345,Z2345⟩,(R u127 Z3292 127)⟩,⟨⟨Z406,(R Z5163 u38 38),Z406,Z406⟩,⟨Z1407,Z6302,Z1407,Z1407⟩,Z2645,Z3632⟩,⟨⟨(R u79 Z659 79),(R Z5511 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z2841 127),Z3886⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5702 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R Z7128 u98 98),Z2016,Z2016⟩,Z3106,Z4756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4774 u36 36) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,(R (R (R Z5713 u36 36) u48 48) u112 112),Z926,Z926⟩,⟨(R Z2027 u104 104),(R (R (R Z7177 u18 18) u82 82) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R (R Z3121 u108 108) u122 122)⟩,⟨⟨(R u65 Z225 65),(R (R Z5003 u38 38) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1273,(R (R Z6104 u18 18) u82 82),Z1273,Z1273⟩,⟨(R (R (R Z2374 u38 38) u42 42) u48 48),Z7426,(R (R (R Z2374 u38 38) u42 42) u48 48),(R (R (R Z2374 u38 38) u42 42) u48 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u1 Z426 1),(R (R Z5189 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1412,Z6336,Z1412,Z1412⟩,(R Z2668 u36 36),Z3641⟩,⟨⟨Z682,(R Z5523 u38 38),Z682,Z682⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6760 u18 18) u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u127 Z2852 127),(R (R Z4034 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4863 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R (R Z5757 u36 36) u38 38) u48 48) u112 112),Z1023,Z1023⟩,⟨(R u106 Z2119 106),(R (R Z7215 u18 18) u82 82),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3175⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1301,(R (R Z6188 u18 18) u82 82),Z1301,Z1301⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7650 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3433⟩,⟨⟨Z491,(R (R Z5248 u36 36) u84 84),Z491,Z491⟩,⟨Z1471,(R Z6512 u94 94),Z1471,Z1471⟩,(R u49 Z2701 49),Z3735⟩,⟨⟨Z715,(R (R Z5573 u48 48) u112 112),Z715,Z715⟩,⟨Z1811,(R (R Z6905 u18 18) u82 82),Z1811,Z1811⟩,(R u88 Z2903 88),(R (R Z4356 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4911 u36 36) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,(R (R (R Z5811 u38 38) u48 48) u112 112),Z1129,Z1129⟩,⟨Z2235,(R (R (R Z7237 u18 18) u82 82) u122 122),Z2235,Z2235⟩,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨Z300,Z5104,Z300,Z300⟩,⟨Z1366,(R (R (R Z6214 u18 18) u82 82) u108 108),Z1366,Z1366⟩,(R u113 Z2535 113),Z3517⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5281 u38 38) u48 48) u84 84) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1512,(R Z6600 u122 122),Z1512,Z1512⟩,(R Z2775 u22 22),Z3816⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5621 u38 38) u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),Z6980,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z2986 u42 42),Z4534⟩⟩,⟨⟨⟨Z158,(R (R Z4969 u36 36) u76 76),Z158,Z158⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5872,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2326,(R (R (R Z7267 u18 18) u82 82) u108 108),Z2326,Z2326⟩,(R u127 Z3260 127)⟩,⟨⟨Z354,(R Z5138 u36 36),Z354,Z354⟩,⟨Z1396,Z6236,Z1396,Z1396⟩,(R u49 Z2598 49),Z3595⟩,⟨⟨(R u15 Z619 15),(R Z5468 u36 36),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1628 u24 24),Z6695,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u86 Z2797 86),Z3861⟩,⟨⟨(R u15 Z764 15),(R (R Z5663 u36 36) u38 38),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1960,Z7070,Z1960,Z1960⟩,(R u127 Z3062 127),(R (R Z4696 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4816 u36 36),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z964 u84 84),(R Z5722 u38 38),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R Z7184 u18 18) u82 82),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,(R Z6132 u98 98),Z1283,Z1283⟩,⟨Z2382,(R Z7567 u94 94),Z2382,Z2382⟩,Z3322⟩,⟨⟨(R u65 Z441 65),(R Z5222 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1424,Z6416,Z1424,Z1424⟩,Z2681,Z3663⟩,⟨⟨Z691,(R Z5532 u36 36),Z691,Z691⟩,⟨(R Z1786 u36 36),Z6776,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u40 Z2862 40),(R Z4122 u84 84)⟩⟩,⟨⟨⟨Z35,(R Z4870 u38 38),Z35,Z35⟩,⟨(R Z1048 u22 22),(R (R (R Z5764 u36 36) u48 48) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R Z7223 u18 18) u82 82),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,Z3195⟩,⟨⟨(R u86 Z281 86),(R Z5054 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z6192 u18 18) u82 82) u94 94),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R u49 Z2515 49),(R Z7680 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R u106 Z503 106),(R (R Z5258 u36 36) u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1493,(R Z6536 u98 98),Z1493,Z1493⟩,(R u113 Z2727 113),Z3741⟩,⟨⟨(R Z721 u94 94),(R (R Z5583 u48 48) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1815,(R (R Z6909 u18 18) u82 82),Z1815,Z1815⟩,(R u49 Z2917 49),Z4426⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4923 u76 76) u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1153 u24 24),(R Z5815 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2240 u108 108),(R (R (R Z7242 u18 18) u82 82) u94 94),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u15 Z320 15),Z5112,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R Z6219 u18 18) u82 82),Z1375,Z1375⟩,(R u113 Z2540 113),Z3539⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5303 u48 48) u84 84) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1521 u22 22),(R Z6656 u108 108),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R (R Z2779 u22 22) u38 38),Z3828⟩,⟨⟨(R u79 Z750 79),(R (R Z5643 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1905,(R Z6993 u98 98),Z1905,Z1905⟩,(R Z2991 u42 42),Z4550⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4979 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5963 u18 18) u82 82),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2330,(R (R (R Z7285 u18 18) u82 82) u108 108),Z2330,Z2330⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z374 u24 24),Z5146,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1400,(R Z6256 u98 98),Z1400,Z1400⟩,(R u113 Z2623 113),Z3613⟩,⟨⟨(R u79 Z645 79),(R (R Z5484 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),(R Z6712 u122 122),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z2806,Z3874⟩,⟨⟨(R u79 Z792 79),(R Z5677 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z7107 u94 94),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,Z3083,(R (R Z4716 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4834 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R (R Z5739 u48 48) u112 112),Z969,Z969⟩,⟨(R Z2104 u42 42),(R (R Z7189 u18 18) u82 82),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3152 127)⟩,⟨⟨Z244,(R (R Z5019 u36 36) u76 76),Z244,Z244⟩,⟨Z1288,(R Z6168 u122 122),Z1288,Z1288⟩,⟨(R u106 Z2393 106),(R (R Z7633 u94 94) u98 98),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3352⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1442 u84 84),(R Z6448 u122 122),(R Z1442 u84 84),(R Z1442 u84 84)⟩,Z2690,Z3691⟩,⟨⟨Z696,Z5541,Z696,Z696⟩,⟨Z1796,(R Z6818 u94 94),Z1796,Z1796⟩,(R u40 Z2873 40),(R (R Z4174 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4894 u48 48) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1057 86),(R (R (R Z5784 u36 36) u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,(R (R (R Z7228 u18 18) u82 82) u98 98),Z2189,Z2189⟩,Z3200⟩,⟨⟨(R u86 Z287 86),(R (R Z5063 u36 36) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z6198 u18 18) u82 82),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R u113 Z2526 113),(R Z7687 u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3462⟩,⟨⟨Z512,(R Z5267 u84 84),Z512,Z512⟩,⟨(R Z1497 u94 94),(R Z6556 u98 98),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u113 Z2738 113),Z3765⟩,⟨⟨(R u15 Z727 15),(R Z5598 u36 36),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z6916 u18 18) u82 82) u122 122),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,(R u49 Z2932 49),Z4470⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4928 u38 38) u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1159 88),(R (R Z5834 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z7246 u18 18) u82 82) u94 94),(R (R (R Z2264 u36 36) u42 42) u48 48),(R (R (R Z2264 u36 36) u42 42) u48 48)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z335 79),Z5127,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R (R Z6224 u18 18) u82 82),Z1382,Z1382⟩,(R u49 Z2544 49),Z3560⟩,⟨⟨Z583,(R Z5312 u84 84),Z583,Z583⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6672 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u86 Z2788 86),Z3842⟩,⟨⟨(R u79 Z754 79),Z5652,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1912,(R (R (R Z7042 u18 18) u82 82) u94 94),Z1912,Z1912⟩,(R u63 Z3037 63),(R (R (R Z4605 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4987 u48 48) u76 76) u112 112),Z194,Z194⟩,⟨Z1259,(R (R Z6035 u18 18) u82 82),Z1259,Z1259⟩,⟨Z2342,(R (R Z7290 u18 18) u82 82),Z2342,Z2342⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 Z393 88),(R Z5156 u36 36),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1404,Z6280,Z1404,Z1404⟩,(R u113 Z2634 113),Z3618⟩,⟨⟨(R u79 Z656 79),(R (R Z5504 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6749 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2834 127),Z3881⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5694 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,(R Z7117 u122 122),Z1977,Z1977⟩,Z3091,(R Z4733 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4850 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,(R (R Z5748 u48 48) u112 112),Z990,Z990⟩,⟨(R u106 Z2112 106),(R (R Z7194 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z269 u38 38),(R (R Z5026 u38 38) u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1294,(R (R Z6176 u18 18) u82 82),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7641 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨(R Z482 u42 42),(R (R (R Z5243 u48 48) u84 84) u112 112),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1447,Z6482,Z1447,Z1447⟩,(R Z2697 u84 84),Z3716⟩,⟨⟨Z706,(R Z5550 u36 36),Z706,Z706⟩,⟨Z1800,(R (R Z6884 u18 18) u82 82),Z1800,Z1800⟩,(R u88 Z2889 88),(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4904 u76 76) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5794 u38 38),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2215,(R (R (R Z7233 u18 18) u82 82) u108 108),Z2215,Z2215⟩,(R Z3224 u122 122)⟩,⟨⟨Z291,(R Z5072 u84 84),Z291,Z291⟩,⟨Z1361,(R (R Z6204 u18 18) u82 82),Z1361,Z1361⟩,(R u113 Z2531 113),Z3508⟩,⟨⟨(R u15 Z519 15),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1504,Z6580,Z1504,Z1504⟩,(R u113 Z2745 113),Z3810⟩,⟨⟨(R u79 Z742 79),Z5607,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z6936 u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,(R u113 Z2956 113),Z4502⟩⟩,⟨⟨⟨Z139,(R (R Z4936 u76 76) u84 84),Z139,Z139⟩,⟨Z1167,(R (R Z5864 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2300,(R (R (R Z7254 u18 18) u82 82) u98 98),Z2300,Z2300⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z5134 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1392,(R (R Z6228 u18 18) u82 82),Z1392,Z1392⟩,(R u113 Z2568 113),Z3579⟩,⟨⟨Z589,(R (R Z5450 u48 48) u112 112),Z589,Z589⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6684 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2793,Z3849⟩,⟨⟨(R u15 Z759 15),(R (R Z5659 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1922,(R (R Z7050 u18 18) u82 82),Z1922,Z1922⟩,(R u127 Z3051 127),(R (R Z4636 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1265,Z6080,Z1265,Z1265⟩,⟨Z2347,Z7299,Z2347,Z2347⟩,(R u127 Z3294 127)⟩,⟨⟨(R u1 Z408 1),(R Z5164 u38 38),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1408,(R Z6308 u94 94),Z1408,Z1408⟩,Z2647,Z3633⟩,⟨⟨(R u79 Z660 79),(R (R Z5517 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6754 u18 18) u82 82) u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2846 127),(R (R Z3959 u48 48) u112 112)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5704 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R Z7129 u98 98),Z2019,Z2019⟩,Z3115,Z4757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z960,(R Z5715 u36 36),Z960,Z960⟩,⟨(R Z2028 u104 104),(R (R (R Z7178 u18 18) u82 82) u98 98),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1274,Z6108,Z1274,Z1274⟩,⟨(R u106 Z2379 106),Z7431,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3317⟩,⟨⟨(R u65 Z434 65),Z5191,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R Z6348 u122 122),Z1413,Z1413⟩,(R Z2671 u36 36),Z3642⟩,⟨⟨Z688,(R (R Z5528 u48 48) u112 112),Z688,Z688⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6761 u18 18) u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2855,(R Z4066 u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4864 u36 36) u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1037,(R (R Z5758 u36 36) u38 38),Z1037,Z1037⟩,⟨Z2125,(R (R (R Z7216 u18 18) u82 82) u94 94),Z2125,Z2125⟩,Z3177⟩,⟨⟨Z275,(R (R (R Z5051 u48 48) u76 76) u112 112),Z275,Z275⟩,⟨Z1304,(R (R (R Z6189 u18 18) u82 82) u94 94),Z1304,Z1304⟩,⟨(R u49 Z2510 49),(R (R Z7651 u98 98) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3434⟩,⟨⟨(R u106 Z492 106),(R (R Z5249 u38 38) u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1490,(R Z6527 u94 94),Z1490,Z1490⟩,(R u49 Z2706 49),Z3737⟩,⟨⟨(R Z718 u94 94),(R (R Z5577 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1812,(R (R (R Z6906 u18 18) u82 82) u94 94),Z1812,Z1812⟩,(R Z2906 u104 104),Z4370⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,(R (R (R Z5812 u38 38) u48 48) u112 112),Z1142,Z1142⟩,⟨(R Z2236 u108 108),(R (R (R (R Z7238 u18 18) u82 82) u94 94) u98 98),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨(R u15 Z305 15),(R Z5105 u36 36),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1369,(R (R (R Z6215 u18 18) u82 82) u108 108),Z1369,Z1369⟩,(R u113 Z2536 113),Z3521⟩,⟨⟨(R u79 Z555 79),(R (R Z5283 u38 38) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1513,Z6608,Z1513,Z1513⟩,(R (R Z2776 u22 22) u38 38),Z3817⟩,⟨⟨(R u79 Z747 79),(R Z5623 u38 38),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1899,(R Z6981 u122 122),Z1899,Z1899⟩,(R Z2988 u42 42),(R (R Z4538 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4970 u38 38) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1216 88),(R (R Z5886 u18 18) u82 82),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2327,(R (R (R Z7271 u18 18) u82 82) u122 122),Z2327,Z2327⟩,(R u127 Z3261 127)⟩,⟨⟨(R u40 Z357 40),(R Z5139 u38 38),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1397,Z6243,Z1397,Z1397⟩,(R u49 Z2610 49),Z3596⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5469 u36 36) u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1629,(R Z6700 u122 122),Z1629,Z1629⟩,(R u86 Z2798 86),Z3863⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5668 u36 36) u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1970,(R Z7072 u98 98),Z1970,Z1970⟩,(R u127 Z3063 127),(R (R Z4710 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4822 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z965 u84 84),(R Z5723 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z7185 u18 18) u82 82),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5015 u36 36) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1285,Z6136,Z1285,Z1285⟩,⟨Z2383,(R Z7568 u98 98),Z2383,Z2383⟩,Z3324⟩,⟨⟨(R u65 Z446 65),(R Z5224 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,Z6420,Z1427,Z1427⟩,Z2684,Z3668⟩,⟨⟨Z692,(R Z5533 u38 38),Z692,Z692⟩,⟨(R Z1787 u36 36),Z6790,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u40 Z2865 40),Z4138⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4872 u38 38) u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z5775 u36 36) u48 48) u112 112),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R Z7224 u18 18) u82 82),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,Z3196⟩,⟨⟨Z282,(R Z5056 u76 76),Z282,Z282⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R (R Z6194 u18 18) u82 82) u98 98),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u49 Z2518 49),Z7683,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3456⟩,⟨⟨(R u106 Z504 106),(R (R Z5259 u38 38) u84 84),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1494 u94 94),(R Z6540 u98 98),(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u113 Z2731 113),Z3746⟩,⟨⟨(R Z722 u94 94),Z5585,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1817,(R (R (R Z6912 u18 18) u82 82) u108 108),Z1817,Z1817⟩,(R u49 Z2920 49),Z4450⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4924 u76 76) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1154 u24 24),(R (R Z5824 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2241,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),Z2241,Z2241⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z328 79),Z5114,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1376,(R (R Z6220 u18 18) u82 82),Z1376,Z1376⟩,Z2541,Z3540⟩,⟨⟨Z574,(R (R (R Z5307 u48 48) u84 84) u112 112),Z574,Z574⟩,⟨(R Z1522 u22 22),Z6660,(R Z1522 u22 22),(R Z1522 u22 22)⟩,Z2781,Z3830⟩,⟨⟨(R u79 Z751 79),(R (R Z5647 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1906,(R (R Z7037 u18 18) u82 82),Z1906,Z1906⟩,Z3018,(R (R (R Z4574 u36 36) u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4980 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5964 u18 18) u82 82),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2338,(R (R (R (R Z7286 u18 18) u82 82) u108 108) u122 122),Z2338,Z2338⟩,(R u63 Z3266 63)⟩,⟨⟨(R u88 Z382 88),Z5147,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1401,Z6264,Z1401,Z1401⟩,(R u113 Z2624 113),Z3614⟩,⟨⟨(R u79 Z646 79),(R (R Z5495 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1650 88),(R (R Z6714 u18 18) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u63 Z2814 63),Z3875⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5678 u38 38),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1974 u104 104),(R Z7108 u98 98),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3085,(R (R Z4718 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4838,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z978,(R (R Z5743 u48 48) u112 112),Z978,Z978⟩,⟨(R Z2107 u42 42),(R (R Z7190 u18 18) u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3153 127)⟩,⟨⟨Z247,(R (R Z5020 u36 36) u76 76),Z247,Z247⟩,⟨Z1289,(R (R Z6170 u18 18) u82 82),Z1289,Z1289⟩,⟨(R Z2398 u112 112),(R (R Z7638 u94 94) u108 108),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3372⟩,⟨⟨(R u65 Z452 65),(R Z5236 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6450 u94 94),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,Z2694,Z3697⟩,⟨⟨Z697,(R (R Z5542 u36 36) u38 38),Z697,Z697⟩,⟨Z1797,(R Z6819 u98 98),Z1797,Z1797⟩,(R u40 Z2876 40),(R (R Z4176 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4898 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5785 u36 36) u48 48) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2191,(R (R Z7229 u18 18) u82 82),Z2191,Z2191⟩,Z3201⟩,⟨⟨Z288,(R (R Z5064 u38 38) u84 84),Z288,Z288⟩,⟨Z1341,(R (R Z6200 u18 18) u82 82),Z1341,Z1341⟩,⟨(R u113 Z2527 113),(R (R Z7724 u94 94) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3463⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R Z6564 u98 98),Z1499,Z1499⟩,(R u113 Z2739 113),Z3773⟩,⟨⟨(R u15 Z732 15),(R Z5599 u38 38),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1867 u98 98) u104 104),Z6920,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,(R u113 Z2952 113),(R Z4478 u38 38)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4932 u76 76) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1161 88),(R (R Z5853 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2266 u36 36) u42 42),(R (R (R (R Z7247 u18 18) u82 82) u94 94) u122 122),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z340 79),(R Z5128 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1388,(R (R Z6225 u18 18) u82 82),Z1388,Z1388⟩,(R u49 Z2546 49),Z3572⟩,⟨⟨Z585,(R (R Z5427 u48 48) u112 112),Z585,Z585⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6676 u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u86 Z2789 86),Z3845⟩,⟨⟨(R u79 Z755 79),(R Z5653 u36 36),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1918,(R (R (R Z7043 u18 18) u82 82) u98 98),Z1918,Z1918⟩,(R u127 Z3045 127),(R (R (R Z4606 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4989 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1260,(R (R Z6036 u18 18) u82 82),Z1260,Z1260⟩,⟨Z2343,(R (R (R Z7291 u18 18) u82 82) u122 122),Z2343,Z2343⟩,(R u63 Z3273 63)⟩,⟨⟨(R u88 Z396 88),(R (R (R Z5161 u38 38) u48 48) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1405,(R Z6292 u122 122),Z1405,Z1405⟩,(R u113 Z2635 113),Z3619⟩,⟨⟨(R u79 Z657 79),(R (R Z5505 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6751 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2837 127),Z3882⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5699,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1978 40),(R (R Z7118 u94 94) u98 98),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z3093,(R (R Z4742 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4855 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z5749 u48 48) u112 112),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u106 Z2113 106),(R (R (R Z7197 u18 18) u82 82) u108 108),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5027 u38 38) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1295,(R (R Z6182 u18 18) u82 82),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7642 u94 94) u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417⟩,⟨⟨(R Z483 u42 42),(R Z5245 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1452,(R Z6490 u122 122),Z1452,Z1452⟩,(R Z2698 u84 84),Z3722⟩,⟨⟨Z708,(R (R (R Z5555 u38 38) u48 48) u112 112),Z708,Z708⟩,⟨Z1801,(R (R Z6901 u18 18) u82 82),Z1801,Z1801⟩,(R u88 Z2892 88),(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4908 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5803 u38 38) u48 48) u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2229,(R (R Z7234 u18 18) u82 82),Z2229,Z2229⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨(R u86 Z292 86),(R Z5092 u36 36),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1362,(R (R Z6210 u18 18) u82 82),Z1362,Z1362⟩,(R u113 Z2532 113),Z3510⟩,⟨⟨(R u15 Z530 15),(R (R Z5274 u36 36) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1506,(R Z6584 u108 108),Z1506,Z1506⟩,Z2750,Z3811⟩,⟨⟨(R u79 Z743 79),(R Z5611 u36 36),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,(R Z6972 u98 98),Z1871,Z1871⟩,(R u113 Z2958 113),Z4510⟩⟩,⟨⟨⟨Z141,(R (R (R Z4962 u48 48) u76 76) u112 112),Z141,Z141⟩,⟨Z1181,(R (R Z5869 u48 48) u112 112),Z1181,Z1181⟩,⟨Z2313,(R (R (R Z7255 u18 18) u82 82) u98 98),Z2313,Z2313⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z346 79),Z5135,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1393,(R (R (R Z6230 u18 18) u82 82) u122 122),Z1393,Z1393⟩,(R (R (R Z2593 u82 82) u98 98) u122 122),Z3589⟩,⟨⟨Z590,(R Z5454 u36 36),Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6686 u108 108) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u86 Z2794 86),Z3854⟩,⟨⟨(R u15 Z760 15),Z5660,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R Z7051 u18 18) u82 82),Z1923,Z1923⟩,(R u127 Z3056 127),(R (R Z4678 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5000 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,Z6091,Z1267,Z1267⟩,⟨Z2348,(R Z7333 u98 98),Z2348,Z2348⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z414 1),Z5171,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1409,(R Z6312 u98 98),Z1409,Z1409⟩,Z2652,Z3635⟩,⟨⟨Z669,Z5519,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6756 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2847 127),Z3994⟩,⟨⟨Z917,Z5706,Z917,Z917⟩,⟨Z2022,(R (R Z7173 u18 18) u82 82),Z2022,Z2022⟩,(R (R Z3118 u108 108) u122 122),(R Z4758 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4803 u36 36),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z961,(R Z5716 u36 36),Z961,Z961⟩,⟨Z2029,(R (R Z7180 u18 18) u82 82),Z2029,Z2029⟩,(R (R Z3123 u108 108) u122 122)⟩,⟨⟨(R u65 Z227 65),(R Z5010 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1280,Z6112,Z1280,Z1280⟩,⟨(R u106 Z2380 106),Z7432,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3318⟩,⟨⟨(R u65 Z437 65),Z5192,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1414,(R Z6408 u94 94),Z1414,Z1414⟩,Z2678,Z3644⟩,⟨⟨Z689,Z5529,Z689,Z689⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6762 u18 18) u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2859,(R (R (R Z4106 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4866 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),(R (R Z5759 u36 36) u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2135,(R (R (R Z7217 u18 18) u82 82) u98 98),Z2135,Z2135⟩,Z3188⟩,⟨⟨(R u86 Z276 86),(R (R (R Z5052 u48 48) u76 76) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1307,(R (R (R Z6190 u18 18) u82 82) u94 94),Z1307,Z1307⟩,⟨(R u49 Z2511 49),(R Z7662 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3437⟩,⟨⟨(R u106 Z495 106),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1491,(R Z6528 u94 94),Z1491,Z1491⟩,(R u49 Z2707 49),Z3738⟩,⟨⟨Z719,(R (R Z5581 u48 48) u112 112),Z719,Z719⟩,⟨Z1813,(R (R (R Z6907 u18 18) u82 82) u98 98),Z1813,Z1813⟩,Z2912,Z4378⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4919 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z5813 u38 38) u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2237 u108 108),(R (R (R Z7239 u18 18) u82 82) u94 94),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u15 Z308 15),(R Z5106 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1370,(R (R (R Z6216 u18 18) u82 82) u108 108),Z1370,Z1370⟩,(R u113 Z2537 113),Z3524⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5288 u48 48) u84 84) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6624,Z1516,Z1516⟩,(R (R Z2777 u22 22) u38 38),Z3823⟩,⟨⟨(R u79 Z748 79),(R Z5624 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1900,(R (R Z6982 u94 94) u98 98),Z1900,Z1900⟩,(R Z2989 u42 42),Z4542⟩⟩,⟨⟨⟨Z174,(R (R (R Z4975 u48 48) u76 76) u112 112),Z174,Z174⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5918,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2328,(R (R (R Z7278 u18 18) u82 82) u108 108),Z2328,Z2328⟩,(R u127 Z3263 127)⟩,⟨⟨(R u40 Z360 40),(R (R Z5144 u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1398,Z6244,Z1398,Z1398⟩,(R u113 Z2621 113),Z3603⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5477 u38 38) u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1630 u24 24),Z6703,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u86 Z2799 86),Z3866⟩,⟨⟨(R u79 Z786 79),(R Z5671 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1971 u98 98) u104 104),Z7095,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,Z3068,(R (R Z4712 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4828 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z966 u84 84),(R Z5724 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R Z7186 u18 18) u82 82),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5016 u36 36) u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1286,Z6148,Z1286,Z1286⟩,⟨(R u106 Z2391 106),(R Z7577 u122 122),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3326⟩,⟨⟨(R u65 Z447 65),(R (R Z5225 u36 36) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1433,Z6428,Z1433,Z1433⟩,Z2685,Z3670⟩,⟨⟨Z694,(R (R Z5538 u48 48) u112 112),Z694,Z694⟩,⟨(R Z1788 u36 36),Z6812,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2870,Z4142⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4874 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z5779 u36 36) u48 48) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R (R Z7226 u18 18) u82 82) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,Z3197⟩,⟨⟨(R u86 Z283 86),(R Z5061 u84 84),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R (R Z6195 u18 18) u82 82) u98 98),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R u49 Z2524 49),(R Z7684 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3458⟩,⟨⟨(R u106 Z505 106),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1495 u94 94),(R Z6548 u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u113 Z2732 113),Z3756⟩,⟨⟨(R Z723 u94 94),Z5587,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1854,(R (R Z6914 u18 18) u82 82),Z1854,Z1854⟩,(R u49 Z2921 49),(R (R Z4454 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4926 u76 76) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R Z5828 u48 48) u112 112),Z1155,Z1155⟩,⟨Z2252,(R (R (R Z7244 u18 18) u82 82) u94 94),Z2252,Z2252⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z331 79),Z5116,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1377,(R (R Z6222 u18 18) u82 82),Z1377,Z1377⟩,(R u49 Z2542 49),Z3553⟩,⟨⟨Z580,(R (R (R Z5308 u48 48) u84 84) u112 112),Z580,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6663,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u86 Z2783 86),Z3831⟩,⟨⟨(R u79 Z752 79),(R (R Z5648 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1907,(R (R Z7040 u18 18) u82 82),Z1907,Z1907⟩,(R u63 Z3024 63),(R (R (R Z4576 u36 36) u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4981 u36 36) u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,Z6019,Z1235,Z1235⟩,⟨Z2339,(R (R Z7287 u18 18) u82 82),Z2339,Z2339⟩,(R u63 Z3268 63)⟩,⟨⟨(R u88 Z385 88),(R (R Z5148 u36 36) u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1402,Z6272,Z1402,Z1402⟩,(R u113 Z2632 113),Z3615⟩,⟨⟨(R u79 Z647 79),(R (R Z5499 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u94 94),(R (R Z6731 u18 18) u82 82),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u63 Z2815 63),Z3879⟩,⟨⟨Z811,(R Z5679 u38 38),Z811,Z811⟩,⟨(R Z1975 u98 98),Z7115,(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3086,(R (R Z4720 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z979,Z5746,Z979,Z979⟩,⟨(R Z2108 u42 42),(R (R (R Z7191 u18 18) u82 82) u94 94),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3154 127)⟩,⟨⟨Z249,(R (R Z5021 u38 38) u76 76),Z249,Z249⟩,⟨Z1291,(R (R Z6172 u18 18) u82 82),Z1291,Z1291⟩,⟨Z2401,(R Z7639 u94 94),Z2401,Z2401⟩,Z3378⟩,⟨⟨Z459,(R (R Z5237 u36 36) u84 84),Z459,Z459⟩,⟨(R (R Z1445 u76 76) u84 84),Z6462,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2695 u84 84),Z3703⟩,⟨⟨Z702,(R (R (R Z5547 u36 36) u48 48) u112 112),Z702,Z702⟩,⟨Z1798,(R (R Z6829 u94 94) u98 98),Z1798,Z1798⟩,(R Z2881 u24 24),Z4178⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4899 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1059 86),(R Z5790 u38 38),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2193,(R (R Z7230 u18 18) u82 82),Z2193,Z2193⟩,Z3211⟩,⟨⟨(R u86 Z289 86),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1343,(R (R Z6202 u18 18) u82 82),Z1343,Z1343⟩,⟨(R u113 Z2529 113),(R (R (R Z7726 u94 94) u108 108) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R u15 Z517 15),(R (R Z5269 u36 36) u84 84),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1501,(R (R Z6568 u98 98) u122 122),Z1501,Z1501⟩,(R u113 Z2743 113),Z3794⟩,⟨⟨(R u15 Z735 15),(R (R Z5604 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6922 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u113 Z2953 113),Z4494⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1162 88),(R (R Z5857 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z7249 u18 18) u82 82) u98 98),(R (R (R Z2268 u36 36) u42 42) u48 48),(R (R (R Z2268 u36 36) u42 42) u48 48)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z341 79),(R Z5129 u38 38),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1389,(R (R Z6226 u18 18) u82 82),Z1389,Z1389⟩,(R u49 Z2547 49),Z3575⟩,⟨⟨Z586,(R Z5433 u36 36),Z586,Z586⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6678 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2790,Z3847⟩,⟨⟨(R u79 Z757 79),(R Z5654 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1919,(R (R Z7044 u18 18) u82 82),Z1919,Z1919⟩,(R u127 Z3049 127),(R (R (R Z4608 u38 38) u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4990 u76 76),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1262,Z6052,Z1262,Z1262⟩,⟨Z2344,(R (R (R Z7292 u18 18) u82 82) u122 122),Z2344,Z2344⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z401 u104 104),(R Z5162 u38 38),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1406,Z6300,Z1406,Z1406⟩,(R u113 Z2636 113),Z3620⟩,⟨⟨(R u79 Z658 79),Z5510,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6752 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2840 127),Z3885⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5700,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R (R Z7127 u94 94) u122 122),Z2015,Z2015⟩,Z3096,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z995 u24 24),Z5751,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z7199 u18 18) u82 82),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5032 u48 48) u76 76) u112 112),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1298,(R (R Z6184 u18 18) u82 82),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7647 u98 98) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3418⟩,⟨⟨(R Z484 u42 42),(R Z5246 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1455,(R (R Z6496 u94 94) u98 98),Z1455,Z1455⟩,(R Z2699 u84 84),Z3726⟩,⟨⟨Z710,(R Z5558 u38 38),Z710,Z710⟩,⟨Z1808,(R (R Z6902 u18 18) u82 82),Z1808,Z1808⟩,(R u88 Z2898 88),(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z4909 u76 76),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5804 u38 38),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2230,(R (R Z7235 u18 18) u82 82),Z2230,Z2230⟩,(R (R Z3226 u94 94) u122 122)⟩,⟨⟨(R u86 Z293 86),(R (R Z5098 u48 48) u112 112),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1363,(R (R Z6211 u18 18) u82 82),Z1363,Z1363⟩,(R u113 Z2533 113),Z3512⟩,⟨⟨(R u15 Z531 15),(R (R Z5275 u36 36) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z6587,Z1507,Z1507⟩,Z2753,Z3813⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5613 u36 36) u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1892 u38 38),(R Z6977 u108 108),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R Z2961 u122 122),(R Z4518 u38 38)⟩⟩,⟨⟨⟨Z147,(R Z4966 u76 76),Z147,Z147⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5870 u48 48) u112 112),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2318,(R (R (R (R Z7256 u18 18) u82 82) u98 98) u122 122),Z2318,Z2318⟩,(R u127 Z3258 127)⟩,⟨⟨Z349,Z5136,Z349,Z349⟩,⟨Z1394,(R (R (R Z6231 u18 18) u82 82) u122 122),Z1394,Z1394⟩,(R u49 Z2596 49),Z3591⟩,⟨⟨Z591,(R (R Z5460 u48 48) u112 112),Z591,Z591⟩,⟨Z1606,(R (R Z6688 u108 108) u122 122),Z1606,Z1606⟩,(R u86 Z2795 86),Z3858⟩,⟨⟨(R u15 Z761 15),Z5661,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1958,(R (R (R Z7052 u18 18) u82 82) u122 122),Z1958,Z1958⟩,(R u127 Z3057 127),(R (R Z4680 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5001 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1268,(R (R Z6102 u18 18) u82 82),Z1268,Z1268⟩,⟨Z2358,(R Z7423 u94 94),Z2358,Z2358⟩,(R u127 Z3297 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5187 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,Z6328,Z1410,Z1410⟩,Z2654,Z3637⟩,⟨⟨Z671,Z5521,Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6758 u18 18) u82 82),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R u127 Z2849 127),Z4006⟩,⟨⟨Z922,Z5707,Z922,Z922⟩,⟨(R Z2024 u104 104),(R (R Z7175 u18 18) u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3119 u122 122),(R (R Z4764 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26087 ok26087)
