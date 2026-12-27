import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s26623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 85771570872336) (lf 57349) (lf 57349)) (node (lf 57728185999397) (lf 117661435084876) (lf 57728185999397) (lf 57728185999397)) (node (lf 1089990970752647314) (lf 950280) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16577781943)) (node (node (lf 13758603403) (lf 1080976068271767576) (lf 13758603403) (lf 13758603403)) (node (lf 64324987412517) (lf 9932890132) (lf 64324987412517) (lf 64324987412517)) (node (lf 138003542139083) (lf 7969741127546529169444) (lf 138003542139083) (lf 138003542139083)) (lf 2105535)) (node (node (lf 3691192343) (lf 105558753935400) (lf 3691192343) (lf 3691192343)) (node (lf 136352328261812) (lf 1004418177570586674) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315693605) (lf 990883185271996454) (lf 7315693605) (lf 7315693605)) (lf 3309863)) (node (node (lf 1319067) (lf 864790090139303988) (lf 1319067) (lf 1319067)) (node (lf 1769673) (lf 111063493148746) (lf 1769673) (lf 1769673)) (node (lf 1135039063399416012) (lf 14764703812) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3244381))) (node (node (node (lf 1089541) (lf 112159850332176) (lf 1089541) (lf 1089541)) (node (lf 1053944578863022218) (lf 16912449620) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972254741) (lf 8117306064141126238228) (lf 48933972254741) (lf 48933972254741)) (lf 140754200477880)) (node (node (lf 9731956875) (lf 810733698323677212) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 122605479559188) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 111061680865316) (lf 68725718605901) (lf 68725718605901)) (lf 8658034753)) (node (node (lf 84628054252200188107210772) (lf 1135019264605519912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581247) (lf 1826884) (lf 1581247) (lf 1581247)) (node (lf 1108016365720617126) (lf 108863597101106) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3522871)) (node (node (lf 4362346525) (lf 138550545711156) (lf 4362346525) (lf 4362346525)) (node (lf 8043708269824413548682) (lf 1062970471157170268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040714415) (lf 14093713490) (lf 16040714415) (lf 16040714415)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 105557411561496) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 105014366601224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 828743699860488212) (lf 135804116164807) (lf 135804116164807)) (lf 16846315707)) (node (node (lf 1543675923) (lf 10469670940) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 909817291058266148) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1135028616763637916) (lf 8707836070477622345764) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3293449)) (node (node (lf 12550627475) (lf 12080021548) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 15839518828) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 108863999754296) (lf 7181262891) (lf 7181262891)) (lf 3260741)) (node (node (lf 1351717) (lf 13423345728) (lf 1351717) (lf 1351717)) (node (lf 130306960629963) (lf 747687700647411720) (lf 130306960629963) (lf 130306960629963)) (node (lf 7718199347) (lf 115456506216516) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 9740061028098951421956) (lf 12080021528) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 100617462112403) (lf 115461539381256) (lf 100617462112403) (lf 100617462112403)) (node (lf 136903762043081) (lf 990873288056537108) (lf 136903762043081) (lf 136903762043081)) (lf 140754468946156)) (node (node (lf 29139004497941) (lf 837768490630152232) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023605) (lf 945847187588923430) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 828753597881057318) (lf 1925349) (lf 1925349)) (lf 3391773)) (node (node (lf 10805813397) (lf 16643981356) (lf 10805813397) (lf 10805813397)) (node (lf 127008023060679) (lf 129757338239044) (lf 127008023060679) (lf 127008023060679)) (node (lf 68727060930605) (lf 891813888269008952) (lf 68727060930605) (lf 68727060930605)) (lf 3162451)) (node (node (lf 88859811120685952352403462) (lf 13826064462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302231057) (lf 1062947375842476040) (lf 5302231057) (lf 5302231057)) (node (lf 112434528969722038816768052) (lf 120954064535644) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 3539327)))) (node (node (node (node (lf 90119) (lf 109960826814480) (lf 90119) (lf 90119)) (node (lf 10920940896786378440712) (lf 138552156323916) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 64327403610195) (lf 7785185288) (lf 64327403610195) (lf 64327403610195)) (lf 66528440393833)) (node (node (lf 13758603397) (lf 131948912214040) (lf 13758603397) (lf 13758603397)) (node (lf 64325255864341) (lf 891794096455729172) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 765702103586127908) (lf 120410684874907) (lf 120410684874907)) (lf 2056383)) (node (node (lf 14429642899) (lf 112163608428584) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 105015709040696) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 828755796904312874) (lf 15906676901) (lf 15906676901)) (lf 3375405)) (node (node (lf 1826977) (lf 13423247412) (lf 1826977) (lf 1826977)) (node (lf 99739700883462732043010058) (lf 990907373118521426) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211051) (lf 111063962566726) (lf 7584211051) (lf 7584211051)) (lf 3162467))) (node (node (node (lf 2483200005) (lf 119856431841296) (lf 2483200005) (lf 2483200005)) (node (lf 164933992292394) (lf 136353804124246) (lf 164933992292394) (lf 164933992292394)) (node (lf 64327672045589) (lf 91269397528596) (lf 64327672045589) (lf 64327672045589)) (lf 140754200232120)) (node (node (lf 11745222795) (lf 900818891990007836) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957927) (lf 1004396186398179364) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995575837) (lf 11006705700) (lf 51132995575837) (lf 51132995575837)) (lf 17249050817)) (node (node (lf 1269787) (lf 131948912214056) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 13556768842) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 120958225186866) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 10805813393) (lf 13423263798) (lf 10805813393) (lf 10805813393)) (node (lf 1679437) (lf 129755190755432) (lf 1679437) (lf 1679437)) (node (lf 7584211053) (lf 129756868477016) (lf 7584211053) (lf 7584211053)) (lf 3482023))) (node (node (node (lf 13355901063) (lf 327704) (lf 13355901063) (lf 13355901063)) (node (lf 16174817425) (lf 105014769303560) (lf 16174817425) (lf 16174817425)) (node (lf 9076798002144061571270) (lf 828743703081713684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 138548935098396) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 972867685841567780) (lf 35737953558581) (lf 35737953558581)) (node (lf 778327) (lf 90167738957860) (lf 778327) (lf 778327)) (lf 3457297)) (node (node (lf 14698373275) (lf 113263120072748) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565911115702338) (lf 108864469516356) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906726059) (lf 120958627840056) (lf 15906726059) (lf 15906726059)) (lf 3227975)) (node (node (lf 88255274378863047984037892) (lf 113262583201856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129757137707210) (lf 972867685371379720) (lf 129757137707210) (lf 129757137707210)) (node (lf 16846315699) (lf 120954064437316) (lf 16846315699) (lf 16846315699)) (lf 3219847))) (node (node (node (lf 5033517067) (lf 1116992771199516696) (lf 5033517067) (lf 5033517067)) (node (lf 102816619585683) (lf 120952655151112) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354006221000) (lf 7969939277134040809492) (lf 136354006221000) (lf 136354006221000)) (lf 140754468831452)) (node (node (lf 83418980840616371656237074) (lf 98961684070440) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953443865) (lf 93464864260138) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 108862791794726) (lf 1925351) (lf 1925351)) (lf 3408159)) (node (node (lf 990879889489084564) (lf 98967723868206) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151111) (lf 945864779774967878) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016382146554406048989228) (lf 8707809059874974351416) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3424599)) (node (node (lf 819750800901554310) (lf 14362935382) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 184723188580368) (lf 972878680487821320) (lf 184723188580368) (lf 184723188580368)) (lf 8121147495) (lf 12080144436)))) (node (node (node (node (lf 1138821) (lf 810727103401459728) (lf 1138821) (lf 1138821)) (node (lf 32438613270539) (lf 119860592590926) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132995624981) (lf 1062968266563715080) (lf 51132995624981) (lf 51132995624981)) (lf 113643749955258445950943320)) (node (node (lf 112160656195722) (lf 16107044888) (lf 112160656195722) (lf 112160656195722)) (node (lf 99517816152213) (lf 1004421474092253204) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191345281055680184474) (lf 101166076067876) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1958111)) (node (node (lf 963870385950048390) (lf 1638440) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126004372998078618) (lf 972882535221231672) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274567) (lf 118758665027626) (lf 7047274567) (lf 7047274567)) (lf 3359023)) (node (node (lf 1826971) (lf 927840484922605620) (lf 1826971) (lf 1826971)) (node (lf 120410416455883) (lf 1062972121699680338) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449731119) (lf 129755660517446) (lf 7449731119) (lf 7449731119)) (lf 3342691))) (node (node (node (lf 1351813) (lf 85764859985944) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 138553095848026) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 747678909788897300) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8389615675)) (node (node (lf 13892968591) (lf 864776895999770652) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 14966620196) (lf 135802102669479) (lf 135802102669479)) (node (lf 12839352759550854397980) (lf 990882084149559332) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3162371)) (node (node (lf 6107144219) (lf 14630469672) (lf 6107144219) (lf 6107144219)) (node (lf 1441222253865320480) (lf 14966997074) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 13282196222757368004648) (lf 97864320057394) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3440961)) (node (node (lf 303139) (lf 119858981978166) (lf 303139) (lf 303139)) (node (lf 51132458688581) (lf 129757338304620) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 14764900444) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195253))) (node (node (node (lf 13745036271621) (lf 13422133272) (lf 13745036271621) (lf 13745036271621)) (node (lf 131954281660560) (lf 778248) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 115458653700116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366109)) (node (node (lf 14161191059) (lf 360488) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 90166933577764) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 765703203097755686) (lf 1827023) (lf 1827023)) (lf 3293461)) (node (node (lf 10478164982626875818004) (lf 131954818023468) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 97926681115943859833552900) (lf 122609103093828) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 891813885987291192) (lf 16846250155) (lf 16846250155)) (lf 3195211)) (node (node (lf 98967120789636) (lf 131954281152576) (lf 98967120789636) (lf 98967120789636)) (node (lf 113813078204559) (lf 11140382728) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306159669) (lf 1062960569982451786) (lf 66528306159669) (lf 66528306159669)) (lf 3441021))) (node (node (node (lf 1663115) (lf 105558753935384) (lf 1663115) (lf 1663115)) (node (lf 8929043885775664726162) (lf 129749620613128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278219) (lf 972858891157831700) (lf 51133398278219) (lf 51133398278219)) (lf 974959)) (node (node (lf 99516339626131) (lf 864791188308672552) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719541) (lf 990885382885965866) (lf 106115288719541) (lf 106115288719541)) (node (lf 8929278100447367282850) (lf 129753513033766) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178789)) (node (node (lf 778273) (lf 11677630510) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 1062958370959122502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104127639757) (lf 8707854095871248138296) (lf 139104127639757) (lf 139104127639757)) (lf 3227993)) (node (node (lf 8486322024707295297670) (lf 16913072252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033618231379) (lf 557064) (lf 50033618231379) (lf 50033618231379)) (lf 7986667575) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 105562780467216) (lf 1204359) (lf 1204359)) (node (lf 129205167055019) (lf 14362001492) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076869) (lf 6125057704176870785044) (lf 51133264076869) (lf 51133264076869)) (lf 113643749955257345633878072)) (node (node (lf 5301739535) (lf 864776894657396764) (lf 5301739535) (lf 5301739535)) (node (lf 101167217918100) (lf 81370840555540) (lf 101167217918100) (lf 101167217918100)) (node (lf 1810525) (lf 828752498369429540) (lf 1810525) (lf 1810525)) (lf 8658067577)) (node (node (lf 48929945329673) (lf 112155823800360) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 105015709433912) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 93466273841194) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 1826959) (lf 117659824472116) (lf 1826959) (lf 1826959)) (node (lf 120410282221707) (lf 118754235899992) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175194319) (lf 13556842570) (lf 16175194319) (lf 16175194319)) (lf 3342697))) (node (node (node (lf 1543577607) (lf 1080949679992307736) (lf 1543577607) (lf 1543577607)) (node (lf 11745452175) (lf 1564767) (lf 11745452175) (lf 11745452175)) (node (lf 119311441748119) (lf 7748434233061047418900) (lf 119311441748119) (lf 119311441748119)) (lf 16980599019)) (node (node (lf 1224996691971784712) (lf 1080973872201596956) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 891817740586237988) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053652125) (lf 8707773020082839044132) (lf 139103053652125) (lf 139103053652125)) (lf 3293443)) (node (node (lf 10537361555) (lf 1135039055815114792) (lf 10537361555) (lf 10537361555)) (node (lf 1153027620231119008) (lf 1826920) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976939) (lf 945853786067976242) (lf 7449976939) (lf 7449976939)) (lf 3547567)) (node (node (lf 1351843) (lf 117660227125306) (lf 1351843) (lf 1351843)) (node (lf 7315497029) (lf 81368424022024) (lf 7315497029) (lf 7315497029)) (node (lf 1990771) (lf 972892974139195460) (lf 1990771) (lf 1990771)) (lf 3342709))) (node (node (node (lf 9739988966106397196292) (lf 819754091852234776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 63225878470707) (lf 122608834625544) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526426882073) (lf 129752305074196) (lf 66526426882073) (lf 66526426882073)) (lf 14020102025498824900700)) (node (node (lf 14161240211) (lf 810743593928343592) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136297) (lf 12819152934) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 828753595465138214) (lf 942183) (lf 942183)) (lf 3424537)) (node (node (lf 1279072873855819796) (lf 688172) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 12027736550504384708614) (lf 12818645060) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 62129722712141) (lf 990893079265837112) (lf 62129722712141) (lf 62129722712141)) (lf 3211601)) (node (node (lf 30239724216359) (lf 112163608494156) (lf 30239724216359) (lf 30239724216359)) (node (lf 1071978770998050958) (lf 11408850952) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305913909) (lf 990907374527807570) (lf 66528305913909) (lf 66528305913909)) (lf 3383707))) (node (node (node (lf 13624369291) (lf 1638424) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 765693306889125908) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825608357357895706) (lf 81371645935636) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595)) (node (node (lf 98966516703378) (lf 109963645501480) (lf 98966516703378) (lf 98966516703378)) (node (lf 105565532897460) (lf 12819251250) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047258181) (lf 945847188998209574) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 188431) (lf 100067638165556) (lf 188431) (lf 188431)) (node (lf 14497161414) (lf 990902975072010314) (lf 14497161414) (lf 14497161414)) (node (lf 139104127590605) (lf 13288128580) (lf 139104127590605) (lf 139104127590605)) (lf 3440987)) (node (node (lf 31338833174537) (lf 981896874993287244) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 14496235528) (lf 133605361377491) (lf 133605361377491)) (lf 16712130743) (lf 688195))))) (node (node (node (node (node (lf 90117) (lf 109960826781712) (lf 90117) (lf 90117)) (node (lf 57727112224777) (lf 119860458373196) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 115454224400392) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577650871)) (node (node (lf 10537279621) (lf 1117004865827602456) (lf 10537279621) (lf 10537279621)) (node (lf 64324987412501) (lf 14966489108) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733373595) (lf 8117315080136474017828) (lf 121510733373595) (lf 121510733373595)) (lf 2056439)) (node (node (lf 5838675991) (lf 12885426216) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 105015306780722) (lf 1531963) (lf 1531963)) (node (lf 7852564549) (lf 97867943788586) (lf 7852564549) (lf 7852564549)) (lf 3424553)) (node (node (lf 1319063) (lf 105565196386356) (lf 1319063) (lf 1319063)) (node (lf 1663051) (lf 972892974609006674) (lf 1663051) (lf 1663051)) (node (lf 1135037413930598604) (lf 852036) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3277149))) (node (node (node (lf 1409359877) (lf 113259361976336) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 1117024657037197396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 738671709728833556) (lf 64327403610133) (lf 64327403610133)) (lf 1153058410315055288)) (node (node (lf 9731956871) (lf 85767544471580) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796967) (lf 1004393987374891044) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398229021) (lf 115459727441956) (lf 51133398229021) (lf 51133398229021)) (lf 8657969217)) (node (node (lf 84628054252196339615170568) (lf 13825065000) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564859) (lf 13289119814) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 111062620389426) (lf 66528037642343) (lf 66528037642343)) (lf 3359035)) (node (node (lf 2214797329) (lf 102266795671606) (lf 2214797329) (lf 2214797329)) (node (lf 8634004080183119200394) (lf 1062970465587028060) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 14093811794) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408241))) (node (node (node (lf 11208351879) (lf 13422100504) (lf 11208351879) (lf 11208351879)) (node (lf 12953444497) (lf 90166329114632) (lf 12953444497) (lf 12953444497)) (node (lf 118211661586583) (lf 7748461254658811691028) (lf 118211661586583) (lf 118211661586583)) (lf 16846250203)) (node (node (lf 1812111379) (lf 1080949679992766492) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1004413778584485924) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297830044) (lf 990882084955062308) (lf 138553297830044) (lf 138553297830044)) (lf 3326217)) (node (node (lf 14698111123) (lf 109963377033260) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 1564788) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 111063023042616) (lf 16040960235) (lf 16040960235)) (lf 3293509)) (node (node (lf 29140078370853) (lf 1117002671636545600) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738507) (lf 828752495148040200) (lf 14832738507) (lf 14832738507)) (node (lf 16577880275) (lf 990910671452045380) (lf 16577880275) (lf 16577880275)) (lf 3506553))) (node (node (node (lf 1138699) (lf 1080962874132037656) (lf 1138699) (lf 1138699)) (node (lf 133602945179827) (lf 115455096930312) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354006221000) (lf 81370840334356) (lf 136354006221000) (lf 136354006221000)) (lf 140754468946140)) (node (node (lf 46731190542357) (lf 864790088797028392) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638497305) (lf 972868785353195558) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 8707691956389057855526) (lf 1990885) (lf 1990885)) (lf 3440925)) (node (node (lf 121506840682645) (lf 16912449580) (lf 121506840682645) (lf 121506840682645)) (node (lf 118210990497927) (lf 12818743364) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129722466349) (lf 8707773031077955321912) (lf 62129722466349) (lf 62129722466349)) (lf 3277139)) (node (node (lf 100617059360903) (lf 119860189937748) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583948817) (lf 97864319909896) (lf 7583948817) (lf 7583948817)) (node (lf 112434676543674628493180980) (lf 129750157590632) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 1335336)))) (node (node (node (node (lf 155655) (lf 79170474704912) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 963883575726997582) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 990907372917112840) (lf 48933972369429) (lf 48933972369429)) (lf 66528306077785)) (node (node (lf 85771571773572) (lf 136347495596056) (lf 85771571773572) (lf 85771571773572)) (node (lf 64324987297813) (lf 909808494965243924) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855771) (lf 97867541135396) (lf 138003407855771) (lf 138003407855771)) (lf 2023663)) (node (node (lf 12282159239) (lf 113263120072744) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109979) (lf 101161445654584) (lf 138001260109979) (lf 138001260109979)) (node (lf 15839568036) (lf 11409063978) (lf 15839568036) (lf 15839568036)) (lf 3391789)) (node (node (lf 1269911) (lf 1080973873812209716) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 115461539561554) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211047) (lf 118760544075846) (lf 7584211047) (lf 7584211047)) (lf 3195235))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (node (lf 164933992292388) (lf 138552827412566) (lf 164933992292388) (lf 164933992292388)) (node (lf 64327135043605) (lf 747678906567671828) (lf 64327135043605) (lf 64327135043605)) (lf 2056315)) (node (node (lf 13892706443) (lf 98966515908636) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957911) (lf 860285396368900132) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718556701) (lf 129753378816036) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 1946378259) (lf 136347495596072) (lf 1946378259) (lf 1946378259)) (node (lf 1441187619047669792) (lf 14966931530) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196226605860044900) (lf 11946229810) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935)) (node (node (lf 12953329821) (lf 1117002670965456950) (lf 12953329821) (lf 12953329821)) (node (lf 5167996997) (lf 129749620686943) (lf 5167996997) (lf 5167996997)) (node (lf 7584211049) (lf 14496464984) (lf 7584211049) (lf 7584211049)) (lf 3506545))) (node (node (node (lf 13356032135) (lf 136347495235608) (lf 13356032135) (lf 13356032135)) (node (lf 12886327440) (lf 122606955347976) (lf 12886327440) (lf 12886327440)) (node (lf 8191327264458147414166) (lf 9932668948) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2072701)) (node (node (lf 10134659219) (lf 98959536521256) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 990896932388569124) (lf 31339772813353) (lf 31339772813353)) (node (lf 778319) (lf 1062939679798427684) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 8043618171440365453450) (lf 13422460972) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953868503918561476612) (lf 108858027065412) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040943819) (lf 12348883000) (lf 16040943819) (lf 16040943819)) (lf 3293511)) (node (node (lf 88255274414891845003001860) (lf 12885590080) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1695823) (lf 990882084149297160) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 129749620686916) (lf 16309182643) (lf 16309182643)) (lf 3375485))) (node (node (node (lf 1171595) (lf 12482723864) (lf 1171595) (lf 1171595)) (node (lf 133603213631667) (lf 12818645000) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354006221000) (lf 8117513229723985657876) (lf 136354006221000) (lf 136354006221000)) (lf 1056887)) (node (node (lf 83418980840614172431630340) (lf 981883680853491752) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524816023593) (lf 891806191083634730) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 111061815083046) (lf 1990887) (lf 1990887)) (lf 3440927)) (node (node (lf 270363) (lf 837765193840148526) (lf 270363) (lf 270363)) (node (lf 127008023044231) (lf 1004421477447696454) (lf 127008023044231) (lf 127008023044231)) (node (lf 110016824868412175078228012) (lf 945857084602859576) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3539287)) (node (node (lf 1035927981531652258) (lf 14631370842) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1513271052682756112) (lf 990893079265738760) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 8121147479) (lf 1638563)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 131955220676686) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135158341) (lf 120953259130888) (lf 64327135158341) (lf 64327135158341)) (lf 113643749955258445950812216)) (node (node (lf 112160656146564) (lf 16643981336) (lf 112160656146564) (lf 112160656146564)) (node (lf 101716973625493) (lf 990873288258060308) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 828752495953510436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1958079)) (node (node (lf 13745439023113) (lf 131954818023464) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 1004421476508172344) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274535) (lf 120957688315946) (lf 7047274535) (lf 7047274535)) (lf 3408175)) (node (node (lf 1237135) (lf 113261777895476) (lf 1237135) (lf 1237135)) (node (lf 129206509478091) (lf 115461539659858) (lf 129206509478091) (lf 129206509478091)) (node (lf 110620845065368920025317422) (lf 13288505414) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 864776894657298456) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594852366) (lf 136355548954736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 93468420816916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8255266875)) (node (node (lf 7600842263877932630150) (lf 105563585773596) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669463) (lf 105014366863396) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766861) (lf 90166933356580) (lf 139103053766861) (lf 139103053766861)) (lf 3187075)) (node (node (lf 6107127827) (lf 16107044904) (lf 6107127827) (lf 6107127827)) (node (lf 12953526433) (lf 14967079004) (lf 12953526433) (lf 12953526433)) (node (lf 13282196226605860044840) (lf 8707755013380910923826) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3473729)) (node (node (lf 319523) (lf 105565599039546) (lf 319523) (lf 319523)) (node (lf 59928551710789) (lf 738671705165299720) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194349) (lf 15838576744) (lf 16175194349) (lf 16175194349)) (lf 3228021))) (node (node (node (lf 22541666164741) (lf 5637505048) (lf 22541666164741) (lf 22541666164741)) (node (lf 16107700368) (lf 12818350088) (lf 16107700368) (lf 16107700368)) (node (lf 1777753) (lf 118757188632596) (lf 1777753) (lf 1777753)) (lf 114852675792889672658419804)) (node (node (lf 12013723795) (lf 131948911886376) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 1062939679261450276) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 97867675353126) (lf 843877) (lf 843877)) (lf 3326229)) (node (node (lf 10478164982626875818004) (lf 136352864600108) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1630279) (lf 115461539381316) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 909828284765208632) (lf 15772246187) (lf 15772246187)) (lf 3244363)) (node (node (lf 125355399856260) (lf 136352327729216) (lf 125355399856260) (lf 125355399856260)) (node (lf 131405532684431) (lf 972868784883023880) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867109) (lf 8117540285406610391122) (lf 68727597867109) (lf 68727597867109)) (lf 3506557))) (node (node (node (lf 11476787339) (lf 12885426200) (lf 11476787339) (lf 11476787339)) (node (lf 8929061900174174208146) (lf 12818743304) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 104576584825608357357961290) (lf 990873288862040084) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 974943)) (node (node (lf 99516339626117) (lf 109963377033256) (lf 99516339626117) (lf 99516339626117)) (node (lf 136901614297269) (lf 105014769811498) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 11141021734) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 221207) (lf 7084369478396991160372) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 108864469893190) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 990893080876646456) (lf 139104396091621) (lf 139104396091621)) (lf 3277145)) (node (node (lf 31338833174565) (lf 1117024662405972080) (lf 31338833174565) (lf 31338833174565)) (node (lf 102158438020456222141603906) (lf 13288128520) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16712130803) (lf 117653516222499)))) (node (node (node (node (lf 1335431) (lf 109960827142160) (lf 1335431) (lf 1335431)) (node (lf 837765199679471754) (lf 14630469716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672078421) (lf 90169885884436) (lf 64327672078421) (lf 64327672078421)) (lf 136905775325369)) (node (node (lf 5301723147) (lf 109961632088092) (lf 5301723147) (lf 5301723147)) (node (lf 828761849185206420) (lf 1062930883168428052) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 51133398294605) (lf 8707691955289546227748) (lf 51133398294605) (lf 51133398294605)) (lf 8658067569)) (node (node (lf 48932092846089) (lf 13690830888) (lf 48932092846089) (lf 48932092846089)) (node (lf 516155) (lf 122607895478328) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 101167015591986) (lf 16577781959) (lf 16577781959)) (lf 3309875)) (node (node (lf 8191210140627507527822) (lf 119858847760436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 1062968266563772504) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 13556940874) (lf 16175194287) (lf 16175194287)) (lf 3178861))) (node (node (node (lf 2617319431) (lf 2953117720) (lf 2617319431) (lf 2617319431)) (node (lf 16040452267) (lf 12818571332) (lf 16040452267) (lf 16040452267)) (node (lf 135804250415303) (lf 8707664924895688933396) (lf 135804250415303) (lf 135804250415303)) (lf 16980599003)) (node (node (lf 1187983) (lf 1117002669220626460) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 891802892548751396) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553297944780) (lf 8117513238520078680100) (lf 138553297944780) (lf 138553297944780)) (lf 3326211)) (node (node (lf 10537361547) (lf 1135043453861691432) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 15838576703) (lf 565315) (lf 565315)) (node (lf 7315742795) (lf 8707836078174203740210) (lf 7315742795) (lf 7315742795)) (lf 3178821)) (node (node (lf 1368227) (lf 119859250413626) (lf 1368227) (lf 1368227)) (node (lf 7315628109) (lf 945837291111350280) (lf 7315628109) (lf 7315628109)) (node (lf 7852679251) (lf 990907372917112900) (lf 7852679251) (lf 7852679251)) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 864790088797028376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92487031301390908245950482) (lf 111063492804616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426865689) (lf 9933062164) (lf 66526426865689) (lf 66526426865689)) (lf 139105067180253)) (node (node (lf 14161436819) (lf 109962840096808) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136281) (lf 14966636582) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 7305739406784581795878) (lf 942187) (lf 942187)) (lf 3473689)) (node (node (lf 10537361557) (lf 14362001452) (lf 10537361557) (lf 10537361557)) (node (lf 118211393167559) (lf 6980100164) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722712109) (lf 101162049634360) (lf 62129722712109) (lf 62129722712109)) (lf 3244369)) (node (node (lf 56628540203047) (lf 13691846732) (lf 56628540203047) (lf 56628540203047)) (node (lf 1071978770998018190) (lf 93465468026888) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 68727329169461) (lf 1062964968028962898) (lf 68727329169461) (lf 68727329169461)) (lf 3408255))) (node (node (node (lf 13624500363) (lf 131954818023448) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 860288693830090772) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733439179) (lf 6789149506826970382372) (lf 121510733439179) (lf 121510733439179)) (lf 2105591)) (node (node (lf 98966046916740) (lf 12482723880) (lf 98966046916740) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 14966734898) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047258149) (lf 972868785957175334) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 778263) (lf 837768492375031860) (lf 778263) (lf 778263)) (node (lf 1646790) (lf 111063493050442) (lf 1646790) (lf 1646790)) (node (lf 9298240007368016167116) (lf 13556596804) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473755)) (node (node (lf 57728185999399) (lf 13690896460) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970954113218) (lf 14764703752) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16577880279) (lf 1597524))))) (node (node (node (node (node (lf 155653) (lf 79170474672144) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 131955086458956) (lf 57728185999369) (lf 57728185999369)) (node (lf 51133264076883) (lf 120952453627912) (lf 51133264076883) (lf 51133264076883)) (lf 9150697582724241866934)) (node (node (lf 13758505093) (lf 13825064984) (lf 13758505093) (lf 13758505093)) (node (lf 31339638464533) (lf 105013293121556) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003542139035) (lf 747687705076613156) (lf 138003542139035) (lf 138003542139035)) (lf 2056431)) (node (node (lf 5838921751) (lf 1116998268757737512) (lf 5838921751) (lf 5838921751)) (node (lf 11585104751532957843482) (lf 12819300408) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564517) (lf 101166478721066) (lf 7852564517) (lf 7852564517)) (lf 3457321)) (node (node (lf 1319055) (lf 109963243061300) (lf 1319055) (lf 1319055)) (node (lf 50033081294923) (lf 1004421478253002834) (lf 50033081294923) (lf 50033081294923)) (node (lf 1135039063399366860) (lf 15838576708) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 9664364560) (lf 2483101701) (lf 2483101701)) (node (lf 59926403964965) (lf 119861129461846) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045637) (lf 8707601874500905631764) (lf 64327672045637) (lf 64327672045637)) (lf 136905708208312)) (node (node (lf 11745239183) (lf 10469343260) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 860280998322323492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 118758262374436) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 84628054252200188107210760) (lf 119852807913512) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564855) (lf 13288333382) (lf 1564855) (lf 1564855)) (node (lf 66527500754985) (lf 115460666966066) (lf 66527500754985) (lf 66527500754985)) (lf 3391803)) (node (node (lf 4362346521) (lf 900825490804703286) (lf 4362346521) (lf 4362346521)) (node (lf 8634058123378647646346) (lf 120954064437311) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 120960775323736) (lf 1974385) (lf 1974385)) (lf 3441009))) (node (node (node (lf 13355835527) (lf 112155286634520) (lf 13355835527) (lf 13355835527)) (node (lf 16174817455) (lf 122606552645640) (lf 16174817455) (lf 16174817455)) (node (lf 135804116164759) (lf 8117396136133673811988) (lf 135804116164759) (lf 135804116164759)) (lf 16846250171)) (node (node (lf 3422724115) (lf 119857237147676) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 945860936114782244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 990882085760368676) (lf 1826911) (lf 1826911)) (lf 3375377)) (node (node (lf 12550627467) (lf 109964048203820) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 950367) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 115461069619256) (lf 16846266603) (lf 16846266603)) (lf 3342661)) (node (node (lf 24741763391493) (lf 112163071557696) (lf 24741763391493) (lf 24741763391493)) (node (lf 15906480331) (lf 11006148616) (lf 15906480331) (lf 15906480331)) (node (lf 16577880243) (lf 118755041148996) (lf 16577880243) (lf 16577880243)) (lf 3539321))) (node (node (node (lf 2885804043) (lf 864791188308672536) (lf 2885804043) (lf 2885804043)) (node (lf 102816485367955) (lf 118753631862792) (lf 102816485367955) (lf 102816485367955)) (node (lf 14564376776) (lf 1062930883168206868) (lf 14564376776) (lf 14564376776)) (lf 1153060609606910172)) (node (node (lf 46732801155093) (lf 109963242799144) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119913) (lf 12819185706) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 828753598686363686) (lf 1876163) (lf 1876163)) (lf 3490077)) (node (node (lf 14832378013) (lf 900818893197967406) (lf 14832378013) (lf 14832378013)) (node (lf 127007083520135) (lf 14966227012) (lf 127007083520135) (lf 127007083520135)) (node (lf 68726792233005) (lf 8117513249515194957880) (lf 68726792233005) (lf 68726792233005)) (lf 3293523)) (node (node (lf 127005875364007) (lf 1638484) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583932433) (lf 12348489736) (lf 7583932433) (lf 7583932433)) (lf 112434676557187076642734132) (lf 109963242922036)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9664036880) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 13825114190) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 115456506216456) (lf 51132995625029) (lf 51132995625029)) (lf 66528306077753)) (node (node (lf 918820095555354756) (lf 14362001432) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 101716973740197) (lf 945860935041040404) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407790235) (lf 801730898189238308) (lf 138003407790235) (lf 138003407790235)) (lf 2023647)) (node (node (lf 14429642887) (lf 13422460968) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 122607895085112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 108863060230186) (lf 1892455) (lf 1892455)) (lf 3440941)) (node (node (lf 1269903) (lf 112162266251316) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 115455701016658) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211023) (lf 120959567364166) (lf 7584211023) (lf 7584211023)) (lf 3260771))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 7748380189865518874644) (lf 1761367) (lf 1761367)) (lf 8389615731)) (node (node (lf 11745222791) (lf 8855247889082935050268) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 860288694903832612) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 11006804004) (lf 68725718491165) (lf 68725718491165)) (lf 17249018049)) (node (node (lf 1946378251) (lf 138546787287080) (lf 1946378251) (lf 1946378251)) (node (lf 1441222253865320504) (lf 14094426194) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 108807751488355205487820840) (lf 129754318340146) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3375425)) (node (node (lf 12953329809) (lf 113261912113206) (lf 12953329809) (lf 12953329809)) (node (lf 6241755211) (lf 12818743400) (lf 6241755211) (lf 6241755211)) (node (lf 70926084186217) (lf 14764802140) (lf 70926084186217) (lf 70926084186217)) (lf 3539313))) (node (node (node (lf 891803995751956615) (lf 138546786926616) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16107700398) (lf 105015708942344) (lf 16107700398) (lf 16107700398)) (node (lf 9076798002144061571222) (lf 108861583835156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 68727732084845)) (node (node (lf 10403094675) (lf 13422133288) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 990882084351082532) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 6789167522324991524902) (lf 1827035) (lf 1827035)) (lf 3195157)) (node (node (lf 1286173) (lf 117661166649388) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 111063492804676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943787) (lf 129754720993336) (lf 16040943787) (lf 16040943787)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 1116998268757901376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302214727) (lf 90166933094408) (lf 5302214727) (lf 5302214727)) (node (lf 1126035163082014898) (lf 7785480260) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3391869))) (node (node (node (lf 1269899) (lf 109964048203800) (lf 1269899) (lf 1269899)) (node (lf 6863008549520194945170) (lf 6980100104) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16644776136) (lf 945837292588253204) (lf 16644776136) (lf 16644776136)) (lf 1056863)) (node (node (lf 83418980840616371454885892) (lf 12080021544) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023577) (lf 945849386612178986) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 120957419880486) (lf 1990891) (lf 1990891)) (lf 3490079)) (node (node (lf 270359) (lf 102266258800686) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 990900776048754758) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 972878681561825336) (lf 139104396091627) (lf 139104396091627)) (lf 3178841)) (node (node (lf 1035923583015338118) (lf 16107765872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 184725470281744) (lf 101162049536008) (lf 184725470281744) (lf 184725470281744)) (lf 8121147447) (lf 1638595)))) (node (node (node (node (lf 1335429) (lf 819734302656217104) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 136353267253326) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 1062970465587003400) (lf 46734814781461) (lf 46734814781461)) (lf 113643491687329514818043960)) (node (node (lf 112160656195716) (lf 16912449560) (lf 112160656195716) (lf 112160656195716)) (node (lf 828761849185206420) (lf 1004423673115541524) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9224371956933029609626) (lf 7969822192339821985828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445859000902036996286)) (node (node (lf 18143619751945) (lf 136352864600104) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 105015709335608) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 11409358890) (lf 6912794663) (lf 6912794663)) (lf 3457327)) (node (node (lf 1826967) (lf 12080283700) (lf 1826967) (lf 1826967)) (node (lf 113813212455051) (lf 122609640308818) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194347) (lf 118760812511306) (lf 16175194347) (lf 16175194347)) (lf 3211625))) (node (node (node (lf 1105927) (lf 109961631989784) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594819598) (lf 138554572243056) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 97866467393556) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8255135803)) (node (node (lf 1187857) (lf 109961632448540) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 90166329376804) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733389981) (lf 1062939679261229092) (lf 121510733389981) (lf 121510733389981)) (lf 3219847)) (node (node (lf 6107127819) (lf 16643981352) (lf 6107127819) (lf 6107127819)) (node (lf 17248559289) (lf 852031) (lf 17248559289) (lf 17248559289)) (node (lf 13282196226605860028456) (lf 8707773027779420438578) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3506497)) (node (node (lf 352291) (lf 13423296570) (lf 352291) (lf 352291)) (node (lf 59929625469003) (lf 828743699054886920) (lf 59929625469003) (lf 59929625469003)) (node (lf 17248952557) (lf 950376) (lf 17248952557) (lf 17248952557)) (lf 3277173))) (node (node (node (lf 22541666230281) (lf 360472) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 14965833736) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 120956211920916) (lf 66526426882133) (lf 66526426882133)) (lf 14020102025499227619436)) (node (node (lf 14161207443) (lf 136347495268392) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 1062972118612672548) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 8707664934791293583398) (lf 942181) (lf 942181)) (lf 3375385)) (node (node (lf 1279072873855819802) (lf 13690830892) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12027736550504854511682) (lf 118753631862852) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9224444023324234301610) (lf 945857082321043512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490125)) (node (node (lf 1026919682161262724) (lf 138551351017536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1071978770998051014) (lf 91266444738568) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867093) (lf 972892976018292818) (lf 68727597867093) (lf 68727597867093)) (lf 3539325))) (node (node (node (lf 13624270987) (lf 1116998268757737496) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 860277698713649172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 990873289667346452) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 909407)) (node (node (lf 810733704834072708) (lf 12214255656) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 105014769909802) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315726437) (lf 945847186716393510) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 221199) (lf 900819993112264756) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 945866978798223434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823949) (lf 1062950674377801784) (lf 132507057823949) (lf 132507057823949)) (lf 3342681)) (node (node (lf 22542605918217) (lf 113263388508236) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438002440724053245970) (lf 13556596744) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130791) (lf 117653516222531)))) (node (node (node (node (lf 1204363) (lf 13422952464) (lf 1204363) (lf 1204363)) (node (lf 1053944579064422562) (lf 16107044948) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076821) (lf 738671707312914452) (lf 51133264076821) (lf 51133264076821)) (lf 141303956054201)) (node (node (lf 5301723143) (lf 85767544438812) (lf 5301723143) (lf 5301723143)) (node (lf 99517749035156) (lf 1062972117538930708) (lf 99517749035156) (lf 99517749035156)) (node (lf 68725718605909) (lf 11006410788) (lf 68725718605909) (lf 68725718605909)) (lf 8658067521)) (node (node (lf 84626873552489231146975240) (lf 1080976068271767592) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516151) (lf 1564740) (lf 516151) (lf 516151)) (node (lf 16577781927) (lf 8707691962986127622194) (lf 16577781927) (lf 16577781927)) (lf 3326259)) (node (node (lf 2214830105) (lf 131953475846196) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 122610042962008) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 118761349382226) (lf 16040943823) (lf 16040943823)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 98959536488472) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 12818645087) (lf 11745419407) (lf 11745419407)) (node (lf 119311441649815) (lf 801722105317441556) (lf 119311441649815) (lf 119311441649815)) (lf 16980598971)) (node (node (lf 1319057) (lf 112160655638556) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 1004411579561197604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510666272924) (lf 945846089486581796) (lf 121510666272924) (lf 121510666272924)) (lf 3178761)) (node (node (lf 12550643867) (lf 109962840096812) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 15839256684) (lf 581699) (lf 581699)) (node (lf 7315742763) (lf 1062947375842918450) (lf 7315742763) (lf 7315742763)) (lf 3195205)) (node (node (lf 1400995) (lf 131953878499386) (lf 1400995) (lf 1400995)) (node (lf 59929625468997) (lf 1062930883167813640) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 115455700910148) (lf 7852679219) (lf 7852679219)) (lf 3375481))) (node (node (node (lf 9740061028098481635332) (lf 109963242799128) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 92487031319405306755432466) (lf 111057050353672) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1549304248486510676) (lf 945837291111743508) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 141304224653533)) (node (node (lf 7748434236364146507923) (lf 11677319208) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 91265841004582) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 7748461264554416341030) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 121506572230805) (lf 14630469676) (lf 121506572230805) (lf 121506572230805)) (node (lf 127007486189767) (lf 129755190755396) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722662957) (lf 1062950674377506872) (lf 62129722662957) (lf 62129722662957)) (lf 3260753)) (node (node (lf 88859811084653856798556166) (lf 1080976074177642572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092016033906830) (lf 11945787400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 115456506396754) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441023))) (node (node (node (lf 10537279627) (lf 136352864600088) (lf 10537279627) (lf 10537279627)) (node (lf 64325255864371) (lf 9932627988) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 91270471270436) (lf 138003542139091) (lf 138003542139091)) (lf 2105583)) (node (node (lf 810733704834072708) (lf 109964048203816) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136351858475188) (lf 105015306387506) (lf 136351858475188) (lf 136351858475188)) (node (lf 7852630117) (lf 8707836071577133973542) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 516111) (lf 102266661453876) (lf 516111) (lf 516111)) (node (lf 14497161414) (lf 111057654505546) (lf 14497161414) (lf 14497161414)) (node (lf 1135039063399416036) (lf 14093533252) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490139)) (node (node (lf 57727112241161) (lf 1080976068271833164) (lf 57727112241161) (lf 57727112241161)) (node (lf 981902380672499858) (lf 851976) (lf 981902380672499858) (lf 981902380672499858)) (lf 16577880247) (lf 14631067738))))) (node (node (node (node (node (lf 286725) (lf 9664004112) (lf 286725) (lf 286725)) (node (lf 10920940896786378440740) (lf 136353133035596) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 48933972369477) (lf 129749620391944) (lf 48933972369477) (lf 48933972369477)) (lf 2039929)) (node (node (lf 13758603409) (lf 688152) (lf 13758603409) (lf 13758603409)) (node (lf 64325255864357) (lf 81370236354580) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003407855819) (lf 93469494558756) (lf 138003407855819) (lf 138003407855819)) (lf 2056415)) (node (node (lf 12282159251) (lf 1135012667535654952) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 14966784056) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 828755794488393770) (lf 6778560549) (lf 6778560549)) (lf 3522857)) (node (node (lf 1564833) (lf 963880283500363828) (lf 1564833) (lf 1564833)) (node (lf 99740291233317385855918146) (lf 990907379560972370) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1957999) (lf 950340) (lf 1957999) (lf 1957999)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1134986279256752144) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409380) (lf 131955757547606) (lf 164929764409380) (lf 164929764409380)) (node (lf 51132995510293) (lf 738671710534139924) (lf 51132995510293) (lf 51132995510293)) (lf 1153058410315055288)) (node (node (lf 13892722831) (lf 7084360458003596869660) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 765702102982148132) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556749) (lf 120957285662756) (lf 68725718556749) (lf 68725718556749)) (lf 17249050865)) (node (node (lf 84628054252200188107194376) (lf 688168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564847) (lf 14966898758) (lf 1564847) (lf 1564847)) (node (lf 66527500738601) (lf 118759201898546) (lf 66527500738601) (lf 66527500738601)) (lf 3440955)) (node (node (lf 4362346513) (lf 9150449851752004452406) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 120959097798748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129856946281) (lf 14496366680) (lf 62129856946281) (lf 62129856946281)) (lf 3457393))) (node (node (node (lf 11208417415) (lf 5637472280) (lf 11208417415) (lf 11208417415)) (node (lf 16174669969) (lf 122606686879752) (lf 16174669969) (lf 16174669969)) (node (lf 135804116066455) (lf 8707691946493453205524) (lf 135804116066455) (lf 135804116066455)) (lf 16846119099)) (node (node (lf 5570207763) (lf 131951865233436) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 945846088077295652) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 1062939679261524004) (lf 778331) (lf 778331)) (lf 3440913)) (node (node (lf 14698111115) (lf 12885426220) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1826932) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 118759604551736) (lf 15906726091) (lf 15906726091)) (lf 3162439)) (node (node (lf 55528357437477) (lf 9150503900445091135552) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906611405) (lf 90164517175304) (lf 15906611405) (lf 15906611405)) (node (lf 16846315731) (lf 120953259130948) (lf 16846315731) (lf 16846315731)) (lf 3187075))) (node (node (node (lf 5033287691) (lf 109963377033240) (lf 5033287691) (lf 5033287691)) (node (lf 133603213615283) (lf 122610042732552) (lf 133603213615283) (lf 133603213615283)) (node (lf 16644776150) (lf 81371645640724) (lf 16644776150) (lf 16644776150)) (lf 139105000063196)) (node (node (lf 46732801187861) (lf 918833285130780712) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119897) (lf 105014769516586) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 11140628518) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 14832345237) (lf 810743596075876398) (lf 14832345237) (lf 14832345237)) (node (lf 127008023109831) (lf 909835982755938374) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016824881924623630630988) (lf 945857083797553208) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3359063)) (node (node (lf 127005338427527) (lf 138551887888468) (lf 127005338427527) (lf 127005338427527)) (node (lf 184725470298188) (lf 101159633616904) (lf 184725470298188) (lf 184725470298188)) (lf 8121147507) (lf 12080021539)))) (node (node (node (node (lf 1106053) (lf 900818891184701456) (lf 1106053) (lf 1106053)) (node (lf 58827026571307) (lf 8043744299713359953998) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327672045651) (lf 118754235842568) (lf 64327672045651) (lf 64327672045651)) (lf 66527500640313)) (node (node (lf 112159850840196) (lf 14630469656) (lf 112159850840196) (lf 112159850840196)) (node (lf 101716973740181) (lf 945837291984273428) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 8707664933691781955620) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023615)) (node (node (lf 14429905047) (lf 119860189937704) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 945860937456959544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7449944167) (lf 111062083518506) (lf 7449944167) (lf 7449944167)) (lf 3457325)) (node (node (lf 1564827) (lf 8855355988668131672116) (lf 1564827) (lf 1564827)) (node (lf 99740291233317385788735498) (lf 1062964968028889170) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 13288407110) (lf 7584210991) (lf 7584210991)) (lf 3309923))) (node (node (node (lf 1220741) (lf 138548129792016) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 136354072559706) (lf 25841409253391) (lf 25841409253391)) (node (lf 103367511432038939215151174) (lf 8707610881700160389140) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389615707)) (node (node (lf 13892706439) (lf 102265050841116) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 12819136548) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788973043788) (lf 945846087204765732) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 17248952513)) (node (node (lf 3959660571) (lf 14362001448) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705568800) (lf 14093639762) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13282160193960349040680) (lf 11946328114) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408193)) (node (node (lf 105563922071696) (lf 12214501430) (lf 105563922071696) (lf 105563922071696)) (node (lf 7315497035) (lf 129755190820972) (lf 7315497035) (lf 7315497035)) (node (lf 7584194665) (lf 129757136912476) (lf 7584194665) (lf 7584194665)) (lf 3178869))) (node (node (node (lf 13745036271623) (lf 98959536521240) (lf 13745036271623) (lf 13745036271623)) (node (lf 16107552912) (lf 1564680) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061472918) (lf 111060607123476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70926889558125)) (node (node (lf 12013707411) (lf 112155286667304) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 105014367158308) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 93469628776486) (lf 1827031) (lf 1827031)) (lf 3277077)) (node (node (lf 1279039888305635348) (lf 1638444) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953940565910645915652) (lf 111057050353732) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250187) (lf 12348981304) (lf 16846250187) (lf 16846250187)) (lf 3162443)) (node (node (lf 125906229436549) (lf 119859653066816) (lf 125906229436549) (lf 125906229436549)) (node (lf 131405532717255) (lf 828753594659684360) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 129750157590596) (lf 68727597867123) (lf 68727597867123)) (lf 3416479))) (node (node (node (lf 1400971) (lf 918839882200645656) (lf 1400971) (lf 1400971)) (node (lf 8929061901273753084066) (lf 129755190755336) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1794139) (lf 945837293393559572) (lf 1794139) (lf 1794139)) (lf 1007735)) (node (node (lf 83418980840616371656237060) (lf 1135006070465789992) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279021593) (lf 972870984376451114) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925283) (lf 11140923430) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 270351) (lf 13423198254) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 108864469794886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507057873101) (lf 990893080071340088) (lf 132507057873101) (lf 132507057873101)) (lf 3211609)) (node (node (lf 1035927981061849222) (lf 16644636792) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1062950674377408520) (lf 1728595) (lf 1728595)) (lf 7986798679) (lf 13691543628)))) (node (node (node (node (lf 1138823) (lf 837748701165731856) (lf 1138823) (lf 1138823)) (node (lf 102816082649227) (lf 138552290541646) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 120954064437256) (lf 64327135158293) (lf 64327135158293)) (lf 113643749955258445145505848)) (node (node (lf 3154255887) (lf 810733698323644444) (lf 3154255887) (lf 3154255887)) (node (lf 101167217918116) (lf 105013293416468) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956382669815962) (lf 8117396144929766834212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105473)) (node (node (lf 31337759285257) (lf 138551887888424) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 1062972119954849848) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 129753781469226) (lf 16040911047) (lf 16040911047)) (lf 3522863)) (node (node (lf 1564815) (lf 1080962874132299828) (lf 1564815) (lf 1564815)) (node (lf 129207314784459) (lf 990910671653404760) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194343) (lf 120959835799626) (lf 16175194343) (lf 16175194343)) (lf 3309929))) (node (node (node (lf 1006706695) (lf 10469212184) (lf 1006706695) (lf 1006706695)) (node (lf 11745452199) (lf 138555109113976) (lf 11745452199) (lf 11745452199)) (node (lf 119311441748167) (lf 801722102096216084) (lf 119311441748167) (lf 119311441748167)) (lf 16980599027)) (node (node (lf 1140973577) (lf 13423050780) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 122606552907812) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766813) (lf 90167738662948) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 6107389979) (lf 16912449576) (lf 6107389979) (lf 6107389979)) (node (lf 17248559265) (lf 1564776) (lf 17248559265) (lf 17248559265)) (node (lf 1925227) (lf 8707809056576439468082) (lf 1925227) (lf 1925227)) (lf 3522881)) (node (node (lf 417827) (lf 12482936890) (lf 417827) (lf 417827)) (node (lf 6241755205) (lf 9932275720) (lf 6241755205) (lf 6241755205)) (node (lf 140753663541484) (lf 15838642284) (lf 140753663541484) (lf 140753663541484)) (lf 3309941))) (node (node (node (lf 79790579942186610048679940) (lf 136347495268376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32439284441139) (lf 108864469516296) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106603545) (lf 9932963860) (lf 48934106603545) (lf 48934106603545)) (lf 14020102025499227553884)) (node (node (lf 12013756563) (lf 138546786959400) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 105014367256612) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 101166210285606) (lf 876647) (lf 876647)) (lf 3408153)) (node (node (lf 1279072873654468628) (lf 13825065004) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12027736546106338197510) (lf 120952655151172) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 972878680487919672) (lf 1941613) (lf 1941613)) (lf 3178833)) (node (node (lf 1368103) (lf 927853686846767180) (lf 1368103) (lf 1368103)) (node (lf 999912930287337614) (lf 828755793682972680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727597867061) (lf 990907373722501202) (lf 68727597867061) (lf 68727597867061)) (lf 3359103))) (node (node (node (lf 11476885643) (lf 13422460952) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 738671709124853780) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 1062930883168501780) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950)) (node (node (lf 85771907383428) (lf 1116992771199516712) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184565) (lf 860288695843356722) (lf 136902151184565) (lf 136902151184565)) (node (lf 7852597349) (lf 91267250290726) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 778267) (lf 819754093865517108) (lf 778267) (lf 778267)) (node (lf 14497161414) (lf 972888576562495562) (lf 14497161414) (lf 14497161414)) (node (lf 139104396091597) (lf 101162855235640) (lf 139104396091597) (lf 139104396091597)) (lf 3391835)) (node (node (lf 57727112241189) (lf 963882476215369804) (lf 57727112241189) (lf 57727112241189)) (node (lf 102158438020455122562727954) (lf 14093533192) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130775) (lf 1335380)))) (node (node (node (node (lf 7158066364012550996100) (lf 1117002668415320080) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1053937981793255562) (lf 16643981396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610181) (lf 7748371182666264117268) (lf 64327403610181) (lf 64327403610181)) (lf 140754200477912)) (node (node (lf 5301985295) (lf 10469310492) (lf 5301985295) (lf 5301985295)) (node (lf 101167217803412) (lf 105013293514772) (lf 101167217803412) (lf 101167217803412)) (node (lf 51133398294557) (lf 108862657576996) (lf 51133398294557) (lf 51133398294557)) (lf 8658034801)) (node (node (lf 84628054144109948558278664) (lf 1117004865827602472) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516143) (lf 778308) (lf 516143) (lf 516143)) (node (lf 15503777959) (lf 11945934898) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 2214830097) (lf 136351522422836) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478226456770) (lf 120953259155548) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040911055) (lf 120960372670546) (lf 16040911055) (lf 16040911055)) (lf 3211631))) (node (node (node (lf 2617368583) (lf 100059182333976) (lf 2617368583) (lf 2617368583)) (node (lf 16040452263) (lf 105013292728328) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415255) (lf 101165002326036) (lf 135804250415255) (lf 135804250415255)) (lf 16846315739)) (node (node (lf 1204243) (lf 113260167282716) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 909832139095752740) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553297944732) (lf 972867686445547556) (lf 138553297944732) (lf 138553297944732)) (lf 3211529)) (node (node (lf 14698127515) (lf 98961684070444) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 15838576735) (lf 614467) (lf 614467)) (node (lf 7449960491) (lf 12348588088) (lf 7449960491) (lf 7449960491)) (lf 3227973)) (node (node (lf 1466531) (lf 138550948364346) (lf 1466531) (lf 1466531)) (node (lf 12249124504285601153092) (lf 81371645247496) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8255332403) (lf 1062964968028782660) (lf 8255332403) (lf 8255332403)) (lf 3424633))) (node (node (node (lf 9740061028098951421958) (lf 918833285130780696) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 102816619602099) (lf 122609103093768) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486494232) (lf 972858889278619668) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 819754091852234792) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 891803992060379174) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 8117396146029278461990) (lf 1892581) (lf 1892581)) (lf 3375389)) (node (node (lf 14832345243) (lf 16107044908) (lf 14832345243) (lf 14832345243)) (node (lf 113812943986823) (lf 129749620613188) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930637) (lf 101162854940728) (lf 68727060930637) (lf 68727060930637)) (lf 3293521)) (node (node (lf 88859811120682653817520134) (lf 113263120121934) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7583948877) (lf 945853783786012680) (lf 7583948877) (lf 7583948877)) (node (lf 112434676557187077582258228) (lf 990910673062690904) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 3506559))) (node (node (node (lf 13758505099) (lf 13690830872) (lf 13758505099) (lf 13758505099)) (node (lf 29140480991253) (lf 12819005460) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 747687702660694052) (lf 121510733439131) (lf 121510733439131)) (lf 2105567)) (node (node (lf 98966516703364) (lf 918839882200645672) (lf 98966516703364) (lf 98966516703364)) (node (lf 136352328261814) (lf 97862910771250) (lf 136352328261814) (lf 136352328261814)) (node (lf 7315693637) (lf 990883184466690086) (lf 7315693637) (lf 7315693637)) (lf 3211559)) (node (node (lf 86441664369572614215221262) (lf 7527136372163099492404) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497161414) (lf 1062960569982378058) (lf 14497161414) (lf 14497161414)) (node (lf 1080994218402152652) (lf 14496235588) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539291)) (node (node (lf 31338833158153) (lf 8043744298613848326220) (lf 31338833158153) (lf 31338833158153)) (node (lf 1089988771729391762) (lf 15838576648) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16577781975) (lf 9663873040))))))
set_option maxRecDepth 524288 in
private def p26623 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9021eec4d107b9086e0de821a843f06f410f421d837a0872247c4cd091d0e9e1a283a687430d141d0439f868a0e7a6f9c1bf1be50f5e26883d687ab13441ea43db89a20f6a15fc325057d0b0e19282c2858b0c9416243fb868e0fea18ac32306290c3e191830e861b0c8c18641ef837607ba0f5c1bb03d507c60dd81f0844306f4110426d837e09b2138c1bf04e1100e1a3840287fb0d1c1fe41e9837607a21b9c34306e511462678450889f133c227444d899e113215ec32505790b0619282c084eb06fc13a426f837e09ba139c1bf04e5088e0de822286eb0d0c1ba437186860dc21b6c34306d90dbe1a1836e87470d141d143a5868a0e92200c3470801112626784488897133c225433986420ce26fbc5991bed125e2668496892713342494491899a124224ac4cd092937c61a28df09d6f0d0c75b4ec98a12391a74fc3471d3d3a1e0de8e869c3f133c70f4e3f837e38fa714c3251c5139b6062825b1cda03b236cc7c10db105d60cf80b902ea053a1becdf906f907b628f81ec8dd31ba40bf4ec780560d3a762c0ed18160d3a381c7c10e051c7e3e0871e9d8717841a78ec18e861eda618c0c519ed30ae6158c309d7f08e4039821e9d7b1b443db4ebb808631a47264eb98ada15cc2784eb78096147c1ba4e93837e18f431b827498d302b4054801e869f0cec1a74c5f98be1024211841f18b9317e63484170826317a634cc69085636e2616cc2d1d26210c16988f29d270ba47494cf58c7612dc3314c2d90da269416b88fc87ff0d1c1ff4c2b985630b42158cf49857105c2098c2a9d6b137c0e94eb3834204bc0a94eb1882e36ea757c42b082e36f2373c7390dcd3ab609b863507e211da610c63d061d22366108caf183a1044658445588b611544464eab8b2e165427847bf8f821efa752cea51d56210416a883e9d570bb416d88f09d4b0bbc16c82eb10c9102e6338dc50816370267ccc751b9210546ec4cf7867600ac0758c0b069d0ffe2e583fe934f269c7524c31986233e420a8cf6972b2a845ca841516c93aa662d8da3082a361a1ffc0db07fd207e48a887d00aa207a23ac13107e211d2753c02f1c350c461918310934f269c17482d311ed269e48282d7134d3a96434884b05a221d2751c0d108013a862678466842f09d400f8217028a0c4a74fc4cd099e0fea74ec51d0a321a5212dc1b704b53a6e1a380d107fd3a6631e831098433a6460f840d18413a6621384151975390e3538e429d2f1aa419c4e95868e0ffa749c86705a221b2748c50903a53a3e288803d0a620174746c7970d831e143604e8b812e08d2189c32306253a26191863d06253a1e2a9807b044107860d9803b03c13a1627c853086970cec1a54e8388b227ba740c4f9069d07560dc81d49cff13fc1a847438f0a1d0a368c7850da1305e17785e083ab00c40ea4c0b8e8a1b4e39586d2980b302c60b8413180939f627484eb0c9139ee27084e30c9137e628f8df89cf31a24342868303ca0b140c982409cef1a2434281e7048139d62c7831f012e08ca739c69d065d39c61a6855f0a5d39be19d83b909fe0d32736c7190d9539ae72786a50d2939a61a184d1099e0dd2733c11b02323102732c119084603aa38cc7c70e31398e65a84fd196d398606d8402854b0c741524e5f804e0d3402c86bf8d7e1cf272ec0270699396e1a1804501620dd20f6c1bb009608fc0f64e59855237e272bc0710741395609f813b0741394e2678585003e04e40cd4e518e5a1c463ec87108dc31f3c3704e4f8c7218dc27840958a96168a048c09100220252726c1bb03d9392e03883a29bf306ec6fc43d989a202c41ec4e4980e20e92723c03103a539160178e0b003d390e2ca86949c83133419186470d2938fe2e580db04e138f6141842b018a03b271dc4fb039538e602d8e378de61afe3e486be89830534237864b098138d60d886f10e761e4c0e5834f0bb214c20e8c03103a118a631e86948c4b18a433d86248f3713743cd87c70f1138ce32884290bc538c6045815b02c2066a717c73f0f3b1eec3ce4e2d89ce138410f4e2b8b5e14ba35bc6b70f6a178a714c603021e0b023a7c74f0f8e1cea713c16701ed3896281802b08560d42711c417018e03b2710c5050516073270fc603021e1132367c7a10d9d387608185eb024a185c07fc6dd0f0e1f0a07cc0ff002603e270dc06f011538661a28e1881eb382c07a4e198aa601ec1d14e1780de08dc10f4e1581ea007470580bd0115382e06680cb03351bf670586fc87b316841ec466989a216841ee46678cce19e43344e138092007a708c4d107b1383e380874b8f0a1d2a706c237049d1d1e3e3874e8d671acc3a34007800e000428981dc9c171f1c3c94e09803a03f23b1c6b70ec51e5628883568d6b1ad43ca45dd8a6213642ee4e0783720a4c0e846ff8f921bfa702c1b903a1380e06780fc83a706e40e94e018f8e1bf26ffc1b903a91b263d486c88b0b0424086801e8b03161427085809bfb042c083801e9bf718ec09f84929bf3012c0f74df7899a0e441ec417d82fa05d431883050cae37d639187d90f950cc618c83309be70a3c06782709be304ec09f83a49bdb10942068d6a839306c40e44deb9bd637b465682791a5d37be3408679027a0c426f6c27d050e322a6f5cc911a360a046a74de99a9616bc6a64de787be27826f2c02f01f9) (q (ReplayFast.packedGroup 6 0x141c01681cd1f131be43a1834c9f0f181c23643558a220d527c2c47b1c910e36034854107193e0e19e85110f113e0630584230bc115ae1dc856a9eff0c8c1928f7d81b6172c13a47178e2e19da7bdc323064e3db27bcc323064e3bda60bc5bd018a3de412d871b0e321b443d78c1701d53de616b82d901d63af42f04f7782ce37927bac511007a0d627b9c5111d093dc621b8e9a9edf034407d4f6d80de086a6ffc323064a09bc13684e3002637fa7b5c5bd0bc1094605a82509ed33da416882d710b53da641e82d311c53d9e192832105f13d4e22c8f529ecb0c6c318878c9ec727b44f083e310393d8677681c89e07172478146578c62195a7afc18b092d3d7635f834a9c27066c7a28e129eb70524323849281430284051801e9eb318041624f578be204141534f55841a3be27a9c1030bd610ca7a8c6fb0ddd3d3e6fe801f04c20b02722c06f037a39127a6c4a5093e28827a5c2db020217b41534f4988b2116c50c4e8390f23a0c4f446598ac219627a3c10f08a13d1606c80d503353d0e34e862f09423bca7a0c323027a066a78bc0af0b323c5a79fc13d06250e5e09f839709293c7610f859d1e3920b6519882d07c62852797c5a101620f6a756c1051e5d04de10681368e1f01bc11947099d5a08a2119c549043d05be2c7820d04521c2438787110e6608cc0b78ebe9e7b04f474c4ee18732052477083129e77063475183129e7300ec0ef4f378c5e195a79ac6830bfa180c74d84929e67033c1364e75821e113a0bec20d02f91c4e1068e750e260c12798c13d02d13cbe2f882a487330e640a3849498eb176c0738c748dcf1b9c0aa47138e4a1c4a76fc12f0c623b7c0aa4f2d8db21aea71dc03b0a2638ea795c02f01153ca635a878a9e4f1ad439e4f259c1603ea791cdab18a610ac6bf4f2197f633b40fa8ca69e3f1b64398832e9e3b154c7084ed18c763b4278dc35f07ad3c665ff8cf103ea32aa770c21f0436154c7704e2d9c0a07540088e2c9e2f0d7c1ed46658cca1a142db415181c6054278ac72b08f13c4e1f884729e230cc40aa8f0f8dca1cd2128c5a504a13c36776834e9e17020c7294f09827204ec00f4f0783360ad41204e89827a3a22782c5fb0d293c0e2e286949e0316441194eff8a623bf635a86f28c8b19141894efb841639d277cc12f0c620c1277bc54904393bd634e8ef38662195c778c7b50e5d3bbe10683049ddb1bec3a24eeb9ce60492774cdfd05853b9e32384969dcb130c24a4ee38dc20552046c02f01193b860a484949dbf195c373c6e70fa904de09b863506093b7608181249db71a741984ed98a12075276bc13f09293b5628f83729da704c4252862f08f13b461c884948f970e441ec417d8c62195c0be87cb0e2208ca767c3911d9b052432384949d970d6c1eb4ec383423afe35183309d77166c2db4ead8e1e1cca752c3d9049d3a2e09781549d0301c404947ad8e6e1eb273fc6e10dad39ce36e873488ef04c431783f108ed39c62c882349ccb1d8c3a04e5f8c5e11da72ec7430dd9390e08181209c7b01cc03d8e109c771ae4376479182fe1e4271ac59907b538ce2818ec289bb1e8426e4e318b3216da710c35b089d387606d85cb04e503f6007801901f9385e27a8e70842f06fc10b4e158a0638d24d3c02f1c291f860178e308bbb13dc2ee47df8676397a3eec4591c391f6e0dd8eba8817317c2054475898e11d23ecc0231cc91f5e27e8e328173067c05c47cf898e3ab23e6c0271d0118e631c8e428f930c7c74547c79d4a269a3e0c3191ce51eee19d8e7e8f530cec72e4795867a1e523c3c0291c411e160d88e3a8efb00ac71e4739837a385a119c31f04650e3e19f838e86ab0cf41aa4359867a0d62153c31d054d077e0d981de83bb06cc0ee4235863e08d21c5c33f0715072e0d881ca839b06c40e6425d836e0972197c319065d0cb618c832c86570c64195434d86760d321a4c33b06910d4619d835087eb0d041fa4357867a0d5a1f9c34107e511e6263847888e7131c23946eb8e721baa39bc7390e6d1c8639c87208e2f1ce438b47078e721c1a0bfc78702fd1b963c386e48eab1e1c3aa472b8f0e1df236ec7870db90036395800c8df71cac37d46c38e561b0a38ec72b0e391ae63c286b88ebf1e143af47658f0a1d923d3c7a90f4d1c563d487148e1f1ea438747058f521c123b4c7c10ed11ed63e787cc8eef1f3c3bb47258f9e1c92385c7cf0e151e363ec878c8ecf1f643b347238fb21c8a3d0c7a10f691e0e3d087828ee71e843b947818f761e023adc7bb0eb51d4e3dd87528b271f242c9476f8f921dba3acc7c90eb11e263e387888d631f1c35847618f8e1d8233bc7e10ced1e7e3ed86768f231f7c33b478f8fba19da3c6c7d70ced164e3cf859289bb1e3426e478b8f1613723c4c78909b91bbe3c884dc8ddb1e3c26e417f8dda05fa375c6ef02fd1aee375817e801b1aec00646b98d720032358c6b100190c1618d830488ef131c23b442f899210ba219c4c9086510c62648430886b132421a4389867e0e221c6c33f07190e1e19f838687ef0d041fb4ea3837a3afa610c32318413a5e1908e969d330c8c74c4e77868e3a8a72cc51f1cb107460dc81d0815b02b473b4e55868a395272bc3451cad39862e58e609c930d147244e2586763892725c3451c9537ee25b8dfa9c0f00cc7034241864e) (ReplayFast.packedGroup 6 0xc5c37886f90dee1d8436887a107ea0fdc71180eb0bc2178c22c85eb020618bc2528131033a1a6430b87dd0f8600ec395817f0d62019c23c496b816a00a40f881f303961be43608a5300af00ec08b805684470a2c5b142158392088c5ac41db83b608543c44223864a0c8c799828f04ee00b411187b90df609440e54223864a0c8c799828f0446181c19283210f8e2c122bdc4e309da160a111cf7f064a033c2bd802d06463ccc13b8ad709da16e40f88689031e088c0f981cb0df21d0c1a885e1075225ac2498ba71c920ec45c0496b805e389a2bdc02f0af600bc20984251c4e2e1a2bdcb93081a389c5d34223864a0c8c799828f04ee2b5c2dc8b1904461782128c1f103e607d45264223864a0c8c799828f1efe2c642098b0e839307c40d98323064a07dc2898251067600b40e48ad7019e3ccc2dc84ed09c609dc3c286f10df21bcc3c487430d6a00bc0f885130d121a041a7834d0a5e0ea42ac85a501ee059c331857b1645084e30685e0839309447bf81c9151a084c2098a9e842700b419d81f10a2607dc1928321147e00ec3e6873b0e8a1cf470086fb0d6a077c3c28e85059e09dc30382fb14f50726128802d03e207dc0e487850df21d0c109842b069d084e01681f103ee1e147bf8b930df21d0c20a834e83930944016833b03e2144c0fb8f7f03660c8c192832704ee0a2c136826f017e00742dc84ed04462bd45c9841514ae07241a7873b0f12083c109896a94af0cec0f881b30de21be43b087890e860fdc29e854106a211bc5d78b8107523e3a128c323064a094413b8f3316c60a2c5424a49878a3e3a128c1f103ee2dcc52986f30d6a1be436081f10a2607dc19383210076009412843dd803a09d21acc03d1565087602d8e8d0a5d07c657981f1043a294c1ee8ad91f2a2d242888aa509f6080c01e8fa9039108760f88af3154a0f7427d8a4f04063d847d141f195e62b9c56c821d154a0f7427d835907523e541a6873b0e8e07c452b8a49044a29bc1e28a5b00d215041e6838a83e31d1437d8ad915e62a941ee81c1040607c43c24ae795b2087455283dd03820d641d48f9516922b9c1128b5d14a60f140f88203169a1e140348541079a2bf43784af39f722a92559c3cd06ad0f7656c8f9516de0d64349819715662ea41e283dd16f60dec1e689e095672a9456c8ab3044a2bca559ca6b1f4e2d647d1873f0f3a2acc1ac83a9064e0c842b485a504993e9e55281c113ad2bce10e8af29f472a94012835907520d32559c53d0a762bcc7d38b7a954b3e8c5528a4115653e96288852e95fb1d1c1c54aa5954a3e8c5594aa595b22a9457e8ace954b2a947d1cafd15b12a961938ad9064a07ac28684f906b20ea41a6873d0d6a3e8c2d2852b0c0e2a927d1c327064209327c4cf8903952906016802714813e460638f7f17253dce14381ca9dff009c1a786bf00b50d6656c8afd06b11d2e3a586ec9743081401387450e7a1b0c35a805d05b63a1257ec325064e2bf2591cbaf084a2e8257ecfa515f92c26274858295fb0c9419381e9158b003c0e9421d86460c94193821d1f22086a1acc35913af275c27d84f91565275e5ac8507159d0d6656c835913ad1aee38f86ba93af3e545b78b59032e0c94193832103d207ac00b84e9049a38d41d1837b16f60f341d589d686b32b641ac81f1158a2b6457e8607064a0c9c0f5850d16c62c241018a72961300b45844afd8c0e0c9419381eb1f5a14345918a5315fa080c77f8fa2964700b47db8b0983962bde37986b51d092b1656c835903e22b14584802d1f6e072c37886f90de61acc3a186b515ee1ea47da852f1ee62b647ca8b229f6b0c94193850d03d53dce01e8fb495ef07c41ac8fb71f2a0c941908a571ee60bfc57b4fb78406293a584cfb716122dce5b981ca96131bcc35a8ad91f2a2d242888531064a0c8430682ff16113ede1018a52958b2b641ac81f11f6e2b143cc86fb03963ee60168b1c9f6f0c94190820104060bfc5264ac5958a2d8a5b9c02514a52b1656c8f9516e61444562852e9f6b0f7c1ab4f9989be13a42bf4ac595b207c41ac8511005a072c37c86c10de21acc5628a7295af0c8c1928acb819e09d2562c03d00b60f8c1ab4abf81fe04821acc35915652ae61bd84689557151c7254aa5864a0c843e382ff15590d667ca8ab9159e0c941938a4103d207ac7d6800f002e006427484eb06b22aaa53ac7a10bc10d66191832704462a940db803d0a220cec53a873b0d660d5c1ac83cb085a0e8c74a8abf158a15047cc4a7586761f3456b842508562b2c7138a749f671a3c3104fb188f60fea7b4cf6911bd30c62158c309ee700b47b981ca960700f402e4af794e6183452641f1955e09dc57b81f104f22c0a7d7c00f003203ea581cf67163107c60f88b0295ef09dc0f88281050e3d9c57b4f738de61ad47b94f0d9e1a072a7d6c323064a0c9c0f4801904ea13ac0f541f186460c94193826f04da13ac00c81f09f571ad42974fa98de21be437986b30d821ad43ca805b07c614ba128c05b04a214ba7d3c323064e154c03d82229f4b137c0f54fa3804a0a043c24efd9dfa14ba7d0c53d0f113e7e2a0838a9f3713dc1418f9a9f3b13ec77f87849f3716f47c04f998b821e227cbc9e107c220727cac325064e3e4e28f804b03e13e46274801703e13e3e2a38e489f1b0c9c190824a9f17))) (q (q (ReplayFast.packedGroup 6 0x2f1a7ecc0cf04e13a36746805a9faf007404548a381ca228a7eac5ed0c2d3f460138fd09fa739747124fd180b63f3e35f87a89f9b0f0c7254fcb8f7e1e927e4c06f011d3f1e06982709273234c48e856512713f16015842b1f8716f471940078a2614bc3c987971c021d0c003834c9f8316f4062825c9f7f38045c54ae595ca0d327dec0c516013eee00b821e9f73138c26f82a9147e006413a4e158676385277ec69d1df92dbe20b8b6e982f0a2460b421389ee084a715c4f51c55196634d86589dc3191c7704c75895631d27dbc41f1f413ca606b8f28945311545144b598a0e2d6272bc4fb1cad3b560148ed49f6b13e47634629864618a223bc49f08ed11d624f84749f4f141c7d34a3b83fa28ea1cbc4b5072d3b6e0d08eda9da312cc76847cd86761f323c3c1b10f0d0dde06f83769f53029c71a4dfb899a37ea7d3c02d06993e8e27c87a89f43140c1a74f9588f60e9273ac6031ce90a962f682a49f2304fc2494eab8d161a142e68eaa9f1b18fc7c64f8f80920dba7c6c13f07f212d42494f858a960e9a7c0c04503353dfe0d480a3033531ce212842b18e53d1e17981ea83bb144c0ee4f43851e05a2794c191031e3c9e781827291631344053819a914f0694090487183760d0c28f8e4e876b0ed41de83b31b2d0ed66c083b51af520ce41988a71302038443848a781ce038c42d48339066229c07288b09453224c22b8a289e2b16742784f1180f2120c1d24b59805a2d62786c06f04413c06352861e9dfb12843178f371e861f4c0b58f149de706ac19c4ef183423a2a580c5bd04b51ef606380c516011d9e3b387bc9dab0a140e54eb587be248a750c37b08c93a7e26f8e469547133c2688aa29d0b3bf40e54e69882e1782730c5110a262b6a72bc2030395389e00c81ee9c2f00ac1a7873b0e32031412d8f4b19ed37fe39f879d0acd29660b380f8948f133c2688a591d6e291a593c62108cd2b6e59384cf09a23adc56d4bb1851e2d325c8c1f70406291a5a0c28f019e2c6601780fa962f00b47864b0d80de087a583c5490e7127ce58c88608f6f3ca4297465f95060dde32f84cd02ce0ddc1e384bc86ef197c0b384cd097a2ce45838e07161e00c41d48b0d06ee2e445d884130b760d243a087a1162e38121bbce070d2219fc2db868d0c423a8433f868d0c4200c459c84cf09a2183c4f983771d6a1eda4f9c5af13e52c36348867f0b6e2ce43468b61161a16bc3108b650c1a28ca583c4f509f22d8251bc1b509ea3e8232fc6870cfe3b2432f8ec9146e2d1c5998a958ca22d0251bca950cfe1a347038621160e2ce45a3860d146d2a8616f8a9d9e3e048254aca951d922a7455086510d0e19fc32f8a9d16721a4433f85b70b5e28d25d7c01d002203da5d6c4a514352ea67938e84974f3c9c1a64b1784ee0a4c2f0860d162d2e4e0198e049717144c01d81fd03b92c6e2a48220957b00cc7484aa395463adc55e460f8c1e18343058b128c1f2e743078b1a970f033c1394b818a9215f20e6c50703992dee1e18e5696e7010428a835696df16ec59e8e2296c7133c26683fd1d3e00642758e6896bb138411046b78d6e1d02584c4df16112d661a88eed0399259e4b38744813b005c045409b813602743584b539de219525a6c0cf01f52d26343867f0cc52cf675e85e2966f027c7804b2d8ede1cf2591c6a306592c6622c8998961f133c2668afd81a20ff257cc3471cc10e7e2a3839e95ef191c0a4831295eb1a743178ef28b7f16fc318825c95e7012c76a4ae78d56189a314c6a70c512b96793852e95b313dc7c04ad789da0882552c685091d1d963b2871a953f1aac30f8a978d1616da546c60b08b92a162a4857e94f708dc1194a6f8bfe13c2535c4e91c99296e2a983a494af11b452b86ab0d29295e23685f708c9294e288803d06ad0d662888358947f0aa40f74a3d8c7a198251dc5131e7125de288853092d70aa413849678da603aa3eec6031e8d1ede1c0836c839b00b40e6471d803a024a37ac47b1ced15ae0d08f10862f1efc37141db955e015c58e81db1ef62b920edca7f03b62cf4016850715f209fc18b86f30d6a1bd43ce86f90e860cec0f882250a7a15ac59b81f70a26385a0edc02d0a0e2be453f827f062e1bc419d8f7915ca1c740ed842b1685076e0f881b306460c94193897712f6259c12c81da8e3b29fc57c827f064a0c8414a82ff005a07c43038b3703ee144c57b8784862f07c40e581f7062d1b4639b87c48ab30f0c7c2452d84ba1c74377403f8366019401f800c844700bc06880f680af015c5578dff051a2c144b587dd0da2088c7bf8b1d14fe2cdc13b81f10366144c0fd860d0a5a16ec596452d88560cec2f087af0f6e1ec43c487430d6a38942ac852c92d70a3413b86d104463dfc5b18a9f17262c647c8841514e6045c67b47dd9d922cf2368c323064a0a447994223844613dc2818b5884472d8c27c8bac80af07044eb80571f190856009801d011d072629e856880cf005c0474057842a072454b8067044607240f8802d016a07cc14281cb0df21b0402b8a6a80cf088c10a81c9062e1b440168f7f147a2e2c5d6828b00ce072a368cf7f151a2a7c20980b503e228fc23cc03b1dfd0c5e0f881f514d5088e10a81c91efe07c451d8b53150a00a41118f8d16c625ac03381cb03ea294a033c5bb082e031c1a081f10366) (ReplayFast.packedGroup 6 0x32668528c7b03fa3262852c20303ea338284fc4ff09f2331a83dc4fb0a02141c6e5506f8a323932272c12709ca411c8184bcf83ee2f3a0eec1f703b935ae0138e3289cb13940934bdf97be10ac20a8d6a97bf357c20b8d54977f16ec2de8bde9777338c1128ccc977341bc5dc8bbb08262efa837d06f08561054606506f9812105c601505f882a32f282ec1f5213d31fe0fe871d8772417a37cc0130e39139626f80bd214a02ec764907b016a31fc11d85a109ca15e41c0837b1d92413c835843d086e41740498021215e3b242bc904d09c2392c27982770df131fe05e80bb0af21a1433e906f0cc52f1e6598c7f03fa2f1a858c5bb0bc542be8578bfd178a07dc5e850afa15e32a40fe8c7ca15f07d41018ceea1171d3c1c54f51985607f46648eaf18451be637c8c0117fa2f145fb8bf517a22f643c2851303620d042dd85411ea11be637c8c1b18fa32b48458c9c8df3072c71c86f900761d0c615834f19cd42b66578c1d082e32da845c03b211542760fa909c8da314a43684691840638e2272c6850cfa198c27384e509c61a4c3488e89010601f40b3815f053a066c0698dfd04e942ae83a8d46a15327a422b8878a0f741ec09350a78b3a3924833507ba08e1a1433e86630b6602f405d906f0b42379a837c5b30a8615fc2718ec92066093474b82f120de41ea852c23f049a07ac1788e969bcf379c4ed50a39226242c850c3df1211427e01d8e38a13b00ec84c509b89f638e284cc5011c73009471c81ca812b0f3c04a46bf8f52009c35f5077805610ac71945cb8b9641da776c02917713346642822519a1341e5ff8db3195636140138fa31dda395a5ebcbd7044a2f0a459cd07044a324a0d0c1a11165425e097856a957f0b6c55f5095940e21fc22d89fa8da31a84368832ea1273d141fe4de79bce27b2848c8b71de226d283ad07510f1423e351832e82db141c0b6508d889e3a0a845c42b1dfd047e0d2811ea113033c07b50878ab211427e5cfcb0b6141be0b38e8920dd421635185b0a1071a8c2d887ad1d7d42061068d0488ab3d2422a8886a0ff01fc0428dfca073308481c8e98826f26d44f5813712dd41f61bd9069070110be2f5842ea0f712f48268af720df41bc14e43ada0f60edc1d68d7aa0f7365c1d58d80834306940d08836a0df41bc13a466b88a619aa368c6d10c293be670e87dc83bf01040ef46578cae3be283cc36308a119ae3358e8282b303840ac4a1387c2284a68dcc3f1a3609fc648412d825a1c0283bc0db0801414e12f9053062141d64f7845b13c941ce0c182c2a0e3098c2e650238d0a1a2c811506f8d261a440698ffca0db10dc1bd506b8a2e0dd2834c35b08cd419e05383d693a31a844e840a381460132832c4ff07723fba7f5c6a11fd5418673a8e82a08b145c1b64f0f89be4182335d02b0cd522ce439819d116505668228f0f02b1418e4e889c907be2712830c4e10b45417e27f8fd0a0bb1a4c348905b80da01ac0cd454d8a9a087a82cc0770335415e0ad8092a0ab20dc0738860a0a7062c160505187de3d6a827c00f002e024a826c02f0126007407b4f3785b64132250c4a11e6d37d6176904e8caf37d432b504f88b640fa826c699033a116c07185d5157d412e44b80e311d141260188e1aa08f1a1433e8661078e198a822c1a1065d410e57b84bca08313ac27685a282a703840ce8153065d40fe07181a509561f040a9c7310e6a1b643728152957f04042f68abea07b0b7c4cf503b85820afc0858e4ca073051410f461992c218644ac50378a8615f281ac1bb037e0afa819c54d1619054e0a9812088ef132423b862f0eef1ddc3cf50318a8615fa78ac59f1e29099e1338310a05f1a642ea8612953b0b7c54e494b92a6214422d894a953b06940708a9ca05b00bc07b502b868e0d0c22448a1837e0d1c2e584f090a7057c04948319142213c42980e7106119ae2c2844e8c33116c42a46158c3219ac30a50298166066a2ecc5d90bae24b280ac44f202a1122813c073043d409674a8496a047125c0c58450a043176c4cf501f8bae1754474501d8e4a1ba276bc4b71dad2afe55f86129187007400c80b2915b043c1624105820a10ca451c8c3114622b2461c0e101c6265a451c0e51185228680e88a31141407607080e3127d406e17a8620a0330f1c2c0501787e210ca458c1a9116103fe08082db01fe3f5280ac1090801404e12f8e98a023097c74c818b05890a9608082a4a01f125424781431d29403673988a6a01717ac21a44dd89ba178a804c0e102ad401e2888f9ca00b00f47468fa4a007382c08850018bda0b6c30b4f2d9e5a04827ffc1a501c23c7c0914ffd81ae066a07fc0ff02493fee24c83c89ff310b42354fe3821e0b0a308c7bf0c2105b6016816c9ec33f8c4b046e78eee1cba0b6cf611f4d05ae09886e71e6d055e0ab816b02b1049e342867d0cc1048e093816d0245054e0b98152825b04b435c4b59851610ac5ac4ff7892e12fa65cc3ab19713fd602381ee9fe7210c070889a9fe3012c72646bf8d7e01827efc0471fbd24862b0856312413fbe01d8fd09fdb144c5c586fd8dfa14ba7f5c1a5065e1b4430b47b78a261eda7f4c049087a0dca639cc6318e631e27f3c5ed02021e4204ec00f01393f9617388ca9fc711644ad4fe187661ea27efc2af03dd3f7638f8f569973392c65c4fdb8046)) (q (ReplayFast.packedGroup 6 0x29e62799113153213845538a7915da087c39c822d03ba2b82553caef043e1ce411681dd15c529e627184e11ee210dc1fd8ecd04422bc453c8425051631e42948e32941f132c279850915a21cec35983551532138426384c915922aec5638aa7086e088410f8ecd07b2283a568cfa7069210945664a71964a13cc54c85091652443c5388ac7078a2b42563d0fb158e0fcc732834895a3131c0168fa7220e444c3a080b517121e0c2128ad0a21f131c5648b971f4e441c21283c50e8202d43c18ad1896205340484a7189e6138c2658a71086e1ea439e875907d202d41e282151d2929de1458e5693ef13244fb4a71886e138c26f84c907f63a5400c8375072227dc2128a68948710dc1fd46f595a22d1427986f50826444c1f980270ec61d041a483b91486142453846f5968a1e1c56884e309c213cc26584c70dea14241e38ac70ab22b041d58a99159229dc55d8355165f1d2435987530e760e24001834c94ef13247b8843714ee10ac4fb46f5968a1e1c24c84e10dea0ee41d591108deb126427984cb09922cbc1aa8a990dea10ac712873d0eb20f9c2d78b8f17362dc487cc43714312a66264841f0c160d2422ecb2d08b91bd627184f309961bd41a4873d0eb22a62597c4e109e6132c26387490d661d6c3a9873b07ce0d342d780030712444237ac4e309961bd454cc3e70b5e2e3c54d8b9b1ee22dc237ac4e309c213cc26584c70eae1d643a3873d1f460d34001838915321bd45978b751ee22d9a597c4e1165d2b465a281c115a2142a597c55914c52b4656883ab165213cc016911309c215645974b7d84462a2a568d10721f202d42d283c70b02024426384b714051e1e3c38b4495332a2c2ac8a8e8ba317443c447a382ce3caa3c3c4f30cea132c263817702e219b45368a99173e0edc21287a915fe1cec3a287410e7a02d43a386fb0f061d6488784b107ce2b445d585b1029a1eac3d180910dca1c2c1e2814f16fa1e1c1c4806904512a66279802722262e3427191151cee2a6488bc42b17054456265847b16fa0eac3d4873b0e7a1d1c3ac910b07d20f9c5d580b50b4a0f1c04884b70b012e0e2638a1a8deb107c2128b9717061bd45bb510f898e443a889c41322252b465d5850915a1444e1a78e6507e544465d18b7f0ab22e3a1f9c4c7099216ec1f94aff89960fa439f834895bb2bfc72c8adca21f19442574a89884a10ac5b682231511443603580711c21442e26584c70a760e1a1aac4cb09920d52884c2011da9441e2658fa70e7e0fa287cc4cb21f144162e0825a9743144c01d873b1742380479c4e3d8b3238f4119510387c6264a7cbcf9713b51c1e38387c4a2030c942fc869494b701ec52d50ff809643fa646c5f70c4130de646828b050230da87fc51f06e1113e2ff844e991b30741418c8ca1fb3c0c13750218baa40822e1c5c70b861a52657c40f195d43ee2128cbb882632ea87ccfa707ce1cfe3ad873e8ecb16f40648b010eca0fd2329c62f093a194a738c0f101e631a2589c09f1ce12c465898b11033543de0ec87c8a1eb17d42f984f0a1e7152478650f18d5a0bdc7794f538bd6116430b4613820617ac350832f0e621b643b487bf114e3d4c20b8612a017040c22c900aa1c302c42d090e107b139ce739908ea1df1a0c2308f00a1db0d6c79750e7814e166470885990d4e16dc8738a48a1d71a9c31c86950c763922874c01d0749439e3538cf480c31a9c2db405f8bee113a000c0610002017a7ffc2df1ffd439628d86948bb317648724ddd881a10946ee4c73984e3abc63950e5933e24ac2ed893aa1c706ec12050e19d0e0902022c04506dd437e0d38330984f309c6e650dd89be13a42be50db838614a465446d185d61b4286cc19f02d5435e2a2857ca1ab1a1433c85b681df0c0471440e981de001407450d3945a28d425288c6a13f24c449b84a5113d3fc6283909e8447059c11149d18d3e2742152c2db05493ede0138fb69caf009472b4ed78c763b5a7f1c6031fc53c1e28f8ff0872f190c1cb4e138686384a296c1b70a5926ae1938f06934b16842cc824c85ab0b544d582d905d626924d5c9ab05a2270a7b0c2e905d6222a7a4cf6110a9312662490d31e92271a869c2eb05de21ba868c5671c5e0d226a9c3af1aa5320e0fd82011905337e66f8d6f03ee325a867c16720993d261748882945328a450f8f49110d43361e18e808fe30f7c3f847058e0a1b6a865c35b1ce943262058c5f0842101c63750c7824a39cc195505f8946286a7c4c0790912052a63cc507005a3e22613cddd082a31e260fcc1f20be309a60fc4130856307a862cdb519e607dc6564eb592663ad448d50c380e20f14049489385d6224a860c28d0589146628c81ea85ab23f448a82d511e542fe47e891505da210a85ec457125d303e514892697a713ec01e8e389793303c5e981f7179142ee1ef8a148863040c21850b997ca335c0fe8d4aa16f3c3c8184f9f80d23e7a85ac425081a3032859c1ad1d2d4296342867d0cc53d4661581f51ea13f0e1a1837a979f2f3c17f4cc98a063322272c4e5024d3126422891f05da23fa621c03b185531066208c490826310a272c5b309c932660138fc2990b0a7c844829697ab0a7c5e7c2a905392f0e2098e32978332145e78bcd178207ec5e14bcf979e08040f98bd4979f2f3c5f64c85993208140fc81ff1909) (ReplayFast.packedGroup 6 0x140c2129115173d12c60a48ee6871300240a884b113ca132c2638a0d0fee286c3fd835b0712408c1fc8f148963132450c438987aa384421b8367031a125c0eec63f0c8613c20c3c5991c2105460c3815100062d145cf8b5b076e10944fd418783ba0e440a88003168a2e7c265818714190d1605383da83bb05440018b45098e286c5cf8187884a2d6a0a8c003168a054423d817b94da2d6c5c680270a06444a0bbc4c913d105461c4817703ba05440c3817b00f20f0c1d2418783ba0d140048b450996131c2628183030a061c3fe8a11096219cc1ed843b0f620d9c50d842b08262a3c0b184bf1cd611b2339c68b079e1142258c1dd0996131c5088185086e0f6c2cc8a2d0962280c25e83e5035220a2258c1dd0996131c5088185086e0f6c5a283c1096211844f544b18d0a19f42638a1b145e17543308a3082f7077426584c7142212c421b817b032e1a4c1ed417b83ba12c42e5843902a212642298003168a131c262817102f6066c03a8f95143610ac4f58461111e28bc2ea8a3109723a6446289bb0ce6048416382db1c5226c2339c673098e19b436b86dd0dc21f0c7598617139e0b1c74b44b183ba000c5a28757170507765a2800302ee11ec3ab84b1168a0024001815102ee07741a284c513f61fdc1dc8a390eea2eaa258cb45000605440bb8e4b03bb11ec26583910eae28320bbc00316b505462a7854b096211ec1cd81dd0932132c0a8846113c105462298003168a132c262817702e205ec3368a150baa285c6fd88bf110a038c0a886e30db21efc090900105da26b44e483250c061aa434a44b18a8e12c40018baa89631d6c3a784b08eb7132c263839314211d5e2098b8c8e9f131c501856312b912c62a585470996131c5168a110b6e1a9c1c984ba8733080c4884389898e13245124387886e11ec7ca84ed07f50d5611b8f0680072d140018b1f0b5e13dc1dc8a0f15be2a643ab87590d661cf41aa8e2506921ea4212841315c229941a484130f520e1c5318349084a1ea421b8a69098e13241e1847b13fd0e1e2098a8916d1000e5a28003070e2d7c1c484250856104c553438989ee2d7c1d48a99173613241a4873b0d661d841aa83f316e243e45c7438780060e241c38b1e871f00c40454387878a0f1c22983a9168a13dc00484cb098e1d3c1a48aff0e761d143a0873d016a1acc3b086fb0f061d641aa83f307ce16941c38b7916ce2dd425884af086e0534325857d21ae13b454583fb14ba0e6453b808b00622b021c3c4cb168a13dc3a783490e7a1d641f385a50e821e0c39d87470012131c1c3838f0a6e282c2be8af10c9612ba3a7c4f7084a10ac2098b7915262e243ad835516da3dc42768a0b14d22bc43d4874f071d1d6e26584c7165d0e260018b45075213dc1e383c507122a645ab841b0eb600c40178ab50ede2a1a1c4c4f70996131c5aa8b77172e10945c183491d9a1cec3a38389071e018c58d8aee8eb713dc2658a9914f22d3c5ab876d0ee21d1c3ad8781071e0fa45388ae9016a27e2505c4cb098e3c345868ecd07b228424fcc14d1c3527de1ad8a1883bb132c50640158eb61d22001cb1f00062d1427b8009002a444c0168e4715a500565c7801516fe0eac0ee8ba313f610ac54641dd89ee2a642638499084a0d244fb8a0b07f227e200acb8f09ee005424c83b7084a2a641a48a0b13ee13b41fc8e48802b0e0c5c78ba3222211ec2768e77222e2a6a001cb450012000c1db83ab165213dc26283450a8e2924725857f0b0616643538ae3002a0084018802f2226076c875877515d615642e18acd09e2146c0ee4aeb89922a3c2158a1895bb16cc34a400380122d142658add00060fa41f380b50b4a15fc2a38091098e3b5c501400389ee2a6426584c70eae1d6435987470e7a0d541a68e2506920084001842508260e24545857f15c22b8e86180711c96439c0474ae196f22df45ba4a8b89da151c5ba8b6716ee3dc45454add968a13dc54c80090996131c2c185810a6e13b42a385a507ce1d5c3ac86b30e8e1cf41aa83871c4a0d245b38b771516104c7b88b7494df0a445a6438f8996131c0348541071d1ec626584c7099228941ad8a108eeb15fc2c185990d4e18ec34a85fb14dd1dbe27b842300520a2c53c876d0eea1dbc35986fb0f620d5488481cb1f362d2c58581f715b92b7e26583af22160f9c3a8c7590ea12b462cc8ac98d5616da563c6ab0bee187a55dc01901ed29c62638a70954f2e8c5c78a8d84462a6a53cc4c9151929c620d84b08f0f08047b9400980122c7a37ac071005e023a22ec3c500e2023a004cb4509c613cc3c386f5001211740158a71076e109454c83490e76282c3b083f294e3138c2798ba315260ee45078a990eae1d645cb86b30e7a0d541a48b6d08263dc45c4445d8012138c279911308ba282c1a68e6f076e2e8a505c73b0e7a1acc3ac8355141e2e8c5c78b71076e10945cd843707f6132c26489f707920e445054a0f89960ee42d783e6801313cc2848009076e2b3401681dd08ba283c5cb445d8992107c305845d069d283e279802d22262e242718f71152610ac145834f0e8a1bec72b8a6883bb00b45b6851106aa1acc70a820314d1002628484e109e6132c2638ad10e761cf43598e010e8e1d641aa83e714e20e0c1c4838700060024031806909b6283c53c8aeb043e1ce411681dd15bd)))) (q (q (ReplayFast.packedGroup 6 0x3f9a638d0a7068905660d2815898d70bb47f5415385be054a630c4a920bd2f4e1018bd28fe313fc2b347ef8fe21fba62fc0a71c211d4e3a98f9e9883333c1128c7c8dc3333c3708c86987b333c63e822519e13096456846684f7309413d8c8e8d931b243f14b238d3a437a3d6d0850f5a2c8a61cc1a7211d155605885a10aa91b860fb8d148db70384091c05502451b5e6d88ca7050234a2364c1b9037642ba0bac6d70db61b84364817495e31a0c33d8af1062130de3f680831e113036283905c97c710dc5794bd786220c345dfc55116192eae0fe820319011d9e7a9876720152ea611b824c811b059c038808c89af135c6ff4ba393e222dc25289ea973f109c20a8d64963f144c27d81f70a6127e6345867d0c3d102e62f840b13f22c7a5cdc1fd18552e665df8be30b823032204c41f081236ea202c41b083210146e04b97893e12ac5184b8f88da39d25c6c24905fd2e260d28e73114d2e0e7a88bb88fdb3f0c3f64b7f97ae2fba082c5f102092df6352862096f3060c19c4b77858e2f025bac5f905852ca66358c61082633e22e9c027165105ce1f8843302e6397a2e7c5d30b9e3f4a5b8cd810826367a5b6c6830cc5128e09884a30ad51dde2f587770f9d2da60d2908e820b0fc40824ad3835604f45694b678aae3bd25afc4f91f6a144472e4b5b85c60bbc4cf4b578d5e3bca596c45f165a0d2a5aac1910d292d3e2fc82be969704f41864b45878e024a3fbc25f057e0af434187f6965f13fc7f04b299f9e0172592c4710719077e28a81de963f31c420a8dd4962f1a0c33049f988a643224fbc9f913ed2c2e2b08f1895ff0ac40f74af183020ce2577c1ab1d2d2bb61bd8f6295d736846d6840d1b052ba60c5818302d12b8e6e98dc30826377a570cdaf1a26089465346658d4e199256fc59907a919a6058866895a70c4c18686791e863bca566c13901e205a2560c5c707f52ad62308ac6955706ac0b44aa798b232ac1458db69537197432d86948e7f1cfc1f54a9984be0c02549c079074d18fe61b863e91e30b7c16688f0951f150c2a28694951b416c8144a8b95ee24c2431c2e711c520e6451883901ce218a544c13f0c911086142842114711136084844c950f41ec7f88e628c4f1ab43134a799e4629de53b8c4b083e316a53bc4210846361a538c5f70c060bf2536c6a91479086e10f821b0aa20c42535c51b0bee0dd2226c5f7089929a61e28aaa93930f844e44a6587c2248a531c02b069909762de825c800f13e40034a5d89f2144c5724a398a0e2c5a517c59920d528b60538186944b2334404805510a122b630188ac942b2ea47d1463f8c7e32da508c35b0689283e303852a9417153c24083a480f701ec2a9821e93ff170c20049f985020a2c61a49f798b609fc69745d984ee17624f0cdb1085636024e7d051086505ae252816a93773be471449b1899e3c124d6c2f103dd247e7818274911f08f47264883888e0dd242fc1a902d11ff611b8a6b0e711fee18e81010dd51fde0c583108fab1a7409884a50ad51f0e2fe82c3058a098c18042678c82099a3d8c6ad035a0ce23c0c35b20cd1dd601d84f91dfd1dc60f581e909d23eea3b7c6ad1de50d0e35683428deb0f1437a476d8972199a039c21b00e641623b1c2f11fc5189e17a85f90c4d1d6e23e83fa8eaf311c20a8d5c8e9f2f7c62046e3a03e23ba36ec6dd133e0bbc47346dd85c60b9c48f46758b961f72104c529041119ce339903d110519ce17082ed10bd19b609181a51e3d032606491048cab151c1d24643a006066a050d02b089a066c06880a08c7f070461b8d3104fe319a31cc4ff09f2140c6f145fb89f233221c2c3851df915560de90e289930c940838ffd098b17e4160444f8a2614ba220c323064a0a3c1364349834a069c3ff421386923b0410943f987c6255a1fbc3ab21163e9a1f9c3ab18f10e762dd83f687370e6c61e841318710e6e21584151a710e2635785b68287051c0a1417782ee19521b4c3d50ce638421a3c0e113290d0e17a8ef286630d6c321417b829212c41ff817a832f05240bdc647062105de3ea87370661056616f815882e317dc2308e2082a3276c40e83e513d9002640383e51265000e0a88003168a05dc0cb8171099227dc004819702a213241a14009832e05ec0a8800909920d1c1b4819702e213244fb436994320fe43fb83688687190c50c41438286007a0cbcb45000605442658a0d02ef0e245cc4171899627840bd8151000600245a28675098a05c43368343068e05dc1fc87eb13ca3c541b4844106ce0774278839b07b238444b7818d032e029c34a881d073a27b41f289db1da227c42ea89ef0d5a270484190df0aae1cb42aa87111df50e7626286390d5627c42ea89ee86d33c541ea83db0736064c22784f0868713241a18003168a18fc50c434382f6054432183430d161a141e78f5f08990d0e0bd85fb032638441ce810902a2190c1b4834300062d145c6863f07e61d8c3a08003168a2d6c3f58503069e008400f45fb82a2190c1b3834302f6002422686830bf619cc708839b0fd613c2339c18d07a2125a321c44b0892064c34583da8713107c5ad417b898e27ac0a887b106f1054626584c7099205440bd8a2514220f641c4843707aa419c2cc824e87130e240018b450c7f2e342098b5a82f7000c5a2817b0712000c5a28b5b14da) (q (ReplayFast.packedGroup 6 0x2c066a7828b187d1c6e38d8b008bbb11b453c44d19c8a134220fc60b083e17747db4bad99420f3464f4ae589f22b925d0cfdf1c9a1a34827421d8076144c10e4b9d851232b25caca45011d2e46067801e970b02f405d819a96f706340c980dc96d716142284b658286124a5b1c0190805123e0ee848e96c3034c0884b518d1212525a4c69504e12d1e246854f074d2ce6245841a9667077424a4b2b8c76052a594c07f003d2c9e33f801e828b05140a0801e964b01e41d24b21934e413a588caf70b9527de4fb8e7718352bee02a81a305d23bac61c4af184be2bc256ecc6904812b5611b807a8f33011c021819a8f2b063472a8df10b3a0f6a35ec5bb1dcd017662c8bff040a364401e805d0d7a1b0c35987450f321e546c28bff1f4613e41ef8fa480bb00f4102811700460172561c30703352ade1ef89569567140c7634aad85063ef2554c42b0efa302c7d04aa382b6066a1d8c3b116492a6e5948a9b18de109462e4a9b881a103c6334a958c7a198a548c5f92035185629482ef0c291ee6282827f00523dac60b87b90df63b5201ac0351df52a3e01a8eb28fdb00d43f64a8d806a2b72533c03521f9297e01a8a8c94b300d454749ff806a27fa52bc0351535190e01a864294ab00d47924073806a01ca050c0350141247e01a891e899300d42644a4b806a424a523c0351e4d291601a905a8b8700d42e149ab806a44024d3c0351efd18a601a86288fc300d452b4695806a3c0a348c0351c251a3601a8f408d0f00d46e1467f806a3d1232fc0351355188e01a87e08c1f00d474e44d1806a367a07ac03501e9133e01a8e0a899b00d44d34471806a1a520cdc03503350dde42490bd124d0d5e1ec8f1c833300d47598370817f136c2f14035833202fc52c803514be2d4456185071672398455682031cae31e471c86f307ca3eaa0ccc471166613342688b7a806b2ce473080bf006a291455b802703320eac27c834d0e761cf43598e010e8e1ad41ab83e3079a14bc54a8aa286af02fc5228e6114a63e7c5518aa9152a2e2c0378e2b045a08cc56a40359cc202fc52c84fb06ee0eac016834d18f21cec1018a9517221acc3a38a47079a0d5c7cf80350ffa292a1bbc4fb1cc229642388b3309a229541bb82031cae1bcc35a8e2b0a5e2d841f183e5078e27d21bbc0bf14b2295455b8aad0d21066627c8e61075602fc7d18aad0e763f443598203152a2acc5514195848a0bfa0c8c0251f3906262818b64817f02fc267818903220ddc2338a2915222cac5ce8a6700462ce427b860f040a3a3c4458b6b082e2d8c5c24191817e19fc3468620831302fc33f84cf0d1a2c9c05f8199032a19fc267818903221a343118a29162102fe5908ec90cbe1a1c33f866106ee29642388b33099e133425f84bb029a0ea40e88e47051a138c05f83fb169210ac5ca4ab18b7628da541c11919ed29665a38a5915f62e84558828b1506033c13b84711eee2cca5d0c27703a12de600e822094b329641418b4694b309dc541847114b22cca5b3c00f1c992d961418c3094eb389439d8719018a16f47de85031c4a2cc43a082db14e92cae0cc8195031206445954b49805603b4605834a96633894015896696572c44533811715212c3e77f8a0c952b075c5c881fd14891ef65d08fa288e319fc34384990cc611c454a87bd14412a562668b97152a12744644a95899a28c65cb88c4938f127424f88c90aee231a3dec471118213345d640bf899e133405f83fd0f7925fe008801d01f511c624c8189032205a45878b31169225fc26684d1138e286c2388b2b14d22a545a349c7881e10345b2497f899e13345158a3107e22882437c3e31419027e18d809f203a3bba339c673138e21bc173897e969312645a44adb89da138c2bf4aad807600f456d4067801e019a31bc4010c6e198a3e9cb670b6d1f4617585290f5909461288aac82e71f4c39587d10ed205ca578c2f115e2414c160867916f13c2e3568b7909892b762da8adc9e1315bc2ba84f09e0b15c42bc8e449dff0f8c50e4efd909224d422d89269df70c8435785c29df309243e34ee99e0e39d2773c0c7082a0fd276bc503084a0ef432886b70f753b4657b82748bbb1d0439e87a10d6a177271fce3f09610c5631583149d73256442a845712b53ace0248f809d57129486c4d03827a217a645cd03191608946964e77995a0a0c6454e738d5233d2738c0af003d39ae78383d921fd39961f188068e971d2c1ab4e638c76198272fc06d20ad39767ad8fcd096114d6345867d0c4114ce07282df08ae040c806832a89a714d426985328fdb145c87241dd8fda07720a1c7ed0285394e3f68f0a9c9f1fb47844e458fda43d2710c7ed1ce138563f68ee89bfb1fb483f4de38fda3c526efc7ed1d55374e3f68f4e9b871fb472247db8fda1f6a6ddc7ed1d71085e3f682169b3f1fb47354d398fda394a698c7ed1c9d344e3f68dfc8b0b1fb42c2401f8fda007a278c7ed09e127ce4f9899e8b8317045af475f8722317a38dc75f0e35332627f87de8ebf1d7c1f54c7b818a16f42964bbb834a431a563cac705fd2d565dd8c7a959f22b417f4aad83e22b3c0fd8aac95cf17dc2308ae68837063c5aa4409883610225d0c1f917411e1e27d87869107146c441475b8b8e1d6a2fdc5070bf5323e27d91088883033c2204c698fda1b246344c81863a) (ReplayFast.packedGroup 6 0x16940e285b7048e40cc23182491f52165427a85110e7e089c1bd87df1c960ea464e8eff1f46081439e8c910d6a283c7fc47df802a089c65044638b4a091c0e285b7206602d45ed8463195107de016851303ed0b56272830083ef07dc57241c59f52092412385a50cf61aac0e28d9117fe02d402e82d5038207447238e0704ee0a34279870d845636146d98d2d1b6e31643868027085616f438f821d1ad50b5605a8db3044e32aa02ec37b007a31fc0e88e4709be13cc27087df05aa017480e42d585aa07ac6ae90f919c51f7e6e58d750fbe0ea41d58e4b1ba131fe5438c7f198e326c8738cb498ff00f48638d7503fe38e448a82e111f9089e27d90c6838b1aac33d8249048e169411381c503a20dec5f982c11c0e0a346bc8d93189a34840c4811905fe362c5c7cb8f08d50b0672384f309be0dec0dc80b518fe35e46c78d41077234641604c7f85aa07ac6b08d5119b61a5e013821c838b0714280cc9f044a3432231c2250a02399a113c5a5048e09247d4867b0d021aac33581c5017a1a5c05a837b0d92350c80281c103a2391c0188e07051a138487d8227148a2e1400a8b5f1c960e9c7e683a90912114474184631afe34446d58da50a7a43425afc33d1a1e348c6278d9b16be35ea113c03d058e02d487a90df00e22704196872f0e16089c87e8d7b18fe33aa87ec3af07d543ee6c18d1518ae36d469583b9004e14f455483eb21a205346cc90cd1b5940162d2824704923ea4355867b0d0207143358d4306f602d4543900519523fe664e83b90f521cec35982ff1fa63dd47fc8ca4a1eb0abc17f5005844a399e8638d149a870cf439f81d11c0e0a345f88bd9176e2ff46008b5f17b91cfe39f8bc4975b133c816466b838a02d45d6909906f61b2487a866b170a399c241cd051a9e34fc29e83b907d643446a184831a91399e72384f303a200f416a90e5203a0a446258d8300464012335ce4709be00c401e80b51cce19ac00b8e4d1a9634fc66b90f983fa3bfa335c5850cd611ac6a34e679c8e13cc0e880b505aa439480e810f052221e42358e66a1eb0dec01e80b5175a2a1c6488c9d21cb0ee43ef5099816a2f145ec8bf11c8e14f41dc84e107d630045fa90d11f9a2fea68ccdfd18912eb611285010e7e00f48638d092132346239fc22517b1071679181c5193e2fcc6c7820321e907160e28f2300f602d45d641c5816a1cfc0e250c7804a439239fc07b06f624441018d83218e36620e2c0b500f60dec48881c517ea1cfc5f850f586f62442875c50116cf009410ec1fd043900561d7801480bb0a4402e42c1858e0b5416182c116ce0a445f98d93189a183408b887ca1cf081477f4b6783aa381426f8b66a00b08148024b5f836a14f45af50e58406401239fc3cd0e7d438e1438a388e7f0ee439f8e6e8ea3141c0fa8fee87d70f341f587511f3d2eb65e28c9d175a33da241c0710786120c1d050df9a260bfa441c0bd170a2a3c44150d9841a23e23efcfd10fbe270e17782e9138532e61d48cb8a1a313fc212865121a142660ff82872131435e01d81f50e3935ae70b8d6aa193180c23350c7879a33da861c55108e1224e4498872a0470c8c1839022a17b0c2479250a78c06043c161828d1159424e6db8d8518b206246964ac589be2b12845ccf117fe07f46d95083897a398c261507f915a43fc73a507b9d063f4c87f88aca0cf20f442082e1109509465e082510c1e07aa830c10f0c06097c162505f83c6007a82dc695053941662e48296a0af17dc08850539eb60b12598c42b1661414616d82e712f140ee03b82208c2f1a7c30b4e5f805e397a815ce450c3d40a652c857c9ca701f472950238336034c5a4501f94b219227a0ca45012513be2bc85711eb5139e27784e70af9228e00b8f4091130e547084839914620e44444a918d5a2a4280ece4709be40ea80dca8f06e540363cc81e8a0073d6c2384ffd85e618827f8c0831b8534767f8837a988f326c68e8c469fe30e04230906a9fd717e41798b7c9fcf1a944d54e8f9c0a07540078e8e9fc3166c36483270d5639142384fd388a641827e7c60f03dd3f0e238860f1eb607ba7dec2b108e13eee0d782ff055e066a7dbc42715353ed654d842b19f118fe06e801e873718fc4468a9b04fe0e6a7d5c9b10bfe13c27cac46d191a11927c0c3610a413dfe0188fc89eef166c36483270ae613427b9c5c31ebf19fc74a4f5b8c0217f42784bdb97b608945e64f5183ba3d3e0a184949e8b10ec75b454f8a9e11c268ec27f1a393d0e2708f0c9e8300740884f278d2a37ca21fc43f02213c9630d861d08e13c8e58684e11c8d399e5f88e671afd3c7e27290369e2b1fb46dd4f0380ae247a59ecb3d01d93bfe01384f92009017602e8d4c9df739143104eef9a7e0eac6a14e2b97a2339c6698c291c5633ca775c37b087a0e02773ce130d062df276ac63d1c253b1e037821a9d6701b40454b5f885616f45af4e9d8a122e02747c4df03dd2bfe28e8afe9cef10946da4e6183ae07c434a82b714b213c2429c06d10a5017602e8db29c57009c5544e138d4a1982705cae521fe144464f4dc383de393c689819a9b3f393c42f4cf789fe0ee439f87a898df06340c2816898cf1a0c33c862098bb05940af819a987301bc2a98e871cba0e9a5e7cbcf060100561e68a53002a0faa618c73f1f45305e215828b1471))) (q (q (ReplayFast.packedGroup 6 0x2c240f580570905171614e825d87fe102a02bc057000a09742da86890cc6433c0ed4057800a097405a82490af6015c0f885b50b4a2c744eb8a411f663be4526821d1629015e17f82f904ee181c0f8838106f62c744eb81db155e015c5208f7120ba29cc5308b991785134618580d704e9097612e8875000a091c12486c907020dec7838bc112763be41da85730ada16d42d986c909a234c46dd84710b8a26c481c8deb09e6238484088d8927715cc2b685b51df509760028875048e2c240f58bc10b660e0412e8ef908ce28445348eef12351a4e0248b21209e1a34349425d800a0dec43a8247161207ac5e085b50b662b9c27980bd0176097414f8c6712760c4c0a08b49061d24ee533888d9bd623b243ac0050b66092436482ff05f221d42b685731c8a2ad45468a5706f602f405d825d053a3a4c56686f890eb092417f8005048e2c2443a8ab509e60dea43ac24905f20bfc0028b090b6a16cc1c0837b08c23c9405e80bb04ba0a7443a8a2d06ea0064547904f027a247a43ac57b14d201c45058f17111a004c43a49078c8e4092459c3251a26007c0cd80d7058913462b9856d0b6a16cc36484d11a6236ec17f84710b8a0a5a446c6551da20a7243ac57b0d92151c55a829d16c20ffc43a819b06461a2413a849321d121d60a18b24909b17e47fe47df97d635bc1018c968a5713e45d3852a8e1b1b2477d46fd82022eea378c84912060b4c47a4681924e1a046218bb88d2f133c07b4693827e39ea340c9271772223484d8c728b2f165c4e38a308b2f28842cb8a1a8cd7280c4fd849f117917fe48d89270952227a2cbc4a5138e2302279ce3d0466005c1ba44899dd6119a1dac36108cd097672f8a8f0c8500565ad801505ba0b9443a4015802a267a0dcc5ff0a4101762ff8f80802b0bbc175885a800f0c8c0cd40058b4a02d412380151e0e071405e81b900ba181c3558e310b6e165c819825d03a2391c003827709e61884703828d000a2ffc6c284890d2e33c2002c18b1c8e13cc0e88277016a19ac0a680871caa057c0028463091207f47154005876a0012335c27700623d041d480050a5f118c24481fd19ce30a46698fc519e512266c18db51a563f1462b446398022fc45db8fc517b90016002846309a61e5c3a18fa319ce1224625446399de41946c1425d848e017435585b72066005478385a5016a2a1c2318c410e7e165410e8027004a3272003ca8f1a3a0662002c27717fa2f446008bf117b2144c1dc8ae50a5e001c002802b0f2608345db8719052209745ee45959952089468a44639b6633c46558b6717fd06e634086930b6d01760e28247002a3c1c124846305fe0c0402e81b91c8e00c42e090a709be012486f83750acb28bc886405d8492118c180827705fe0a8412380151e0e169402e8f1917fe36cc67885131476380437887931cae14bc27b8cca80bb092423182ff0542017412380151e0e16942b2859509ea31040fe85130dfa28ea2cac5650492118c180827700ba091c00a8f07016a334484e8ca88acb017439f4463838a091c00a8f070b4a02d423181b91c8e00c426f84f309d23be42ca44e99fc60b0c70a804900e228b41ba446380ba091c00a8f070492169405a8bc10aca13a43e38fe3181e19ac6d984671982118c67e466b88ce3042274cb7f193613a45aa45dd89f608722b2c247002a3c1c5e081c50492177436487c71fc60b0c68c80490aca28bc2db86a7120e24ec176884c8bbb091c00a8f071782017405a8b7f16aa00ec38e88b28b8343045c6459597ca352c280ccd70d2e34fa274c4631ae91226011821c890742bc488446389f62d9a160cd05192208946a6405d817a071412380151e0e09242d280b51ef63c8c160804900ba0bfc77c8c911a96335c6a690eb17c90b061608247161a13a405d806f1e3a3dec05e81c5002a3c1c12483751dd6118c02e82fe88c7091c7b68f7b00de0b0458684e901763c7400a83751dd62e1418380bd0d0e3c8c78380b51fc63be468d8c9119ae353484e8be48583091c58681c51ef613a405d806f1e3a3c8c05e80151e0e09241b8804900ba0bfc5e08910838b19ec54b407389d20dd202ec07305862a641624015802a364400a81c50b6e091c7d482490b4a02d416081c103a2391c13b84f317fe0174703828d0e190176345853500b90b0600a81c50b6e16547d485a5016a2ffc6d98227196a32e45074015838a16dc1239033017a165434986850d163ea412485a5016a118c0e88e4709e6140400a84830a7a2fcc6bc8d930772009c7d190d1043a1cec6c68ce90e8e3f3428c906f1b123ff400b80190f320e340af82c108de0a34187814a890740cc68640158b4a091c1248fa9038a16dc2ca80bd08c6140472384f303a20dec81986930d1602d419e87df17b606d429e8c7f0a3241bc7fe80170f3200547e68e4b1f0a3b84244866b1f721f747038e8308d617746298d9d1a4e17046bf4015802a00f472384f303a235ec87284831c0e0a345af4c7f8a7a005463f80711f9a392c7c283a91dc2331c0fe90d91fd9331e6798ce721a233b263fcceb0d2e35ea5edc5a5048e3ea40e285b70b2a118c28087df206602d468583b9141f3e8c39e875907d91f7e0e09033213114066c79033016a345429e85011f9a392c1d48d831b6a43446d64501a1fa3662231c1c50b6e091c8198501016a) (ReplayFast.packedGroup 6 0xd2a495c92b13ad27564ea89c5094e272a449c8931459274e2088fb71b8124ae1db83bb1ab92406495890105da211a449c89305d20bbc4e94a2d920624d41768848911740d470a42e185ce273216fc2e105be222a507c4532119280e6a683b91a7d275e6b883b91ab1270e06b819a93631aac310495b8de225124a6c4a9095a28824a4c2650619251649b8849124e240c81f889e917b282445e903f13f524f66ca8da9076635fa47ecc53194a09fc69348e79b4e32945fc8bd31b15238634e8b530f81076e0ed905a91b30c2414e48b39cc6052a43accf91f6a3ac454d46a18cfe27fa349c5730d4e36ec69889b08d033eac2384033806629ba309c1eb158a07a2297c07d0106007a023c13f008d149e0868e5285d70b74175899e8a0318ec23842499d922f02123c36306f507ee07880f3003d063e5e48bab19f607d465f4047831e106c09e901e800b1a4c02382470b4a02d42808047049200142d280b5128a07ec42882e90d01140643681fa8917122c279c4f3195207fc5fe44f3840208145e2448b9a9632441018be483f7122c0fcc1fb17fa07e467741fb840a07ec5e8448b9a9634fc5f284f90a01011e0238249060209dc17f84f3058e001434090af1c0e429c146848b129a14bc4a288510bd6040c35081a5065a31ac5dd86130e620af429381fd0e3e33cc6148cd30b7a385a2e0c42b082e35f2279c37b048e011c78390af048e3c1c12482ff0602429c27985c102163a7c1ba45c184920c0414682471e0e0bfc85385c11eb207141ba800f1d2113ce12482ff048e3c1c364859906ba3c5c27981070062443400f44f3945a092417f832506021b242e087c30d0607142798f090a8e14242c146fd83e2293c0fa8aae808f181c16380470d0242bc29781d08d030924123800503ae3c1c7d4894910a22514340893c808f1bf4002824908c2011c30382470a5e21b6783837a8a5f09dc8578e07051a14ba37ec0050702253a349c00511a11a060d28b131ca20caa321c56f0aea3bea307cc951ada080c5f4459783ae07ac299c1f10c1d13ce3538fa91e2a38c21b6cf8f1e0e3d641b644e99bea2292250cee91159122e0028f48808f251c42a895b128225640d28532800b011c7648004890b270c43682eb10f90fae27b821c86cb2fc469f811718950af65f881fd19cd064666c81fd17cd011e00285a5016a091c02383a903220f1438784831e0e0af41b28399190e327c1f58ca086cb363c68a83eb1b310af65f98bf507d62f6215cc1d703e202f45c28dfd2019064605a8047075200141e3824706f63c1c15c80bb017a021403f8087078a15d42b785770d9216942cb82bd03223d6c4598a8d06ca07720c8c5a5000a092412385b3008e15dc2ba83c5010e01fc04283c7017a02ec0c8837b070215bc364848b090a119a245c36106c63d42242c5b50e190e160a18490832302d41d4837b1e0e0ae485783810b2e064415ec18f16a1064617f86c91e4a07742868365164e064215ccced1b02329c3a88bfa8567329c5fd82031b59064630382f9124e09dc5758191084a31e4656419197e2064464e42519c9e190a02bc6c9186e05a2023c057064a00142d986c9008e15b42b98f5b151a295c31d8a490572011c02b8325000a15b436485731eb62a3431d8a490b66295c123837b1e0e0eb4857891a808f015c1928005048e09242ab8b0904a20acc38780bd008e2f047f1891711fa236c484869d057a3ea4534890b075a16441c28499121e05f457b88f8857b001480d837306da413c516813f1491011e00282471e0e39347d480471642413c534815f05730eb44ed42b384a2015c00282470492155c163870f056642bc48b88fd11b6242434e832d0e5e1c2c3da8229041a23e457b84a1121d0ace05d80bd000a15ec58483250b6a091c1588fdf1c9a2e845468a59170a2a248274251800a1b242da805716120944152837b048e3c1c7f184f30b660acc15e807d01060ae43418e14857b00141238b091e0e015c7f184f317820c942da85b30aae413c37c8375145a292457b8a471bd6267c46c88e711c2225c4778699041a12b432b42b9864a1b2403e80831e7e344c15e8f2917090ace00286c900ae2c24128837b048e3c1c192829f052e397c0178b85057213a2152c5f90c41094615982490602094405d80bd048e00141bd8f071612015c19285b50b661b245468a590b061a4c152802f051e22cc456839ba21a0dd2152c057064a00141bd8a8d0b6a296413b82a5048e3c1c2bd80b5053a0aac12f8b850c921214245868084a30924159830104a2015a159c2a5017602f4123800506f63c1c1c08b0900ae0c942da85b30d9202d430d8f25109a118452c85830d260dd4516910d1492282c24388b31c82004c0178a47124e0e6c34042a5848e0dec78390ae84a30c9415982ad138e2e1202bc6fd000a21d42b680570b6a091c12486c90e1e02f46168b0512760a945e0825103d2403400c8e5f1d260a546f58988854b30b447988fd11b6210c48a81a50d420cbc398871f054a095481c908111f11bf612482ff000a21d417c85b5048e1bf40eb8f4703d207c43078019008e2c8474989c79cbe0a7237ec005048e21d42d9856d0d9215cc12482ff1c8a18a477b82f91e02114c13b82c700ae02d485788f911e623f446d8843041a1bf46438d0b181a333a43ac005048e)) (q (ReplayFast.packedGroup 6 0x38441ba851b10920b0c5d74a2d849a01cc124837b0d920d8c14f8abb1235272603a819a8fef1fdc12585a510d308b46a58d3f09f228b241fc9c91f911fde00287f7075220fa3fbc0731d920f762d283dc87a31f1c3fb801486cb2d8456140a987a20f22039c36506f61abc125867d0cf602a43e380151fc618043fb82c304823a1c08580731e1902a61b286af049619f400280a9006221a410a8f7f15b921a605481d106f6179485c886908cd28b66a58be5149e335a434c24d0d920d8c21b8abb0e9e249a054c3650cfa1abc12580a906f617940028bc110d22ddc8348be690d31abc12586c908ce09348768363086e21a40408089047230e45168d38815300142d2809107520f74824838f015209021eecc911a9634fc0fb8cd686cb17942338fe319261f1c1228005059e3bcc04885b7206643541d4824d019609dc19c818106260f741b244d7869a135c5724c939fc600146498bda96ef08541208c6900622dda649c24d000a091419c8ef30302032c86a85b720660c4c1ee8b77978221a616088d087bb391c0e8838f09c60f7414c42d9833e1ffa167c2cf10d20b623f8ce2f0fe1233e467891a86cb2ddc424836518f22f1408b8c1a8eaf1d5c6b44be7923638641cd4acb89fe37fc73749cd9ab62f9c1018c92920324047b0888705de2732532c5c307f5275e14b8acb053d2726017829e859f0b3c16c48d793922712166d0a913c90b2616682c91ed1233e532880688b7267c22d88608737275c6a98d5c83cb37e40f2810f0736344a2afc8d311ae157c4674cc784e627da660cf37122932fe069827099731abc7184c9783c6092a64ac5af09a531fe7ad82c2976b2a14818824090770ea42c045e58c1e17946a38da7040a2fe2307c38112210b6e2d08bb485a3189416885e51c8e137c6a382db0702121400286af048a3bcc04e8e4c85b70b441c085e51a8e3b240e284850d5e0ce40c189ef10f20b0c16d82ef11e50b462f2838105a2224c41d42d187020b4400285e504ee1abc7798091075221e430789ef05de2442307cc951aae183c63c4c6b994a36a41128d10976b02c41204baf91ea0b6c49a46019fc6064c72d860105852e1e120824a96b708dc3b8824b15e23db255dc02f019603c4040801e832306446ad4973a1e2092a3b8c2370ee1259e23887ed0c0925360078aba8017002c4b349058496094c052824091e33cbc1274059804e016243ec4f909fe35d243dc02700562ed2433c87b0a5221f2066c24d019740b45d780cd01962e1479545df805e386c12685de90cb42cc127485b81a609d242cc06f01251796312838120e9177e05e80bb175913562f284d50bbd215e4a68eb6909f158434d8eaa90970914783483f96ae0242266c0bb0999112e5c38dea859f112c42582cf107d112e1738864859323c416442dd80de0b5e11d854c85a30e0448242cd85ba0b3442d82d110b10b3617482d712e5017e6fc8ff500bd0b2e63582cd05960b8c43344499c3e37e4224844b0a3a3fd241dc60f12210936190824c85cb20ec5ad885705ca213a166c843059a23ca639c0a5204d2416482862521552416312890512222d6c172887c98d725d442e82d711c92c065808c9098c3034c13949398f621dbc0484921924224e2434cb5b05ca21a2621c3e5102527465d49010865f423c19789d114650936193824b849a092a620ce8707b12b9e2768ae6917b22f443f48e18baa2382509c3e5142527264e48818983f307c8564c378a263a1251ac57704a528ae51a882f07c6285a44aca2b08ae2252616c5f709ca1a948778470982331844604c0d87be28325f5c5630451264e1ef899297d328bc2db4bdb84963aec1294bd397a627ea126c00504992f4e500845710fd2aa65548ca89793098c14e4bc38b4241aa52dca5b07b101ce1ec807296730f6475b4a9b8286125a16cc99f05b2267c46f82db10792a4e33a8466938700ac76240d381a6270a4e9c05d1a6121d61e483db1525211643a8a9b0852274a420c5f90c3d102e7af840a8dbb1b7442242c9907e0b2442042d985de0b624a8c8cd12a614a44a848f185c623c24fac9f51439035e59c86a0800f035c069800704dd23de4cf88e50a52262a46ac54b074921a6165886890cb2d6c16688f685bb0b8c16e82cb10c920ee46a8fe5107524164cf88ed05de21822a7c877130a038445a45018d5214022a5c54b0a9d0ff623d83fc90c726748818812802b0054833886305da40f2431c86312092eee7f382f8975726ac7e74a6b8d16317c5354ba787b22b325d0c45713310b6616c885897330c942fc8a58971b3c042c04b678d4a3bea5afc6a50cc52d56192900296a740545144b51832e296a53ac4e514ad289e2158a7491b3154446c822093eb224422b8a26904320844fa83e314092c9e34186790c3d2c5634586850b9a378a589c40d1ba92c16352902a95cf138c2be4acd926639944914ac59bc60f6a242c485217d2ad673e8532955f36ac62984291b492aa6695827f18ad29d61418a7482e712740b94aa18ada3dda54cc0051e3d2a5e0158aa895131aa454a4a7385ea3c2a537c6c91e1102361e1808c89a31724268453383ae14ca109c503042529860d28aa0949f07f47f64a4da06a374a4a6c3d91e0d129e4a684a7119129064a688c0946302cc0cd4a2d82ca0f224ebc3b90756358a4b3c02b12ce) (ReplayFast.packedGroup 6 0xf52311cb011c0637aa1fcc35f19a1091e7648246876b257c1fc880c848f094c58886c9048e15e435483c70769091e123824f180a2b3412990dd06f642bc245804b13590ed63318d31076a0dea091c2ef02450f568529036848f0f5417e825306422c4436483c7048e190c23386030c4615e485286a90a02198c31b8d3106c21f72311c467048e190c6f28b11078e0f5417e8ed906f60d6c21b8845132227dc1548c43218a2b32123cb11078a0f5417e825306421b2404480810356344c2338603048e056c509862315fa08f4518424788ce0f1c12343d584a63b6458883c515d2190c6f28b0108ce0f544314ae996220f1c12983211db21b240448081049e119c574858501f6188c067823d1bd62f044764cfd8022382267dc6431bc933161ad837a848f02240b482471c9d2ba6577808915d206ac7798ae702d219ec09c813f1c9e100483c440382d204e409f840287ab3b2c1ad818507aa19f419c426d819e09b25c3cded1abd09b67ec8b8704d92c461c08b1106f530467758c109623331423349e7881a279c588891699f3152481c8ef6888f111c0cd4ced861211c252dca5b05b52726676895485f7161423340ef81de0bea138c271114619524cbc6e3183e080c5dc45cb8b960fec20088ad047a19fa4c8c811132e0f8c4c848858b4202c4442427184e2272432a4cf1805e085407d4ced901a0f944af445b88b62652602d0ed08cd2c065808b9d980a2e7460d4b258cf62c92675c86d17813016142828718b527864f08c0499d3034c1364be78a522f9a66dce5b1d6e090265bceb706fd32ce62a8ca7051636c2631c325055a2962599cf3f20852bf61ec8f0718c525ae57e813f166517ee4b584eb147d141628285fb196e13dc6594cd181560f6a667c32304d907760a181dc9113007c055888886db22b41b64ccb989604645f84cc586b62082137ce3f04dd20a6412882f093a20a2128c0f304a133064e98680997b29e465dc9f7130932c65f18d7896732ce41bd4caf804e00ac5d94cad94ea19745924c9387fe2de414e466ba1be414c17f449b893619aa636cf2508cd318e1eb83d5015e41ba599ce9b15fa13ac5994a318f320abc5184823886e3ada410c8231041284e4bf80fb1a26033c162489185560ab4442c30b0836066a415cca9194a182c656436786ce39d23ffc7ff110a0f8c44848239426208c1ef882a988728ac2eb882c8013002448d4c03980611c2055c0ab1ce109ae1358c2098730f6c0558654923f034c48f4b6d8cf62db2613c36703713096192823d055e30460b1815d0335302617a846c980714cc2d14be78d3e3f2c30b4acf851e2b3a5d7cdf903da2d52140cc9d1a3e0a046c34ba19e6637cc5c3c5c91e7d0c2e0cd830b18c12c4e68982c4958318ec56045058bf6141427d8dcc93a71a144e94ab5956a3932206cb13081a2e1a588c20313c1279e6028b1304062c424f1c9e7116a12944f14b798b863a6a48bcddd16f1101e4798917113633044214405880a101a5c3ccaf196d2de66de840f1b992dc673b8d829627331465d8cb0962337846e384131bad2b8e5b88db093c342d4601840f1811101620289e1084a2c424f0c40516263712335cc110cd521de43b890d00aa206a204ce1f1451101e57184091b92101c6ec48c593c2315224dc66b093612a446248f591ea2124499890302022e22248c13f09212dde61282fe9193232424e88c489a33eb42684a41948227ea5bac63d14cd19b602a866c81af3c1c0f5900d0a3214740c5818d01ae11425aec5cb15ee3872268c1eb201a134429940d981b23e22206c425081a32f20efce0f03bd231e6d58d270502329245fc8c710020f8c45f4b258d061a2c347868084e3151c5924007800e09c25a7cf2f1bf20b6a595c2db1bf219a2588c40f1b7128b65888f7c91d723ac4c649d78b960a7249cc9f9169227da477c99517422182475cc43133915a60b08b9485870b0c2b441f183d614cc31e81d703e207ac0f4900d0a66005c00c8b2a83ff07fc1028cc28dc7309c7578c6d0826318a184c55106122de448f41d3802600745ae81d283bb077424b45d98bb21b8c4cf48e398d2092a1d7c3b9075e35ea44bc22d149d12ae255889e872f0e5c7c684f090d33df432385ca8fab00ac0138bb68f772a3c0cd81990156007a36ec8e311de225c3ea88ea8c87004c7eb43dd948a3caa1e8c43b12cd0a9621286510db901ce03986ab054a0f741e880730f761b2416486ab0c8624e23ddc3d107ba01cc16486ab1de6001404e86ab0b6e38c468e82ca87bb0f7403985a50f760ea449c47bb90d2092a1eec3dd07a23b6451643d18f7601cc5a786ab0bf22dd40c1825f0a6a064c19c83d1170d1eee12687ba907f14d42db47bb945a001403986ab0a6a323463386210be617d45378091042a20fc79f89d7123e00c414c808f02c21eea41fcf7f107d05de34e81769587065c25d4a2d80e614d456447f78e7e2ffa3f8d05913ad1eee4518a448dbb1fc43dd43d19ef6430c78642d18b324432167c46d0bc901ce039846d05a10b0e717834c80e71fdc44982c3000a01cc2da8ef307520242161c2c30fee01cc2da8ed90d922f0436e8015059e15bc2ba83391eb641ca161c0731d9201cc12487f706f616cc51682c304961f1c1e8860121e60902161c5b50b66001419c8ef303060614048809d078a))))) (q (q (q (ReplayFast.packedGroup 6 0x145e28b8c9c931b01bc78e40a386c6028a28bcce720ba2fc204ac517012924fe0248110922f00741328b1a91d31a8c530475b85561d6c0cd463f86f60e0423388cb06c618fa051c5850145232e233906d08d922ee21c8f5e8fdb2d8c1ba45319d1a14c220dcf3d15850dce3f68372874b42ec519407980f20e9420d48b9913622ec29488b8916731045a746758cea38a2276cb0d1d8e13b400342d780de0b5c1218335177e106a439cd451a9e104c69f48198376012c00f47df95ee29b425f47db9ab22e7c622448d8a122a120ffc1ff0fbd0e9624683a48f4729b44594797847e3ef23adc077060e2b5c63046f38c721bcc6e684fd1b951bce27a84f71b9d01660138f5d00b109f613e8ed68daf2bcc12082db20891ade28186b683e707cc66f4681931a264c4ce45cd916e270425189ea8ad3255455b895e83e7330c0f98cfe86930d242b481a310310b660ce82d885031b5c1db8280855b390415681968ad30d2443944a7844a342a240c09102ca2e52136cc1f177200942828c2681bb1b2400f80dd0115058e6678b4882bb0244017856881e70934814403581e600d40ae8f6707020dec30d8163090209b412944819db2094c2b98a8d10e242ba0b1c0f3006a1a940ae8f670702186c52c837b05ea058c07c897f0fb609b4127848113222e82240cf3d159a08845a7426d8d9215dc2b98a8d1a620d74467416381e60dec1c0861b08c200d40ae8f671db209b40b188ed13ee0ffc4228a570b66093c2d08acc84db03cc1c0861b08c20dec01a815d1ece3b640b1899707fe27dc5608f25151a093c2d0886282c70bd46fc861b0d4a3d9c76c8163049e26544b585a105b627dc1848f2482c72a342d9863d14ce129a01ac15d02c600d407983810c3611841bd82f90d9209b40178a1284db1bd442b416382ba00d407983810c3a3d9c30d8a5908c20dec0b1825304961694546822d1db214141368927108a0ffc201c9f711d909be1e283d884db1d6c493868110ae12041e08e4882c70be47b38ed904a62a342d98163215e3d9c42b8e5913ee26544f385c3090e0fea0b1c75b132e26544fb82a9215d00d607983810c3a05747b3846106f63b6417a8df9006a03e40d590af02c609b486e824f1cb6133c58c426d92fe03e476c86070b4a09142d9823316f209b413786d7124e245c20684d30f2e0a043a183b71f4d09be37988e882c725fc3d1403581e60bd41c0861b08c20dec0ae8f671db2058c1378333006a2b9c86e824f1cb63d7c65f85cc806b16cc4938035108909be17a8df91ece181c1378581049e0f045d3426f9db22a343ad8927183e1b8c6158bb90a260f1c0128f9d0af612ec4fb848104dd058e1bd80f305ea37e40ae8162806b00d420186431d291f6e1bd8df902c73b64857415d81e60bdc12980f307020dec230861d02ba3b2413b86070b4a09342d981630fb62de449386f38a0a10344f080250de6072a3edc5b3049a324c422892682c703cc1bd82f31d92058a0aec2f702ba196c129856d0ae63f84125415d85e6186c17b82531bf2114c16386c90b4a3b242828163049a092c5468927045a1d6c340815d12891a063718c2b149e2ee20b1cdf9215d0576710815d02c62a3c12845cd908a129e4fb899481e703cc123410b8d1622b4162810b145d03ce07986c9094e16cc2b68573164a1a9c1268a8d06f621c46604545849a1a02131c93f1706232a079c37b01e60c043578263048a3c1c2d981ab06420bf4253860306b63bac1b188ad08e21a54185806b0165129e233838084c703cc18082fd07020dec233836101221abc1908a6f109622b42d9869481e70e041bd86c914be0bfc19284a704c60a3c0798b77055e3c1c0258e211c9e05840cd42638fb6129c52f82ff07020dec36484670c060d841ad84370a8a15d41318a6f1cb217346ef86791d92076a2a2c2ff0c0615ec1928ec914d20a74248825f0b6a2a346318648894f30dc52f838106f6129c2a2826385fe119c5bb836104c629ba2a2ca5f05fe3b245ea44a78fb6297c17f838106f60b1c2a28453094e119c1ad90a71e42233a2a2c32505622f5428485830a8a2a323edc3c714be0bfc1c08b0909863b243ed8bd507020dec233835b157742bc46747db85fe0c9407880f308ce2b3c3ed8c1094bf3b2452f8abb051e1abc190838106f6119c1b08a6f0b66416a55dcec914be0c841c0837b0d920a742338363157530de321902c97372ee45cd86e294bf1abc190838106f615ec19985b3048a0244233835b1dd60d8c21d804714bd309e60f86e3186e30aa601c00f00320fe2208c4111aa9275652c8c02895712ac49b48bd870a1922253ca4113aa129c45e4c13904a0f845064bcb976e315c1018c1a8de71bcc35a84d315d507fe0ff8c1304022f2a5bdc24116f62b725c8c35d158909fe62a8ca704fe34a224ec995134212744cd40dd9c9e0372225c44b16012c865908066968f00142bf40af815e3c6a2cfc59f184d14061908500961f01e45a341bf837e2e42574c1a91fe126b60dd8dc2813f132c04f474b867a1d2a2e7c33b0b9d015e0d48056857306ec15c495d837e3982441c28318f51a3e3478882920f052448348c9877a43422c5c8c9118116262c4858b0f11091e1238380894b258c4ae84a51149264616b8cec92d72c3c41248898b420fe4444463792d6138c74d43d59e1e) (q (ReplayFast.packedGroup 6 0xc942e5430983762eba161c4ff05850c1e0d48e5285c7003c1fc42a585c61b6a14bc5c90615097612683dc84930ef415242338d0a0c220efc1df16e5054e6068a1c80bb054c1d480b5049209dc02e850904ba2ea40ded0af0a090176124854902a601740de8b8115320a5c4c882330cb619745aa825d05fd08ce0a98b8116da01fc02e8b8102a6264414b824904662c6c12189d105fd0a5e02e85e484931c3c121824900ba0be42f2424984923de42a48ea3052e42cc0d6824315ad0a5e0a981bd049215e42778dfd04963de42a481bd047608dc63f82c506021a947f3863d16360074523424982a6017474e838104910976121870e849343cc04381bd1bfa3de45c284cd060e32f20eacc5f1bcd054e54285090b02017438790f3048617940ea830102a62d220eaca850a1201742f2858121e61c3c12183810d4a2e344d585f702a63a64147825d13c9054e18389c680bb1234236870f00ba1234124823b08ce284475a405d80ba1234236405d82a615e424682490e1e08dc121823b0a9206f432b805d03aa2c9423341d5864e295c3a181d5052e22323a1c5791142119c7f187c7081e249a32bc5790a9206f417f8dfd0f860174278448d82a615240de8657091a15e45b3448d8cae054c35282490e1e08dc121823b064e12347cc8adb191a27fc3a1881b14b6052437889271d320ffc439481b93fe1a9470c8c8d08a6428c1bd881b06ea0064483481b94ca20f23a1c1530cae152463386a5191a2b6c124870f046e40ec7438b1b003a409452d8eb48caf054c387823b064e3c9431e90f284931c3c12482371636004474890ae80bb017423342498e1e054c31e8237048608ec19381bd1d92195c3a18b85060e092417f8301058a13bc4e347438e1e08dc121848908d60924337c10f05fd195e792824882a740643a1870f04863a7411b84530416155c40d8f21126619bc49789030d4624dc44f88490cae054c47d88ed20c2256a337c1a112061a8c75f8937113e21243988af50cae3bd40818769126223ec33789ce90371d0c255870f1d3a08dc85747ed886e1fb23a1c70f0e863de447a881b0cb608ec52b8fe7219123d647a881b814a1d0c7bc81a9037a021c879806f010618f4681868d0b0a2d7c40d846a91eb1d0c25c8a850a122b6c12180a51ef243cc0418c5d10a63a647e389170e421394509483d978223d449386f117bd1d0e04385808e03412c41e45a3a166092a0bec69b02f9150e2a185a280ef0934751823714f61dc41258077055e2c32360c18f1221174e3558be882db0ee40b645ad8076009c27f8fa303fa144c39d8a5d1fa2174c50a8e010b5a068c55f8a3a80b700ec10184fb004a1c0470086c10e861e4c02d87a907ca113a5b1c5990fc1167e364859e8daf38a44ae8fe2808b2bcc16d80450dad2cf63428f911f092b3e3498a44857f3adc15f4291986e074414985e503a20a4c1488acf16ae093a567c29104950bee26f8e4c8523056c0e88293005e0a443648161049a03c400f879900e62b3c17d440f881e2e1c6b9440f881e35942098d58881f37b42078d5485f71b240e8824d02b6058401782911c420bec0cd429180de1b240e88161049a056c710819b05220a4c59e82411c8e137c7fa8e2905762d8c12990f108cd2d8e4d88466967b01bc36481d11c4203c4149802f047e277a594c1670ccd2ace69686511a51277e4c08ef316ae19f459e498184a6092c2cd824086a3109c01580ed18160d424abc0e91d7a3daa490c955101a0f844ab48d39b7e373c20b8c64888f111c23841d58a1226040ea481b817602f4343837b1cbe2a3a3cdc5030bc50b5616a89048eef139482d46978cfe2ca2128c2510d2d001e34a8006839314f43cd81c8898f0014469417d8b1e15840be431b8636131a299c6830cf614cc49046358b7639a2263c635098e1dda390c29f052e00bc0b390888d9f206c4ec83e113bd0e7e61c839e8cef0a340e845e188562aca000c203191e045c00040eb8b76031c36787a1216203ac2f08699022e1d9a319c2891661000671b800084b30c6c0db82591e9617b43c487210c6619da55ec27713ee133467d49ff8bf22df24ddc2f50495016621b88568017002c02c4981957a0a62176c8d5003a27fa170cfe31e0e26ea16fc88705da0b7c17042ed933e0bb44c04b178cf62c5a5a4c30120260bfa565c3b915952cf656e824e8a4f1b242934b0d8666066a0f9ccdf190607ca56bc75b19f12ac6190802f01e926ae180889190820be2003c891000d0d061a08ab08d4326ac82b447d88fa1a82567d0f104a52b0e2de80c5167917ce31085b70be617d45374ab78c5e3c4a07bc0bb01ee298204fc635013d03de0d68321005e03dc36482f7005e06b419080f10a5e01f40ad8a8f134e16142338379122103de07b80bb099d299e7b78e1f05fa113407d40cb82ce032a530c02f035a0c8452a4a5f8d5a092a4e2c9c5034a21fa52cc5f716d523d637888f4895712ac4934a3385063f02517c23716b638b2349c43d127d06e621b81b88b3f167c3494a1385fe42f413a4921856207aa2afc9210abd0db6783836c93271cc44f48fdd1351154604380ca843f154410f49918d923c045938f051c2519063a88c288a2f1a940938b751c2514162828517132231e463e803b178913b66748007027a190427683129323145c7e88c791789) (ReplayFast.packedGroup 6 0x102e1638277051a051476483d50de60ea42058bff14c61d043d0873b0e3230042d7802b085602fc3288bdd03122ab45198f9b033a04040928e7f1d1502660018fa30e7a1d6401583eb07ce0fb470b80990d75102e0a283d5081610ac4f2440b87aa0ea47d1873d0eb23b240a6840b09320f246db80710b5e0e3c05a83ec88170f541d48fa30e761acc0a28ec9005636c46db83c30b5e366c1ac8d931cd6101e67983eb83fa297205fc0bf15950f560a682119d921bcc0a2828d17e2347c6c28d871b06008c2d7821119ce0af452783eb089e02d43c990490e32342c466820d146508466c18ec91b0a16bc6c3828d1a3e16f40a280c517e2008c37983a904ee07246bc90ff07aa39ac1ca80b5071d07262d781b7067a00f42888a2f1a1614f40e486ef0a5a084400643d59bf243fc15083cb0e350f462878f64871b1704754438b8ff61f14800436d89fa140c6c2432d955e108c20e8db08643182c4ab42d78d6e3e820a2c14505263b2462c429790a62e1424042359e86391a10dc07100620a4c723808f012613846f8885e83b3154c5a88f0c828b0a4c62b829318b605145db8a2f185213f4791822d037b16bc52741b58bc63b043e641458526316c27e828d04ee0b1c7238c5709be13842718145036a14f45408a7d189630d453f833b0b7a2edc3ea8ed718aa06f43e6873b0e821e242898511185231347ef80431bf2317417887a10a1e16f427e85e31ed6193c32686090a4a1e3436f872d02ae0cb444c41bd98960cec29e81b518b613f453c841318a21564627806907662cbc39d87470f120e341c5851108de0f2c3f68c4c833322cc1274145852630ca026c121009a253c0a290af013d051619a8243035a0c840a2877101ae11941668c6a828b090c2998f0705ea30241548fd318d601bc16b821a809b253c70382970d9206b41908145017600c403f8e4709c601340cd858508d2102c4f2404d83320a5c03f80310176090c19081ad03a20bc43098e07013e1b240c5804d003e19fc5cd89e48333391c26f8297010e01fc1218321035a0cd409081d105e2184c04f819906e200643d1800513e2422c2b089ec828b0bdc0e841438062024a04fc00503b2242c48990a103b2027c11a8e4709be0dc400c81ad064206640e882f7048619dc1b683d102420cd404387a30379027e1e881d9046a1b2419a8243035a001419080bb0cee0744723803105ee0bc426f84e31e1e233446d890b1226245447988430c261a7c08083d5009a066c0948e4f0286051444d890f11f2067404f43d5922a23cc2f684cb11b6164418f88cd0d92062c2c28bd70c0a23e4238820d0c561c5c59b43d183b2001403f90a283b308d40d6832103a20bc41bd838103b2007456741d987a20cd4121823503a20bc430980051c8e3c3c271838105ee00c433b80f70d920c840ec840708cd0f4619a82351c8e138c26f838106f6048407b800507a2398c1ea87ed124e1b8c2d78932880f028c775863f0286051473d423581ee048400288d1046a021c20389331092129c26bc561126d129e493889f01c63162231c4a71939101e09086c9066a06b41908661024e199c05d847d08c6420c03e808318ba183c2c2840688c7090c09083350cc2244458b86c900fe021430784070b0a1144783850b13a5101e07b81210642119c17b82f50a2e100a1eac00507aa01fc75a43d5866a048433381270cc203dc12181ad016a0c8405d81d10062024c17886f30752249c0f8847d11a62ee47f78c2a87a3001415cc0871d690a5e0028de6837b101c48641218242021c05d81ad07a22ac419a83c707523b241218005016a0c8414b83d5000e27dc0de42979d9202ec0028f070a660ae41bd89d50316262414b89f687a30bc413b833502420ea47648243035a02d41e884d103790f46764829d02420c842a841219d92090c0028f9902420bc40f582a7a15e08d60028eb4824300140d6833501760c8412190b7000e3b2400281210d010766238838107a20dea090ca6113ed03f603e815b1a262e1206fc0df01fa22ba08ec58f046903f600289bd0f6226cc76187310db221ac47d85e501fa040c4da8461137103f61748453054e229a06fc8af01fa07644be82f310d606741638005137a26cc84787310db2181c08e80df09ae0a342318121023229dc6658c351932316a090c9a302020b1c0ce82a70241135e60d82a781c626da06fc86b05e6268c08088fb058e00144de89b301be381c5c48453136a0a9c0eb90ae854f0df463e411d90d625f417989a3020223ec0ce82c7000a26f484787310e3e1b640e086fd09ae037c08e820303ea26d47ab82a7137219c461687ad0ac226fa26bc1c111f626dc0718bca83b323ec13b886b115e03840e184d681fb0bdc17a897d11f6070c43588af12fa038447d89a3048625b40ec80fd0c26381c61440fd98fa306c07e81e889af074407c8c1a817304040ec809700aa02e436386c50e3e1c44153867104690e8e2b48005124101d603a80ab074505960b288bb18b911062208f2681970934065415d849a0572171c5fd20e1006e00d82e2852f1a2414b42338cf208ca266c24d0d0d010e021888e828305044a4405d800a0172246c02f011605841268aa287f309dc49c41e5837607921eec18d10e90d960dd8ae8864b0c94518432386460d921dec4f509ad0c9e2298b528617))) (q (q (ReplayFast.packedGroup 6 0x1acc72384e100b2364c52983cb1c960d646cd4059806e3b246db80991b0e36d40a2802307aa00dc04c8d871b6a391c26f80311f461cec38c8b43013600fc13b8df91fbe0a8414b80c9043601646d140379d92018c59d8b3f013616f40a28099004603140db803f04ee36141b6833b085636cc0da87cd152e062483b86990e76053408a81130c121c6405f8a330b7e345c0978edf006e12b43c8853f0a1e173a031c0ed029a13f404d85bd028a0a4c09284290856105c53c88c502ca35f429e8d83028a0264011809b018a06dc01f806304b20722092c0ed029a13f404d85bd013200fc0a2827700ca360c01881251d02072601f81c90a7a00c458e81450132008c04d80c5036e35ec11a8ce70a3e3f7c04880bd1e8101960018064839302fc685412589fa16f401180c5036e000c0328d8300c602fc29e8d0a80cb13f42de802305ae178483b864f0c9a1cec3a2873d0da60192031cd7900620cf401e85110dda1ae4031809281db13f404d85bd028a026401180c5036e00fc1498277042214f411881251b060c842d78d7f039203b412486cb1f0635e20e4c53d09fa16f401180c5036e10a420b88c51afa09646bd83af046a339c0e48cb084b301c423d8387074235e41e5803d0a221d2a092c2110a7a08c427e809b0b7a051404c8023018a06dc01f827706f609645b78ac30852108c6bf8d83024a360212cc145007e026c04c8023042214f41bd823109fa16f406281b70ca2360c1c08d810b5e092420b81259afa10dc0928d7b10ae08d46734249828a0264011809b018a09dc73680ed05421b346fc86b519ce0af42274235867e01a471d423181362a5c0a242118136051454b81450132008c04d80c504ee059407686cb0e3228cc18182351a15059601f8145052610a42118417118a35fc58e8d0b1afa391c7bf80bf09c2138c639816481333b245ff8c0109fa026c528814504ee0b1c5f885e10e761d143a0873d0da61e8404c40bf8062216204dc28d1a5e3b240a28277013634b468f8d2b085600ac27e834f0e821e8455980be824f049c030409b851a347c1468d2f007e3b240a2809b04620924697842b042109262f087410ee610ac69e8be11a76182c08c845e84630514146809b1d9200fc13b82311a5a34bc063842b0c72270c0a68d2b077216bc4ee8005012108c604d828d1a5e0514215803f1d92084469e8be11a6e1f344ec873b07561acc69a83511c8e138c7d842118772276204dc28d1a5e05142158ec90c7200ac01f82770bc21cec3a287410ec21b4c3d08211013502fe2d780be8423031c858839d0982388a04dc145051a34bc2f0873b0d660dec1c0842b007e3b2404d8d3d17c234dc1a881251a6a215c1d58cd503fa2462092c3fd003a0e1a04dc145051a34bc1c0837b08563b24015803f1a562f7469283b90b5e10dc1f589fd19a6208c5688466807f0b1c13b81450422096c18b8ec90c7200fc04d802b051a34ac09284db0b7608c42d7824884633494694838101aa0dea092c28d058e09dc0a2821104b60c5c7648639007e026c5ee83a91a56298c3a087a10e761d840158ed715b234a4693837b0b5e0fac66983c301aa215c692842d0d79026e1d48a630e821e843a286d30e761cf40018099885616f43cd864d1ed61a6438c8aad0bda06240808a97033a28cc097833b00ca2ff47cd8099024a0c1436a83d1146d019654b8189033a1c64519812f155a16f406281b7085600ac19d87d901320c1429e8789006e0e2c2878c80806f00dc03286b0813317b418e8101018a06dc015833b0e4e1ca4392871f0f7e05fc3cf8e172002026c28785a70a7208c42c9403f87523b2418b8639028a298c39d871904b60a346968a33060600fc11a8d16807f09dc14681451d920c5c12d8d2d152e0cec01583a90c72298c39d8b3f16762ffc062871914660a4c849819d022610ac3a087a10b7a1e6c7b586990e8a2ab46d985bf0bda04bc0db80990a4616243c8803f04b10d4621684371eea34ca18bcec91b0a096c18b81451d920a3413b8d831a3e16f43eb87af0f661c643ce8a330606194427e849907520f242d785670a7a3a1c685431784b608447648145051a09dc6c184f71b0a347c6c081b70b7a0f0c1c0837b1af616bc19f853b01aa35f420b831719ce0af43db431790ae37e421682a10ec9096e76486f318020ea412d873b0f52361a12dcd870e3208441bd8381028a0a3469780c504ee36d418b8f071bf20a8412d80c90b720d4218bc317028a30041d4802307ab16bc20340d5886e391c12684e307f63a5425a847f01aa2e1432143519b4610dc41187cb07f50c5e7648db6842308441a88d86842309dc1498145062e0d441ea828d1a3e0c84253841d0b5e0844764840a864313dc2118ccb0641102e6bf8f87081508461a882108817021c20589ed13de092c30e8eba894f0d445f8441d86a23b246c2440b85ee207a1eacd8306a305141a88317075238943a286d30efa09dc21580e9051a2f7445a890d010e015441243519d9218e40a2802b062e0ea4146829304ee34bc0628a6313860d4439d86b31b6a30046db88c514f23aa42d783eb19e62f8c6c983590786366a18bc40b1b6a102c1638277051a051476483d50de60ea46958e250e821e8439d8719085603142de8aad14663dac598879b1b662ff434c819d023219447ea83171d15) (ReplayFast.packedGroup 6 0x1e9c39887bf0c961a8c1118a1f0a5211540d884530bca0bfc8658a0d0b1a16c42ab86668363093400289590982192c1948901095a0cbc39887bf0e661e9c50f85290e061a8c36886171faa230433885e70bd216c42ae855b110e1fe40d8878b0f121bfc3d785e303863ffc0f08206836306c40d9820688ab14a41948901095a1a8c22a84670da2185c2f286710bd6179c2f483010b621fcc3fa82770aba156c26e4223849a0ca4480800513ca1304256832f0e621efc50f85290446060c0c284c7099628441ad8ecb0d16167484344c789321a8c002815313f62304259856b0262286a111c499049a0ca4480800513ca1304256832f0e621efc29484c70bca0bfc18080370446132e22a86170bd62862111c0052196387c111815313f602ec5e484b304921002263c4c10a5209341948901000a12b419787310f7e1a8c22984671faa25c446089af014a15ac0878129033513060028a1c895b069444344a7835207ec041814501a6007a126c9cb048625c207ec24d01f90a5e12682968903093442d447f849a22c2223c24d088d11f61268b6284a30934128447b849a1a5a238c24d0eed118e126859e88bf093423e4459849a2af2227c24d0aa10bb612682ec88470934293441f849a145a1b9c24d06e51076126875a800f09340034413849a2eb2205c24d09d9101e126879687f3093424043d7849a2212138c24d04e10f561268cec87a3093465640d7849a035a1e7c24d07f10ef6126891e8767093453243b1849a31721d7c24d0f7508ce1268232874309344b3439d849a31821c5c24d11a9034e12680d2860f09341834387849a152a1b6c24d14e90d961268baa86a309347dd434f849a0d9219fc24d1f9d0cf61268f24867709348064321849a1e6218bc24d16410c2612689ac860b09345c24303849a2a3a173c24d15190b5e1268a56857b093452a40a1849a028214ec24d14950a4e1268a44851b09344d34263849a1f8212dc24d0d29096612686908493093433f40f5849a03d211ac24d099d08c61268470833709340cd422793ee098a10ec24d1ee5086e1268fc284233cbc36741f790e20c220e4c24d02b607ec0b08a8e836f12fc1e18a9a836b162c7a68b971435062612690410b8502ce1268faf016629520b6cde7000a3e5a0b2c0e10071051614e8037053100e66258039176d016e1dc816c8073009c01c8c591cde016c60d873d0d6a315c01c8c59017e316c61f860d040a325202dc0270072316427f81c118ae2f2c0a28225186605947d1873b0e8a1cf435986c30d6a016c6298189189a0d54614816d8b5e07da02dcc5702ca3e8c39e86b503822f2c63c803918b205141128c33004e016c229816d185208dc12785a5077a134c2eb8c5a82db3e8c39e86b50e7606c427f833b03ee144c2d68b1f0ab617420b2c03918b205141128c3318ae13fc1d98563189e2b5403d8897185105160e08bcb007205b462c405b8072316402d83b91895016e0a28bb71836009405a803918b2315c5e585af0bba089c6148c4d098e089402d4145828a312c3ea803918b213fc5db8005016a315c1c0837b0b5e30c410e83cb1852208c75b80bf18b631442308c3f0c1a104c5114145989602d401c8c5918ae16bc5db87d518620fac1e58c2921fe313477f8bcb040a02fc61f412584ee3b64580405b86aa30ca01ccbb71896315c7648c1b028a30a402d8b8b045a00e461f807302ca20ec3de40399d92306c6258c57028a30a402d8b8b045a1c3c6198bcb0072049446683ab041a313c47c8af7149105167648bcb18ae312c27c8b07036a00e40db8909028a0f147e88e6b007a31320dbc8cd18663b2460d83b707563154627854714d229242ac8af718b6314447c8413041a28e446d89f71cb23cba0dacec91796306c61f81b5076e0eac62a8c4f0a8e316c2ac90e3082631420dacc3f1d922f2c60d8b9d18f106267ba8b0308b225da0b2c5a3049d051660d8bb7028a30a43de8c3f007204920a2cbb718363e9c3a286fb1cae080c05a873d0d6a1cec3a385070faa2c1c619816509a62b947d2850d189a012c0a283c7078a315462783b11f3e31441e5882307020dc20a2c24d160e30cc13b8091042a06241e58f9f189e29240a283cf15ee16d452389f68313012c303827706e200d461f82e70ce62d5c4404165986602d42d28145189e0f8c7cf414584ee11741e28a4900262b6c57b8cc6824b2edc7d187d50e761d1c70083eb17161d4411689db07c60f143878c4f1f3e30ca01cc37b024a00d462581450072315a0a2c14501da306a0a2cc4b006a2edc02e8c33016a1d447d38c290e761d1c1e383c518aa313c1d88f9f18a20f2c411838080732edc00280b5028a151c2bf80390a12090c60d8f070c81051627c8bb70f521cec3a3805d1866313c7cf83cb024200e600285810c9613e45db87a90e8a1bec05a8c5b01da306c5e58e57083e1afc7e888ff123a00e44744125806a312c09283ab189d04961268005075216041c083b718aa29a432d835b079e31b2076c0371db103163af8391154902fe01b81d0815706ac17c409b8ca2135201dc03b004e13e42898530813326ec0f440638d563aea02cc4631b0900fe05583d6806f02640a2809b018a3b241498277006e36dc6c384ff007e36ac53c8a82807f00dc7648db71b0e0ee401b8db51b0e026401f8fa30e76)) (q (ReplayFast.packedGroup 6 0xf442a2854301f208b4276805284e3197411585710d9215e477d82ce8457179432e8f9504561b24277827108ce020c03e829684e308ac27781a9096e197429a8b7d13fe32341388c5f02be1a3c1bd44ef84562bbc26e82528457137456d865d0df208ac74a8c8d119508ae37c902d09ba3e643a786f9205a049482786c9097a26543908509006208ac0ee44ed91961d3a26ec5e50ada15cc364865b05ce2c9449d846689ab08dc5a744d3906203e461f44cf841a25ea168c92105a22722115c031045510463ed8b9f0821132e0168cae898f00ac0148fda859303e401c401585920052126c277049a2c02260cf071e4112b65dd8300891f00e48578700891b28b40a244878c86386c56e42978b0a0a5a22ec1ab1e610d661ac83cd0ea61d221d6c5db18b5039e1b280e710690c2628f804b06110ad60178235103109861e286f51cbe0c120f1c45d058e2d5c0f18073056e26c400a41e388ba09841638b570062391c12584e10b3631a47868241056e0ad40f18a4d13620ec40408071075a312222ec2c705330014148829903a10afe71483750a360afa22ac4670bc90b264ff82c88813040c80b410788120b1c4ff8aef04a6041c37844418d922d9a216c15f010601f4689830488130b1c577889287bf003c00b8c971115079e77181e685db121c17643bf9c8a0b5a1b9c5611de90dae747908a815b02b43568f9481cf038c073885c86cb038c07288a8804b0094776434f886e123a1a3c6a519e90cb62298408860f114c865907485d30adc28e81ef00323c0a165c0bb060d09ce0c788d08007000c796421180061e3a0f3c0030dd105fe001817e8373000c37540db80061e3205cc32103dd02b6123846c815702ec148409998ce0d92023c6ab000a1b242d98ec9015a0f1c2b785f30aea00d472282e7008e29bc2e3891113ce2792023c099000a1b24056856f0aea391417385b30d5617cc01a902b078a02ac2758521008e092c1ec80b9013a0dbc21e88ad035e09740a282f881731484764808901022c4c17c81c911b22dec0dc8044808f00142d986ab015a17cc01a856f0d9215d472282e7058e15dc1e283c701563b24548833305ee091438780b90112011c5a581690c923dbc24840b988b223944ba880f1152217405c8964813300142d986ab015a17cc2b786c90aea39142bb80ab01b62a44199824503d60cec04c816389d6011c04e40db800a00d42b786c90d5615d472282e7078e3b242d9824b047a058c5378fdf0b8e079c04e80db01f21164422898483cf00140408911091a279c0ed8cba82c7092c58386c90ade15d472282e71cf2079c17c80db8d920514066808103f502b600286c900ce02b401a8163013208f406d84df09d6147c5628f9681b702b4002806702c600d40558ec903de3f7c179815d01b5058e0568005042a02ac2d9816305ee092c0a2802f1f922b720b1c0ad000a00d40558ec919e2036e4fb8988815b001403385b30d56036a055c5b30d5600140558067015a036e633836500e502b600280ab042a019c2d986ab04b63b2401a80db0bf6058c13982f5055a092c52d80ac81b716cc355825b000a0bdc179824b04ea036c31485f51541036e17982f704960a3c01a8b09147e036c34185f70c360dcc2e2821081b7092c1ea82db015b42bc485880307c22422055c5b30d56096c76480050d920f1c1e285770ade17cc2ba8a6f006a391417380ab05ee0bcc12583d5015a0b2c0448081003e099406d88bc85970a3c179825b0c863b444eb884513c621dc5fd40ab800a16cc35585f3006a3b24055809d0c8617ec24140ab800a1b242b785751c8a0b9c355902b0b6617cc01a825b14de15dc1e283c70112020402380ab05521484232843706d60e1400f82691cf902ae22080ab02d1093600389f68457151c22e83c5168d08a60a2829f05e61202111c0a7060d08764228052820f07e4364821d044601f404180bb1c9e14bc18284a7020e0b2a111c08703520c84025813f18e205b210ec0bb043a01f41a7851f06f50876025837a83c30cb401c41b391c6066a0d8c685141638420a9c887068e2302029c92712b209344f284c10d46054c4b8888714420ba45b485610e621cbc39986d90e3e1c2c3d38053141a16341ef90850fa227ec50f81b1143211841c041b1810e230444382e9095a040c0d8867d043a21344d789f91eae114c0fe8edc8363221c17484ad06520014216822b0452080c1058edd120a114c65b4053910e0ba45b4872f0e161cc43b48a210ac202948768f2f07b2168450c835306ba0d7c1c1900b00a6230403e834f0452082c1204053910e0ba45b4872f0f6a1cd43aa872b0dca28842b084ad000a05347698a1b0ebe160452089fb0986305477a86592012014c3168e33077d054e001815303621a9412684c10d460c640d98971110e230450c80a505d22da408187310e5a1c7c10e84e51fd626bc7ab85f103ae090402e81e1141a16343c6862b1c2508764438329132a2a7422988910bc907865a788b300ba3b520d9c1b113ca11842fb8f0082a706c435289e5010e27ec03e808703520014364815312e2029c2d08f2f180643b41ae821d069e37ec52d41b18c9609344ac89e5098212b4002832912020cbc39887330f7e1e9c0d88087143e11544fd815321da25c20d8c24d06522404002895913ca1304256832f0e66) (ReplayFast.packedGroup 6 0x1b240ad8161008e00d483a81090226091419d86c0822700bc0b0815b0d9202cc5d8807501e2001401a8109008e0bfa084ce75021e41fc1b383ae80eb001403a8cf102c200bc03a82bd01f6044c0c9897f02b62ec40848ac902c2056c0178bb100ea25fc15e8193021203ec08983890601042600286c9008e15bc2ba83c506020bf48298afd048a0c9203ac00502b6058405986c901e204240ca803500ea0724181856506dd01d600286c9005e04542a38a6900ea38d20cac195153e28a20cac00505221b2401784b7032a0b440e44195800a07ca084c0f1000a056c0b08291005e2ec405986c9010207ec0e48321021209148788ec71452065463581f386fe06ce5128bf8832b001401a86c082131b2408480470ade15d433541098d922a7c86f81b2816705840178109032a07d400284670c3a2b4475d81f3010202cc17b824a83eb07d4084846683eb07d405d81f50d9201f4084802f0562072475041f583ea0a440178bb102c2094c127837b21e229cc6fc82bd016242bc56641f5821211920f9c02f19e2023c0ae82f311450656084819508ce07cc01a846483e71b240b3815b005e021c02e85811f3203f405d8305214a3fd415882f7120906560028047006a11a2084c1f3082e042458c81f5032a11b430e90f104a6011c75d41958d9200bc0f9858500e210f40fa86690102105c0878461032a20820fac02f02ce07cc20b8bb10d9216140378b4b087201c4248808102122c6408681931c0e0e5c2308035165219bc19a8ab5049e061c1b683a3119e10344f081f5187907ce0ad8161005e066c0f980d11ede31a4151839792e611b2151d06d03e700bc0ad830502c20a4c0cd86c903e62964228846d006a0a8c71081c5049d0db64ac88870fee2b844148055124d0a8e0f98a7108a107ce0ad830502ba05841498e070d92059c21d82a3066a07cc236803507920d6c1b08387074e142c1cb41f3854600bc0ad830502c20c0c26a8293033611840f983d3048a0db21e9c6c90392058401780b3049e0f4c13a42a3805e056c5d8816105261b240e4819b03e622b417c4275808e2b220f9c23d1e0d078e6f5849d03e6176446f8d731a5e0a8c680408b9d9200140188275011e01ac0388fc900ce074401b83df01162d5c13b82910b4a435479f8e470496260426f81ef0bca136c08783f903c634fc6a68d491a9e21ec21044db967211aa1efc6ab008e20fa1eec5770ed909d672384e309be001414881d1028a3b240458081006e2d5c01881c521aa01cc5ad8f3f05f6389c13a42fb87be293214cc13f07b9022e0e88037000a027404582451c8e0bec039408b80620014045806b013a3acc70d81d1006e0a64723824b1302137c2cd81ef035e197a22fc08918d1108646484db1dad102622b840885d319ec174403b83fa00ea100c20108410fae01383ea80ef152403b44238cf2117a20bc183084501e61c380788803137c275401180221002012c02d0049006e00c801a8227001408943cf9e7e04f42e4830c81d7105c075425184a20af20f2c841079d012602481e48147003c051432f86520cba1ded0230779117e342845e8847064c21144eb89d62e4227cc555111113de11e824e89e70e4457e44ef8902051226ec139078605a223cc16d068a0542200c01d00de2b721b8c6a51e0a08c2158c0f903520af2141c04708d908be83785b6841f1184180420d86e211841ba42078bf2222a0c4c1890801071e60989fa822b054456f8f968227166c2cc88c280cb0a0c032404d817e253c0898243009a029c4c6411384860134053811309063c1c28c83da822701340538243000a0bc417a82b1022a044c47b8119117213740b2886682331b24002808700fa10b442f813f0b0219548528c5e822b0bc436481ad005e03f455841138aae044c55482a9016a2ff46c190af007232a467785071086039423c4113800a0b1c4cf896510ba1f944c588e50b1e1a7c2d887a50f561c0c3df8f53130e043c18281290226071c5fe90af0072345408c82a9041e08345f386151a5617a44414113863e2f346448c23040e044c08a822f02fd13764728ff300710ac6121848305ea0abc1588f07141e302463544d58d923a9c037815b02c206fc00f8ec7047208d225bcfc918d5096e45f80e30ffd08ae143860d200d0026123824f030a1aa400485490a8e2e645954009830a093c35486c91df62a442bc850909aa2f04004418589da06142bc8820830b12dc12d8e9709da06141278bb50ae21aa4364822a896f13b47b1425b89da12dc12d8571104112de26e824e84b72084127823f046e06ec354857909e234c412d821b002e006427783330cc6308425b832089df1aa4092866289db048485944dd8486147c57644b7896612e40a543d1838213ca1b6c2db1ec50d6619e8466852f00d4002844f0b0109c66548c87193e32841ac8bc4824b15dc083812504e202b42f242718aee15e42b881070d921974115cefb048d04962bb8253020f197400a8f950bc900562f290b304561b2408385710af22d9c23383d10029041e1bd80050456041c826812504e210ec662836d0d0109c6002822b020e1be4827865b0cba119c29a8b7d14d61a842a38f110609039e073854e84571374364865d045615c42bc8efb04e2091c138865d045615c436485791df612e426e865b07020dec233836106b6)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc09d80ed000a092c1168053032a437402e80cd01a106560f7894d028a21a4422417d82fa005402680ed000a01740ba890505f20aa409d803913ee092c116885d06ca014a0bec0f90277021c0d48015009a092c052800500ba05d44828f991fbe066c09d813f0caa07520bac0ed002a0134125823f215e005448840d984963cbc02e82db009608b4364804504460f640ba8c2104c20c1406c821c82eb0f641e2858082d316a423b41218f62002477340ad84a602b43124119964e384a030c6a500c22bbc17a8119008e049a030c25307ba0184023866480c305b42cc86c900c215cc2b683be82333d8c0a884b9152a066208ac5ef0a2a10d207dc07d0106161407d4113a1da092a080c3d9049503f619980068007040400140f3807e1172070c055054a03840ba40c584422b7200ac0c5078e005204ac93711ba05f447d4015800a005408a86830cf203cc04a85e5022603142ab88cb01fa0314002801506f602542f2811308ce0d8c46584e7078a02141c24115800a00542738ae7018a0dec08c8115078a021480783631e9d045608c80c5022a0dec28480950bca0054002811315ce155c52180fc822b02542f28005002a139c57390dd0afa151c0908ec9022904861bd8119069e403a08cc3c701890456062837b000a005481b857d0a8e317c04a85e502262b9c86e85570fda0f1c07ec005010e03f4029822d19d6048449a411386f6025429a85e508c21ec408a8ec902250456062805d000a0f0442b89048227031404a87b1010e0dec63385e508c2001400a8ae7078a021442b900f190a188c5e086dc802b005436480c50ae215e404a8b66802b044c04a80c5002a13b42f28467078a1e02089c0870189005604a85e5012a005423380c50ae215e4364811311960dec1b084f11a621f1c17180f9108a0b7a089c1130d92025400a8467018a15c42bc805d1fc6232c1bd836110e2103c278805304d60b8c11682e08227232c04a8015214a01741bd840f00a608b47c9800512090426230862481bf081c23340c5812a179404a80050b02005406286a516da1882062c00508ce331475a8095015f3b242454095800a03b406280af01be06b40848f9915b613b466280a70486413c1c0837b1c9a4134089865b012a317c27284bd02f60e7422c848e812b001404a83588227031406f84ed214a2db462f85011491042606f83c5018a13b48238c5e81bf037c1e380c501be15c42bc86c900ba0014852838106f604241b884ad05fe232c23382e306c213c2084c8711209037e062810900ba02bc08a80df1fd603b408980af2099037e163830103422d7c07c8499166600e441888330656037c39a86e51de2230445580e5106d04560028adb015e0314076865b0c760e0408a820f07f6126c57182b3124d045606281091fd602bc076805d209a044a084c0c500ba0be4272800506f637e448240af818a02bc12580a5000a021c56d805d1d1206a40768109007e044c114839d0805044e0028112821300fc05780c501da0174002810902272f3c16a4109818a02bc125822d00a60294002808715b6017474481a901da08a41a382f90616265a057c005018a021c56d805d1d1206a40768e7309da1b2401f807d0232292405d8cc515fa02bc1fd8481094e27dc11388ed17061b842678052818b00142c08087000a2b9c07680c50212045414b837b02263c8426080bd1bf208b4185821c822700142c083c501da045414b80c502250486494889d125a211c492869f033a05aa08ac4bf021300142c083c7000a16041bd80c521ba03b414b83c50212090c26081139b2e329c6c08cb307e5042608488c5124d03161bd81b5000a16040768499052e021427390dd095604240d683c5024202ec057847b01890426857824b179e012c279822d041a078402940fd819a211207dc0870f020d6c3ca847e81e7142407940d1849608b400284e5120a2f54246821c816706ac09f803f02d102ae76d86e71da502a63df821081430bfc2f24075922226240e1894e807f0584017803f014243c415e80bb01663dbc07d844d01562ec403a8167080a26544638281059a25ac5e9803501520de2050c0b3007e01d40ad8161005e03442fb82530d92105c05040d182b600bc5d8803f01662c9c18881610d920344043824b014a08d40cd80fd127e22cc1bf816c81a301d4129403f80ea00bc364816702c20424068811300fa020403882930c6e110c01f8820822700bc0848f6f006e02cc364815b02c207ec0e4832106fe41d4360410982120c0408486c902b600bc0788113010e01f429790df062d044e03a825302130424089816102b600dc03a80b30d92045483a819503f60c8436041958102054208ac109022605840ad82f100ea00bc05986c906fe0724181806b010201c41288ecb1041044e05986c900fa01340e4837e8213058401782bd022602ec05982fd065a058401782bd015625fc03a8bb10d92059c0848b6d09ee2c4a089c0b305fa0cb40b0815b005e0af4055897f17621b240b38f351626231c11e8f0706fe2622084c8c7093a369203ac0b3005e01d453380b300ea044c0848ac682271b240b08e75021e0a4c0e44109821201d40028291005e2ec405986c902b6058412290f105e23b1c19d811306fe07241ad80811575044e83a8c6b036504260788075000a0a440178bb10166) (ReplayFast.packedGroup 6 0x2d46d983b9007a32a486b8cef00a6122c11a82231f1601746fc82f906f6013202ec0bb017a0aa41578aa9060a00bc0ad80f480a732a41288c78807b007c6c183b910fe02fc1358d4b1b5a045c0658038803f2ff400f8d83007a09e46d9403d99de0ea405a80171a9607e47f785031b69007e00f8d9900a601e46c1803d1b66017468a854100d20fdc7648ca880f30f2c1e690ff1b1d014e00a803d1b65007e00f83c500f236ca00fc6c9003d00f62ab809b07922bf40298e6b0079014e6c1838106f6208c0658f071b4200e4116841500a5026e3648079003f0dec0258f07045a029403f80850786007c05e82b50492087203cc26f007b360c5fe80b51b1e00f438e807904e242ba03ccd83077202d45fe803d19921c740138e6f0e7a1d643a087a10e8a1bec042808700f236b48668d99079a0fa203cc0871b060ee42ab849907922b5404d8ca90b2a088c45280790399026e05f81d11a9636d45b8827705de026a137c26f21fd09e627f83b917fa02d467790d71fde32a4138c1f9017e352a137cd8317fa009c737873d0eb20ee405a83cb07d109ae01383bb10fe02fc6a58117007200cc6da8d2b0b7a09f2130c49902ba16044ed815d002e00545b68b7d16210946654827704a201d46a58257850e36d2128cca900720a2c6da424785521dc211ac48b215e005c6d98595045308dc29981e8844f42bc2458db31b060ee403a822384ee3e2c5ad859484431aac0fd421f82ba049a108c87d14c507160ae81c483f700140ae8bda830f00fc066406380c605760c3815d06f5061e141807682bb0574108818703f601dc00b8073000a087c2618b5711ae0d2424c8f450b6616d4173862b0fa620bc50b83e11411087e1088187002e01dc0ae8073104600140e389e115d6103c10288ce8423005c0ae90ff00e507de0b080f882bb08842cc8077000a005c2da81f70a3e2bcc6fc8fe90dae15d40ae8af30a3e005c2da8df90dae14242ba8e6b03f62c0410f8210844316d400b807700e607ec0c3857b109604046fc83550a8e160c284822104ee2c042258deb02c22bdc15b8cfd071508860c381fb0a8e160c284801700e6122c108421f802e151c2c18509091508460fd85470b0614246fc80050dea2f5447641fb8d92005c2b986a70ada07ec2cc8073009621c410d41fb802e01cc03b85731e8a21c417341878b6a16cc2ba801706f607dc28f804b1bf2010c4ae82bf078a061a0fbc01700e507d61c6803882a7060c0a941f388d617920f1c4d711a106fe44a8a2082c305840df824b014a07d20dfc161017607ca0b0c6c9007e059c0b0815b005e0a440fb830300d607240df8f6f03f6094c1278aef0ede3bcc11e86790c022d940f141fb96ae092c11e807283ef07cc12581f58d9205840ad802f046a0c0c0cd801f0a5e133421e807113022ce402241f3835600fc0ad876f033610f423341f18aee005400b8009146907a603782dd0496087c19a823083c30aa4199833509a1075600a8246836709ec64d4199850a09e461d40e581ca0eb20cac23b07a904ee09d8acc8307415407180e5115505f601b830082f7218c45f81650ffd05de038838e82eb104461f4163898e307209dc7ff05de20b2090c2f109dd03b612980d181a225c44ac812113c9034607688c10276209450e816314420f944fd82f70d5a25644278a1b10de0e444f280d1136e0ce40bd818302e10346097863101a1058e116813b05ee2192090c0ed118204ec4128a1d024228844278a1b01220f8c3e58a0c82430bdc090413b81da03e444388c102ca2652076c0ed100a03b450e90f11022202c0e186ad0ede0d0c00b813b104e15841b58caa827720544088a3d0eda107c40b89fb04ae158c69640ed910e28744ac892700aa04ec57780170eda27ec2b180ec8277256450e8887124e015451085610ede03b600b8bfe81b3163c87b40d1904a1c4c4ac40a1811202c42d084f909ba384203cc0f902c901de00b85e4808f038c01c40359ec609bc0a84017808e005c01a405f8666066a023c047078a017a03ac03f01f1017e02f85b30b6a011c2ba856f0aee0ea40768017058e155c4f8807900ee01d4050824b13820d24068840705e618ac4f788e113c9034648882c713e2270434e83490d920bfc7228fe10c5605dc3e9861f08a6279421488790cda2072050c01701da011c1d4805f0aee16d42d9807900ee01d4199824505e20cec29981e902c607aa03ace6b00ea09c203cc91101da42ba02fc0171ec63a941e28047802e05442da80ed002e05440b6891100be2c244f28079014203b40c7804720e9028600b828302a101e62cc801715fa3f7c02183db009637e44258f0715fe101c03c819b05da279c4cb8c25035d017e00b81510d9215b42b9805f08a62c1483a405f802e05440b685990d4e15cc2b6891101da017c050846308ca063a050cafd03ee0e7a02fc5730ada1a9c364863b05ce2d541318e450142063c7398333048a07c200bc05f000a05d400b82d72031005e002805d002a01340ba890500be04ec57f800f002e2d1202fc015009a05d4002805d120a017c17f80d121fe0abc15480d881a30054026805f05fe02d4076817d04ee3f4c23688e680bf05f409d800500ba00540268175120a075c16382f301a22d7c19e90dd00be06844e0899306550346002817500ba0054026890502fa)) (q (ReplayFast.packedGroup 6 0x214121807b0a9a317c04f4085834201fc105800512660004163864b120623440f187090f8101fe03f8243000a24cc34d864b1092227c46881e3033a02540b58a8a80ff000416381a11206227c3e087350dca3bc40aa88fb02622a2a029c5af00a501e60008017000a06fc1bb89f516163ae2034c381007501761bd803b800a00ec4f6405b8002005c00585af1a0d014e00288390591013657b819704be0c8a01dc001009a00ec0b68087116e0b1c4e08879034a423c39a86e50e621b643f589e501c6041c4f4808500fe053c2c2809a808b114c2508e8280771b2401d8001009a0b1c4ed88791382021c03f81a516d222dc39a872d0dca1c8c02289eb0262053c07189e4808b0f2c05a83e90eba1e0c4a78001009a276c04388b7138221e40d280a708de0e443e5835712de014c24c8ecf136a3d5403c403b80020134163887913822da435187350e5e1b9438580450076020c4a788b70b9a2fac105805309522792029caf7212101161d48001009a01b4038807d221a22dc2e68685092a3b9424c84e501ce055a01dc001009a2704163887916d21cb439183a9129e024c02285850075011605381a9060a1a3409f813918e204dc40c8a5a807727a41d4894f0ac6000402689c1058e21e45b487310e3e1cb4053818b1a2626a42f88ead04aa00ec79783d903b2011201dc6a3063226344b7858f02de036c18a89b4806701f405182ca805b0d8c165401588ca1792000c053124e014c4248001035a02ec016889f0826011a000c00100fe02140168053017602f400a889f124e21240718413187d005612586c90de2224c264905f040d000605e8053000a3ad400080af2219000602980051d6a24441bd835b002a00b437c89330286024c543802f000200ec02d88d10ac601a4019403b80a6244448d802d000a014c49985e511a2227c2b1808d08ce212400a80b50c0e249c0718c2f177a00ec63b4001805a024c017814300a624441bd80051d6a0d6c1ae904f0bca07bc000805d056e029202ec5e500ba0aec052cb7d08cd017602e85e48003014c4888015000a24cc2af8de9000200a2016c02d00a6001405382b880cb37bc779402d8352001402989330bca021c4888eb5002a0dec1af81610fc614bc069806511a2246c2b1802c80cb01f425381d0805b00b414a88ec80a717940298065014a3f8c041807d01bd029602980c1014e029478380c28183014c0d4808300fa0c2406040c3810e030a032c06500a603061bd81a9000a021c0618479015f19f419c89a480cb014c0d485e51bf22f040b081d10176391c0a284e301a61204349868c80a7014c00582050051014e0578de90196014c2f28065000a257c05a89cd13da1184675837b1d6e08dc1e58b7f018233dc64d40cb81960642029c0532171032e0148a0319ae002c6f483ea80a71794029801508d9014e0298de900cb00144f6837b1e0e090c6fc81ed0062074405e806500920514149825f05d20bea060c2031a1208946ba4053859e21b41678015037608dc16088a50236014c07a8c3e803f0e945034001816a007c01c8001195502de041842d1b3d023600a80b51b9631946038001196901a61cd892b0ac6032c1fe875680b7005405a80b70b5e2fb46708fef1ab500ce05a80c0805b311c0cc81b2805300a45e280bf005a2ffc5f883b900662f740148bc517ca016c5c98039144e300202dcbe5005a2ffc5f883b9001600cc5ee827700b630042de8213084a032c5fd403380522f140198029178a074402dc029178a00b45ff8277180200dc5f2800b0c1a002c2d7803917e21f541dc907709b214aa016c0291d922f12014c1c117e200b40148bfe805b2fc4016800b0382016c7378bd10e8a1bec034812f17ca1e1c600406997e200b4005805b17a20ee42d78069058614dc39c4069801607045ec8bf1005a01a45ff87f70b5e14f41dc82c280d30704014c01709162f940148c79050e3002014c01717ca0edc1d58bfb17ea00a4034808c825f08a439f4029801600e40148bf904022fc2014c3d100520a1400587850dee1e8427d812f1802183431a8bf7086e0ffc5ee87b908562fc2097c00b07a22fcc1158c008253057486a411b85ca134a08bc081035e0a4a083c4571c8503d642a80e312b1000e18e800281d306d425f8f2081870dec0b640c19aba35d4671877517dd02de6ae8d7519c62fbc0fe80b517de3fbc671409b82520c1203cc12f1d16053c07184ae80d30014083901880cb3c1c05281ed017a00bc15a804905250176262846680a7033403e81c906f500f6025851f041900ae5e28381194e32746528419076e009c1a5873d0eb200ac08d8c91002e32ac0058c9d004e16bc1f583e707da31f41e580551c1500ae6538c9d194a10641db802710562cb2005c01f001636cc6c1802b002e122c6a58ca9007a1bd46cc825707e500f601c8c171b69002e01585571b060ee40298d83001600ac1138ca8805700ac7648db28057360c1dc801f0522002e6da80391c4a1d14369842b003e2cd45fe802b00ba01946a5803d022e030c06080e9001605340cf80b7012205dc0f38ec91ff50176144805d1a9501960158bfd08560172015ce250e8a1bec281802b19520a2c5ac82350395017600b8db31b06019433b8d2a807b045c319401f97fa00f400b801f1b0600142c081071b5a0edc130403d9b06) (ReplayFast.packedGroup 6 0x3941258073046e037c0458455008612140ae8029058201fa021c893008503965ab80df81d6037c10f80e5029903ae04e87fd00e5039604580e502ba0b0206fc09d02ba037a072c09d02ba224c06fc6af048a08bc03940d3870201e2065c113074502b627a8d5a80ef26544bc899b020a2662030c077002e018435282f70231018603080090196087c0688e1321de2b0458b8f0103ea03e40b0837a80c302b40698a91083e01844c481d108b1034e02980ad024d032e3528150819316bc6d7407780123b9a024c12514d900d6004876c804703d4261401d804603aa00cc0491e0d00561838a288027044c23e400f82ba174a004c0350012005c08481648013003c00480e4801f003c0ae80091d3a142481b90dd0afa151c009804d07b2336a009c37b08ca01da007c00902ba2b9c0aa800f08ce43c406680c8801f003c00b862502c9003e00783fb08ca004c00b81f280270554004800f02ba43c406884bf08090026004846700ed002600485790ae2005c220400f8012057400b804d00a6003c3e58184801f005c00a801300120f14766815d009a1f2c86e815d009a005c1bd90f316720dd472d800f0032037c04e40138196004c74880090966057457380cb003a3a6c1ff801705360392065c077001212cc25a815d15ce032c74a90dd0782005c23384650a6a319c24b83690302051c58d837b19b6014c52f83388193005c14f401d80120f0425884b302ba437400b8013003a006406480d30a121a0c0728a4d0fe1032e32381491d2a032c24940e5806a01dc072815d02360d6c233803501ca05742c0811b02b20d6c573804d0f960f641fd83c1108a03b20acc07701ca05740fb811a806b057401a804c81cb057403c815902ba058c86e807702ca02bc04f80c101ca3ebc106837a82cb05740ea416382ba02920acc15d001207c403c40ad82ba005c0564125802e04945444157969e01e2065c00907823fda004c15d019605742c0815d002e0024029415582ba014a0a8c1fb00a5053e18f8097037105364b1896112b2251c274885480870574089807307020dec77588230a3e0d54021816101160ec4160817512b1044e1c0815d19722b440898466828708e41d84117880e0cfa012c4cb004a058a000c001022d04fe000825a827700040bb4139800205ea09bc001027500d6000803481a3000406840ed800203b2056c00101590186000806080130004004412f8002121a08dc00111e104660008bda81f7000443b40f78d92086a07ac6c9036d039e000829081bf00044ef40dd80020b6206dc001038d035e00080dc81a71b2454d40cb80020542064c6c903b9030e00088ea818300043ff40bd8002310a05dc0010c8502de000825c80cf000403340b58002233a04ec001013902be0008a2a814f000441040a58002218a051c001117d027e000896a81371b242a2409580020e3a049c001209102460008350811f0004566408d80023aca043c0011c19020e00083b480ff0004512407d8002085203cc0011ec501a6000882c80bb1b242c2405b8002023a02bc0010121014e0008252809b00041274047800206ba01dc001102500ce000880c805b0004404401f8002201a00dc0011049001640080018076007c1d48005005a006c75a8057008e06a405d8001017e01f404186c9002e0dec08c83090066016a00dc057005a007c1d480bb000202fc36480170036014c200804d04860bd40f5811900f1015e016801f0752011c0d480bb000202fc03e803f01061b2400b850b00ba01a400d835f048643c417a8e4f00ae102c12c81b1162a0cf2034c04700fa020c00f83a9035202ec000805d061202fc153402d8d92011c1bd8069005a119a00fc03b008e021c00f405b80f2063a00fc05b000a3ad400f89fb008e06a40008083007e01f405f80bb0d9201fc230837b132e0a7409f825880ff011c0d486c90002016c05d80bf00fa020c0028eb506f60c240198bd3031d016e36480a70002011c0d480bf007e007c002801b048643c417a840b13ee016c4c7401b808e06a403e8083014e092c4d283d91e5e006c184852f05b6034c0ec404d800202fc053801704860bd44c6837d18d609ca00fc001002e42540268243003e029c4c680bf0d92014c2338c6b12a9014e07d8046803f0134121887f008e00041638005003e01fc3f7869f066a027c029852914021d9c1a980c280ff00145024053808e01f404181a9000a0b2c2c2803300320a341b180d7027e06243ee404d800a014c0268a0480a70004023803f05fe2694364801b016d01364e2909513f6011c0008017000a007c83187ef1d6a0bfc36885d5141210b43334047817602f4000804d00a605f4023807f052642bc02e82b5179d021638c80c9194501fe026800100a605f417f8047055e42ba029c001002e011c03f80bf0052002c1018053195501fe00082f3017e011c8578df900b901ee05f90ae809b000405f8047048642bc783805c808f011c2ff8005008e3ad40538001002e02fc468804d0486263419a8ae1000203dc0238911000a3ad403d8849113e24dc0b288ed09ca284400084e505e20bdc2388c5f221a0d1450583a0809b011c82780051d6a029c488893300fe240c424889f0d46128c0ac9097017a092c49888ed11f643b4026407f9236011e424889f089e011c493407b8c9612ac000807f00de))) (q (q (ReplayFast.packedGroup 6 0x40e88003000e00fc07981ab00920bf402783b1083a0abc08788fd215e303a027c23900790006003803d047203cc00382dd009e0f0c7088000809f001c01e821901e60ec401f814500fa0bc4033811105ba0cd401b80090466142c04d400781e606ac0048b4b1e7e1914342803d017e001c1788141009e01dc12083210846014203bcc6b016231a47e68089127a2552027c00705e200f457b8049009d01461d8824108922d82027c1411e7e1a1434183cf009e09046fc8326809f02c4634808900f5001e0248f3f0cf206ac3428b4b000e010401e80b1047a000c05f8053010e4312024c6ad0bca0bd417b8049035603cc01e804f16963cfc1e786831f8e0f5c000404f807a01d40e8800300de0b7411c83bd076223f420d808900ba0e0416640498bca0bdc03a81d101760bdc00186ad03c9010e580829f0005010631e86a90012198201dcaf70c8e052416e823904620ab421f819a8043000c07c8c74801b33142334003808601e406d8003133e012403c808f00760f8c1ca8391009e1de43bd877f0ed21c5400680210006267c01d83e30092023c03c83950722013c3bf87790ed21dec38a800d131243b4865896911da03644bc402191de189c03b400d93361f9c3f480791312114c23080771332218405e82f5020610240d183f10ce202a41a98f2f12d21f240a781d716e6010409a8133040e1d34010800c809f01e4047839113360e0c02489890006267c027806108c226844cc80bd093a2ada027c003133e01e4047839100c2127403c808f0722266c1c18003133e262403089a10c5e11cc07a89948093012404288ab0006267c4c18079011e0e0c1c8899b01560402024c03b0006267c057808503062184082872d0e221cc43b486d90e6a22ac4c181a706321f9c3f4807913120f644b4858f012e1f24024899911de040c0838afb022a047c0bf82d300a2013c79c812b0259041604288ab1306000c4cf8edb020301844d0408580f2021408040f587de0fc419889988153266443088ef0861021601d8079011e0e444cd8983034e250407689a1093a18bc1b9404982e2064c76540038076000c04780790f9600f2001c0791312012487689690b1e0c7c4cd808f00121a7c303899510c2116c001876d134218bc042905112f217b4054902e810b26543038009011e2624001876d13424084024845b10c201e41ad90cb0c06043c33a8a93058e0b1447681d700aa185438382088007181c024845b10c201e44c490ed12d2025c1ad899b1156067c09881530006432c301810f0cea2a4c16382c511da075c02a81230e0a0822001d051000625e2024c99b00f20f8c303899900920ca40d389f3132a0fc4042824b1e5e0f641a98383085e11d43b588ab0e6e03b459189a0810b0fc42f586070ef21dec3bf87690e2a1cdc2198105085e02140bc835305d63cbc0ef811d12d101264c189991336023c004869f0c0e26541f8804920422684354876d14da22ac4be849f0636161c2d485ab0766376a024c9950c0e27cc4cc85eb1336023c004869f00921db44d081730ca615844a04049932a181c4f989990bd6266c34f88ab093e03d44d080490f9e0c6c3bc85ab0c2101264c1808f009225f207ac49f0bd61a7c3258173097e194c5d2816881df00e402c842715c103b6004802b0d5239cc01a8b1700e20e2a075c09d178604ba069c0d300c50396797803c8197032c03140db87b200f2069c0c1019630fa000c00101a5035e000815681a300044f640cb800204fa061c001027103060008136817b000406840b580022872057c00101d9029e0008932814b00044af40a38002434a04fc0010abd02460008950811f0004061408b80020302043c00101790216000832e81070004057407b8002029a03cc001014901a600080a280c7000404f40538002023a026c001010d012e0008082808f000403c4045800201a2021c001133900f6000804c805700040294027836a12fc6d2401383b60482007c1170481000602180010026018c35581290b2e0bd40fd4001808602fc000838102ba003c00982a90452009c122804518d6253a013c0430026003c0008381055e02fc013824b047a0ec4014800b073200aa013c0430026003c00083810052092c1578047052604a411482a9061e02fc0ae823d00ae02ec03f809118d6052c6fb907a802700041c080e4801f010c05f812900020e0417f86af048a165c24140018002003c1bd81290025003e0008129001e004e009816c801f010c0008057007e02fc0ae8113019602d403d82291e0e37e402c8039047a0abc06d842707620aca000c0271222009c021800f08a60b1c10f811306f637e4425804b1046396415781870002035c0448944804f010c0078229075202fc10f815d004e044c1bd8df91096012c75b88231cb200f415082af030e03bc000802504ee035c044814d150e01643fb834d0016322c39d82030109009e00781290086009c357824503c2212c2cb8a73171d009e094824b0b36098a007c07b0752057402180bf038a1694007824503d2234402c87f7187a009c52e800a801f03941bd8043038a022c0758301041e018c13a800f03d2042c4938b5d1f5e07d2075c0e5008602fc179846704ee0dec2d288ad086e249c147826c81cb244403dc07b0085037e85780b48117088417f40738052080c005404387be) (ReplayFast.packedGroup 6 0x308c83e80ca802b000c01582f705e20e0400480148033004c048807f179900560528091005a254c03f885112861a7c0d1894b01fd004e039801191a200240028380801f03940254005800a00aa003c33501f900160028007014d00160028007807a005400890ae800b001c0028935001e018449b40078c0e001c233400f807a007c1f2884f07c6246c49887cb1245001600088370002001444f800b80aa00a2003c001000e33140344007800e00f4876808a800f1184229800701ba005405a8a1f00361a7c49380e100aa14a400180ff0ec626ba003c0e3000e00e2004c02100790006000800f000600f400880070356002411c823b04990026000803d0022001c00a800b215e000c00e8009013e2a9a005c03d001200443fb8015187a01640038025045a0ea4543834d0e763efc005400184ee001c01e8011004a08b40048015150e00048578059187a1fdc00c83a9069a31e439d8e01171632a2000c03d0022000400382390476004a00cc03d00020064008801501bd003e19a800e803b00f407683d9006a01ea00cc01521c100460188015002204bc3428057013a0084013801900120dec1e4803f086e411c011401180320f6400880410181006600880e7027600bc00c8607004200ac0d580a10181006601783c30276039c00a801900860b6a00cc13b00820112008c01100320f0c017401987b2007400c8044803b0084013837b00621184020803e80330084013801106f60f6411680bf005201ec004839b01ce30fc023821110fa006439d87610e820d4c05f80e7187e00c470280d504ee2f7c6bb8d670b76031c00e83f480330084013801106f60f6411680bf005201ec004839b01ce30fc02382110e76380401880151716338c02485250056381406a801919ca33741a08ccc809300241088015005208b439d8e011716338c2d780a6808f002400a8d5b19b2357405681bc808302fc3b7802a8023009c05f80110d1619f42d086211196002405f892b01ce05d44fd83c900e22cf409d401181ce00c40048015002204bc02d83c90082010e743845d005501060188015025e039c6378240807f00540754027817e1792010c02b002a011c16d83d900023a1a00cc23b1c8e01bc00081d3002a13840e780c4802b0054015803d000e000411f823d0027010c19a83330025005600a80e7017e00ac01e823f047a00640d58337013a026470880d2803302fc2f28e4709be3b2401e802b0062039c00a80210032057c0464019847a08fc0cd80b90032043c5488ab880430f2402d805700da2aaa00ac027002a00ac01e823f047a002403883c301ce00c4723813b004213840d5830905310056004801515aa1fda00ac03d047a00ac01383c300762b5402080ef05820cd4199804905ea0abc203819b161e005401f8c6a809337e41bd80d680270934009800280830b1c2f2803d004e0f0c015803b15aa03bc01fc06301f602f4602403b800e00aa013c027005f01c4018805a804f0024038805700ce142c013802b066a2bfc01e8387071608fc07b8a0b0165009e038805b005e010a010c13b155600aa007c00703a2010a003c00700ea000c073800f019e37aa007cb19000f033401f876f01e200f40ad803f035600bc634819b0bca122423640018002001c066802f035600fc3b7806502ce119c01e80cf169a2b4c634806f00ba1a32003c0071c8e00c40e884df15e2003c04e8093012a02340f7831300d61a14120803c801f001c0e8814504ca02fc5788e4709c61384018800108ba43c47798679007a3cec10b83b1021a119a003c0070086008422e800f05ee02f4001802713ee12d457c81f4801f001c2338000800f010c010845d027a003c00084610076000c17e89f7000e09a401e845f004d00ee021802108ba06ac01e80270112020402e868d028605046344027807a0104000807d00ce009c25d4021807a027405d80010042010c013c333066a00ea010c03d00ae003c020837b0042012c1ec83c311a2129479081ff1bf2396457880488043003c000837b007a010402b8009004243b41ec83c30726009c23386ad05ee142c38640278006002c01380a7213e0322013c00b03860acc65585af01450086034808300a642bc6fc8af1097e0084031400f807a0004007845d004e02c479783b1087a1192013c00f08ba05b41e183d9008d003e4888057001e1f2c02083d900120f0c5d1894f1e420134570400f9222003c87f90ae801f3cbc0234001801e00040a4813d008201b404a838100bd003e000813d001e02743fe400f8082000409e806d0bca02540c6803d001e1a141208027009e0f6c6fc8af100060e0448889ef01a2436c4a7404f8002063409e8181031602dc020800f0d0a00f4120804706fa2bc406140498006129413f402785ea0df46fc83db008d003e000814900da009c01e818d027a02742f2800f0b423e1402b8009097e0f22013c3350bc900062f28051009e000405f804900822bdc00487df036a2b840134051817e000402885df16820c3202fc0e91221014602480070006099c1788001013a02ec01e8333033604440288af706261a0c34282411bf24052028c00101760274024800700060bc4199819b02220cd401e81450082091c11982dd032a0864223844507b6397425f81b51b4a3c8477e40278c32009a003c27713ee0bf4155805e8003)) (q (ReplayFast.packedGroup 2 0x2154019800b11a1000605f8001215e0042000c00104ee00ec01589f703c208f411f80068003000c0088037215e00ac006800305e237e4000800e801b000c01582f7006e00340048018801b004c001801500560bdc00882f1006e00ec1bd8df91e322f1c1dc800d008a032c00d852917660fac60c401b8026) (ReplayFast.packedGroup 0 0x6005c00040038006002400285e48007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26623 : (runProg 6 (evenMask 217) (s26623,get4 s26623 0) p26623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h48 h68 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4764 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z985,(R (R Z5803 u48 48) u112 112),Z985,Z985⟩,⟨(R Z2134 u106 106),(R (R (R (R Z6838 u30 30) u68 68) u94 94) u122 122),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u70 Z282 70),(R Z5026 u76 76),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1297,(R (R Z6127 u30 30) u94 94),Z1297,Z1297⟩,⟨Z2329,Z7183,Z2329,Z2329⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z5261 u84 84) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1446 u76 76) u84 84),Z6428,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2548 49),(R Z7394 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3505⟩,⟨⟨(R u79 Z742 79),(R Z5535 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R Z6626 u122 122),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u116 116)⟩,⟨(R Z2803 u86 86),(R (R (R Z7693 u30 30) u94 94) u98 98),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3745⟩⟩,⟨⟨⟨Z35,(R (R Z4872 u48 48) u112 112),Z35,Z35⟩,⟨(R Z1074 u86 86),(R (R (R Z5849 u48 48) u106 106) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2151,Z7049,Z2151,Z2151⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u79 Z328 79),(R Z5074 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1341,(R Z6168 u122 122),Z1341,Z1341⟩,⟨Z2356,(R (R Z7240 u30 30) u94 94),Z2356,Z2356⟩,(R u63 Z3271 63)⟩,⟨⟨Z588,(R Z5284 u84 84),Z588,Z588⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z6496 u30 30) u94 94) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2645 u116 116),(R (R Z7579 u30 30) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3579⟩,⟨⟨(R u15 Z761 15),(R (R Z5583 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1919,Z6694,Z1919,Z1919⟩,⟨(R u127 Z2852 127),(R (R (R Z7720 u30 30) u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4926 u76 76) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R Z5962 u68 68),Z1181,Z1181⟩,⟨Z2229,(R Z7108 u98 98),Z2229,Z2229⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z6203,Z1390,Z1390⟩,⟨(R Z2399 u106 106),Z7285,(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3357⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6528 u30 30) u94 94),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R (R Z7634 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3637⟩,⟨⟨Z864,(R (R (R Z5713 u36 36) u48 48) u112 112),Z864,Z864⟩,⟨Z1958,(R Z6748 u68 68),Z1958,Z1958⟩,⟨(R u49 Z2932 49),(R (R Z7758 u98 98) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R (R Z4975 u48 48) u76 76) u112 112),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1264,(R Z6006 u68 68),Z1264,Z1264⟩,⟨Z2276,(R Z7133 u98 98),Z2276,Z2276⟩,(R (R Z3225 u94 94) u122 122)⟩,⟨⟨Z471,(R Z5223 u84 84),Z471,Z471⟩,⟨Z1407,Z6271,Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z7340 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3452⟩,⟨⟨(R u70 Z708 70),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1799,(R Z6564 u98 98),Z1799,Z1799⟩,⟨Z2768,(R Z7657 u116 116),Z2768,Z2768⟩,Z3697⟩,⟨⟨Z943,(R (R (R Z5764 u36 36) u48 48) u112 112),Z943,Z943⟩,⟨(R u40 Z2034 40),(R Z6816 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2989,(R (R Z7850 u116 116) u122 122),Z2989,Z2989⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4789 u36 36) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z995 u24 24),(R (R Z5813 u48 48) u112 112),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2139,(R (R (R Z6847 u68 68) u98 98) u122 122),Z2139,Z2139⟩,Z3073⟩,⟨⟨(R u70 Z291 70),(R (R Z5039 u76 76) u106 106),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1304,Z6135,Z1304,Z1304⟩,⟨Z2339,(R Z7199 u116 116),Z2339,Z2339⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5268 u36 36) u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z6454 u98 98),Z1491,Z1491⟩,⟨(R u113 Z2574 113),(R Z7431 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3527⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5547 u36 36) u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1893,Z6659,Z1893,Z1893⟩,⟨(R u63 Z2808 63),(R (R Z7697 u30 30) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4894 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R Z5858 u48 48) u112 112),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2155,(R (R Z7057 u30 30) u94 94),Z2155,Z2155⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u79 Z340 79),(R Z5105 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1369,Z6176,Z1369,Z1369⟩,⟨Z2366,(R (R (R Z7245 u30 30) u94 94) u116 116),Z2366,Z2366⟩,(R u127 Z3294 127)⟩,⟨⟨Z618,(R (R Z5295 u84 84) u106 106),Z618,Z618⟩,⟨Z1606,(R (R Z6503 u30 30) u94 94),Z1606,Z1606⟩,⟨Z2665,(R (R Z7584 u30 30) u94 94),Z2665,Z2665⟩,Z3595⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5613 u36 36) u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1924,(R Z6702 u116 116),Z1924,Z1924⟩,⟨(R u40 Z2862 40),(R (R Z7725 u30 30) u94 94),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1228 88),(R Z5970 u68 68),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2236,(R Z7117 u122 122),Z2236,Z2236⟩,Z3175⟩,⟨⟨(R u1 Z426 1),(R (R Z5189 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z6215,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7291 u116 116) u122 122),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3395⟩,⟨⟨(R u79 Z660 79),(R (R Z5374 u36 36) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u36 36),(R Z6534 u98 98),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z7639 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3645⟩,⟨⟨Z887,(R (R Z5728 u48 48) u112 112),Z887,Z887⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6759 u68 68),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u113 Z2956 113),(R (R Z7765 u98 98) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4989 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1273,(R Z6015 u68 68),Z1273,Z1273⟩,⟨(R (R Z2292 u76 76) u106 106),Z7158,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R (R Z3229 u94 94) u122 122)⟩,⟨⟨Z482,(R (R Z5228 u84 84) u106 106),Z482,Z482⟩,⟨Z1411,(R Z6311 u98 98),Z1411,Z1411⟩,⟨(R u113 Z2530 113),(R (R Z7344 u30 30) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩,⟨⟨(R Z720 u94 94),(R (R Z5427 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1809,Z6579,Z1809,Z1809⟩,⟨Z2776,Z7676,Z2776,Z2776⟩,Z3719⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5775 u36 36) u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),(R Z6824 u68 68),(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,(R u63 Z3023 63),(R (R Z4407 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4819 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1031,(R (R Z5828 u48 48) u112 112),Z1031,Z1031⟩,⟨Z2143,(R Z6876 u68 68),Z2143,Z2143⟩,Z3092⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R (R Z5051 u48 48) u76 76) u112 112),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1322,Z6152,Z1322,Z1322⟩,⟨Z2343,(R (R Z7227 u30 30) u94 94),Z2343,Z2343⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z562 u76 76),(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1496 u94 94),Z6474,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2597 49),(R (R Z7439 u30 30) u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3536⟩,⟨⟨(R u79 Z750 79),(R Z5559 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1899,Z6668,Z1899,Z1899⟩,⟨(R u63 Z2826 63),(R (R Z7703 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3774⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4905 u76 76) u86 86),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,(R (R Z5865 u48 48) u112 112),Z1148,Z1148⟩,⟨Z2211,(R Z7067 u122 122),Z2211,Z2211⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z346 79),(R Z5141 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R Z6192 u30 30) u94 94),Z1376,Z1376⟩,⟨(R Z2370 u48 48),(R Z7253 u98 98),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3317⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5303 u48 48) u84 84) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6512 u30 30) u94 94),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),(R (R Z7596 u98 98) u122 122),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5643 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1929,(R Z6712 u122 122),Z1929,Z1929⟩,⟨(R Z2881 u24 24),(R (R (R Z7729 u30 30) u94 94) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3843⟩⟩,⟨⟨⟨Z152,(R (R (R Z4942 u36 36) u76 76) u86 86),Z152,Z152⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5987 u30 30) u68 68) u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2241,(R (R Z7122 u30 30) u94 94),Z2241,Z2241⟩,Z3194⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1399,(R Z6223 u116 116),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7304 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3418⟩,⟨⟨(R Z693 u6 6),(R (R Z5379 u36 36) u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1737,(R Z6540 u98 98),Z1737,Z1737⟩,⟨(R u113 Z2744 113),(R Z7643 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R Z5747 u48 48) u112 112),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z2016,(R (R (R Z6768 u30 30) u68 68) u94 94),Z2016,Z2016⟩,⟨Z2969,(R Z7815 u116 116),Z2969,Z2969⟩,Z3876⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z5005 u76 76) u106 106),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1285,(R Z6023 u68 68),Z1285,Z1285⟩,⟨Z2300,(R Z7166 u122 122),Z2300,Z2300⟩,(R u63 Z3241 63)⟩,⟨⟨Z491,(R Z5236 u84 84),Z491,Z491⟩,⟨Z1421,Z6335,Z1421,Z1421⟩,⟨(R u113 Z2540 113),(R (R Z7351 u30 30) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3488⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,Z6595,Z1814,Z1814⟩,⟨Z2787,Z7683,Z2787,Z2787⟩,Z3727⟩,⟨⟨Z969,(R (R (R Z5785 u36 36) u48 48) u112 112),Z969,Z969⟩,⟨Z2084,(R (R (R (R Z6829 u30 30) u68 68) u94 94) u98 98),Z2084,Z2084⟩,(R u63 Z3037 63),(R (R Z4634 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4855 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1064,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1064,Z1064⟩,⟨Z2147,Z7037,Z2147,Z2147⟩,Z3097⟩,⟨⟨(R u15 Z309 15),(R Z5062 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6159 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2348,(R Z7235 u116 116),Z2348,Z2348⟩,(R u63 Z3265 63)⟩,⟨⟨Z580,(R (R Z5278 u84 84) u106 106),Z580,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6490 u122 122),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z7487 u116 116) u122 122),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3553⟩,⟨⟨(R u79 Z755 79),(R (R Z5573 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1906,(R Z6679 u116 116),Z1906,Z1906⟩,⟨(R u127 Z2840 127),(R (R (R Z7709 u30 30) u94 94) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4918 u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1158 88),(R (R Z5911 u30 30) u94 94),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2219,Z7101,Z2219,Z2219⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z5154 u36 36),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1383,Z6198,Z1383,Z1383⟩,⟨Z2394,Z7270,Z2394,Z2394⟩,Z3325⟩,⟨⟨(R u79 Z645 79),(R Z5311 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1655 u94 94),(R (R (R Z6524 u30 30) u94 94) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2701 49),(R Z7622 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5694 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1936 40),(R (R Z6738 u68 68) u98 98),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2912,(R Z7754 u98 98),Z2912,Z2912⟩,Z3849⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4966 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1248,(R Z5996 u68 68),Z1248,Z1248⟩,⟨Z2252,(R (R Z7126 u30 30) u94 94),Z2252,Z2252⟩,(R Z3203 u30 30)⟩,⟨⟨(R u65 Z450 65),(R Z5208 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1403,(R (R Z6250 u30 30) u94 94),Z1403,Z1403⟩,⟨(R u49 Z2515 49),(R Z7333 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3434⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R Z1789 u36 36),(R (R Z6558 u98 98) u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2756,(R Z7648 u98 98),Z2756,Z2756⟩,Z3690⟩,⟨⟨Z922,(R (R Z5754 u36 36) u106 106),Z922,Z922⟩,⟨(R Z2027 u104 104),(R (R (R Z6782 u30 30) u68 68) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2981,(R Z7839 u122 122),Z2981,Z2981⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,Z6111,Z1290,Z1290⟩,⟨Z2319,(R (R Z7171 u116 116) u122 122),Z2319,Z2319⟩,(R u127 Z3248 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z5248 u36 36) u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z6406 u30 30) u94 94),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2544 49),(R Z7387 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u15 Z735 15),(R (R Z5517 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),Z6615,(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨Z2796,(R (R (R Z7688 u30 30) u94 94) u98 98),Z2796,Z2796⟩,Z3737⟩,⟨⟨Z978,(R Z5797 u106 106),Z978,Z978⟩,⟨Z2121,(R (R (R Z6834 u30 30) u68 68) u94 94),Z2121,Z2121⟩,(R u127 Z3051 127),(R (R (R Z4659 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4774 u36 36) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z986,(R (R Z5807 u48 48) u112 112),Z986,Z986⟩,⟨Z2135,(R (R Z6842 u68 68) u98 98),Z2135,Z2135⟩,(R u127 Z3063 127)⟩,⟨⟨(R u70 Z284 70),(R Z5027 u76 76),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1298,(R (R Z6128 u30 30) u94 94),Z1298,Z1298⟩,⟨Z2330,Z7184,Z2330,Z2330⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5264 u48 48) u84 84) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R Z6446 u122 122),Z1447,Z1447⟩,⟨(R u49 Z2549 49),(R (R Z7412 u30 30) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3510⟩,⟨⟨(R u79 Z743 79),(R (R Z5538 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1871,Z6655,Z1871,Z1871⟩,⟨(R Z2804 u86 86),(R (R (R (R Z7694 u30 30) u94 94) u98 98) u116 116),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4879 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,(R Z5850 u106 106),Z1075,Z1075⟩,⟨Z2152,(R Z7050 u116 116),Z2152,Z2152⟩,(R Z3120 u122 122)⟩,⟨⟨(R u79 Z331 79),(R (R Z5081 u86 86) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1343,Z6172,Z1343,Z1343⟩,⟨Z2357,(R (R Z7242 u30 30) u94 94),Z2357,Z2357⟩,(R u63 Z3273 63)⟩,⟨⟨Z589,(R (R (R Z5288 u48 48) u84 84) u112 112),Z589,Z589⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6498 u30 30) u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2652,(R (R Z7580 u30 30) u94 94),Z2652,Z2652⟩,Z3589⟩,⟨⟨(R u15 Z763 15),(R (R Z5594 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1920,Z6695,Z1920,Z1920⟩,⟨Z2855,(R (R (R Z7722 u30 30) u94 94) u122 122),Z2855,Z2855⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1216 88),(R Z5963 u68 68),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2230,Z7112,Z2230,Z2230⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z411 1),(R Z5175 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,Z6204,Z1392,Z1392⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7287 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3359⟩,⟨⟨(R u79 Z657 79),(R (R Z5342 u36 36) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6530 u30 30) u94 94) u122 122),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),(R (R Z7635 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3639⟩,⟨⟨Z875,(R Z5715 u36 36),Z875,Z875⟩,⟨(R u70 Z1959 70),(R Z6752 u68 68),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2952 113),(R Z7759 u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3863⟩⟩,⟨⟨⟨Z194,(R Z4976 u76 76),Z194,Z194⟩,⟨Z1265,(R Z6007 u68 68),Z1265,Z1265⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z7134 u98 98) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R (R Z3226 u94 94) u122 122)⟩,⟨⟨Z472,(R Z5224 u84 84),Z472,Z472⟩,⟨Z1408,Z6275,Z1408,Z1408⟩,⟨(R u113 Z2527 113),Z7341,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3454⟩,⟨⟨Z710,(R (R (R Z5414 u48 48) u86 86) u112 112),Z710,Z710⟩,⟨Z1800,(R (R Z6566 u98 98) u122 122),Z1800,Z1800⟩,⟨Z2769,Z7665,Z2769,Z2769⟩,Z3703⟩,⟨⟨Z960,(R (R Z5769 u36 36) u106 106),Z960,Z960⟩,⟨(R u40 Z2040 40),(R (R Z6817 u68 68) u122 122),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2990,(R (R Z7852 u116 116) u122 122),Z2990,Z2990⟩,(R (R (R Z4238 u48 48) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4792 u86 86) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R Z5817 u106 106),Z1023,Z1023⟩,⟨Z2140,(R Z6870 u68 68),Z2140,Z2140⟩,Z3085⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z5040 u76 76) u106 106),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1308,Z6139,Z1308,Z1308⟩,⟨Z2340,(R (R Z7216 u30 30) u94 94),Z2340,Z2340⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z555 79),(R (R Z5269 u36 36) u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1492,(R Z6455 u98 98),Z1492,Z1492⟩,⟨(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z7434 u30 30) u94 94) u98 98),(R (R (R Z2593 u98 98) u116 116) u122 122),(R (R (R Z2593 u98 98) u116 116) u122 122)⟩,Z3528⟩,⟨⟨(R u79 Z747 79),(R Z5548 u36 36),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,(R Z6662 u116 116),Z1894,Z1894⟩,⟨(R u63 Z2811 63),(R (R Z7700 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4898 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R Z5859 u48 48) u112 112),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2156,(R Z7058 u98 98),Z2156,Z2156⟩,Z3124⟩,⟨⟨(R u79 Z341 79),(R (R Z5111 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1370,Z6182,Z1370,Z1370⟩,⟨Z2367,(R (R Z7246 u30 30) u94 94),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z619 15),(R (R Z5296 u84 84) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6504 u30 30) u94 94),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2668 u36 36),(R (R (R Z7585 u30 30) u94 94) u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩,⟨⟨(R u79 Z787 79),(R Z5615 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1925 40),(R Z6703 u116 116),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u40 Z2865 40),(R (R (R Z7726 u30 30) u94 94) u122 122),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4935 u76 76) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5972 u68 68),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2237,(R (R (R Z7118 u30 30) u94 94) u98 98),Z2237,Z2237⟩,Z3177⟩,⟨⟨(R u65 Z434 65),(R (R Z5194 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z6218,Z1396,Z1396⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7292 u122 122),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨Z669,(R (R (R Z5375 u36 36) u86 86) u106 106),Z669,Z669⟩,⟨(R Z1734 u36 36),(R Z6535 u98 98),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2738 113),(R (R (R Z7640 u30 30) u94 94) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3649⟩,⟨⟨Z888,(R (R (R Z5734 u48 48) u106 106) u112 112),Z888,Z888⟩,⟨Z1977,(R Z6760 u68 68),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R Z7766 u98 98) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1274,(R (R Z6018 u68 68) u116 116),Z1274,Z1274⟩,⟨(R (R Z2293 u76 76) u112 112),Z7159,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R u63 Z3233 63)⟩,⟨⟨Z483,(R Z5230 u84 84),Z483,Z483⟩,⟨Z1412,Z6315,Z1412,Z1412⟩,⟨(R u113 Z2531 113),(R (R Z7345 u30 30) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩,⟨⟨(R u15 Z726 15),(R Z5447 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1811,Z6584,Z1811,Z1811⟩,⟨Z2778,(R Z7677 u122 122),Z2778,Z2778⟩,Z3724⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5779 u36 36) u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z6825 u68 68),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,(R u63 Z3024 63),(R (R (R Z4574 u36 36) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4822 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,(R (R Z5832 u48 48) u112 112),Z1032,Z1032⟩,⟨Z2144,(R (R Z6878 u68 68) u116 116),Z2144,Z2144⟩,Z3094⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R (R Z5052 u48 48) u76 76) u112 112),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1328,Z6155,Z1328,Z1328⟩,⟨Z2344,(R Z7228 u98 98),Z2344,Z2344⟩,(R u127 Z3261 127)⟩,⟨⟨Z567,(R (R Z5274 u36 36) u84 84),Z567,Z567⟩,⟨(R Z1497 u94 94),Z6476,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2598 49),(R (R Z7440 u30 30) u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3538⟩,⟨⟨(R u79 Z751 79),(R (R Z5562 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1900,(R Z6670 u122 122),Z1900,Z1900⟩,⟨Z2829,(R (R (R Z7704 u30 30) u94 94) u122 122),Z2829,Z2829⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4910 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1153 u24 24),(R (R Z5869 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R (R Z7071 u30 30) u94 94),Z2212,Z2212⟩,(R u63 Z3139 63)⟩,⟨⟨Z349,(R (R Z5144 u48 48) u112 112),Z349,Z349⟩,⟨Z1377,(R Z6194 u98 98),Z1377,Z1377⟩,⟨Z2382,(R (R Z7254 u98 98) u116 116),Z2382,Z2382⟩,Z3318⟩,⟨⟨(R u15 Z631 15),(R (R (R Z5307 u48 48) u84 84) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u88 Z1649 88),(R (R Z6520 u30 30) u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2672 u36 36),Z7603,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5659 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1930,(R Z6731 u68 68),Z1930,Z1930⟩,⟨(R u88 Z2889 88),(R (R (R Z7730 u30 30) u94 94) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3845⟩⟩,⟨⟨⟨Z155,(R (R (R Z4945 u76 76) u86 86) u106 106),Z155,Z155⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5990 u68 68) u98 98),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2242,(R (R Z7123 u30 30) u94 94),Z2242,Z2242⟩,Z3198⟩,⟨⟨(R u65 Z446 65),(R (R Z5205 u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z6227,Z1400,Z1400⟩,⟨(R u49 Z2509 49),(R (R Z7321 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3420⟩,⟨⟨(R Z694 u30 30),(R (R Z5380 u36 36) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1765,(R Z6546 u98 98),Z1765,Z1765⟩,⟨(R u113 Z2745 113),(R Z7644 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5748 u48 48) u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2022,(R Z6774 u68 68),Z2022,Z2022⟩,⟨Z2976,Z7833,Z2976,Z2976⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1286,(R (R Z6026 u68 68) u122 122),Z1286,Z1286⟩,⟨Z2316,(R Z7167 u116 116),Z2316,Z2316⟩,(R u63 Z3242 63)⟩,⟨⟨Z502,(R (R Z5237 u36 36) u84 84),Z502,Z502⟩,⟨Z1424,(R Z6338 u116 116),Z1424,Z1424⟩,⟨Z2541,(R (R (R Z7352 u30 30) u94 94) u122 122),Z2541,Z2541⟩,Z3489⟩,⟨⟨(R u15 Z731 15),Z5510,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R Z6598 u122 122),Z1815,Z1815⟩,⟨Z2790,(R Z7684 u122 122),Z2790,Z2790⟩,Z3729⟩,⟨⟨Z972,(R Z5786 u36 36),Z972,Z972⟩,⟨Z2104,(R (R (R Z6830 u30 30) u68 68) u94 94),Z2104,Z2104⟩,(R u127 Z3045 127),(R Z4649 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4861 u36 36) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2148,(R (R Z7042 u30 30) u94 94),Z2148,Z2148⟩,Z3107⟩,⟨⟨(R u15 Z315 15),(R (R Z5063 u36 36) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1338 u122 122),Z6163,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2353,Z7236,Z2353,Z2353⟩,(R u63 Z3266 63)⟩,⟨⟨Z585,(R (R (R Z5281 u48 48) u84 84) u112 112),Z585,Z585⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6492 u122 122),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z7567 u30 30) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3560⟩,⟨⟨(R u79 Z757 79),(R (R Z5577 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,Z6683,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R (R (R Z7711 u30 30) u94 94) u122 122),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1159 88),(R Z5915 u98 98),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2223,Z7105,Z2223,Z2223⟩,(R u127 Z3153 127)⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z5155 u36 36),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1387,Z6199,Z1387,Z1387⟩,⟨(R (R Z2395 u106 106) u112 112),Z7279,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3327⟩,⟨⟨(R u79 Z646 79),(R Z5312 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6525 u30 30) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2706 49),Z7625,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5698 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z1938 40),(R Z6742 u68 68),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u49 Z2920 49),(R Z7755 u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4968 u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1259,(R Z5998 u68 68),Z1259,Z1259⟩,⟨Z2258,(R (R (R Z7127 u30 30) u94 94) u122 122),Z2258,Z2258⟩,Z3211⟩,⟨⟨(R u65 Z452 65),(R (R Z5212 u36 36) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R Z6252 u30 30) u94 94),Z1404,Z1404⟩,⟨(R u49 Z2518 49),Z7334,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3436⟩,⟨⟨(R u70 Z702 70),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1796,(R (R Z6559 u98 98) u116 116),Z1796,Z1796⟩,⟨Z2757,(R (R Z7649 u98 98) u116 116),Z2757,Z2757⟩,Z3691⟩,⟨⟨Z935,(R (R (R Z5757 u36 36) u48 48) u112 112),Z935,Z935⟩,⟨(R Z2028 u104 104),(R (R Z6790 u68 68) u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2984,(R Z7840 u116 116),Z2984,Z2984⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5018 u36 36) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,Z6122,Z1291,Z1291⟩,⟨Z2326,Z7176,Z2326,Z2326⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z5254 u48 48) u84 84) u112 112),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),(R (R Z6408 u30 30) u94 94),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2545 49),(R Z7389 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u15 Z737 15),(R Z5525 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R Z6618 u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116),(R (R (R (R Z1867 u68 68) u98 98) u104 104) u116 116)⟩,⟨Z2800,(R (R (R Z7689 u30 30) u94 94) u98 98),Z2800,Z2800⟩,Z3738⟩,⟨⟨Z979,(R (R (R Z5798 u48 48) u106 106) u112 112),Z979,Z979⟩,⟨(R Z2130 u106 106),(R (R (R Z6835 u30 30) u68 68) u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3056 127),(R (R (R Z4660 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4777 u84 84) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R (R Z5811 u48 48) u112 112),Z990,Z990⟩,⟨Z2137,(R (R Z6844 u68 68) u98 98),Z2137,Z2137⟩,Z3068⟩,⟨⟨(R u70 Z286 70),(R (R (R Z5032 u48 48) u76 76) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1302,(R Z6130 u98 98),Z1302,Z1302⟩,⟨Z2331,(R Z7185 u116 116),Z2331,Z2331⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z531 15),(R Z5266 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u30 30),(R (R Z6450 u30 30) u94 94),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2550 49),(R (R Z7423 u30 30) u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3512⟩,⟨⟨(R u79 Z744 79),(R (R Z5544 u36 36) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1873,Z6656,Z1873,Z1873⟩,⟨(R Z2805 u86 86),(R (R (R Z7695 u30 30) u94 94) u98 98),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1083,(R (R Z5853 u48 48) u112 112),Z1083,Z1083⟩,⟨Z2153,Z7051,Z2153,Z2153⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1364,Z6174,Z1364,Z1364⟩,⟨Z2358,(R (R Z7243 u30 30) u94 94),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨Z590,(R (R Z5293 u84 84) u106 106),Z590,Z590⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6499 u30 30) u94 94),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2656,(R (R Z7582 u30 30) u94 94),Z2656,Z2656⟩,Z3591⟩,⟨⟨(R u15 Z764 15),(R Z5598 u36 36),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1922,(R Z6697 u122 122),Z1922,Z1922⟩,⟨Z2859,(R (R Z7723 u30 30) u94 94),Z2859,Z2859⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4928 u76 76) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1217 88),(R Z5964 u68 68),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2231,Z7114,Z2231,Z2231⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5183 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,Z6210,Z1393,Z1393⟩,⟨Z2401,(R Z7289 u122 122),Z2401,Z2401⟩,Z3392⟩,⟨⟨(R u79 Z658 79),(R (R Z5363 u36 36) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6531 u30 30) u94 94) u122 122),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),(R (R Z7637 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3641⟩,⟨⟨Z876,(R (R Z5721 u48 48) u112 112),Z876,Z876⟩,⟨(R u70 Z1960 70),(R (R (R Z6753 u30 30) u68 68) u94 94),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2953 113),(R (R Z7762 u98 98) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4980 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1267,(R Z6011 u68 68),Z1267,Z1267⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7135 u98 98),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,(R Z3227 u94 94)⟩,⟨⟨Z475,(R (R Z5225 u36 36) u84 84),Z475,Z475⟩,⟨Z1409,(R (R Z6306 u30 30) u94 94),Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R Z7342 u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3456⟩,⟨⟨(R u70 Z712 70),(R Z5421 u36 36),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1801,(R (R Z6568 u98 98) u122 122),Z1801,Z1801⟩,⟨Z2773,Z7674,Z2773,Z2773⟩,Z3704⟩,⟨⟨Z961,(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),Z961,Z961⟩,⟨(R u40 Z2046 40),(R (R (R Z6818 u30 30) u68 68) u94 94),(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2991,(R Z4383 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1025,Z1025⟩,⟨Z2141,(R (R Z6873 u68 68) u122 122),Z2141,Z2141⟩,Z3086⟩,⟨⟨(R u70 Z295 70),(R (R (R Z5043 u48 48) u76 76) u112 112),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1316,Z6146,Z1316,Z1316⟩,⟨Z2341,(R Z7217 u98 98),Z2341,Z2341⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5270 u36 36) u84 84) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z6456 u98 98),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,(R (R Z7435 u30 30) u94 94),Z2594,Z2594⟩,Z3530⟩,⟨⟨(R u79 Z748 79),(R (R Z5555 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,(R Z6663 u116 116),Z1896,Z1896⟩,⟨(R u63 Z2814 63),(R (R Z7701 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4899 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5863 u48 48) u112 112),Z1129,Z1129⟩,⟨Z2189,Z7062,Z2189,Z2189⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z343 79),Z5112,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,Z6186,Z1371,Z1371⟩,⟨Z2368,(R (R (R Z7247 u30 30) u94 94) u122 122),Z2368,Z2368⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z620 15),(R (R Z5297 u84 84) u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6510 u30 30) u94 94),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2669,(R (R Z7586 u30 30) u94 94),Z2669,Z2669⟩,Z3614⟩,⟨⟨(R u79 Z792 79),(R (R Z5628 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 Z1926 40),(R (R Z6706 u116 116) u122 122),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2870,(R (R (R Z7727 u30 30) u94 94) u116 116),Z2870,Z2870⟩,Z3832⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4936 u76 76) u84 84),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5982 u68 68),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2238,(R (R Z7119 u30 30) u94 94),Z2238,Z2238⟩,Z3182⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z6219,Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7295,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3413⟩,⟨⟨Z671,(R (R Z5376 u36 36) u86 86),Z671,Z671⟩,⟨(R Z1735 u36 36),(R Z6538 u98 98),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2739 113),(R (R Z7641 u30 30) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3651⟩,⟨⟨Z889,(R Z5736 u106 106),Z889,Z889⟩,⟨(R u40 Z1978 40),(R (R Z6761 u68 68) u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2961 u122 122),(R (R (R Z7767 u98 98) u116 116) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3874⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5002 u36 36) u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1282,(R (R Z6019 u68 68) u116 116),Z1282,Z1282⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7160 u116 116),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R u63 Z3235 63)⟩,⟨⟨Z484,(R (R (R Z5231 u48 48) u84 84) u112 112),Z484,Z484⟩,⟨Z1413,Z6327,Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R (R Z7349 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3465⟩,⟨⟨(R u15 Z727 15),(R (R Z5450 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,Z6587,Z1812,Z1812⟩,⟨Z2781,(R Z7679 u116 116),Z2781,Z2781⟩,Z3725⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5783 u36 36) u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R Z6826 u68 68) u116 116),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,(R u63 Z3025 63),(R (R (R Z4576 u36 36) u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4831 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5833 u48 48) u112 112),Z1038,Z1038⟩,⟨Z2145,(R Z6879 u68 68),Z2145,Z2145⟩,Z3095⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R (R Z5053 u48 48) u76 76) u112 112),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨(R Z1335 u94 94),Z6156,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2345,Z7233,Z2345,Z2345⟩,(R u127 Z3263 127)⟩,⟨⟨Z576,(R (R Z5275 u36 36) u84 84),Z576,Z576⟩,⟨Z1499,(R Z6482 u116 116),Z1499,Z1499⟩,⟨(R u49 Z2610 49),(R (R (R Z7441 u30 30) u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3540⟩,⟨⟨(R u79 Z753 79),(R (R (R Z5568 u48 48) u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1901,(R Z6672 u122 122),Z1901,Z1901⟩,⟨(R u127 Z2834 127),(R (R Z7707 u30 30) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3794⟩⟩,⟨⟨⟨Z88,(R (R Z4911 u36 36) u76 76),Z88,Z88⟩,⟨(R Z1154 u24 24),(R (R Z5870 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R (R Z7096 u30 30) u94 94),Z2214,Z2214⟩,(R u63 Z3140 63)⟩,⟨⟨Z353,(R (R Z5150 u36 36) u106 106),Z353,Z353⟩,⟨Z1381,(R Z6195 u98 98),Z1381,Z1381⟩,⟨Z2383,(R Z7255 u98 98),Z2383,Z2383⟩,Z3320⟩,⟨⟨(R u15 Z633 15),(R (R (R Z5308 u48 48) u84 84) u112 112),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z6521 u30 30) u94 94) u116 116),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2673 u36 36),Z7610,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5668 u36 36) u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1932,(R Z6736 u68 68),Z1932,Z1932⟩,⟨(R u88 Z2900 88),(R (R (R (R Z7731 u30 30) u94 94) u116 116) u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3847⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z158,Z158⟩,⟨Z1235,(R (R Z5992 u68 68) u98 98),Z1235,Z1235⟩,⟨Z2245,(R (R Z7124 u30 30) u94 94),Z2245,Z2245⟩,(R Z3199 u30 30)⟩,⟨⟨(R u65 Z447 65),(R (R Z5206 u84 84) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z6228,Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z7330,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3432⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R (R (R Z5386 u48 48) u86 86) u112 112),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R Z1786 u36 36),(R Z6551 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R Z7646 u98 98),Z2750,Z2750⟩,Z3677⟩,⟨⟨(R Z915 u86 86),(R (R Z5749 u48 48) u112 112),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z6776 u68 68) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2977,(R Z7836 u122 122),Z2977,Z2977⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5010 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,Z6102,Z1287,Z1287⟩,⟨Z2317,(R Z7169 u122 122),Z2317,Z2317⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z5243 u48 48) u84 84) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1427,(R Z6346 u122 122),Z1427,Z1427⟩,⟨(R u49 Z2542 49),(R Z7356 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R u15 Z732 15),(R Z5511 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z6607,Z1817,Z1817⟩,⟨Z2791,(R Z7685 u116 116),Z2791,Z2791⟩,Z3732⟩,⟨⟨Z973,(R (R Z5792 u48 48) u112 112),Z973,Z973⟩,⟨Z2107,(R (R (R Z6831 u30 30) u68 68) u94 94),Z2107,Z2107⟩,(R u127 Z3049 127),(R Z4651 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4864 u36 36) u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2149,(R Z7043 u98 98),Z2149,Z2149⟩,Z3116⟩,⟨⟨(R u15 Z318 15),(R (R Z5066 u84 84) u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6164,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2354,(R (R (R Z7238 u30 30) u94 94) u98 98),Z2354,Z2354⟩,(R u63 Z3268 63)⟩,⟨⟨Z586,(R Z5282 u84 84),Z586,Z586⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6494 u30 30) u94 94) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2635 113),Z7576,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3561⟩,⟨⟨(R u15 Z759 15),(R (R Z5581 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z6688 u122 122),Z1912,Z1912⟩,⟨(R u127 Z2846 127),(R (R Z7718 u30 30) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4923 u76 76) u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1161 88),(R Z5943 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2224,(R Z7106 u122 122),Z2224,Z2224⟩,(R u127 Z3154 127)⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5161 u48 48) u112 112),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1388,Z6200,Z1388,Z1388⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7282 u122 122),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3351⟩,⟨⟨(R u79 Z647 79),(R (R Z5317 u36 36) u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6526 u30 30) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2707 49),(R Z7630 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5702 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1941,(R Z6746 u68 68),Z1941,Z1941⟩,⟨(R u49 Z2921 49),(R (R Z7756 u98 98) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3858⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4969 u36 36) u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1260,(R Z5999 u68 68),Z1260,Z1260⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z7131 u98 98),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,Z3217⟩,⟨⟨Z455,(R (R (R Z5218 u48 48) u84 84) u112 112),Z455,Z455⟩,⟨Z1405,(R Z6255 u98 98),Z1405,Z1405⟩,⟨(R u49 Z2524 49),Z7337,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3437⟩,⟨⟨Z704,(R (R (R Z5408 u48 48) u86 86) u112 112),Z704,Z704⟩,⟨Z1797,(R Z6562 u98 98),Z1797,Z1797⟩,⟨Z2766,(R Z7650 u98 98),Z2766,Z2766⟩,Z3692⟩,⟨⟨Z940,(R Z5758 u36 36),Z940,Z940⟩,⟨Z2029,(R (R (R Z6807 u30 30) u68 68) u94 94),Z2029,Z2029⟩,⟨Z2986,(R (R Z7841 u116 116) u122 122),Z2986,Z2986⟩,Z3883⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z5019 u36 36) u76 76),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1292,(R (R Z6125 u30 30) u94 94),Z1292,Z1292⟩,⟨Z2327,(R (R Z7177 u30 30) u94 94),Z2327,Z2327⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z510 u106 106),(R (R Z5258 u36 36) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z6410 u98 98),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),Z7390,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z738 15),(R (R Z5528 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u116 116),(R Z6619 u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116),(R (R (R Z1868 u68 68) u98 98) u116 116)⟩,⟨(R Z2801 u86 86),(R (R (R Z7691 u30 30) u94 94) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3739⟩,⟨⟨Z980,(R Z5799 u106 106),Z980,Z980⟩,⟨(R Z2131 u106 106),(R (R (R (R Z6836 u30 30) u68 68) u94 94) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3057 127),(R (R Z4694 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z992 u24 24),(R (R Z5812 u48 48) u112 112),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2138,(R (R Z6846 u68 68) u98 98),Z2138,Z2138⟩,Z3071⟩,⟨⟨(R u70 Z288 70),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1303,(R Z6131 u98 98),Z1303,Z1303⟩,⟨Z2338,(R (R Z7191 u30 30) u94 94),Z2338,Z2338⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z550 79),(R Z5267 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,(R (R Z6452 u30 30) u94 94),Z1490,Z1490⟩,⟨(R u49 Z2551 49),(R Z7424 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3515⟩,⟨⟨(R u79 Z745 79),(R Z5545 u36 36),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1892,Z6658,Z1892,Z1892⟩,⟨Z2806,(R (R (R (R Z7696 u30 30) u94 94) u98 98) u122 122),Z2806,Z2806⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4888 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R Z5857 u48 48) u112 112),(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨Z2154,(R Z7052 u122 122),Z2154,Z2154⟩,(R Z3122 u116 116)⟩,⟨⟨(R u79 Z335 79),Z5104,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1366,Z6175,Z1366,Z1366⟩,⟨Z2365,(R (R Z7244 u30 30) u94 94),Z2365,Z2365⟩,(R u127 Z3292 127)⟩,⟨⟨Z591,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z591,Z591⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6500 u30 30) u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2662,(R (R Z7583 u30 30) u94 94),Z2662,Z2662⟩,Z3593⟩,⟨⟨(R u15 Z766 15),Z5606,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6698 u122 122),Z1923,Z1923⟩,⟨Z2860,(R (R (R Z7724 u30 30) u94 94) u116 116),Z2860,Z2860⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),(R Z5968 u68 68),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2235,Z7116,Z2235,Z2235⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5187 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,Z6211,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7290 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3394⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6532 u30 30) u94 94) u122 122),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),(R (R Z7638 u30 30) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3642⟩,⟨⟨Z877,Z5723,Z877,Z877⟩,⟨(R u70 Z1970 70),(R (R Z6754 u68 68) u98 98),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2955 113),(R (R Z7763 u98 98) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z4981 u36 36) u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1268,(R Z6012 u68 68),Z1268,Z1268⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7136 u98 98) u122 122),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R (R Z3228 u94 94) u122 122)⟩,⟨⟨Z478,(R Z5226 u84 84),Z478,Z478⟩,⟨Z1410,(R Z6310 u98 98),Z1410,Z1410⟩,⟨(R u113 Z2529 113),(R (R (R Z7343 u30 30) u94 94) u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨(R u70 Z715 70),(R Z5424 u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1808,Z6571,Z1808,Z1808⟩,⟨Z2774,(R Z7675 u116 116),Z2774,Z2774⟩,Z3716⟩,⟨⟨Z962,(R (R Z5773 u36 36) u106 106),Z962,Z962⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R Z6819 u68 68) u98 98),(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,(R u63 Z3019 63),(R (R Z4405 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4816 u36 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,Z5823,Z1027,Z1027⟩,⟨Z2142,(R (R Z6875 u68 68) u116 116),Z2142,Z2142⟩,Z3091⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R (R Z5047 u48 48) u76 76) u112 112),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1317,Z6147,Z1317,Z1317⟩,⟨Z2342,Z7225,Z2342,Z2342⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z557 79),(R (R Z5272 u36 36) u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z6470,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2595 49),(R (R Z7436 u30 30) u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3531⟩,⟨⟨(R u79 Z749 79),Z5556,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1897,Z6667,Z1897,Z1897⟩,⟨(R u63 Z2815 63),(R (R (R Z7702 u30 30) u94 94) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3773⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z4900 u48 48) u112 112),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1141,(R (R Z5864 u48 48) u112 112),Z1141,Z1141⟩,⟨Z2210,Z7066,Z2210,Z2210⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5134 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z6190 u30 30) u94 94),Z1375,Z1375⟩,⟨(R Z2369 u48 48),(R Z7251 u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5299 u48 48) u84 84) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1629 u30 30),(R (R Z6511 u30 30) u94 94),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2670 u36 36),(R (R (R Z7587 u30 30) u94 94) u122 122),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3615⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R (R Z5634 u48 48) u106 106) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u40 Z1927 40),(R Z6710 u122 122),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u40 Z2871 40),(R (R Z7728 u30 30) u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3842⟩⟩,⟨⟨⟨Z146,(R (R Z4938 u76 76) u86 86),Z146,Z146⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5986 u30 30) u68 68) u94 94),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2240,(R (R Z7120 u30 30) u94 94),Z2240,Z2240⟩,Z3188⟩,⟨⟨(R u65 Z440 65),(R (R Z5199 u84 84) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,(R Z6222 u116 116),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7296 u30 30) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3417⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R (R (R (R Z5378 u36 36) u48 48) u86 86) u112 112),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R Z1736 u36 36),(R Z6539 u98 98),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2743 113),(R (R (R Z7642 u30 30) u94 94) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3661⟩,⟨⟨Z910,(R (R Z5743 u48 48) u112 112),Z910,Z910⟩,⟨Z2015,(R Z6767 u68 68),Z2015,Z2015⟩,⟨Z2966,(R (R Z7768 u98 98) u122 122),Z2966,Z2966⟩,Z3875⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5003 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1283,(R Z6022 u68 68),Z1283,Z1283⟩,⟨Z2295,(R Z7162 u122 122),Z2295,Z2295⟩,(R u63 Z3237 63)⟩,⟨⟨Z485,(R Z5234 u84 84),Z485,Z485⟩,⟨Z1414,Z6331,Z1414,Z1414⟩,⟨(R u113 Z2536 113),(R (R (R Z7350 u30 30) u94 94) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5469 u36 36) u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R Z6590 u116 116),Z1813,Z1813⟩,⟨Z2782,(R Z7682 u116 116),Z2782,Z2782⟩,Z3726⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5784 u36 36) u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2083,(R Z6827 u68 68),Z2083,Z2083⟩,(R u63 Z3035 63),(R (R Z4606 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4842 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1063,(R (R Z5834 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2146,(R (R Z6880 u68 68) u122 122),Z2146,Z2146⟩,Z3096⟩,⟨⟨(R u15 Z308 15),(R Z5059 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6158 u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2347,Z7234,Z2347,Z2347⟩,Z3264⟩,⟨⟨Z579,(R (R Z5276 u36 36) u84 84),Z579,Z579⟩,⟨Z1553,Z6488,Z1553,Z1553⟩,⟨(R u113 Z2632 113),(R (R Z7442 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3543⟩,⟨⟨(R u79 Z754 79),(R Z5569 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1905,Z6675,Z1905,Z1905⟩,⟨(R u127 Z2837 127),(R (R Z7708 u30 30) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4917 u48 48) u76 76) u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1156 88),(R (R Z5871 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2217,(R Z7097 u98 98),Z2217,Z2217⟩,(R u127 Z3151 127)⟩,⟨⟨(R u40 Z360 40),(R (R (R Z5153 u36 36) u48 48) u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1382,(R Z6196 u98 98),Z1382,Z1382⟩,⟨Z2384,(R (R Z7256 u98 98) u122 122),Z2384,Z2384⟩,Z3324⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5309 u48 48) u84 84) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1652 88),(R (R (R Z6522 u30 30) u94 94) u116 116),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2700,Z7621,Z2700,Z2700⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1935 40),(R (R (R Z6737 u30 30) u68 68) u94 94),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R (R Z7732 u30 30) u94 94) u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3848⟩⟩,⟨⟨⟨Z162,(R (R Z4950 u76 76) u86 86),Z162,Z162⟩,⟨Z1236,(R Z5994 u68 68),Z1236,Z1236⟩,⟨Z2246,(R (R (R Z7125 u30 30) u94 94) u116 116),Z2246,Z2246⟩,(R Z3201 u30 30)⟩,⟨⟨(R u65 Z449 65),(R (R Z5207 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1402,(R Z6230 u122 122),Z1402,Z1402⟩,⟨(R u49 Z2514 49),(R (R Z7332 u30 30) u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3433⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R (R (R Z5393 u48 48) u86 86) u112 112),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R Z1788 u36 36),(R Z6555 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z7647 u98 98),Z2753,Z2753⟩,Z3689⟩,⟨⟨Z917,(R Z5753 u36 36),Z917,Z917⟩,⟨(R Z2025 u104 104),(R Z6781 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2978,(R Z7837 u116 116),Z2978,Z2978⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1288,Z6103,Z1288,Z1288⟩,⟨Z2318,(R Z7170 u116 116),Z2318,Z2318⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5245 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1433,Z6402,Z1433,Z1433⟩,⟨(R u49 Z2543 49),(R (R Z7361 u98 98) u122 122),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨(R u15 Z734 15),(R Z5514 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),Z6611,(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨Z2793,(R (R Z7686 u116 116) u122 122),Z2793,Z2793⟩,Z3735⟩,⟨⟨Z974,(R Z5796 u106 106),Z974,Z974⟩,⟨Z2108,(R (R (R Z6833 u30 30) u68 68) u94 94),Z2108,Z2108⟩,(R u127 Z3050 127),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4866 u36 36),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5848 u48 48) u106 106) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2150,Z7047,Z2150,Z2150⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5069 u48 48) u84 84) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6166 u122 122),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2355,(R (R Z7239 u30 30) u94 94),Z2355,Z2355⟩,(R u63 Z3269 63)⟩,⟨⟨Z587,(R Z5283 u84 84),Z587,Z587⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z6495 u30 30) u94 94) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2636 113),(R (R (R Z7578 u30 30) u94 94) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u15 Z760 15),(R (R Z5582 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1918,(R Z6691 u116 116),Z1918,Z1918⟩,⟨(R u127 Z2849 127),(R (R Z7719 u30 30) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4924 u76 76) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1162 88),(R Z5958 u68 68),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2225,(R (R Z7107 u30 30) u94 94),Z2225,Z2225⟩,(R u127 Z3162 127)⟩,⟨⟨Z406,(R (R Z5168 u48 48) u112 112),Z406,Z406⟩,⟨Z1389,Z6202,Z1389,Z1389⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7284 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u79 Z648 79),(R (R Z5333 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6527 u30 30) u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2713 49),(R (R (R Z7633 u30 30) u94 94) u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5704 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1949 u6 6),(R (R Z6747 u68 68) u122 122),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u49 Z2930 49),(R Z7757 u98 98),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3860⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4970 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1262,(R Z6000 u68 68),Z1262,Z1262⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z7132 u98 98),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,(R Z3224 u122 122)⟩,⟨⟨Z459,(R Z5222 u84 84),Z459,Z459⟩,⟨Z1406,Z6259,Z1406,Z1406⟩,⟨(R u113 Z2525 113),Z7339,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3451⟩,⟨⟨(R u70 Z706 70),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1798,(R Z6563 u98 98),Z1798,Z1798⟩,⟨Z2767,(R (R Z7651 u98 98) u122 122),Z2767,Z2767⟩,Z3694⟩,⟨⟨Z941,(R (R Z5761 u36 36) u106 106),Z941,Z941⟩,⟨(R u40 Z2033 40),(R Z6812 u68 68),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2988,(R Z7845 u122 122),Z2988,Z2988⟩,Z3885⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z5025 u48 48) u76 76) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1296,(R (R Z6126 u30 30) u94 94),Z1296,Z1296⟩,⟨Z2328,(R Z7178 u98 98),Z2328,Z2328⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5259 u84 84),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6411 u98 98),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2547 49),(R Z7392 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3500⟩,⟨⟨(R u15 Z741 15),Z5533,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6623,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R Z2802 u86 86),(R (R (R Z7692 u30 30) u94 94) u98 98),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3741⟩,⟨⟨Z984,Z5802,Z984,Z984⟩,⟨(R Z2133 u106 106),(R (R (R Z6837 u30 30) u68 68) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3061 127),(R (R (R Z4747 u48 48) u76 76) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26623 ok26623)
