import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s28277 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309941) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 7600959357463881646096) (lf 1368227) (lf 1368227)) (node (lf 12618104422856248672278) (lf 9298240000213807661152) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 1062926485121695756) (lf 2023543) (lf 2023543))) (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102816619602099) (lf 98966515908636) (lf 102816619602099) (lf 102816619602099)) (node (lf 2072797) (lf 1004411578487455764) (lf 2072797) (lf 2072797)) (node (lf 16980549853) (lf 990885382684442666) (lf 16980549853) (lf 16980549853))) (node (node (lf 9731940489) (lf 131954482479148) (lf 9731940489) (lf 9731940489)) (node (lf 516151) (lf 113261777895476) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 108858027065412) (lf 15638257863) (lf 15638257863)) (lf 3244315)) (node (node (lf 10330320810210796666888) (lf 1080983770423492698) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1663117) (lf 981897974504865836) (lf 1663117) (lf 1663117)) (node (lf 16175194347) (lf 765686707202113544) (lf 16175194347) (lf 16175194347)) (lf 3457353))) (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 7379400274593406222360) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15101255833) (lf 1004393985495842824) (lf 15101255833) (lf 15101255833)) (node (lf 9150697582724241866934) (lf 8117333085738890510356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624254603) (lf 981874339434151964) (lf 13624254603) (lf 13624254603)) (node (lf 7852171285) (lf 7896017197248293535772) (lf 7852171285) (lf 7852171285)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023663) (lf 1098976173398360114) (lf 2023663) (lf 2023663))) (node (node (lf 14161207443) (lf 927848737702264884) (lf 14161207443) (lf 14161207443)) (node (lf 47834058006599) (lf 131953878499386) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835915977) (lf 1004418178912763974) (lf 136904835915977) (lf 136904835915977)) (lf 3309861)) (node (node (lf 12550643867) (lf 83572547584016) (lf 12550643867) (lf 12550643867)) (node (lf 16040714443) (lf 8043708256622689763380) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200723052) (lf 1062924286098341896) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342675))) (node (node (node (lf 565253) (lf 878300893047848976) (lf 565253) (lf 565253)) (node (lf 8633913991695749628042) (lf 131951596797976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033349713947) (lf 1099000913752653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905708437736) (lf 891794094777991188) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10537246853) (lf 12483584058) (lf 10537246853) (lf 10537246853)) (node (lf 135252212596902) (lf 9298122869240100470812) (lf 135252212596902) (lf 135252212596902)) (node (lf 1925351) (lf 990885382885965866) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 1044956066809086008) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 981886984287633466) (lf 10537312403) (lf 10537312403)) (node (lf 8486466157489704943750) (lf 119861129461846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 109412288176133265261412394) (lf 1004423677276291154) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162419)) (node (node (lf 10478164982626875817996) (lf 98965710602256) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1646737) (lf 9298167921729048674362) (lf 1646737) (lf 1646737)) (node (lf 8255332403) (lf 8707854069482969071624) (lf 8255332403) (lf 8255332403)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 878287699444989976) (lf 11208302727) (lf 11208302727)) (node (lf 96218744414351) (lf 8855247886883911794712) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555816989) (lf 1004423672578670604) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 9002812839971183280166) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13892706443) (lf 16913031292) (lf 13892706443) (lf 13892706443)) (node (lf 12550758555) (lf 14362001452) (lf 12550758555) (lf 12550758555)) (node (lf 893029) (lf 1099000916571226162) (lf 893029) (lf 893029)) (node (lf 3408145) (lf 1099005860212703300) (lf 3408145) (lf 3408145))) (node (node (lf 5838659603) (lf 1008919577168183374) (lf 5838659603) (lf 5838659603)) (node (lf 15638012041) (lf 900818886352863276) (lf 15638012041) (lf 15638012041)) (node (lf 13429734148749317144620) (lf 5460866824533992112136) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506491)) (node (node (lf 778267) (lf 981863889644126224) (lf 778267) (lf 778267)) (node (lf 8929206034056095482002) (lf 9150566958536455831630) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250681444) (lf 9002776796880513089548) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3178861)))) (node (node (node (node (lf 155655) (lf 3449251) (lf 155655) (lf 155655)) (node (lf 6778429485) (lf 8265105194513416765456) (lf 6778429485) (lf 6778429485)) (node (lf 14430036119) (lf 122605479125012) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 9002902897670079692812) (lf 8121147447) (lf 8121147447))) (node (node (lf 900803498022609028) (lf 1134996726496591896) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8929061900174174208146) (lf 119857237147676) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 794719) (lf 990873288258060308) (lf 794719) (lf 794719)) (node (lf 1056887) (lf 8560181056392919564330) (lf 1056887) (lf 1056887))) (node (node (lf 1812111379) (lf 138551552344108) (lf 1812111379) (lf 1812111379)) (node (lf 581699) (lf 131953475846196) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 115455096930372) (lf 16577781959) (lf 16577781959)) (lf 3473693)) (node (node (lf 10268893333) (lf 1080987066810892384) (lf 10268893333) (lf 10268893333)) (node (lf 1941725) (lf 1008926169741606956) (lf 1941725) (lf 1941725)) (node (lf 16040943823) (lf 8707628889501600137224) (lf 16040943823) (lf 16040943823)) (lf 3260747))) (node (node (node (lf 1597587) (lf 3506559) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9150287705672744402968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843353) (lf 122604673761288) (lf 1843353) (lf 1843353)) (node (lf 66528440295481) (lf 801722102096216084) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13624369291) (lf 1080953531236483100) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573461) (lf 9297969746852769595420) (lf 134702322573461) (lf 134702322573461)) (node (lf 843877) (lf 1004423674323501094) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 1098976173398458418) (lf 8658067577) (lf 8658067577))) (node (node (lf 1220629) (lf 1080962877555081268) (lf 1220629) (lf 1220629)) (node (lf 98531217821735768226848834) (lf 117661166649416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1080992019110461640) (lf 1062958370959122502) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3260711)) (node (node (lf 14698111115) (lf 8043465042451602014224) (lf 14698111115) (lf 14698111115)) (node (lf 16040714383) (lf 8265105214304626065460) (lf 16040714383) (lf 16040714383)) (node (lf 16175194349) (lf 1044909887320522760) (lf 16175194349) (lf 16175194349)) (lf 3490135))) (node (node (node (lf 81373256810629) (lf 900827137522073616) (lf 81373256810629) (lf 81373256810629)) (node (lf 7315234829) (lf 927825091356885016) (lf 7315234829) (lf 7315234829)) (node (lf 138003542139035) (lf 765688908842614796) (lf 138003542139035) (lf 138003542139035)) (node (lf 8255332443) (lf 1098959680724041748) (lf 8255332443) (lf 8255332443))) (node (node (lf 3154255887) (lf 13825761358) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 8855446047466539712540) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990891) (lf 1098971775352168490) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 1099005860212703288) (lf 3350935) (lf 3350935))) (node (node (lf 10268876933) (lf 1080971125435793466) (lf 10268876933) (lf 10268876933)) (node (lf 57729259986953) (lf 123159932829786) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1062972121699680338) (lf 15906726059) (lf 15906726059)) (lf 3326259)) (node (node (lf 10537361557) (lf 113259361976336) (lf 10537361557) (lf 10537361557)) (node (lf 1080987069697294480) (lf 8265105225299742343240) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16443662547) (lf 666609714423037964) (lf 16443662547) (lf 16443662547)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 107212584615960) (lf 11208417415) (lf 11208417415)) (node (lf 1974447) (lf 8043681219631762702360) (lf 1974447) (lf 1974447)) (node (lf 1567305453124927516) (lf 1098955282677751820) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 70926889558109) (lf 9003074048749571244070) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 7600842263877932630150) (lf 107214597963820) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138001260109995) (lf 16643981356) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 122608834625592) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8560280150977884684358) (lf 3522833) (lf 3522833))) (node (node (lf 10268893319) (lf 1117005968225271886) (lf 10268893319) (lf 10268893319)) (node (lf 12175256455500754599946) (lf 1135006070465789996) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 630578719186059272) (lf 139104396091627) (lf 139104396091627)) (lf 3178821)) (node (node (lf 1269911) (lf 6641611572038928285712) (lf 1269911) (lf 1269911)) (node (lf 16443482323) (lf 8265123247394833252438) (lf 16443482323) (lf 16443482323)) (node (lf 13724936103172250566708) (lf 9002812825677532119052) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3342701)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 160535408967684) (lf 9298140877041540218896) (lf 160535408967684) (lf 160535408967684)) (node (lf 135804116066455) (lf 122609640030271) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 8707908114877520871436) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 107212853051420) (lf 5033271307) (lf 5033271307)) (node (lf 31339638579221) (lf 138548935098396) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843423) (lf 1062930883168428052) (lf 1843423) (lf 1843423)) (node (lf 1007727) (lf 8707854088174666743850) (lf 1007727) (lf 1007727))) (node (node (lf 3422773267) (lf 900827139535339566) (lf 3422773267) (lf 3422773267)) (node (lf 1663171) (lf 123157516910646) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 127550328922180) (lf 1908841) (lf 1908841)) (lf 3440927)) (node (node (lf 1269787) (lf 1135030262339436640) (lf 1269787) (lf 1269787)) (node (lf 1695823) (lf 1135030259721961516) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 7748434226463977652232) (lf 16040714415) (lf 16040714415)) (lf 3440975))) (node (node (node (lf 1409359877) (lf 878285499884830736) (lf 1409359877) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 98966247473176) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16711950537) (lf 1004413776705437704) (lf 16711950537) (lf 16711950537)) (node (lf 113643749955258445950943288) (lf 9002812830075578630164) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944059559947) (lf 1335340) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339772796967) (lf 9298059818845317169180) (lf 31339772796967) (lf 31339772796967)) (node (lf 942183) (lf 1062972118746890278) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 9003056040948131495986) (lf 8658034785) (lf 8658034785))) (node (node (lf 29138736029701) (lf 927841589735833654) (lf 29138736029701) (lf 29138736029701)) (node (lf 98531217821735768159698950) (lf 136352864600136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 945866978798223434) (lf 1925227) (lf 1925227)) (lf 3195179)) (node (node (lf 51129237069845) (lf 6641530507245635469328) (lf 51129237069845) (lf 51129237069845)) (node (lf 1974479) (lf 9298167918430513791028) (lf 1974479) (lf 1974479)) (node (lf 16175177961) (lf 7748524298456525225992) (lf 16175177961) (lf 16175177961)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 981891930814890000) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 1116976278525018136) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003407790235) (lf 76972189843468) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599019) (lf 9002956945263654748180) (lf 16980599019) (lf 16980599019))) (node (node (lf 3154239495) (lf 14631329882) (lf 3154239495) (lf 3154239495)) (node (lf 1405189058262892568) (lf 9298239962830412316700) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1990819) (lf 122607492431922) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 990900775847247940) (lf 3260681) (lf 3260681))) (node (node (lf 12147925125) (lf 963880284506996808) (lf 12147925125) (lf 12147925125)) (node (lf 1646791) (lf 131956428636256) (lf 1646791) (lf 1646791)) (node (lf 16846250155) (lf 1062972122370768988) (lf 16846250155) (lf 16846250155)) (lf 3473719)) (node (node (lf 14832345237) (lf 131951059927056) (lf 14832345237) (lf 14832345237)) (node (lf 12470512453668972421186) (lf 8855446071655795523656) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315731) (lf 6272640659568023879692) (lf 16846315731) (lf 16846315731)) (lf 3162467))) (node (node (node (lf 1122313) (lf 878304192119652376) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 9298122867041077215256) (lf 1466419) (lf 1466419)) (node (lf 1810651) (lf 1004396185324437524) (lf 1810651) (lf 1810651)) (node (lf 14020102025499227619420) (lf 891806189405798442) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10035172900632860393480) (lf 113260637044780) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1532061) (lf 113261375242286) (lf 1532061) (lf 1532061)) (node (lf 1892455) (lf 122609640030264) (lf 1892455) (lf 1892455)) (node (lf 3277077) (lf 9003056051943247773766) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 1008923977362178134) (lf 14429642899) (lf 14429642899)) (node (lf 14698537163) (lf 927851479636181036) (lf 14698537163) (lf 14698537163)) (node (lf 16980484325) (lf 9002641686692668473352) (lf 16980484325) (lf 16980484325)) (lf 3293509)) (node (node (lf 1826967) (lf 7379508356586416799760) (lf 1826967) (lf 1826967)) (node (lf 1810581) (lf 9298167937122211463254) (lf 1810581) (lf 1810581)) (node (lf 139104933028069) (lf 945832893065134092) (lf 139104933028069) (lf 139104933028069)) (lf 3441009)))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 1324114369164140550) (lf 9298275985030361579536) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 2040023) (lf 1004379691844468744) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 8117315071340380995604) (lf 16577880247) (lf 16577880247))) (node (node (lf 5033517067) (lf 878304192388087836) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 1008892084880769052) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843297) (lf 1004400584578973734) (lf 1843297) (lf 1843297)) (node (lf 115457138689183988937637950) (lf 9003074050948594499626) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10403094675) (lf 1135014320159031342) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 109963645616186) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205487820872) (lf 134148203995204) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178789)) (node (node (lf 6107389979) (lf 1135039058432458864) (lf 6107389979) (lf 6107389979)) (node (lf 61028197523471) (lf 9150512897748741242926) (lf 61028197523471) (lf 61028197523471)) (node (lf 70926084186217) (lf 891787497708126216) (lf 70926084186217) (lf 70926084186217)) (lf 3162451))) (node (node (node (lf 106501) (lf 13087408144) (lf 106501) (lf 106501)) (node (lf 837765199679471754) (lf 113259898847256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278219) (lf 1044909887320743944) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710125199416) (lf 990873288056438804) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9887652990688889487364) (lf 13087653934) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135801968418983) (lf 9298086840443081441308) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925349) (lf 122606955462698) (lf 1925349) (lf 1925349)) (node (lf 3195139) (lf 127550328700984) (lf 3195139) (lf 3195139))) (node (node (lf 10182836931262867980292) (lf 1135014320695902262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8486466157489772093634) (lf 123159127523406) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960491) (lf 1044957722653294666) (lf 7449960491) (lf 7449960491)) (lf 3359023)) (node (node (lf 51129237020685) (lf 8264843985735028801552) (lf 51129237020685) (lf 51129237020685)) (node (lf 16175079631) (lf 8265042167208377647162) (lf 16175079631) (lf 16175079631)) (node (lf 7852679251) (lf 8560199052099731406856) (lf 7852679251) (lf 7852679251)) (lf 3244381))) (node (node (node (lf 4764917767) (lf 1080971122617221136) (lf 4764917767) (lf 4764917767)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 9224371956933029609626) (lf 1004413776973873164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315707) (lf 9003056024455457079316) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 11585104751532957843482) (lf 12214255660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7047258181) (lf 1004423675128807474) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1044956066809086020) (lf 3244301) (lf 3244301))) (node (node (lf 1677910023) (lf 1135017070347386952) (lf 1677910023) (lf 1677910023)) (node (lf 13490512009) (lf 138554572243056) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712109) (lf 1062977070374420584) (lf 62129722712109) (lf 62129722712109)) (lf 3359035)) (node (node (lf 270351) (lf 819734300642869264) (lf 270351) (lf 270351)) (node (lf 14698602707) (lf 9298239987019668127816) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 765688907030675468) (lf 2007157) (lf 2007157)) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 963859940656201752) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878454323) (lf 9150593950447406153752) (lf 63225878454323) (lf 63225878454323)) (node (lf 14832853149) (lf 122605479067668) (lf 14832853149) (lf 14832853149)) (node (lf 16980599029) (lf 1044928579018096682) (lf 16980599029) (lf 16980599029))) (node (node (lf 1224996691971768328) (lf 119859854393388) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 2072757) (lf 138550143057966) (lf 2072757) (lf 2072757)) (node (lf 7047274535) (lf 129749620613176) (lf 7047274535) (lf 7047274535)) (node (lf 3408153) (lf 9003056064037875679324) (lf 3408153) (lf 3408153))) (node (node (lf 7896026202252887867526) (lf 1135024766928781398) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14698504331) (lf 1080973869248479276) (lf 14698504331) (lf 14698504331)) (node (lf 7584210991) (lf 7305577260705321746440) (lf 7584210991) (lf 7584210991)) (lf 3227975)) (node (node (lf 6509830173) (lf 8855247882485865283600) (lf 6509830173) (lf 6509830173)) (node (lf 65426781003847) (lf 9298167939321234718810) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549861) (lf 1098955282677432332) (lf 16980549861) (lf 16980549861)) (lf 3539313))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 8265042144118633463824) (lf 1400995) (lf 1400995)) (node (lf 12618104422856248573974) (lf 9298276029010826690656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147507) (lf 1098955282677530636) (lf 8121147507) (lf 8121147507))) (node (node (lf 900799099506311300) (lf 1080953530968047640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 6863008549520194945170) (lf 109961632350236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1810589) (lf 909808494965243924) (lf 1810589) (lf 1810589)) (node (lf 16980484317) (lf 1044928579018194986) (lf 16980484317) (lf 16980484317))) (node (node (lf 1187981) (lf 136350381572140) (lf 1187981) (lf 1187981)) (node (lf 516143) (lf 117659824472116) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 122608834625604) (lf 15638257831) (lf 15638257831)) (lf 3375389)) (node (node (lf 10330428900450345598996) (lf 1117012567442522202) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15906611403) (lf 1008919572671741996) (lf 15906611403) (lf 15906611403)) (node (lf 16175194343) (lf 765686708007419912) (lf 16175194343) (lf 16175194343)) (lf 3162443))) (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 7895909108658213191704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16711868569) (lf 1004396184519131144) (lf 16711868569) (lf 16711868569)) (node (lf 2039929) (lf 8707628896098669903892) (lf 2039929) (lf 2039929))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 8043591149838238384156) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023647) (lf 891810587452407858) (lf 2023647) (lf 2023647))) (node (node (lf 12013756563) (lf 981891933230809140) (lf 12013756563) (lf 12013756563)) (node (lf 56630687948871) (lf 136351925076026) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1004423676470984774) (lf 136904835899593) (lf 136904835899593)) (lf 3326245)) (node (node (lf 14698127515) (lf 684626311150501904) (lf 14698127515) (lf 14698127515)) (node (lf 13893197967) (lf 8855364995867386429492) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 1098953083654176776) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 878301992559493136) (lf 9463472261) (lf 9463472261)) (node (lf 3020251149) (lf 136349643374616) (lf 3020251149) (lf 3020251149)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 909808493555908628) (lf 2056315) (lf 2056315))) (node (node (lf 702640716170477700) (lf 13087752250) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135252212596886) (lf 8265123215508996046876) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990887) (lf 1004423674591936554) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 1062970465587003448) (lf 3293443) (lf 3293443))) (node (node (lf 12147925139) (lf 981891933633462330) (lf 12147925139) (lf 12147925139)) (node (lf 1646665) (lf 123159664394326) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 1044950569250971730) (lf 16040960235) (lf 16040960235)) (lf 3195187)) (node (node (lf 10478164980977407000588) (lf 100065222246416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1974497) (lf 7896134315027861192776) (lf 1974497) (lf 1974497)) (node (lf 7718199347) (lf 8707908112678497615880) (lf 7718199347) (lf 7718199347)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 10939990040) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 9150395792063801491480) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 891803990382542886) (lf 2072701) (lf 2072701))) (node (node (lf 11745222791) (lf 107214061027372) (lf 11745222791) (lf 11745222791)) (node (lf 16845856939) (lf 14630469676) (lf 16845856939) (lf 16845856939)) (node (lf 7852564549) (lf 6375899192) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 1099008059235991620) (lf 3440913) (lf 3440913))) (node (node (lf 5838659591) (lf 1008919579315667022) (lf 5838659591) (lf 5838659591)) (node (lf 1663051) (lf 927840484519739436) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314407980) (lf 6272523563778688778248) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3522875)) (node (node (lf 188431) (lf 1008885487811002384) (lf 188431) (lf 188431)) (node (lf 1810643) (lf 9298140911126400680014) (lf 1810643) (lf 1810643)) (node (lf 13724936103172250681396) (lf 801717703244398604) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3244397)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 160532187676676) (lf 8855401004873196158992) (lf 160532187676676) (lf 160532187676676)) (node (lf 16577650839) (lf 122606687084582) (lf 16577650839) (lf 16577650839)) (node (lf 7986798647) (lf 8707809035685718540300) (lf 7986798647) (lf 7986798647))) (node (node (lf 1138699) (lf 1135014318682636312) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 123155772080156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 1004423673115541524) (lf 778331) (lf 778331)) (node (lf 1056879) (lf 8707755008982864412714) (lf 1056879) (lf 1056879))) (node (node (lf 3422724115) (lf 878300895061114926) (lf 3422724115) (lf 3422724115)) (node (lf 614467) (lf 136351522422836) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 122609640030276) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 10268893321) (lf 1080987068958376032) (lf 10268893321) (lf 10268893321)) (node (lf 1810573) (lf 1135026961187029036) (lf 1810573) (lf 1810573)) (node (lf 16040943791) (lf 801715504221143048) (lf 16040943791) (lf 16040943791)) (lf 3293515))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9297861658262689251352) (lf 1400875) (lf 1400875)) (node (lf 2040009) (lf 74773166587912) (lf 2040009) (lf 2040009)) (node (lf 70926621122665) (lf 7305712375291212873748) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13624500363) (lf 1080971123422527516) (lf 13624500363) (lf 13624500363)) (node (lf 16443154581) (lf 8043681221830785957916) (lf 16443154581) (lf 16443154581)) (node (lf 876645) (lf 1044926379995160614) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 8560181060790966075442) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944596496403) (lf 1080971125033140276) (lf 15944596496403) (lf 15944596496403)) (node (lf 98530627489893313900199942) (lf 119860189937736) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 1062972120894373958) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3309863)) (node (node (lf 14698373275) (lf 8264825971336519286800) (lf 14698373275) (lf 14698373275)) (node (lf 8781650092016033906830) (lf 8265123228703135580212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 1062924286098440200) (lf 16175194345) (lf 16175194345)) (lf 3539287))) (node (node (node (lf 1105927) (lf 927831143100301328) (lf 1105927) (lf 1105927)) (node (lf 1351139264859291660) (lf 963853888912719896) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003407855819) (lf 801717705861644300) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255266907) (lf 8560181044298291658772) (lf 8255266907) (lf 8255266907))) (node (node (lf 5301739535) (lf 13826023502) (lf 5301739535) (lf 5301739535)) (node (lf 66524279136309) (lf 9150593952646429409308) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925315) (lf 1099000916034355242) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 1099008059235991608) (lf 3178761) (lf 3178761))) (node (node (lf 12147957909) (lf 1135009371618508858) (lf 12147957909) (lf 12147957909)) (node (lf 57729259970569) (lf 131956025983066) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 1099000918718709842) (lf 16040943819) (lf 16040943819)) (lf 3391797)) (node (node (lf 10537361549) (lf 117657408552976) (lf 10537361549) (lf 10537361549)) (node (lf 1728595) (lf 8265123239698251857992) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 666609715228344332) (lf 16443662515) (lf 16443662515)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 878297595049787416) (lf 13355901063) (lf 13355901063)) (node (lf 16174669969) (lf 9150485864056349065240) (lf 16174669969) (lf 16174669969)) (node (lf 1567320846287716380) (lf 1099000914021089292) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 70926889492573) (lf 801734195918815274) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1187857) (lf 102265520603180) (lf 1187857) (lf 1187857)) (node (lf 138001260109979) (lf 16912449580) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 111057050353720) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 8707854103567829532742) (lf 3178773) (lf 3178773))) (node (node (lf 12282175639) (lf 1135020368882270286) (lf 12282175639) (lf 12282175639)) (node (lf 12175328513094792527882) (lf 900819985864507436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484331) (lf 7305541231908302716936) (lf 16980484331) (lf 16980484331)) (lf 3195205)) (node (node (lf 1269903) (lf 7895990169053459496976) (lf 1269903) (lf 1269903)) (node (lf 14832787605) (lf 9150566962934502342742) (lf 14832787605) (lf 14832787605)) (node (lf 139104933028083) (lf 76970377805836) (lf 139104933028083) (lf 139104933028083)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 1315106070263595012) (lf 8855446040869469945872) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 9076798001593970114710) (lf 122610311200831) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130775) (lf 9003056020057410568204) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885804043) (lf 878297595318222876) (lf 2885804043) (lf 2885804043)) (node (lf 64325255864371) (lf 810733698323677212) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827035) (lf 1062972117538930708) (lf 1827035) (lf 1827035)) (node (lf 1007711) (lf 9003001993354556440618) (lf 1007711) (lf 1007711))) (node (node (lf 5570256915) (lf 963877534318641198) (lf 5570256915) (lf 5570256915)) (node (lf 1728707) (lf 131953610063926) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 127558314950724) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 3959660571) (lf 1135030264486920288) (lf 3959660571) (lf 3959660571)) (node (lf 61028197556295) (lf 1117024657037197356) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 8560090965708674318344) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457359))) (node (node (node (lf 73733) (lf 734172510832263184) (lf 73733) (lf 73733)) (node (lf 10994736881380184383498) (lf 100065759117336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 16711753881) (lf 945830694914506760) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710259515448) (lf 81368424316948) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 15944059559941) (lf 548908) (lf 15944059559941) (lf 15944059559941)) (node (lf 93696104730989123407855638) (lf 7896134290838605381660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942187) (lf 1098969576328912934) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 9003074055346641010738) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182728842672787832836) (lf 927848737836482614) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127008023060679) (lf 138551887888456) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795)) (lf 3260715)) (node (node (lf 51129237069837) (lf 6862891436130552741904) (lf 51129237069837) (lf 51129237069837)) (node (lf 1695889) (lf 9298239976024551850036) (lf 1695889) (lf 1695889)) (node (lf 1974509) (lf 8117459179931387346952) (lf 1974509) (lf 1974509)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 1134990677302935576) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029675210) (lf 122604942295052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599003) (lf 8560280123490093989908) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301723143) (lf 15033720928) (lf 5301723143) (lf 5301723143)) (node (lf 1531963) (lf 9298275991627431346204) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 1004411580500721714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 1062958370958917700) (lf 3293449) (lf 3293449))) (node (node (lf 6641530511650192507012) (lf 981894683016511560) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15638012103) (lf 136354475212896) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 1098999263142862940) (lf 15772246187) (lf 15772246187)) (lf 3506487)) (node (node (lf 14832345229) (lf 136349106503696) (lf 14832345229) (lf 14832345229)) (node (lf 12470404365078690807826) (lf 9150593976835685220424) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315699) (lf 747674507715854348) (lf 16846315699) (lf 16846315699)) (lf 3309923))) (node (node (node (lf 13745036271623) (lf 900827138058944536) (lf 13745036271623) (lf 13745036271623)) (node (lf 32439284441139) (lf 8265123213309972791320) (lf 32439284441139) (lf 32439284441139)) (node (lf 16980353243) (lf 1004400583371014164) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227553884) (lf 909820588183715882) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1224988445433233416) (lf 113262784528428) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 2072763) (lf 123156980039726) (lf 2072763) (lf 2072763)) (node (lf 7449944167) (lf 122610311200824) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 9003074066341757288518) (lf 3293461) (lf 3293461))) (node (node (lf 12282159239) (lf 1080981569252753494) (lf 12282159239) (lf 12282159239)) (node (lf 15772278987) (lf 963880277192015916) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 6567707497755597504520) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342661)) (node (node (lf 122056126677134) (lf 7600869285471334072336) (lf 122056126677134) (lf 122056126677134)) (node (lf 2007189) (lf 9298239994716249522262) (lf 2007189) (lf 2007189)) (node (lf 16980582645) (lf 990868890009927692) (lf 16980582645) (lf 16980582645)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109417990) (lf 85772107743256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1761433) (lf 666607518017028104) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 9002758786880050085908) (lf 16577781975) (lf 16577781975))) (node (node (lf 9597722763) (lf 900827138327379996) (lf 9597722763) (lf 9597722763)) (node (lf 3825639445) (lf 1134992876326191132) (lf 3825639445) (lf 3825639445)) (node (lf 70925010313249) (lf 122606687027238) (lf 70925010313249) (lf 70925010313249)) (node (lf 2056439) (lf 97861098733618) (lf 2056439) (lf 2056439))) (node (node (lf 12013707411) (lf 878304193998700596) (lf 12013707411) (lf 12013707411)) (node (lf 11953940559313576148996) (lf 113262180548666) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860044900) (lf 134155384815684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3195173)) (node (node (lf 85232590957988797898440714) (lf 1135039060579942512) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12322920488879339945998) (lf 8265105211006091182126) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 909801896486043656) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3195219))) (node (node (node (lf 4630618117) (lf 89619861700624) (lf 4630618117) (lf 4630618117)) (node (lf 1053944579064422562) (lf 117657945423896) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133398278171) (lf 1044957718224109576) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130805) (lf 1044916484390191124) (lf 16712130805) (lf 16712130805))) (node (node (lf 9887652997285959254020) (lf 12080930868) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968418967) (lf 8043744272225569259548) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 93464864260138) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 129749620391992) (lf 3219847) (lf 3219847))) (node (node (lf 10182836931263069331460) (lf 900827140340645946) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 7896134315035445444742) (lf 131955220676686) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266891) (lf 1098989367538212938) (lf 8255266891) (lf 8255266891)) (lf 3408175)) (node (node (lf 10477894764999764770828) (lf 9150287701274697891856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 16174932113) (lf 9150485882748046737466) (lf 16174932113) (lf 16174932113)) (node (lf 7852679219) (lf 8560235080896750436360) (lf 7852679219) (lf 7852679219)) (lf 3277149))) (node (node (node (lf 4765048839) (lf 1116999919636250640) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 7600869289869380583448) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956382669815962) (lf 945832893937762316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846250203) (lf 9003074038853966594068) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745239183) (lf 16644333688) (lf 11745239183) (lf 11745239183)) (node (lf 12550824107) (lf 12482723884) (lf 12550824107) (lf 12550824107)) (node (lf 860261) (lf 1044957721042681906) (lf 860261) (lf 860261)) (node (lf 3293453) (lf 1062970465587003460) (lf 3293453) (lf 3293453))) (node (node (lf 3691192343) (lf 963883580894396494) (lf 3691192343) (lf 3691192343)) (node (lf 1908937) (lf 138555109113976) (lf 1908937) (lf 1908937)) (node (lf 68727060930661) (lf 1099005867393450088) (lf 68727060930661) (lf 68727060930661)) (lf 3391803)) (node (node (lf 516129) (lf 900799095143497744) (lf 516129) (lf 516129)) (node (lf 14430134419) (lf 9298276015816687157320) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 7305676342096147333132) (lf 68727597867123) (lf 68727597867123)) (lf 3260777))) (node (node (node (lf 9740205138888510980100) (lf 963877532842246168) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878470707) (lf 9298167903037351002136) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843421) (lf 81370236354580) (lf 1843421) (lf 1843421)) (node (lf 16980599021) (lf 1062942977796014122) (lf 16980599021) (lf 16980599021))) (node (node (lf 9731956877) (lf 123156241842220) (lf 9731956877) (lf 9731956877)) (node (lf 2072733) (lf 100067638165556) (lf 2072733) (lf 2072733)) (node (lf 6912794663) (lf 129757338239032) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 9003074085033454960744) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 1008926174237950042) (lf 1253401) (lf 1253401)) (node (lf 8634058124478159274122) (lf 1117002666804314156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 8117233999950018412552) (lf 7449960527) (lf 7449960527)) (lf 3342663)) (node (node (lf 2214797329) (lf 9297969740255699828752) (lf 2214797329) (lf 2214797329)) (node (lf 47834326425623) (lf 9298239996915272777818) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549813) (lf 891789696731480076) (lf 16980549813) (lf 16980549813)) (lf 3178869))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 1466531) (lf 8265069165716397735952) (lf 1466531) (lf 1466531)) (node (lf 14430134471) (lf 9298276037806919712880) (lf 14430134471) (lf 14430134471)) (node (lf 8121147495) (lf 8560181039900245147660) (lf 8121147495) (lf 8121147495))) (node (node (lf 900803497552822404) (lf 1080971123154092056) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8929061901273753084066) (lf 113260167282716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980353181) (lf 1004413777510744084) (lf 16980353181) (lf 16980353181)) (node (lf 1139548161054703836) (lf 1062942977796112426) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1187977) (lf 136352529055788) (lf 1187977) (lf 1187977)) (node (lf 1597507) (lf 119858847760436) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 111057050353732) (lf 16040911047) (lf 16040911047)) (lf 3391773)) (node (node (lf 10330428900450345598984) (lf 1135026963804553306) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14832722061) (lf 981902372551442476) (lf 14832722061) (lf 14832722061)) (node (lf 16175194319) (lf 7305676339897124077576) (lf 16175194319) (lf 16175194319)) (lf 3195211))) (node (node (node (lf 1597579) (lf 3441023) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 8043483061248158040088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843401) (lf 1004400582565707784) (lf 1843401) (lf 1843401)) (node (lf 66528440393833) (lf 9002776801278559600660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13624270987) (lf 1008895937198424092) (lf 13624270987) (lf 13624270987)) (node (lf 12148170901) (lf 8264952078723155656732) (lf 12148170901) (lf 12148170901)) (node (lf 1585337444088922144) (lf 945847187588923430) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1958111) (lf 945853783786160178) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 1008905283517022260) (lf 14161240211) (lf 14161240211)) (node (lf 47834057990151) (lf 138550948364346) (lf 47834057990151) (lf 47834057990151)) (node (lf 9150666052579048063176) (lf 1044943972181205062) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3162407)) (node (node (lf 14698111123) (lf 6641512492847125954576) (lf 14698111123) (lf 14698111123)) (node (lf 16040714439) (lf 9298086853637220974644) (lf 16040714439) (lf 16040714439)) (node (lf 1657395039200706664) (lf 909801896486141960) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424599))) (node (node (node (lf 10000343173) (lf 837759150552727568) (lf 10000343173) (lf 10000343173)) (node (lf 7315234859) (lf 138548666662936) (lf 7315234859) (lf 7315234859)) (node (lf 104576584825608357357895706) (lf 1004384090159480844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 990873288056537108) (lf 8389615707) (lf 8389615707))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 135252212498582) (lf 8855419025868775440412) (lf 135252212498582) (lf 135252212498582)) (node (lf 1892547) (lf 1044957720505810986) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 1098999263142838328) (lf 3318163) (lf 3318163))) (node (node (lf 10537345173) (lf 1008908582051905594) (lf 10537345173) (lf 10537345173)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846266603) (lf 1044957723190165586) (lf 16846266603) (lf 16846266603)) (lf 3277107)) (node (node (lf 10478164982626875768844) (lf 102264245534736) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1843345) (lf 8043708267617806041160) (lf 1843345) (lf 1843345)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 13087473688) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 9297969744653746339864) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 68725987057693) (lf 1044957718492545036) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 990883183661088806) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706439) (lf 98966985670700) (lf 13892706439) (lf 13892706439)) (node (lf 16845856923) (lf 15033172012) (lf 16845856923) (lf 16845856923)) (node (lf 958565) (lf 14965833784) (lf 958565) (lf 958565)) (node (lf 3457297) (lf 8560199086184591867974) (lf 3457297) (lf 3457297))) (node (node (lf 5838921751) (lf 1080977171206242382) (lf 5838921751) (lf 5838921751)) (node (lf 58829979639883) (lf 981883680853491756) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788191944845590572) (lf 6567671468958578475016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3350935)) (node (node (lf 516119) (lf 1116971880478507024) (lf 516119) (lf 516119)) (node (lf 2007251) (lf 9298167932724164952142) (lf 2007251) (lf 2007251)) (node (lf 13724918087124272316468) (lf 801717704049704972) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3260781)))) (node (node (node (node (lf 9518817189505810874372) (lf 3539321) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 160535408967724) (lf 9298122862643030704144) (lf 160535408967724) (lf 160535408967724)) (node (lf 135804116164807) (lf 14965833791) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 8707854071681992327180) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812045835) (lf 10940022812) (lf 1812045835) (lf 1812045835)) (node (lf 1482805) (lf 131951865233436) (lf 1482805) (lf 1482805)) (node (lf 778327) (lf 1044916484390510612) (lf 778327) (lf 778327)) (node (lf 1056863) (lf 8707809052178392956970) (lf 1056863) (lf 1056863))) (node (node (lf 5570207763) (lf 878301994572759086) (lf 5570207763) (lf 5570207763)) (node (lf 680003) (lf 138550545711156) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 120952655151172) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 10268876937) (lf 1117015863829921888) (lf 10268876937) (lf 10268876937)) (node (lf 1941645) (lf 1080987063388209196) (lf 1941645) (lf 1941645)) (node (lf 16040911055) (lf 801715505026449416) (lf 16040911055) (lf 16040911055)) (lf 3342667))) (node (node (node (lf 1089541) (lf 123156241842243) (lf 1089541) (lf 1089541)) (node (lf 32438747504683) (lf 10200907800) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646745) (lf 122604673859592) (lf 1646745) (lf 1646745)) (node (lf 66528306077753) (lf 8560090972305744085012) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7453250302387237781643) (lf 1116999920441557020) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134152566751380) (lf 8265042150715703230492) (lf 134152566751380) (lf 134152566751380)) (node (lf 942181) (lf 1044957720237375526) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9002902918560800620594) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496389) (lf 1135014320561684532) (lf 15944596496389) (lf 15944596496389)) (node (lf 98531217785703672605851654) (lf 123158724870216) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465800) (lf 1098987168514957382) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3326247)) (node (node (lf 8043618171440365453450) (lf 85771570872336) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1695945) (lf 8855419039062914973748) (lf 1695945) (lf 1695945)) (node (lf 1974511) (lf 1098953083654275080) (lf 1974511) (lf 1974511)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 963877532305375248) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 981868287690637336) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 1004400582834143244) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255135803) (lf 9002902902068126203924) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154239499) (lf 14362632278) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136281) (lf 9298167905236374257692) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925283) (lf 122607492333618) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 909835981346619460) (lf 3211529) (lf 3211529))) (node (node (lf 10537312389) (lf 1135014320964337722) (lf 10537312389) (lf 10537312389)) (node (lf 1477237857281687560) (lf 136354072559706) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943787) (lf 1044957723861254236) (lf 16040943787) (lf 16040943787)) (lf 3359031)) (node (node (lf 14832345243) (lf 119856431841296) (lf 14832345243) (lf 14832345243)) (node (lf 63228026216531) (lf 9150566955237920948296) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 8707529812508821061644) (lf 16577880275) (lf 16577880275)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 13356032135) (lf 13356032135)) (node (lf 1974417) (lf 8043744270026546003992) (lf 1974417) (lf 1974417)) (node (lf 1567320846489067548) (lf 747678908379611156) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 68727329366109) (lf 9002812842170206535722) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 9346855575561) (lf 109962102112300) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126002723126591642) (lf 98967723868206) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16443613413) (lf 122609103093816) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 9003002008747719229510) (lf 3195157) (lf 3195157))) (node (node (lf 14429659287) (lf 981902379597906006) (lf 14429659287) (lf 14429659287)) (node (lf 12175328519691862294538) (lf 1008906378532012076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 8559919828922833928200) (lf 139104396091621) (lf 139104396091621)) (lf 3227973)) (node (node (lf 1826971) (lf 6715425569931664982032) (lf 1826971) (lf 1826971)) (node (lf 16443400341) (lf 9298140915524447191126) (lf 16443400341) (lf 16443400341)) (node (lf 16712114419) (lf 891789696731381772) (lf 16712114419) (lf 16712114419)) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9298167898639304491024) (lf 1368103) (lf 1368103)) (node (lf 1843415) (lf 127558314950719) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 9003074034455920082956) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033287691) (lf 878300893853155356) (lf 5033287691) (lf 5033287691)) (node (lf 3557187605) (lf 900805692213264412) (lf 3557187605) (lf 3557187605)) (node (lf 1827031) (lf 1099000914557960212) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 8707908131370195288106) (lf 974959) (lf 974959))) (node (node (lf 5570453523) (lf 981891932828155950) (lf 5570453523) (lf 5570453523)) (node (lf 1459221259681833026) (lf 136351656640566) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 66527500738633) (lf 129749620613188) (lf 66527500738633) (lf 66527500738633)) (lf 3490079)) (node (node (lf 6107144219) (lf 1117024659922944112) (lf 6107144219) (lf 6107144219)) (node (lf 43435743043599) (lf 8265042160611307880494) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 9002812823478508863496) (lf 1974385) (lf 1974385)) (lf 3490127))) (node (node (node (lf 4630585349) (lf 878287698908119056) (lf 4630585349) (lf 4630585349)) (node (lf 102816082649227) (lf 102264782405656) (lf 102816082649227) (lf 102816082649227)) (node (lf 1117015867253129368) (lf 1004418174752014344) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872496543863466164280) (lf 891794094777892884) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 24740957921293) (lf 1597484) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407757334) (lf 8043708243428550230044) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 13060808272824844976194) (lf 1099000915765919782) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3162371) (lf 108856349327416) (lf 3162371) (lf 3162371))) (node (node (lf 10182836931263069331474) (lf 1008906383028650038) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 127008023109831) (lf 117661569302606) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763)) (lf 3309867)) (node (node (lf 51129505521685) (lf 7600761199080276983824) (lf 51129505521685) (lf 51129505521685)) (node (lf 16174932169) (lf 8043708257722201391158) (lf 16174932169) (lf 16174932169)) (node (lf 1974505) (lf 8707754990291166740488) (lf 1974505) (lf 1974505)) (lf 3539291))) (node (node (node (lf 2617368583) (lf 1008913528579162128) (lf 2617368583) (lf 2617368583)) (node (lf 11142328850567594819598) (lf 7379481339386699038744) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8191345281055680184474) (lf 1004411577950584844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980598971) (lf 8707854076080038838292) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301985295) (lf 15033983072) (lf 5301985295) (lf 5301985295)) (node (lf 11585104751532957909034) (lf 11677319212) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7315726437) (lf 1004418177570586674) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1098987168514752580) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 1080973872671359048) (lf 1237015) (lf 1237015)) (node (lf 13490512009) (lf 138553498501216) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 1099000919389798492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277113)) (node (node (lf 990878240020267148) (lf 138548129792016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12470512451469747699730) (lf 9298167929425630068808) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16309182643) (lf 8707610877302113878028) (lf 16309182643) (lf 16309182643)) (lf 3342691))) (node (node (node (lf 40133315338247) (lf 927831143637172248) (lf 40133315338247) (lf 40133315338247)) (node (lf 63225610018867) (lf 9150566928849641881624) (lf 63225610018867) (lf 63225610018867)) (node (lf 14832853149) (lf 81368088772628) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025498824900700) (lf 945849385739550762) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1224996691971784716) (lf 117660831105068) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16980074653) (lf 131953073193006) (lf 16980074653) (lf 16980074653)) (node (lf 7986815079) (lf 127550328922168) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 9003074072938827055186) (lf 3326229) (lf 3326229))) (node (node (lf 14429642887) (lf 1080981571400237142) (lf 14429642887) (lf 14429642887)) (node (lf 13893197963) (lf 981894675969933356) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 666607515399782408) (lf 1957999) (lf 1957999)) (lf 3162439)) (node (node (lf 2214830105) (lf 7896017190651223769104) (lf 2214830105) (lf 2214830105)) (node (lf 134155184259220) (lf 8855446081551400173658) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114405) (lf 1044912086343680012) (lf 16712114405) (lf 16712114405)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 702645107706527768) (lf 127005875364007) (lf 127005875364007)) (node (lf 15101255881) (lf 1004384089891045384) (lf 15101255881) (lf 15101255881)) (node (lf 16577781943) (lf 6567806583544469602324) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403029131) (lf 927848736091652124) (lf 10403029131) (lf 10403029131)) (node (lf 7852204085) (lf 6641611578635998052380) (lf 7852204085) (lf 7852204085)) (node (lf 1585337444088922204) (lf 91265841004582) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056431) (lf 990889780730855474) (lf 2056431) (lf 2056431))) (node (node (lf 14161191059) (lf 900827139937992756) (lf 14161191059) (lf 14161191059)) (node (lf 1459221259480481796) (lf 117660227125306) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282160193960349040712) (lf 1004413780866187334) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3227941)) (node (node (lf 10537361555) (lf 1135043458626453624) (lf 10537361555) (lf 10537361555)) (node (lf 12322920488879339913230) (lf 8855274923874838855732) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242088) (lf 990866690986672136) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3227987))) (node (node (node (lf 172037) (lf 107212047745040) (lf 172037) (lf 172037)) (node (lf 1053937981793255562) (lf 119856968712216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 67626206978123) (lf 1062924286098661384) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130793) (lf 1062930883168108564) (lf 16712130793) (lf 16712130793))) (node (node (lf 10537246859) (lf 13087703092) (lf 10537246859) (lf 10537246859)) (node (lf 135801968320663) (lf 8265105201110486532124) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 122606955561002) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 1044943972181000248) (lf 3227907) (lf 3227907))) (node (node (lf 99516071190675) (lf 927843788759089210) (lf 99516071190675) (lf 99516071190675)) (node (lf 8486430125394151096454) (lf 136353267253326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266859) (lf 1099000918181838922) (lf 8255266859) (lf 8255266859)) (lf 3457327)) (node (node (lf 85837127537679366701088780) (lf 9297861653864642740240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1843401) (lf 8265105217603160948794) (lf 1843401) (lf 1843401)) (node (lf 7986896979) (lf 9002956938666584981512) (lf 7986896979) (lf 7986896979)) (lf 3293533))) (node (node (node (lf 9597689991) (lf 1134996725959720976) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 8043591147639215128600) (lf 11745419407) (lf 11745419407)) (node (lf 1810525) (lf 1004418175020449804) (lf 1810525) (lf 1810525)) (node (lf 16846250171) (lf 765703199876530214) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (node (lf 12550824091) (lf 13422362668) (lf 12550824091) (lf 12550824091)) (node (lf 7852630117) (lf 1098976173398417458) (lf 7852630117) (lf 7852630117)) (node (lf 3326221) (lf 1098999263142838340) (lf 3326221) (lf 3326221))) (node (node (lf 5838675991) (lf 963883583041880142) (lf 5838675991) (lf 5838675991)) (node (lf 1646729) (lf 900815587817930796) (lf 1646729) (lf 1646729)) (node (lf 68727060930605) (lf 1099008059235991647) (lf 68727060930605) (lf 68727060930605)) (lf 3440955)) (node (node (lf 221207) (lf 927820693310373904) (lf 221207) (lf 221207)) (node (lf 16309248211) (lf 8265105228598277226574) (lf 16309248211) (lf 16309248211)) (node (lf 66528306159669) (lf 8117333081340843999244) (lf 66528306159669) (lf 66528306159669)) (lf 3309929))) (node (node (node (lf 9740205143286557491204) (lf 981891931351760920) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920813158069854226) (lf 9298275989428408090648) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16980386013) (lf 122605479165972) (lf 16980386013) (lf 16980386013)) (node (lf 16980599005) (lf 1098971775351849002) (lf 16980599005) (lf 16980599005))) (node (node (lf 1187983) (lf 123158389325868) (lf 1187983) (lf 1187983)) (node (lf 138550948823196) (lf 102266661453876) (lf 138550948823196) (lf 138550948823196)) (node (lf 16040927463) (lf 134148203995192) (lf 16040927463) (lf 16040927463)) (lf 3490073)) (node (node (lf 13745439023113) (lf 1008926176385433690) (lf 13745439023113) (lf 13745439023113)) (node (lf 1810635) (lf 1135017065582231596) (lf 1810635) (lf 1810635)) (node (lf 7449927727) (lf 8559955857719852957704) (lf 7449927727) (lf 7449927727)) (lf 3375433)) (node (node (lf 6509830169) (lf 7600896307069098344464) (lf 6509830169) (lf 6509830169)) (node (lf 12618104422856248672326) (lf 9298276025712291807322) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443547829) (lf 945832893065232396) (lf 16443547829) (lf 16443547829)) (lf 3195253))))) (node (node (node (node (node (lf 90119) (lf 3424633) (lf 90119) (lf 90119)) (node (lf 3557138437) (lf 9298086833846011674640) (lf 3557138437) (lf 3557138437)) (node (lf 16577650887) (lf 122604673818632) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 8707754992490189996044) (lf 8121147479) (lf 8121147479))) (node (node (lf 900803498022609030) (lf 1116999920173121560) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8929043885775664726162) (lf 117658213859356) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 1004418175557320724) (lf 1826911) (lf 1826911)) (node (lf 1056891) (lf 1098971775351947306) (lf 1056891) (lf 1056891))) (node (node (lf 1204243) (lf 138549404860460) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 123157382692916) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 122609103093828) (lf 16040911015) (lf 16040911015)) (lf 3440925)) (node (node (lf 84122774184073) (lf 1135026965952036954) (lf 84122774184073) (lf 84122774184073)) (node (lf 15906463885) (lf 1008923970718318636) (lf 15906463885) (lf 15906463885)) (node (lf 16175194287) (lf 8560054936911655288840) (lf 16175194287) (lf 16175194287)) (lf 3244363))) (node (node (node (lf 1335443) (lf 3473791) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 8264843990133075312664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2040033) (lf 74773166489608) (lf 2040033) (lf 2040033)) (node (lf 66528440393785) (lf 801722101290909716) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 11476885643) (lf 1008913529384468508) (lf 11476885643) (lf 11476885643)) (node (lf 16443154611) (lf 8855247889082935050268) (lf 16443154611) (lf 16443154611)) (node (lf 1843421) (lf 1004418176765280294) (lf 1843421) (lf 1843421)) (node (lf 137455464202462) (lf 1044932977064706098) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 14161436819) (lf 1008913530995081268) (lf 14161436819) (lf 14161436819)) (node (lf 56630687883271) (lf 113263120072776) (lf 56630687883271) (lf 56630687883271)) (node (lf 1117024664621465828) (lf 1044957722384859206) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3211559)) (node (node (lf 12550627467) (lf 7379382255796850196496) (lf 12550627467) (lf 12550627467)) (node (lf 13893165199) (lf 8043744285419708792884) (lf 13893165199) (lf 13893165199)) (node (lf 16175194349) (lf 990866690986770440) (lf 16175194349) (lf 16175194349)) (lf 3473751))) (node (node (node (lf 10000375941) (lf 878304191582781456) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 900803493190008856) (lf 59926403964941) (lf 59926403964941)) (node (lf 138003542139083) (lf 1004393985764278284) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615675) (lf 1044916484390289428) (lf 8389615675) (lf 8389615675))) (node (node (lf 1140973575) (lf 13423370312) (lf 1140973575) (lf 1140973575)) (node (lf 1107986125593821334) (lf 9150566931048665137180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1892515) (lf 1062972119015325738) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 1062977062656868408) (lf 3326211) (lf 3326211))) (node (node (lf 99516071190661) (lf 1080966176089964602) (lf 99516071190661) (lf 99516071190661)) (node (lf 40136939708425) (lf 138552827412566) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 1062964968028889170) (lf 15906726091) (lf 15906726091)) (lf 3309875)) (node (node (lf 86322065875085) (lf 109960827043856) (lf 86322065875085) (lf 86322065875085)) (node (lf 1974417) (lf 8043744296414825070664) (lf 1974417) (lf 1974417)) (node (lf 16846332147) (lf 6272559594774731063308) (lf 16846332147) (lf 16846332147)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 89620398571544) (lf 13355835527) (lf 13355835527)) (node (lf 1433745) (lf 8043618169236979400728) (lf 1433745) (lf 1433745)) (node (lf 1567320846489067610) (lf 1062926485121916940) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727732084829) (lf 1062940778772758566) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 13892968591) (lf 107214463729708) (lf 13892968591) (lf 13892968591)) (node (lf 102816351084699) (lf 16107044908) (lf 102816351084699) (lf 102816351084699)) (node (lf 827461) (lf 108858027065400) (lf 827461) (lf 827461)) (node (lf 3490065) (lf 8560235114981610897478) (lf 3490065) (lf 3490065))) (node (node (lf 10268893331) (lf 1080977173353726030) (lf 10268893331) (lf 10268893331)) (node (lf 12175328519692063694914) (lf 1008905279020367916) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 630578718380752904) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3547567)) (node (node (lf 86441664369572614215221262) (lf 1134986279256424464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1728661) (lf 9298276019115222040654) (lf 1728661) (lf 1728661)) (node (lf 13724936101522781798452) (lf 8117369110137863028748) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 160535408902148) (lf 8265123208911926280208) (lf 160535408902148) (lf 160535408902148)) (node (lf 118211661586583) (lf 122609103093823) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130803) (lf 9003001976861882023948) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885787659) (lf 13087506460) (lf 2885787659) (lf 2885787659)) (node (lf 3825639475) (lf 136349911810076) (lf 3825639475) (lf 3825639475)) (node (lf 778319) (lf 1044957719029415956) (lf 778319) (lf 778319)) (node (lf 1007735) (lf 8560280135584721895466) (lf 1007735) (lf 1007735))) (node (node (lf 5570224147) (lf 878304193596047406) (lf 5570224147) (lf 5570224147)) (node (lf 1630403) (lf 109963377180726) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 122610311200836) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 84122707067016) (lf 1117015865977405536) (lf 84122707067016) (lf 84122707067016)) (node (lf 129757137682572) (lf 1117015860944044076) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911023) (lf 7305712368694143107080) (lf 16040911023) (lf 16040911023)) (lf 3359055))) (node (node (node (lf 872488965) (lf 131952334995523) (lf 872488965) (lf 872488965)) (node (lf 25841543503883) (lf 95667712540696) (lf 25841543503883) (lf 25841543503883)) (node (lf 2039961) (lf 1004411577682149384) (lf 2039961) (lf 2039961)) (node (lf 13872528070710259515496) (lf 8707664924895688933396) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 9150485866255372320796) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 1062940778773078054) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 9002920932959310135346) (lf 8658034801) (lf 8658034801))) (node (node (lf 29139004497941) (lf 900827140072210486) (lf 29139004497941) (lf 29139004497941)) (node (lf 98531217821732469624815622) (lf 131954818023496) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621449416) (lf 1099000917913403462) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3162411)) (node (node (lf 1286173) (lf 6420169578360718196752) (lf 1286173) (lf 1286173)) (node (lf 1843407) (lf 9298140896832749518900) (lf 1843407) (lf 1843407)) (node (lf 16175177961) (lf 7453376393276635529224) (lf 16175177961) (lf 16175177961)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 981874338628845584) (lf 1543577607) (lf 1543577607)) (node (lf 25841409253391) (lf 1008889885857513496) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855771) (lf 122604942196748) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 9002920916466635718676) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301723147) (lf 14362894422) (lf 5301723147) (lf 5301723147)) (node (lf 66524279119897) (lf 9150666010240467468316) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990851) (lf 97862910771250) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 945864778902454340) (lf 3227913) (lf 3227913))) (node (node (lf 12147990677) (lf 927851485340483656) (lf 12147990677) (lf 12147990677)) (node (lf 1477237857281671176) (lf 138553095848026) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16846250187) (lf 1062970465587028060) (lf 16846250187) (lf 16846250187)) (lf 3424567)) (node (node (lf 10537312397) (lf 123154966773776) (lf 10537312397) (lf 10537312397)) (node (lf 50033618214931) (lf 9298140907827865796680) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 9002677717688710758412) (lf 16577880243) (lf 16577880243)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 837759151089598488) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107552912) (lf 8265105198911463276568) (lf 16107552912) (lf 16107552912)) (node (lf 15101305051) (lf 1004393986301149204) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619436) (lf 93463052222506) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 18143082815497) (lf 109964249595948) (lf 18143082815497) (lf 18143082815497)) (node (lf 1532085) (lf 109962840309806) (lf 1532085) (lf 1532085)) (node (lf 134156258181349) (lf 115455096930360) (lf 134156258181349) (lf 134156258181349)) (node (lf 3227925) (lf 8707908146763358076998) (lf 3227925) (lf 3227925))) (node (node (lf 12282159251) (lf 1008923975214694486) (lf 12282159251) (lf 12282159251)) (node (lf 99740291233317385788735498) (lf 1008908577555300396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 8707493781512778776584) (lf 16980517101) (lf 16980517101)) (lf 3260741)) (node (node (lf 1237135) (lf 6862999522521609830416) (lf 1237135) (lf 1237135)) (node (lf 2007261) (lf 8855446079352376918102) (lf 2007261) (lf 2007261)) (node (lf 16980549875) (lf 909804095509299212) (lf 16980549875) (lf 16980549875)) (lf 3408241)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 1324114368627269638) (lf 9298239956233342550032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1761481) (lf 630578720997998600) (lf 1761481) (lf 1761481)) (node (lf 16577880279) (lf 747678905762365460) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033385995) (lf 878301993364799516) (lf 5033385995) (lf 5033385995)) (node (lf 7852171315) (lf 981870486713892892) (lf 7852171315) (lf 7852171315)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 909407) (lf 9003056036550084984874) (lf 909407) (lf 909407))) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 1459205866317692932) (lf 138550679928886) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 66528037642313) (lf 129757338239044) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 3959644171) (lf 1117024662070427760) (lf 3959644171) (lf 3959644171)) (node (lf 61028197556239) (lf 9150485876150976970798) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856946281) (lf 74771354550280) (lf 62129856946281) (lf 62129856946281)) (lf 3539279))) (node (node (node (lf 1409392645) (lf 10939924496) (lf 1409392645) (lf 1409392645)) (node (lf 129204361715851) (lf 109961363914776) (lf 129204361715851) (lf 129204361715851)) (node (lf 1794139) (lf 1004423672310235144) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 909808493555810324) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9887580933094851559428) (lf 11678277678) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 100617327796375) (lf 8265069172313467502620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892581) (lf 93462716678186) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 120952453627960) (lf 3187075) (lf 3187075))) (node (node (lf 10182836929063844724740) (lf 1008913531129298998) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 118211393151111) (lf 119860592590926) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449960523) (lf 1004423676739420234) (lf 7449960523) (lf 7449960523)) (lf 3457325)) (node (node (lf 51129505521677) (lf 7895909104260166680592) (lf 51129505521677) (lf 51129505521677)) (node (lf 13893181585) (lf 8043681238323460374586) (lf 13893181585) (lf 13893181585)) (node (lf 1990771) (lf 9002902895471056437256) (lf 1990771) (lf 1990771)) (lf 3178845))) (node (node (node (lf 4764852231) (lf 1080953530431176720) (lf 4764852231) (lf 4764852231)) (node (lf 11745452199) (lf 6862999526919656341528) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675162) (lf 909804096918732812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 9003001981259928535060) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956875) (lf 16107462768) (lf 9731956875) (lf 9731956875)) (node (lf 11585104751532957909018) (lf 12080021548) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852597349) (lf 990889780932476978) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1044946171204288580) (lf 3178765) (lf 3178765))) (node (node (lf 1677910035) (lf 1080973874818842696) (lf 1677910035) (lf 1677910035)) (node (lf 15638012103) (lf 136355548954736) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1062977062656868447) (lf 1941613) (lf 1941613)) (lf 3309881)) (node (node (lf 270363) (lf 810727101253910544) (lf 270363) (lf 270363)) (node (lf 12470512453668770955282) (lf 9150666034429723279432) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 9224480056519836713138) (lf 765688906225369100) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178857))) (node (node (node (lf 13745036271621) (lf 927848735823216664) (lf 13745036271621) (lf 13745036271621)) (node (lf 32439150206995) (lf 9298140881439586730008) (lf 32439150206995) (lf 32439150206995)) (node (lf 16980353243) (lf 81370236256276) (lf 16980353243) (lf 16980353243)) (node (lf 139105067245805) (lf 990885382684344362) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1224996691971784712) (lf 119857706909740) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1482909) (lf 136351119769646) (lf 1482909) (lf 1482909)) (node (lf 7047274567) (lf 127558314950712) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 8707908158857985982556) (lf 3375385) (lf 3375385))) (node (node (lf 14429905047) (lf 1117010368419266646) (lf 14429905047) (lf 14429905047)) (node (lf 15772377291) (lf 1008916274136809516) (lf 15772377291) (lf 15772377291)) (node (lf 7584211023) (lf 666607516205088776) (lf 7584211023) (lf 7584211023)) (lf 3211591)) (node (node (lf 2214830097) (lf 8043591143241168617488) (lf 2214830097) (lf 2214830097)) (node (lf 1761367) (lf 9150593986731289870426) (lf 1761367) (lf 1761367)) (node (lf 16712114357) (lf 1062926485121597452) (lf 16712114357) (lf 16712114357)) (lf 3506545)))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 6641530511643681980440) (lf 127005875298439) (lf 127005875298439)) (node (lf 16711950551) (lf 747672311309844488) (lf 16711950551) (lf 16711950551)) (node (lf 16577650871) (lf 765693304271880212) (lf 16577650871) (lf 16577650871))) (node (node (lf 11476770955) (lf 963877533110681628) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 1585320401457348640) (lf 122606687125542) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2056415) (lf 1062947375842525234) (lf 2056415) (lf 2056415))) (node (node (lf 12013723795) (lf 927840490224205876) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 945864779774967878) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260709)) (node (node (lf 10537361547) (lf 5756068777307456864272) (lf 10537361547) (lf 10537361547)) (node (lf 13893198023) (lf 9297996781644673400884) (lf 13893198023) (lf 13893198023)) (node (lf 1657386792662171752) (lf 1044909887320424456) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 810737552788455440) (lf 4630683653) (lf 4630683653)) (node (lf 1053944578863022218) (lf 123155503644696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398212635) (lf 1098953083654496264) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712114409) (lf 1098959680723943444) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537279629) (lf 13087719478) (lf 10537279629) (lf 10537279629)) (node (lf 100617260679318) (lf 8855401011470265925660) (lf 100617260679318) (lf 100617260679318)) (node (lf 1876131) (lf 1004411579963850794) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 1062958370958917688) (lf 3260675) (lf 3260675))) (node (node (lf 10268876947) (lf 927848738104918074) (lf 10268876947) (lf 10268876947)) (node (lf 8486466154191170060422) (lf 138552290541646) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 990907373118521426) (lf 7181262891) (lf 7181262891)) (lf 3506479)) (node (node (lf 10478164982626875818004) (lf 9664036880) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1974473) (lf 8855419042361449857082) (lf 1974473) (lf 1974473)) (node (lf 8255332435) (lf 8560280116893024223240) (lf 8255332435) (lf 8255332435)) (lf 3342685))) (node (node (node (lf 10134560903) (lf 1135014318145765392) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 8264952076524132401176) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057755) (lf 990868890211549196) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 8707628905994274553894) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 16912769148) (lf 11745222795) (lf 11745222795)) (node (lf 16845856947) (lf 13825065004) (lf 16845856947) (lf 16845856947)) (node (lf 7315693637) (lf 1098976173398679602) (lf 7315693637) (lf 7315693637)) (node (lf 3375377) (lf 1062977062656868420) (lf 3375377) (lf 3375377))) (node (node (lf 3691175955) (lf 981897981551394894) (lf 3691175955) (lf 3691175955)) (node (lf 15638012041) (lf 1008901980485435436) (lf 15638012041) (lf 15638012041)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473723)) (node (node (lf 221199) (lf 963849490866208784) (lf 221199) (lf 221199)) (node (lf 14698569875) (lf 8265123242996786741326) (lf 14698569875) (lf 14698569875)) (node (lf 68727597867061) (lf 8560054939110678544396) (lf 68727597867061) (lf 68727597867061)) (lf 3506539))) (node (node (node (lf 684626317392527492) (lf 1008895936929988632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11289920815357093109778) (lf 10469343260) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 16980386013) (lf 891794096455729172) (lf 16980386013) (lf 16980386013)) (node (lf 16980549869) (lf 891806189405896746) (lf 16980549869) (lf 16980549869))) (node (node (lf 9731940489) (lf 131952334995500) (lf 9731940489) (lf 9731940489)) (node (lf 516155) (lf 109963242962996) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 134155384815672) (lf 16577798375) (lf 16577798375)) (lf 3522841)) (node (node (lf 31337759285257) (lf 1080983768276009050) (lf 31337759285257) (lf 31337759285257)) (node (lf 1941707) (lf 963883575726948396) (lf 1941707) (lf 1941707)) (node (lf 7449731119) (lf 9002677715489687502856) (lf 7449731119) (lf 7449731119)) (lf 3424585)) (node (node (lf 6509830161) (lf 9297996761853464100880) (lf 6509830161) (lf 6509830161)) (node (lf 12617996332616565440534) (lf 9150666047623862812768) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513076) (lf 1044912086343778316) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3277173))))))
set_option maxRecDepth 524288 in
private def p28277 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eca373c7cd0dcd1bf63e686fc801b1d9400647238eca1c8a36ec7650db91b563b286d48e931d943a446c38f821b0a3dec7c10f791b6e3e086da8fe71fd43f947938fea1e4a3c0c7f50f011cf63fa873c8e6f1fd439b47a590121e923bfc8090efd1fae40b88148f5f205c3d7475b902e1d6a3a5c8170e951c5641087148d8f208436347ad90421eb23d1c8210f451e3e410878e8eb320843ac474d90421d323efc7eb0ffd1eee3f587ba8eab1fac3aa419b9006066a3dcc8030f711e1e40187868db3200c36c44b5901e12d235ac80f0d691e6640787988d33209c34c47d590561a623e9c8230d311f4641486988e2f209434c4715903e1a622a0c7df0a8112d63e884b48e271f5425a47118fa612d20f3c71503cd1c3e38981e68e0b1c5c0f347018e22079a363c70f03cd066e380819a801b1b1c00646c38d86003235fc6bf00191af635e800c8d731ae400646b58d6a0032251c1f90912128c3e288170e0a064c0df88150c8e19c43e188210eb20a6416bc2ff05ad0b6617f82d88887122c22143fd891a0ff2200c48d08010ffe24683fe88071234201439d891e0e721b4c30b06d10db6185836c86cf0c2c1b343d7861a0f5a250c48909411276244849c893f122424f4fdf84063f7a796c4931e593ede1008fb69f83080c7e04f8f83fe3e3a7d1c53f1f453e0e2ea8f829e830c1c7a04f5989c23d627aec0631eb93cfe1028f3e9ee30bfc7b843ab892e0eaa11cc203047108f6101823c8477080c11d44538926114a1bdc31106f5089e1008226844708041114229840208a211fc203047d09860518260850708141414287840a0a1a1f0c31307c108861008220867f0c3c19f4413892a104a145c20505150a161028284851308141444241840609021a0c30f06810cf6187833c86730c3c19c433b861e0cea22dc49308b5115e249845688ab124c22a4459892611627edc30f1fb53ed61018fb49edf08147b74fef808a3ee40a94fed83063fae3e386fb90121bea7f4c03f06353f9e7cd831a9fcb04347e146f38f821bcc09b4fe3898617fa3d4c7cd0f511d3e404874e9fc3179418d877110013f7e12c80a304793f7628585030c81098e353826303e53f6e036850d0681038e07180df00550c6e183831a9fb3131400f82249faf05ac1614fd5832606fa7e9c4e90a553f460fc87cf037e1c363b3870c894b12242524fcf8a0614aa7e6c5830b02134a7e5c16b057d3f263e388079012201a7e3c061008a01fa7e2c69b0d093f0e183803f026e3e6c18d4fc18622154c2694fbf808e02227dec1e9031d3eee0f8818e9f73006c03f4fb780c2089a78fc50b0a0e1a9a369c7c10da50216022818d01090d5e18783570a020cf239ccf1f0e713ed62a980ab047d3ece35485df0ce13ec626c851e9f5f163c2c584d28467023c11946b7848e1ada7d6c34b09b20c6a7d5c3a106f53ea635586709f4f171c2e582ec9f4b00ec18e4fa3813208ca18ec4df06391ade26f8535060e023c01d86b68ee31f043b84fa18f821bca7cfc4ed0cfe17fa7cec30703723d047b68f9b8ee61bd63b286f49f33130426186609e0714347814f9789d2140c7bb4f9583de09927c9c579060603241294f918af215742d04f8f89121acc2514f8d89c214d40478f5904623c6438c4f8b8e821baa7c4c30f092e12541a04f87813208c23a0c80f0e813e1627284e11dc53e0e09383e085670c041594f818d9a1daa18cc03506313dfe41087389efb122425181bd1ef71f147bcc8170e093dde328864f09a5089610082249e0708047814f7583be03d27b9c19508891f2e3e687ca9ee319340cc82d68cbb19742c086a69edf175409382869edb0a6408581389ed7136c1084f6980f6204638d86cd90221b327b3c76906353d963f1871c9ec71e8c41086f69ec319b42b24f5f8eea1da218ac30706293d7625e84b706aa0cf27adc66d0bcd3d6601c824904253d5e29985609eab0c1c18e41c78186071c0f94f5385c207ca7a8c76d0fc7200c3f14f4b8b2a09ba397cf4b0e5d1b163b886c50e42083a360c6c10ffe179a35bc2330e5e1adc3b4831c9e9f187c0bb82c29e9b04140414f45813a3d123c1c7831e97203c3b44f498076090c7a3c4e7041d3d1600c8011013604040408f43830e07ca7a0c4e3007e0c7279fc5d30cbe0a2279ec10d02713cee27282a104253ce60fc81e709421c3c41087c29e6f04e479ac71f0de31fac37846d78f06203c36b4f338c6e3cc637e87cd10153cbe1b080869e5b194c22b4089813e030a043c089001e021a795c35b0a4a159e31e86a68ac7159c25585629e5314cc2b246bb89ae1b3436986bb0d8a1ff43ee85e50962147a793c09f04ae08f278dc153022f046408b81f28e4b3c6c3924f25892e16441d54f2380d600aa77ec20505523bf2396c16b031d1b26364872c9e43095c1374f1f90421fb278ec80f0f051dd635b87749e37203c3eb4f19901e1cba78bc16d03e51e7e360879e9e2b13dc1964f138a3e1f6635d87d88e8b1b043a247778d761dda393c8110e4d1e2e362878a8e631c9c40887309e231abc3194f0f901e1c92786c7c90dcb1fd43724f0b82e205d40154f0982e605bc0154f0782d2059c0154f05819203da781c06d044d3c063ac882110250986100826104713bfe19f83ad06813bf608d85cb050d0c5e18383169ac300cc01e80391ac1) (q (ReplayFast.packedGroup 6 0x17e47d7511d8c0e18ba88dc5170b3d420e06a9082a18f077c07b50bd88be19147b3c6ad03f242f47b3479383fe032c86384a48d17032c3d387a30f261f0c1ce868b2209446601984e5053a204603e88110421445e028803500fa3e0418b4f2383e60484791511582ba1ac4889c1fd2223060c37d87c70949443e0d5865f08ad42fe35690be81b3035c06c802aa21b064c885c64705ad442630e82c6a20f1ab422f84a0a12707fc849510583fe1292881c465038144060ae860708011a662cd87f30d3119d67f98674a1ff15dc2d0501f83f20654230901f094143c616690f0856b0b340ad860905692a6e54b8b8b08c22a6a54bc45f08ca2a5a87ec51716b543ee2ae8674a1f305dc2094a2b88be28aa87bc6451fed43d60fe8184a1e7181c31950f182b643b2090c125024207ca877c35f0a5943b6358905b83fa416a5dfc6470c8a2efa875c1a306ee1162846c079211929f653e845f14e943a6359855d0c8a117c339502b81c240aa851d0a30635439e2a4823ca1131d6416c4f758c9a3df2297c715211114b629684b70a5d1c2e0fb86e70e163dd2872c0cb03ee438e7b390e19e1a03d2847c6b303fe423a35fc13f029200aa13bc27904ee1afc3cf83d6a1bf1c3c07a504d83fe413407b50dd8086030a7fdcffb0375436e244815d1f5a1292865d0cb034a0a0a86cc4ed0bfd435e0288218a1ab01e40c250cb9ede432c14250d38aa208fa868c12f03ea06fa867c1f91ecd43363228672a15f42bc0df50cb8ba6115a864c0450101431e1cd90c58f261f22861c1df05ad430608d8282a17f128485ecff30ce142ee1f083f49fef1ab47fb50b986260c4422a4f938346120c0a083df03aa0e0422a4f7d845a3e4c85682d882d3120c0f4816902ce40b482c8f7ca16f0de40d48458a16b006c0a95013a02606ea832c6ab03ee15747c8c0b51f211e4683287908f2f1c143cb50b381ee1c240df50b18e1a0702857c70b0ec142b63ad873aa1571bec38050278aba409a854c0470185128e23284a2a14f07bc16250a58dba1dca361c6c30e694176164905ca147147c850c7d90ed5427e0228fab005542767d5807ea1373fcc25050998a120cfa817c653205d425e3d287c6a12b3c3483947af8f5e1f12849c0cb01e94246828831aa11f15dc0658f9082b31e8c3e184a482af05640ab827d0e8a1afa0cec19d033e00aa846c15b0309422e0f982b704c91c3e372870ea1131fb42d050879efe41fa83ec57901921f0c3e48f7f0dca1fcc7c9907d01e942163c7839a8c2f185c35350838afe0e6a840c5cf0d4d41fe2bf8252a0fb091c2d0507b8a3e41e63ec871aa0ef1f2c2525075807602ea839c0c901e941c635684a0a0df064c32382d8a0db152411d4f17892a3c5a3c0c7810f9141ae11682d8a0d31e543e850678e2e41963d28402a0c701e407b5061834640ba808d0110b41417e2ab838ea0bb07fc03c905b894a3fac0c25059818205340ea4ff58d663fd47c75057816a412a82ac6532069414e10890518e461dca827c07901f2413678684a4a097032411680f51f2641267bf86dea08f07bc0c7504581aa0e72810c55d1f21407623287e088b7197c22d47e183f202d47c790210f92077c37280f48c170c843068165080515f6323819305fe119435681f909121f0c3e287591ef21fac16c82d7037e070433986711e4e023c29a85bb021615843f08f190e8212d4118827d0c1615f438a481d8aee4072386c70d1039410e0cc864d05b141060e0870901e940fe0b582c4a07b0184112503b86e2115281cc503044940de0d18458a06b0f6422950338a1a0cfa818c645088940be1b88458a04307e4810502d828a0752812c577204a0e6a815c3750159409e35590271f1d403632388250af208b43f68f7f0eb24034129502986e216960d5865f08b1167e2d2868b0b3d409e3e287c90fd61fcc33986910b4140961b1838ea04715c42fc8684a0433e3c80fcf7b03814076065839aa0371b9407b50198ca6116280bc57706420e7280ac6b50ed1404e7bc86f8a023401c252500f86420d32806c1df05b1402e7d58082a0131284803c7cb0fed40163c786dea007041404350018afe09527ffc5031f6d3ff67c685a29ff703e4384c6e50e113fe63cf876e9fef12847fac6731fe71fac3e24ff18e2a1f0a7d6c6c70f853eae02e805f03e53e7636187108a4f13a42934f759eea07027cbc1e70fa13e4607a85a11f1b1ba43fc4f8789c63f827bec0bd00553dce32288029edb032c07b4f678d5a3d8623284a09eb71d8c3e74f3b84560b6279cc1270baa0a22793c67109ba19ca78ac4e31ecd3bfe0238f1a838f011c0e3482b86223eaa414c4891e71209e0fc8f7c904b1aac7c8482389ba3d6a410c4dd1ec1207e01a8fac902f08047cb431d860e0c7240ac2491f190c661838318901f00fc7ce48098a7e3e1a401c48b1ee51ffe1848f148feb00f479d47cd807e3db23e0c2031e4d094e181825286df0c2c1b7432986120ca2197c309065d0ad618082b484ab0c0c12a4251860609421b5c30b06d50b5617f82d48f670c3c77f4767807e0c5a1eac30d07a90cae184832a865b0c24196433186120cc21e8c30d07a10f4e18683d2888b122c222439b891e0e6a382c7670e091d8e3b387628dff1d9c37f46e98ece1ba20f3c7cd03cd1c2e3e6870a8f2b1f343ca47658f9a) (ReplayFast.packedGroup 6 0x3e92536c1b906fa353217ac2f514cb0fc41f183ef191e344c6a28d5b021a00fc7a087730dea04dc14f8cf687f30fec1fc839507263e5a531c0190185033e06780d30d6929861c68d5894bf152452ec5b30ae5296e24884932261295e24a8493238d287e24a8493092e0ce419d84c100320dea362c0410d331b147aa462780220dea17aca6d05f2299434f8a6d0d0a1a8c3208d5b19ee353460a8491053a298c3138a5f0d62155c2438493092e297452d8461143e0bd42b78a5714c219342bb869894db1a8c53286411ab63534248849314da29bc53e8a4508be177c52e4a6f94f6297c2ef8a7894db3534248849305ee2892532cd4d0922124c5368a6514de17ec512ca2514e229cc2328a7694e311842318a7a94df29b417b8a659a9a124424a849314be297422f8a650be60fcc1f28435191e344c6a283430cfe04347e184e11ab129b667b829b14470fcc6474a0b892212542498a0b14da29bc5508d4d08c2117c51182fb14e12a865058cf7092212543518d1307e20f8c1f78c8f1a8a356c320810d09c60a7c21a83431f85282e67b8aa11a26282c0a28c8f007e0f8c1f78d451ab616e4086829f234e0f52505caa107122a846898abb18ca00ec183848108ba124424a84971ab23e943b986dd06fa34e404889eb153e282c5f88bef0aba02e4075842d0791282e29983071f4a1da478e809106da06548d587730dba00ec24a81f9157a2fcc8ca9107016a1f145058f79020a06fc0948fba957b02442bb91d0953f2b0405d855d157d27ae29983071f4a1da478e809106da46ac3b687e30ee61b7426f803b092a16541e391950abe091c55e89eb016e07fc0658269220e2a7c84387c293d707e405a91070f8609a47bf89eb174f035483f4abd8922125455e80b514112aee1c58aa199ee124424a84931a9a2e9c6478aa117d22aec55e846317e2475414d8ba895771254249849115422fa44b88ba7191e35340f681af205a0e341c08d591a2634e401f84df1eaa10e43b98d450dea3e0c099810b19b52a865d3842d191e35340f68aa1205a06bc2488497017e0f241c683810b2a35646898d39007e137c7aa85330ed21dcc3b68f1d0dea1f8c099855f0016117c1b64aa1974e323c6a68abb154247565d385fb092a124c1568beda38e0fd2550ccf705362a825d3cd4d092a124c0a291d5150e11845a04aa1892a124c5d3846115412aee55d849509262fb28eac491092a2d0a8e9c359239147468e886b3016e07e48e784a097db2fb42308ac095771254249845f08ca2aea413cf9b02651b660ca88268d9f1b6436751d18d663e3c8e7d0070b4547361a180eb0791472e082807e9833306463251c786263e0a62cc1051f8d30660208c1909b20c6c3b487730ed61e6439187d9238e188c8e591cd188a31646358fa78542084262cc1ed0926125c33f8f9f07de13242e485cb18c2075462e8c4d022a10e462c837b01563e9c17e51cd851a08428e5cc190082136418d877307e631ac3918211053a313a62acc551fb6311a60cc495092e0d0c1a58345183231548e4c0630675471e26c8495092e44dc62a8fdb188e13e428f834306960cec0318c18a32b14cc819c4df232917062e0864704fd28ae0369032944b28945158a269f17042c2dd8299026e3e2c13f51c5a1421472235c46b08d219a482d51c380b6085a8e0c5e50c4614aa8dfc2570449462604891888feb09243fa4d89848636226b9c297054235ca8dec4b307ad46ee264823ea3730f54004832ea36f194c22951b58986089a8d9c23d2363130411251af812202e2046c30d0226023435a51ab812246aa8d6c4f70692014c19651ab8a660daa119c535048e08ca8d4c4f921ad469e3d091a58dea04da87cc61f21f1468e0208212a34300e40198d68a33f3fe47aa5159a296084a08ac1150b860f5a3a4d1590fa11c4e13f87490e2546768ce813880ab024c02a800ca33b1bc43b78f548d931b243b9519b8ee23d028cbc17f232d46667878216a32f0d2c7e151959eaa3d442b05193a29608428c8c5b50a49463e31685e4a31b004c00d9146a297452c390518b8492083a410c5351041462621c836ca30f3d942b05185869245c2794c0bb08c63ca28c1c4f70a39460631f8524a2ff0a74108517d806a0c6c7c0807aa2f700d43b9876b0daa1f6403e82cd1f611cbe397831a845308ec1148238a2f304048bbc045031a0d74040517582ba43cc798cf31030545ce2fb8640a2e3014c03e516f807a05fc408516d899217fa8b5c04122d34244108516780a605fc03e5165811e02e28b1c771063145863d487d0a2bf41e428e515d8a6a12d283bc53f06d51d4e83b8752a0f7136c83d8f6aa2b7139414b8210a2b3123c06a81e69e6b042c14a8f34a2af00f414d817f1e6908a626080190451455633185e6865313dc1945153880a4546031833ea29f026429f836ca29b024405d514b8ee23d528a4c1010101451e0828080824f049c2ea828aa28b1c7405c51438b960a128a0c08f01751c7636c871ca27f027c11c4f35826e3cd47b5513d807a44ee09b91399e6a084289bc34509ee3ec289ac041062d44ce280833ea263297c52e845f14c944be8958210a25b1f7c2f2512b8bca44a63ef871ea24f3c34882512580c20882891c2ff0c8e1c52890c0410d8a0c52840c5d32101447e3238672841700f41054faf8bde))) (q (q (ReplayFast.packedGroup 6 0x5fc61d85f708d607c43518493092e018c0308d27058a0c845da82c9174116f602b83ef1a9a0f946a283811a7210e41c08d391a26015c1f98c8f007e0c5c3b487991e3a0474235815d07ca35140868307182a1244243849307ae12cc2de8627019e0db404b869f1a4e100c1a887ab179607f4382469f80ae0f946a28d1307e6323c01f83ef1a9a0c5c3b48799021a0f5c183877308d6189c192800d0b7e12b4259811d182a121c04b8a6104371db43f1876f0f76086c234846703ea19ac1fc421b83fa086c1fc462780ae0f946a28d1307e6323c01f83170ed21e6408683d709663c741b385c088d711ac2e0c3811a7111ae689805707e6323c1f78d4d07ca3514086843907a6000c530407f820201fa154c6cf00f5093e53b8d3884371acc356855e80af015c68940938d7a1e1c8d540578082356c2718f550ede1f7c2e085b900ae024c15085e4812704746ad85c10b72138c7aa87690f32015c08683d502ba04a41e582a90ee61b741838c1507ea024c2ef812f043634e4220824e872f3f2431b424f88ba124424384970902120c5668ab903fa1ac425080cf1f59086e53b8383070a33146ac8c65048e4502049c45d0922125408e817b0c4616e42718f550ed21e6408683d5086a181c0ae876f0fbe1dcc37a8f1d182a121c79e85e703ea191435480930c6e05fc1ae8c3a8127065440588050eca079c38a8803012a0e5c29b836a80af356c2e085b90552138c7aa876f0fbe1dcc36e8c8f00ae11ac2f340578f62323c6ad85c10b720aa42718f550ede1eec3b487991e1e1dd4183811d02f6305434f8491092a121c2498497051a0b3c2ef83f11a9a10e421d8d3914ee331410d846d035e07d402b83d517e2041c342856b0c4e054a02bc15d0c0e0f3c0c186f70f461b1c201809300ae1ad210dc11d222a124424a811d02f6188c21a83430d6207f460a8487092e0f54004810f03061bdc37e86c7101618dc3028609065e349c7ed8cad049e086a3d8cc8f1ab617042dc82a909c63d543b787df0ee61b742f0846b88d6124c24b843908c619b469c8d5914ee0e1c2a3837b198a31940458243017517061548d5b09c63d543b787df0ed21d043b9811d182a125424384931a8a0c4c7c18cdb00aa0f9c64740558b761bd4271830705321f3408585e70bca07d40ca85c104fe09f4231844302b61ec43da874f0ec61c1415a805520dd0aa66ad84e31eaa1dbc3ef87730dea1da43a08307023a305424a8493055235141898f8319b616ec1f18d4d07ce323c14c87cd021617940fa81b104fa1c0423285e68e03124424a84870926125c5f48bdf02ca440406787a50e010aa66ad84e31eaa1da43cc85b907ae043464782a908d70fc46a642a9823a356c2718f550ede16e43b4879907a20f5c0868c8f020e05743dd87730e4605ec1548071008a0844146829d02a606bc23542a989c63d543b98723042230ec2718f550ed21e642dc83d7021a323c0898107001604741e8815d0ede1eec3b986dd182a12442438493092e0a7415486690bbe282c2158bf717c207f42328183158e1bdc0e786c718ca032c05b4a0b851a323c08e817b092212542498497222611a45e581af068e054c693800f06750aa63dd87df09c6119c88a85e084f3188c21a411d823a34e413c85331a2629946a68a0b1a8a10e400182a91ab616e41eb800b000a0db4536c78306390aa65058d4514ca353408e8d390872344c13c8003022a336c5368c8f055229f2001c5330f3a1e7c3c3876f06da000c18e4a7d94da323c6898a651a9a282c6a2811d1a7210e413c853300820c743b48f1d0f320db408a809919b633142e5811b05b60a22536cd131416351413c803f021a0c743b986f5026e0a6c67b4a0b84f2344c24a849306263e0c66d83e7191e00fc0858a7d06391b060318f8884f309e45308c6485eb1b043b7427984f20bd41f28d4485eb0fbc1f98d4d023a34e421c82f5015e07b48168d13007602441858a0b092a124c24b8c8f037204342168ab502662aac37583210d6a349c025833a84f3356413c83891a9909e613c803b1a2509e66ad827914da0f9c6a24a6d9ab6344c2718f550ee61b543b487991e3a047469c809105ea282c2dc843906d20f5c08a810719b6052c0c6842d1876209c693832122e1209e0f884950d46125c7ed8339058a130c1434279991e06e427282a1227204ea08ec4950926125c53b8cc5104e351413c8c8f023a0fac1f68d1307c235346ad84c909c60dec0508c6500763d543b687e314da20861238820954313241f042799542319424a84930622209c6a28f8319b6125c13c8d590a8e0e0c1bd8d131a9a008440783e10b92356a13ccd131542319401b849509260c444138d451f06336c0858497060e09e41bd802107c217246ad8fa505322aee8d2877284f3137c1838a77198a14d45508c65006e023c24a84930622209c6a28f8319b6042c50584c109920f8400d8fa50d6e3e243b487731a4e1ad437a8327026e09e425a4aa1892a124c18888271a8a3e0c66d810b070e356468984df007e3d5453ec7730dea0a5409b4827904e0e04632482794ee209c6624a778926125c538c0ab0aa60dea413c827191e0dfc6ac8d13061a3e9435b877305a61c8c7ac828d19ee0a741478d5b19b6046c537c5cb0511209e4138a6d86fe3562413ca6d1a2600dc086830d104e) (ReplayFast.packedGroup 6 0x3f6c3348c6f183a01441a5864b0d6a3ec403e821902be1894316862b0faa060a027cc95191631f426b803b1eaa1da478e8091015e07b40ea80b706da14ec29b84b306d206cc3ba830b092a124c1a283950222013c1978bc700a60d7460e404f89ae00ec7aa8769064a013c35a411187960fd2027c16109ae00ec7aa876f0f761f7c6048495090e124c64383131f0631cc08881b70c0e013a0dbc4010f561e943828717036e126c23440b78366135c01d8f550ede1f7c3b487750616302424a8487092610e421e8c8706263e0c63985bb016e189431584b50a6e0d943e887a9049e0ff4200834500b20cb2127c491092a125c5ee8461156506ce24a849709f213dc6378fdb190102de2dd804f852e1792026c5190176015c1f384f3060e136401d804f009a34cc69e85b91eaa1da425a8495092e13e427b8ca31fb63472026c03b00ae136418383e7092a121c24b8091049e30446a581b30696207c02687690ee61dac3ba8f0f1e3a1b5436e87d906da0dac325843d016e34847ed8ca709f201448d48217222e147c28e86090af2056c315843e816f13dc0298393016d093e01d91890f063d520d9c3e7186a044e0c6810f86ba400a027c519017613cc02b83e7095e043c6998d4b012214cc29b853b1a92013c3fe8c34809f00ec26c8f550ed61f643b986d50ed21dd41f38c110922121c24b834b009e03ac2d983c906a2348402980b7865e147c03e86250c564584880404f809a00ec26c8f550ee61b74325834b0ed61f646088487016e06cc413917d0c4a18ac0278f96809b0d2c26c804d1351043e2598519017613cc01d805709b2121c7aa87690ee61dd43cc86dd0552303c69e8a6118620d2c12783d7001600240878113087615ec3258797135303b48be47978f2e0e6a325c03b036e03bc05b443b8926125c8d68a7d1789093e1a58c0f007613647aa876b0fb21da47878775095e125424384970c9610ec12791ad1a3a3f6c65180512352085c88b851f22fa1474304857902b618ac07680ef1f2d093e325834b181e00ec26c8f550ed21e643ba8773060e121c50589a9079e2994067808f049d26a6248849513522f2453ec3511a39299624a8497079e200c0068d1d00a23f6c651424f815e093a505c57b0c9600ec26c8f550ede1f7c259845f0bc2189431587150fa21f0c50581d90949298605d87fc849f15ec1c78557049d282e3ca839a8fab1bfc3ea49a9896612bc8dc4803879e0c9435a47fd86ba063424884950d461ff2334c495092e474a154c519017613cc01d805709b23d543b48799096612bc24884950d46024421c83d107ae002433482a9188206341ae87fd8c8210d2154c76b0fb21dcc39186d5007613641a588271ed61474154807d0d5e1e2e16791748cd312cc05d851909e600ec02b84d91eaa1da43cc843907ae044c1e88161020e002478e809106d2045429f876b0fb21dbc3dd87df0ee61b7429884af0f161ff42f2829d1006209c6128c230cd20b6c008823e904f1364530480380ae1a8c249842d0c8230a41a58bcc8ffb13647aa876f0f761dcc39186d50c5a1ff40bd8c29069601f23fec62b0c5a188c2488495086a0f043fe84670bbe3daa3fec343090e124c88a89a9019607fc252807d0f86301c363478b8122124424a8071008a06343c586698bc21794334828d02a606bc05b84690f6b032c826478b8c46282a279c0571a0e346c279862d19c9199e24a849709f213dc27acc9f1fb6340a154c1b701de0aa405b44f39a360f9c68585b900ae135c60684870f6a13cc25784f51e261ff227ac5e5053a3392279c4390b72135c18591890f121e2c3ef879f0e2217841e883d709e613d427b86670cd2058483347b59a360f9c68584390d4619041a18491092a124c24b8be117d610d4190814b027e340c5858ce5104e0a4c668443f887e10f47cb47b1892a125c65a8fdb1a5d146605d80571aaa1ed468784d71eaa1dac3ec87b11006188c2158519186e29861a5851e8a33343c24884970a321654511c105079114663d88519068a348c0318084900702ec02b8d550f6a343c26b8f550ed61f64401862d19e5200e02b8d0f10061ec426b851e94170d7421a4803892212541a1834b086a063461b47b58076343a3d8c495092e13e427b8ca91fb6348a2e0c5490ae515063599010849f0e6c3ca8540817702bc02b81ed07e6322c64281d50176324c2e087b118fa136401d8f55049e1da23d8c28d09b600e43b287210ee23d5463e476589b600e410945c187e6322c64280bb0b82324a313c42b07911706276867f0486297c638411588720452127c67f0f323c7417e83e5190e10e48c481150a7e31cc08ec2db18e102ee048805709aa14cc63e803b1eaa1da43b9876d1e3a1b743f1836d049202447944057817604746328057048609246628d590a9213b433f8a5c8177015c51180bb023a319402b81b90c4d02ee68984e7023a319401d824f01763d52127c3ef00ad02ee08e87651a9a323c6898c6500761dcc36e85c101763314048824e8ecb0fcc02b46cf89ce468a34fc0131f71189e1f78d4c8b8304746328d13007606e42dec243228111ae1239141214a0c7208ec05707ca0fbc6a28d4d023a11ac21c85c0823b015c1f98c8f023a05ec2de834319ee05fc61d8043229111ae02b83f3191e0474248849502f616f41a1843519ee)) (q (ReplayFast.packedGroup 6 0x10f465841b5805a327c1a2804109b20c6c3b687e30ee61b7437a87690f323c7402a8ca70e02302c24382790b7a328c21c83d307ae12cc2df836d06ce025c1c68cb1043604cc0da83f90b3219ac2af45bd80aa329c64f8041005a0d1426c831b0ed23c743cc87730dba0e0413cc701188e06e413c8ca314ee16f464b4279887246f48c44055993e09e41a1802d06121364020831b0ede1f7c3b986f50ed21d0424a849306263e0c64c83cb0e02302c24383e307ca32a465a82990b76015213cc02d193e13640208345193e125424983131f063264380849107ca32d414c85bb1f863f840bd82788e031254249810d0216329c8e38c988c9705ec04046038042004c061457b853633920d8c03122cd01563e68fe11f86179c13e81b1036a01542328700805b14442bd80b9005a0f9c32545198a6214cc2208ca2805b0c3427a857b0a22013428c80b9005a180c0198495092e207c08887730e46057c38b8fdb1a5609140e78cbf02063efa38bc5110af602e40268519008e32c41228c970206073c04444f5892a125c27a457b8f52043408587170c9617542bd47a9805a180c8ab853a8d77136c14d9157001245ba016c35d020a19a465080610d7613042488493092e0f242ca85b3010634ac008802d00860dec28c8d031a3a09248ca47978906075238bc4950926041c08683e10c951c4633f85728d97073c85446c1807a3e9a35dc53b0a221b0435d829d0d9602e2387c4db0dd91b0626d86c11a061bb602091928db7010c07f80828d970fcc3d846bb853614ea2bdc495092e15ea0d9c4f709f2144429d86bb0f620fa427b84f90a760a6c0d946bb853a06ca333d1290421192636686ec8c4b00f409b457b99a63f6c64c41b389f213dc29d862514ae06cc301857b0c960434324464b892a125c6538fdb1a4115ee2bd862b8a220fa22bdc4f909ee14ec35185110f6219043168b0b0c5602e40a5857a8c5713e427b853b0f6218b435185110c8206cc3018491092a04a4018817f1f7610d4324834300121aec03e41b38c5606cc01e84a90cce452c01e84a9042118ae0c6857a8c4b13e427b853b0c4a06cc3158ca103e21a8c16184f11f6e18940d984f709f214ec3158cd30216180c324c4a9232e199a315c4f9095213c424a84971fb60ce43348c9918420d0c085817f1f86199a312c1f10d460b0c27c84f7095213c42bd817b031a180c01982110e421b4c3128ca10c560d2c333462b80fa012c1134625892a125c19c8f890686012c03e4603892a125c6178fdb184115ee1f9851109f213dc29d84a90962124424a86a30f62190431684350686199c0208fe08a77125424b8ce91fb6326a28cc495092e3152279cf0f0d95126e04f823c887f125424b91c887d30fcc05c411d80a22042088c04d071a0fa205cc04d188a02e41c68c928173015c088811d18fa044426d8041212202e208ec43f02391106249849701420dea21fc5330a6a321453b8c708223044463e411d80ae1254249811d190e0c4c7c18c7318fa136c18a87730e460104108828f18f104760268c4500ae31f408e838119090476020830d09b606cc18d87690ee612d439185b70b8631cc21f80130512057c122811c887f0e2c26d81b300820c6c3b4876b0fb21dcc3918f1d0926322c21c836d0116083c28e8b2b0aba0f045a782fb018510f626a915c87fb0ff456843e99832314a1c9d0a11f610cb633685e085530b14860404d809a015c154839309b629dc19683e90072083c39087710636345a21dc02102a50fa61a18a1f1a560d1468b411182220d1464043938726013453b82a9065a00e402b84db07d206bc21d43e98726013453b82a9065a00e402b84db07d210ee8a086db0e42462a1f4c04d05520fa41c943fd97f6118460043e980ae0df429a8a77065a00e426d8491092e0ff42b085650b2a0fa4687820f0e421b6c3b89165239a0c6a1fec03909b61fa4391918a87d312442498463152e2e221c9c04d055229dc02b8cc70072136c65e914b0072136c8c5432d8492090c66342a986fe0132127c1f7216506de1a5831882c313e4028821682bf136c10740d3808a472a027c34b22f5013602683f1009d02e61468f6a816f152411f4059a14a0c6a027c04d190a013c63e803b00ae13641a2831b0ed20c2c0d98389192614cc2408483017231cc52b8c870076015c26c834506361da478e8091192614cc1b6844103661dcc36e91ab0616302405b88030076015c26c834506361da478e91ab072a1dcc36e877501221254243832f13d6014c02c8a9f03ee1c3c07b40b9896a170c2dd8c8707d2325205bc2490171013e63e8c850076015c26c8f550ed61f643b48f1d0ee23204088804d009e125c24a8fdb18de024418581b31812121c05b871106d6192428f851d0d5e15dc0694111892a125c1a1834b0676018c60e40d38ed61f643b48f0f0a3e180c3e88795073a034c06a8216817702d45c1404f809e015a05bc5330712324a027c497092a32047ed8c6f036630242438669183a31f402783ef1929013e26b8051005e02441a5831b0ed21dac7878f1d0fb2086410b836d06d2147c28e860901aa15e429d862b20d20e72026c0af00ae12540f68487092e02ec0268c8b190a30240ea8c950616024426b8c7d00763d543b487730ed63c3c78e86d50dba1f640d980b706da14dc29d804f1902) (ReplayFast.packedGroup 6 0x3540b28790a2bb19140ca867122b31c340df42d58c8e0b5284dd09b223d43ae2ef90ea8f230c843068790a297056c356905aa18301e48604f319e6218ca8a4c2db047544ee3738760a2731ac42524fed8042006c074449f9fda127a163c177058d44c61f1838ea24704bc86784650f8e1f1437d8f79030207743d446758d62177c33a510394ca29f41a48d728ceb119433a90ce9847177c6114fd19fa2128287dc1fd03f6273a7bdcf7b094143de3588b56a1d719bc3478632a1b70bcc17c82888f231e441ce50c182ba42ac7b1cf63030942ce09483f4a157057485246cd82b60aca35cc07b0d9a1ae215ac6b10569429619090a18c0e100a15ac1fd0569424635984a4a11b1acc24e501383ea404c0c1475383c60e7215ac7530569421e0208f54a0ff045c0bc50698c120b3431b5067a156060a830c5fd09dd417609181f2a0b3199438a504f87b210d2817c4fb0661408e08683d4a01f00cc604834900a63da27f8c17705893fa68cc87189ddf006c0404dc39b863b7c1a38eee9fc307fc2528f0d01e13f2627d91c29f03048c7c04fb9890640b238ec03922ca1c741074fb7832a42c48664d739ae635fc14a8d949f5b3e2422c41c585b60ab20e1c1c303ae07127d3c1dd037d308e23290cf1fe6308a7d2c465219e3dec0e244a38d5a128a799c483071d36de1ad83c89ab702746ad4dad946e04bc5414c198d620e5a392c4770d091af60368224873718247998c18833701448be413189f20584392851c821336dc6e283451b5901ce2ef86a90196123c0fd86331016201437e879503ce448c38a8183030a0e6c08480970c8a04bc098807303361af27c4c1ab03460bf27c1c06b08120cfa7c0c2dd05113d460ad905c9ab3145c3048d589e6f1aa42ef86329e6b18240ad8f969e531ac478ac1fd0949298e0078a629da70b3c56b4d5b8396030a669c04719a535660fe83968e633d4418e42178e62085a6a6c3a500da0cf2656c01119593516029917c8efb0c8480784030f461df23c0c7810949033e06787fa9a7b0b8411f4d398642100a699c18303ba06ea695c11b050d349e56c8ae9059a28b268ec34906963b4a689c4270c4d33de1ae84a70791336e2ef8eca99ab19347f84cd3839e054c01080c2998f04841f04397872e1292662cf81063132fe7e484a49963201c3f8459b8fe6166a656c0190101329e031833c994716ec085827e9943471418d46c98d92058264dc10b0e01325e00c823c991f0c1c78a4c8583fa436a632c1fb209d20ae2a5882a98ab135c8c7432d89ba0cb2623c03f1ea930ee22f90f6986300f479a4c2f853645ba611c6ab21f530860fc9102983307ec846487b83f221ea3eac4610fa9305607f90dc982300e48c543d7807a0f5a388c4ed0e21192e26c864a981f00ec7aa4c0d89064162605c48120452f261238bc8981300cc0af4c07808246825f9c47921d52fae23b902e97c311e48304bcd860e3e920dbc4d9036d200e27388029793023c29a8230810b018c1ac8084978b13645dac04104212ea6275863f06c23f3a27fc4fd09fe1a9a566c503237d0ace30482b295831284862839c957f131425e8524957b01ac19d4ab383d2075254fc50506792a5e03381f294fb29f414b82951c9929f671582a11d5929965328eb1054238b2532c297052a3962530d0810511287e24b80dd03e521ee23084a090f321e443d84d294171ee43ce49eb8b12134a4d4c55d0d56168240fc0cb0aee0e72408c5950791200e02091588ffb027c11f47e98d3a1a123eac1950e2d1ea60fc81be8e2f07e40e047138d6243ca380c5bb04f919ae248849317962aac2328bce82b31ac40fe81592201192e1a28fe88c571e641ea45c9821a042c66a4519892a124c2e483e08223043489e40558a220fa408884db07ca342c086805518a614642bd855e8b7f172c2ff455f807a3cdc1084055822201541c68d1680ab044426d83e51a1601540168309036618ac086803d0abe083c38c85bf197a19ac62983811a0e026435a804b00a630b4021857b06ba0404325913a8cd704440d9802d0612015426d862b007a0f94685855f041e1c847d0810d0af6146409c45bf807a0f94685855f041e1c6453b8d070a6612d42e18cd1054e33942dec29b15ad157e0868249048a314c65e809f04ae1f0411c853105a60b6c66885c3052a1c4a28cc1b907de343a088c51107d20444016834509b200fc18d87730e460f5a220c25705b640f4260823a82230444016834509b206cc0208c4f06361dcc3b587230fb2462c7a4851d19f632e42ca843d89da152438843d785360842088c51107d20f5c088803f005a0d1426c831b0ed61f640d9851f0a3a188c2ca83f9005a0d1426c803f06361dcc3918211053633ea1fcc4ed1f3e19fc264857287af14441f4828d005a0d1426c803f22d101fe021807e843712d42988440836b1ac480f407f80c201fa088c02d068a136402a851107e602e401f831b0ee61c8c108820f05360a541228ccd19720b6c04f82570471015628880550172013462383e7194e136c0168309036606d465a85b9193e0d14020831b0ed212d428c8111196106d628883e900ab015465881b5071232a202ac055194e00b464f83450082136418d8769036a32a41f78cb50b72086c6518309036614cc25a427985b60bf210dc02d061206cc53b8383192e)))) (q (q (q (ReplayFast.packedGroup 6 0x85c1184805841e201438c84af1e3208c2402cfe9041d1d365208a8d025e2c2216bc2cb04e6182432382d7100a3cda16bc74d0eb20b5a7b3c4651ecd4a4633786910b394a3e2fa85ed09a535966b282971ae14a361538f4ea517140419c528583524a12944c3d908a94a1e9318d08817702ec50250b1a16219c2942c1a5005546f61bb91bc87370b341cd445b8356116a32bc6570cb6134a941c4e3181d4a063918c10a4ff095c35e527d837249ee3c492798f7611a293bc5450a8e114a93ac3e31a9d49ce2d486a6a2a70d648a9453f891e122c04c853f06dd49c614f8c54a4c3499c9309268991f49ac6844be986521dd46474bc7891612342448bc7084a2fa25e1c48f091a12245e1842517b94996247848b24c949be1f58c5aa4db0934137526b8b72122c24683d09417122c24685b924d2282c1e85269891612249344ff9891612342dc8ff9063949a633684669ff33fe41e85267891e122c29983668653123c2468328a4cb02441b452638916123408683d2a4c33c743db525f80a60caa1b6c53306d9435e017807a809f13e40288769009e3c3c86b5097a122425c201525d8c2a1a9a92bc06d24ad496e30986409d070a8414b8e289cff39fc74183491b05379e14b8de6a4b3270403c8a30a4af143419e525596fa2d842ef8b7aa1a70b8c8695253898212e429545d18ba2173435352518b8e1714353524f83ee02d40e043dd8cae0f727c8c1f71f2149360a0814d01c5400606a90008c6f1eac34a8636a49713a429252498c22183c26950d58a921ff2850c15d2141148e0fd90d48a43148429152478d664412291c5231eed49161aa9226a4871abc88287c70f92201c3f9862f0d2a168a920c40f00d60cfa91fc54706f548f619c91d124771424353523989fe149291bc517161148d61008264a4673ed4132523180ce0cea658c5170af232c488e47398af2095439c87ab8d5e1eaa917c8ef122224ec8068958a45715dc35785170b461fc43fb87a5245548b63b89134a4571e543a95197898e465a476c8ed11de00aa914c4b7098215ca658ccb10b45489e0318082a44b07dc05a8fb6a44715142b951eb8be619028c0c6af23d5015602a80568277139c08841358276001409a4ea5821a042c75244fd89fa4602910cbf51802118c564521f96aa118c54546cd859a1b32822c57f208948760198f6a982313846084ff18c3e3fc235ec50d0d792fce32d8bf29e470c3c7914277861a09da0abc15b02ad37b66fa8ded068a37aa8e7d1cf21212a7e1d28a9ea4371ac4250490583fa24126ecc249048a37626c4cd891c2148660318a9ea42f13f42c9520780c2481a3dcc7b90ed945ae273916aa42b1abc8ba45078a0e088a804c6b320121682909c2451cf13da626d834900a63da273dcdf7048639ea908cad915ca28b48788ae89ac709246b1520f8a0a0e942c9520d9ace0d2c6f54d6d83f207f450d4d6b9ad60d146b64ef186960d1c7785077813241da905c6cf20a244d2904c4db09c2139c76f52078a0e0892902c50704be08926c8c5b90b76364272ece67048a3972901c5bb0bcd48062dc85e69d2b13a42944d63848a358a6c4c2431d2935be6c48d6e9ed300cc7b48210a3ff00fc7c351fd807a35da8fdc4e1042147e601a81b720a23daa8fbc2451b0147d61228e6ea39f1acc8e751f3a18a420a8f8c2491d8d2ede0ca8193176d464e1669192a3df1acc0fe9010a3db08b45d351eba122145c8e747ab8a2e168a3b1c7630f551ea60ca84610f5147a62739120a11b4234803d0070b3d38161a38e048e3b090c38e43db87b610d28f3c645032a118c2215159a2b219ca7add0cf1eb641ba8f2c4ed0b7d32fe3588cbf0e25478e0f481ef015a3c1a16bc2b303ba0b5a8f0c1a3205901ce167860702ba01ca8efcf3921f1477602d82189ec31aa47b0477d80f2145c303815d0ef93c0624686071f2d1d46780906e8e7b1cf43a843978d62181c1cb46658e2a1994317502f80b640ba8edc0430101299e322864714cd2b063568ac09a6707d40978d32a0f341e4106509b868a460a3c0c46521350d363c0834ca3b30bfc66a51d78b960a1a8eac2cf2181474628283389df312dc77c4fa583f23e9277cc4b90b253bb626f917c9dbb3b7477c83451dd9473628b8dbf1dd33ba41a38ed89ea7027404d81f28d4b1a948d191671ea5472e007801101d11d4e30383210ea6100a8e2c54d0479470e05381f2a37f401c84651bd88e2114a780cf01223d469e00c833c99ab122466a887a8e1b191423181950e194696230819510513dee189910f130d30862328f7b1841468e2a6823a9a9b14146a651998642466425251a189fa14a28ccd0c52089465e00e833ca32b130c26485928e1b06fc3868fb2a327056c3048f30a31f0b0c160817304493e9e356812f08ca3e9a860c6a903f243021eec3dd06e2114a8c5c04702a545ee2a18572a2d3080410282c09f4f07d425087c70f8a1bec7bc8fa70305430623285df22d21282857d10d032642ba4f5c58d13d53fae0fd90c0920b3fac0c048f582ca34e2474c313061e23d487c88e89207219c43484d291fb240c48284d28d1323ec47e84d28c73145c57346358c721a2431a4ee585de2b6a6d7cdaf1dca0d2c766516f88ee11628b4c7c70f8a201c3f586330d1e3eca8b3c0a3047945860f48412893f07f40ad849e8f23) (ReplayFast.packedGroup 6 0x15dc2bc92bb92c61a2c48b52b9890a245a95bc483090222ba95ac76903b121ae242886aa56739f41218df8a15f07dc85752b1860612144854f9b9f360c5a957c26b010507b60f686a6a55b0104273919f02292ed62738bb4a25744ac5da52ab8c2a0b02954cf0f23b94a9e78e8769181d4a969029246a547007c00b8f4c8d8b139c362529f81964a7c490868b12154a8621385fe9aab35542428fd89e7f3cfc229529f8192035442083b712414a7601984e1230e083a94dc8cf0642232a94cc4df06313316662807ca46b10e48a751dd89f647728e9c93921f225e2870c8e11172236441288b4a183238445e88bf11ba0b2c8604edd83fe03d24cdc1ff21c21282479d23511e622ba4b3c99b1256262c4cb888523aa22aa313c2cf11b912161338626817f0c4405f8485071d189e31389670906223a6a8c1ff2011259e3138edd116a09a441c80b503ee11743458311062635444b380cb01ea1b847bc924f038206544a4845b1301354641c868b11964a4c470492d925a248c355855d1aa13b76313826908fa20e422e868b11aa22d405a88d91f1e1f24372909311951c2638487d49db30c3c189815b02ba24dc760d0f912e123be42190f91099189e41c88ef05f6189a6b2c99b12d6267444589790efa2562313c269099e12f418982f70c4e17fc1fa81cf1ac9189e345842704d2189a477c025002e030c47748f391e6264a44bc89721f2227a477c26911dd379e05a90e491df23bc6b2d1d3097a132c2b948f388c2261a477d1d30d164a5c2b78557099e00a433f82f921b6223c0fb88ef016a22f44798de71c1d23ce46c80b503ee23cc1de8d65211e23526b2c96308c2257a479c01f002e020c6b288cb019603d436f86e70f1e1fdc40f859f0692231a477c4cf005212f426584c5002e0c4c479890111f2239c2bb88ef08c21a241fa842902a523be48084cf003e12f426584c5002e0c3c8048689077a020c29488ef1db23b7414e8ec0a52f0c4418991b6a52b15dc2a05293819615dc8325235a46a118c232897ca46b229c22f88a2a433073c1fa52058f921b948494dbb887236ea8efc3110626194c23b8452a36311e48d8468b8b22477a305c3210d16182a8efc30f0622039c1d54ec19d820d2c6ce51d386220e3a8e1c22d233546c60d190b89db30c3c76c8da71da30d24768519ba12641245d34f2581ce3c920b9c61505860b040f88173240a1a9a7eec61505823f748c750f3832607e4358887b0f8e1f0c3e288070eb23de47b881bf05220a64879518b802600440e681aca2db3e241728f98a2a30e9c8e55139880a0fd2890c5090c3e45421a6c6b30a2e0d3287acb1905ae2cca83fc1f908c23f4283ec46503f23fda82ec0a906f5415e284861322a1112e22583f4a0a7161490c50158a8615143534fe982b60b3487a4fe7897245b22f8c29b22d517ae2f585f109a53ede5ab82cf16113d8e0e7918a9e6f136427c8ca09df705747b190a09ddb07fc89c41359fce04d2741cadd137e01e451642c78c3e0b1a1c9c34b072606da700c39f24ad154e0558553047937662da852c9aab185481f41c1832607026a8c4631f6d34de8ef8f4e9a471c843b88c0e9a1f130c25d852a8c2f125430b43dfa1020a2a0d2c1a507be1152679c25d0449336616e828a83b3139c60740f984ae46c43e040f381e6076407c47af8602056c382444589421ebc2224cc3842a3fc2654d2290a4d304e11c823b0042304a64bc2230442130464b4c8b8472028c8e14c618d6641f49234c3783ee415a609c4c109920a248c74acda0fe07ca53bce831d520a54724480589be13642718efa8f23130425c85248e8f080c91a469982de41742b2c615058512a66ec8e8504863802243c4e1230e30420bec57f0f21025e29a8564812b343c04a8097186d02562738041012a05f402b820f0e421dc418d8343068a10fc691417d82fa124424b810106be3cda0becd0f18c200e404a84e70d31025e04a84e719e6448204ac7471a1e0c1c02084e719b23fa461b8a771a6e201404a8c611aaa013404884a906322b3480a4095900a29dc69b8fe9186e336468784e700820c1c3a38c13090e02bc1c68d5106321da43b986d5159a040c8b5807d1dda0a340bd81fb19a6322c254817d0d6a025c04a90de959b012c0288055159a32a253bca77198609141218d51070e31827f4c4971fd2348c24a91d29fd31d1c7f4805500ae06cc66c8d0f09ce44d43b4876b1e1e1f647e4851d049a1654082826e9fd30d7c24884971aaa31840808f378b6a0f226aac74709d609241218d51198619fc2d785c099b3343c3a3834319e630dc21f8cd91a4631841a2824900ae354431f85af21dd33ce1a18495092e0d2c1a380572516348a66ccd0f0686124424b843f0202348c1e483450b6a015a3a3c747100b330c12282431e6d1d1e6aa84e519e600f4150874718c2343c8298c0e8e8f027c67981291a1e1d1c66c8a5707e91d1e6798d55054200f4254880509ca1d1c6a8905306391d1e15080b705a609fc8cd874699e7355494980571fd215242728d410cc60e346308d0f252a0a746795295900a0bd4607466789ca199c9004fe9991635441248fe8a527322c288804d1fd3318404f81cf020642a279bcc61071a35426a0c4e90b6215ca254c10d021612a2402c5bb0b7212a666c8a571a81085e40284ab0952)) (q (ReplayFast.packedGroup 6 0x121411e831105fa116c35c85730e921454443886d0bbe3b2c14d8e5a8a2b145426784bd0bfe16743894749899e12f406685ff0626005c0b1802902a60fd42ae847b12cd16763a492b1121624ac44a89230af207d42458645219a24b4409881b015e1c543f98e7b0c5216723a4c2cf19b51c4e28a8b0b115a260c4cb81f5025e19140ca86ef8aba456235cc52b004a132c242823d02c612f400b80cd099e17fc13680c310ca189c35c88dc8c4f189c45e46b9a566177c45e45a7816a06d2295c4bd019a058c26785ff0a56169c1888f328b4f133c25e80cd0bfe132c8d882f10cc2121400f8025062615cc24183c307620fd40e483bf0b4e0f1c21a80e9092a07cc20586a68a570c4c0e9921882c71c4c3a48485019a133c25e85ff085210b429586ef07e21ae418883131fb2237481f869b117a235422985df02c51d2606684cf097a17fc0a2842d0a561c4c377c4cf00520c3c39682870ddd1c4e21692a28a5712f4262852a8ddf22f488188c68d73223c86088d482c7234485e888e819b033421481628c0b08b47ad416382c623821ccc57f2331058e46a80cd0836052c35681632362233c46e88d10c0e191422f842d0732231c46786070c0a1ae43e1849c8d73231c467801f002e1e3c3d183b311964a6c3a990450aee22e495788d88c0b122418783110e5a22fc24e83010f8e1f0c3d2871511ea15d406e88ca8733231c3568489003e005c1878311010620e43969105117e1f0c180860b0e2a232c2ba90470755058e44788b5019a052c46a81630c0a234423286ad03f212843e28f79032a493c17783988c0b0c4c23883f482c711940fc8311062617641f790bf0c86191422988d0819b0334302816305ee229a302c3c5084a058c20a860505ee218444d8835113e06fc339c3af113918ae1d788768c0b058c17b88ac8a2b1aac354899681e31b7c0784413891a122c4b6439b8a2e0e6a0f3c30f0626079c1ea832108261454315807910b2181442d462b861e0c4c44388850c0b145c8e684391dcd145618783131b6610e46d8441390a2260443e877d13050f5626784bd09961314187831310f225dc426897512da01e428b8dbb2399079e26784bd0996131418881e7064221e44bb884d12ea01e428b8db883cf0c3c1888dae837f01e406581fb02ba429480d87a682c703340b18993078a217c1e183bd075e10546b24163819a058c440898f03ce215424289170766258c06a857f037d079e0de81bf257a262c1d889630afe4ae20dfc6a903ea3b6495f830f06220c4c0df897d08e242e4229819103d21a6c32184131e0225c20dfc6a903ea3b6495f830f0626122c322819503ce3cd43e889370c0e3b020dec0cb01924aea0b1c1af004a005c0b183c50185058e25e84cb02c60f0c2b941638622034623d838e819b058c06680d1122606f446884650d5a07e425087c51ef20c4c23883f5217204a40c881be8733119435681f909421f143f586450ce6065461087c30eb243a4123906f108e0f1c4a441bd832a191423286ad03f212843e287eb037a30841248672837b121423286450d5a06541ea839908ca1ab40fc84a10f9612240de4443861e0c4c49990f912b90c9e187831311dd06f6242883d037a0c9a1eac4cf097a132c26288fc873307e425087cf0912238c18180c910521ebc0ae88e8864f09b448041bd91c60c0c2bc92c90fa1058e06680d108ca1ab40fc84a10f8a3de43e187ad12260a34193887d0c8a06547b981bd088620c43d4888708ca1ab40fc84a10f8a1fac6108673006e02440b183c70aba2212193c3110626116c238887107ea064c09481be82c7119435681f909421f143f581af060a043409b92c30ce63c9c37586ef0bb614cc3cc84b50d6a1f8c1ea860502c60c9c84b8f56837b119435681f909421f147bc8195249e21a2068c913111e0c4c0a7848307e9033606692b706220c4c06881950326261c22d894c81a3222c0fe899d0d62033422e84a10f8e201c3a786fb0f860a34187831301a204ac0de83f721f2105c49c8959059a1b347f490690a2a1c4c2dd83490696179c767862b0ff506f644588f303fa12642448435037a121448c41bd86061b1c06480d5258103460fe86b108ba3f42066c88b11e6267435881fd122612642448305061e0c4c1fa8129029e22bc79487c70f8a1bec3d28f7912860e640de874903060604166802f090a24e448c90f9060625e421a91a522020d0c06680c901a20f3c35c48f3861e0c4c0ae815b23a51d264a1830f06220c4c4c38f7b2172114c4a681e903d61a6c321869d05fe104c1d5848512f225ac3a48918873322bc4a18f290f8e1e943e186b1093212241878311062611844798f7b2172114c4a681e903d61a6c321869d05fe104c1d5897912d6181c8508c8507321c524a1c191032a42e44c3491392262382389c6b1061e0c4c31987130c12474a489c48505ee0fbc24c831106264b1422988f30bb2250a486c30f0626243487c8912a58b126496390b911e64b12964c6070c1223a2963c69d0c861a6c3568489061e0c44189819103d207ac20983ab258a119443088ad1126227c44e81fd06061d260ae86070e914b1632185d925851d262bf874892870c4418992c30c86191c322845305de250a961cf67217e07f443052c190be0edc4b5505f815e417a06ec0dd07554afe18192b8a57b) (ReplayFast.packedGroup 6 0x22f2012c0bf10ca121445e80170b2a03341378025099608f425e84c5086614a410382f905de15cc9178103020a12a415183b8822b138c18d40bf819a10bc43288b5002e081c242826b03fa42443e387c30f8a1f243e786fb1efe3de43f986b304da078c0ee81e502b6057408a890d08de20941299011064e23cc12385571a6602fc0b1426d83fa081c888812f20b60334136842b07a909b60fe81031172005c84887c90fe622d41888579104a40442ab92b7071d09ae1cd88d480531acc889401f86923ad200bc029003e005c46c826d04d6020c18788c684d70efc46c4029819a10bc066842b082600a41e389568053033401488d9077609ac46588bf117205f420c88ce882721941eac8c700f220e2187c207061e365c6cc83450b6a367a189cd99068a367a151c207061e06f61a3834b1d7900a6066848505461854187831321f2133c01484c50622463c86d88d904da16d432082a710ca233c4708289117a123422d82f111a206f444743b9a3ee3682151cd55019909061d583c8840f081c432842f0199081e1cd82a3019a133c01484c504820a241038615090a463a120c2410b2a23540fe90910f921fcc24283b785f24382120c24104da2362120c24108560332120c0250546132c2428241003e005c0bd8081061e09bc4618839118e22e445a8079045a36146c183450b6a361a1cdc42701990e5e6b18d6e86470d2c74443058c2a0b12151c2f1111e0c4c188845b061e121417982f105de081c87c841303ea0a8c097830511a206540de88f31232242442f8303019202d43638703037506f60fa80cd032a118c86887031ef21f1483881bd084e3b620dec0cd084e06f2182c26d11c2234446c88b508c619140ca86ab0ddd0a8e17788bc840f22fc16488bc83cf00d466241bf8d6212720b1c489061e0c4c64287af112d0566357839a822b15dc2bc84430d16243206ecda71b660d146df40cf86460f3c7ce40cd91ba033c066841b119d033606e88d5019a05640b18865082e06fc1e38f290f8e201c187831321f21ac40f3815b059a444c09486090c66176408a41e7925e01e442141bf819a037446a830f0626056487c816310ca43c41e383b110861ac41888933090215bc1c780cb015e3f820b1c163061e0c4c0ac90f901ba235435888bf10ca231c46c82cd1ab1058e20b815981ba235406780cd099e12f426584c510f2056421a897503fa1ac479487c90dca1fcc188848107820eb4426895d019603d482f90fe82b303741df843481bb0f0c26584c5019e10a425e84cf082a21e4212895112ea145c06e801f002e0f1404040dd819a10a4212847d082a254455f91df078a0c4442683d500f236e2067c0cf085223540ac83430d62037406680cf0852477c01280170622058c0df91050f921b94240852b01860e3c2b783c90d16079c455846f1125079e0ff80b520e612140da8914837f037441c416381ba20f43588159220a1f243f980cd062212040df8163071d06fe2ab856f223624020b1c0dd004a005c29580c282b303740668029003e009400b8159109212044768eed0f921b940ff8311090a2444839846f015e17fc4ab4159885a033a06ec0dd019e10a446a40dd819e03340df81e70d62181c06691df090a0bcc0ac82fb01ba248c44a891b1216058c66a40dd82b21ac4303848d040e228c448889911260664326822d05b21d6c3e985750afe037444e42078d6207e41038209122a0e641d9895e84131184879420783f2243c1cc83b3127d079e0df842d23be24744a982fb1136118487982f3127506fe18985fb0296045206ec30f06220372067c3f7019a14ac06781e7110206fc1e08434837f218441881bf099e12f426584c5041106fe41891df10fa21840df87c90dca07e4839886a83cf0fdc06780cd08fa079a0dfc6b110f506f645392bf10aa06540de86c6819f033417c80ce82b30bfc181890e822b12041fa40cf82ba14ac08a83f7019a477c01480172562054c44a80cf124621040df8927086a1ac494f91a4819f045429580170052054c44a860702ba07d40df83f7086a249c0ac86b1256203343318305076e24843138673054632fc1cb812d025611cc2dc84d71246179c06791a4837f0334189847d07ea10942ec891d037e0f1442041bf837e248434583b91216081c495452b85f60332151c15d06261ac40fe8cbf222217648594115822a21920f3c42510e64a5c00f8017078a0f0c0408abf03ce18aa104c0b51205045606682fb0229081e3578cb0822b0574167828d0c0e0334014801702a614ac339811503ea167445341158c0e0b3c0ae828d002e00a40a98673099612f426784c50626060c37b86f90dfa1e8c3a5880b2202428424083f50bb245d431a86af0e26045434483c31201045600f80170412081c151811506860d241a291471aed045618891830fae1f743cc8771022a0c6c721471389ee39141a286b989b20104650467386261ac40fe8f310306176437d83f50f8e117490d45ff8ade0e3a2cec425078a226c41a8feb0ce514ae097888e8a2b387414b8e24819b0334470446f83fe31820b1c5790afe24ac1dd8920819b03340b184cf097a17fc01484cb098a005c189852b02a60fd428a88e710d223f444891d503ea04bc344870d08de23e228ac4cf097a03342ff8313002e058c014852b02a60fd422e80250996))) (q (q (ReplayFast.packedGroup 6 0x6da266d1c719e112fe065857720411216271912a88e715246a0444b9ee242b4800402d80a200b2223c0190105110e0ae911287ab07f41678cbe876f0a846a5439b864e325414b8c72864f0a8414a8ce0864316e42dd8d0b05eb295c66842d7890217cc7e240f183f603c2163c447089509de1508dcc84e738541218e9884a715ac2b8875281cb038407286be84a3046c7b141dd89c619b417a831c832f2a942318baa81eb094c348906a80e702d4871402f9bf20a5c6f140278542389a00ac47307620052012c6b30b4500760fb870c802b0e6c0cb8073005e0074188801511f6251445280b5004a0bcc0fb907312f6264437081950886008e7bc924e802b008c01780150186065c0398027111a07fc18880f503ba02d483986df0dc21b943c78f790f92433c128893d12962504841836304e611742ff42738ca61c5c0c8916e84a30094179898483bb23ac01288f681eb06540ee88eb05e60bbc48380f511c907760ff8311016a1c24839419780e600bc00e883310a62114012884f032a0bcc177885d107e03d635690bd054241fa039c073005e007418888331096214c41d81f9032608b45d3873f0e761f2c3ad906b0d0e1292039c02f003a0c44039896111f6229411681f7016a2e9c824907280e700bc46488b1062208b48cd80b5111900be17d88df05ee0bc4013801d06220c0c1028201064200bc4b0882d11f62514492857f045a2e9c39d875b05aa09cc49a82c7073a0edc4b7887f00e62632017c2f705e2230435681ff06220324323832711e2247c11683bf129e0b5c4ad84a50f8e1f0c3e487a51efe1d64372825304a20b6416a80f501ee1a540ee8199032e00bc028827708010b5e356820504020b1c49882d71ea225a42118874864f0c44193873f090a2e9a193c6ad04950c86188884b10a620ec42286ad0c8e08b45d3873f0e761f2c3ad906b03ae1292013c01d10ae009c454831112ca262417d89990d5a0bc447f8947045a2e9c39f824b8f964412013c857003a26244b2802713320c4417988ff128e02d48e14027a1ca02d447f401d803a0f0c4b280271332215c45481f70622092c190897f004a251c323819311fe02d4835913b20e50c8642b88a9032a1914231831105de23fc4a380b520d61c2c3b0424b90ae24a44cc83110afe20bc1818427085210544ca888300e625ca013c3c310ae007445481f712ca0c4447f80b520e61b7c7bf8ba7045a0bcc4a3401d804e14441e188ff10ae10a44418205003a12fc26684c70406005417d82f70ae60c8449483bd067a2554040910300f2073c1cb4027803a12fc266801508520f0c441885711fe009c17d8573077a451c4aa8079064d009e01380af0622092c42b896505e2251c116919b174e262439f84290dce220c0fd9072849702bc013831105e20bec125885d201a2112125c2fb05e20c4412581ff03f60f542148991201a25121eac31111124034437424b862241cc82586e712961fdc4124027839e02bc1028027003a008c00a88ff107623c41ea88fb05ee0bec21483bd11ca0c84433824b11da01e46b9480b89d215ca3fdc06b152d1f4e23192248fa31cdc0ea47af81ca00aa3d4c493012a117c59547a7832a07e4222445b89ca0a7462a9129041900060008009026d0e16887838508b51e8e69b92571fe117ae350864081e3032c0ae807904d603c2282c5052475005e00b85ea8f2b005c9474657802e195a3c0c01725091df600b924c833b005c0ce4521802e14823a9c01724911d2e00b91e28e93005c4f54747802e3eba06cc01701b11afe00b86be82d3005c0b44737802e427a392c0171f991c4e00b88168dfb005c7bb46f9802e3c22377c0171e0d1a9600b8f0a8057005c01544d3802e134a345c51722391a2612282491ba119ce72f82431ba9132e0fc84ca8cbf194c39244fd89d613f224ec25b093918d60208f468c57048c66c46278ca645ba2cec4db07ad0f7623883dc8aeb027c86940e3802e093418880e28a571aa487544cf83f23f42265c6ad0f011316231915c897b07e4891449d8a9a1a92242c22d116111f60cc8f7488e749b4188444388e6119422144739142117c452444388c625ea209c1a308ea40b21ddc03b22810ede102820125550e7610282011f950e6e188824d1e950c461cd88d3116e099c45888b7062209a4464883711ae0edc2bb81ff248e1acc80887c90aae1b941ce83ba87ab1acc2bb8ffd21250eee06581ff05f6223405a87e101ea117436f878f20490ede4588577019612fc26688df0ae615744d49027211e1fdc22e80af0f2a40921cec0af21250e6e1e283bd073622dc46283c3097e131c1de85290852007400a9147106e0c448cb8205097e133417d82f70ae60c8445d88b110c6440c03c8cd3064d0e6e41b83bd116e0f0c4628311116222340fb80b511ae23242bb80cb01ea1b7c373878f0fee405c3d588cd083e236a193c203072d0c8626884bf25410c4607385910e8d0c3e355855d0cdd0a8e10281ab82960ab2012c1ab004909b60fc8f6084d70c843c787a3073a1a5469c424b802a007404042078332193416c824b0e6e1d7a0e3c63b0d4d017e8bc81011e8a017c02e81c683cb2f5455684631795058e51580cda24240fa05fcd911b2a170c6de4025840a080c32f82ec802f22d4012826b03fa005c84887c90fe612142ca80bf076e) (ReplayFast.packedGroup 6 0x136c24884930dda346c3168b0b0296053c5148a7508c229e201bc07b00ae136c0168ce5185233fc02090870ee61c8c01b8c4f032e02e40ee915b1999082e0c6807e83bb06340d8c2a504a1065e03d805709b6339484387730dea010422e8129032e0fd452b8ccc806f01ec02b84db19ca421c3b986f5009a125424981b9006e04cc0cb810d099a33320cbc10b026e0a4414c8cfe827310fc674402d80f6065c09c8343005a02e401981b103ba014488c83f31a35077627a805500a6446468d41b180f6015c0cb8139068606cc28881b70726445c3b9862d0361065e09c834300f6015c0cb8ce4827301ec02b813919ca0d2c0cbc1b7006a445c3b981970a7504e603d802d0172124404c8495086a052c1f98139053a01ec01680b907e6015c68d834b036e00d488b877303631ec40cbc6d522e104e603d8057161618b48fc8d1a813301ec35183f30c8100b603d86a3025204e40cb802d01320f94320402d825204e40cb8a5700f6015c1a1802d19ca333426c810b052a3f0a016c343025204e40cb8a57006201c403d8057005a1b4436a86f10ee61cec0858291026d00b6018807d036200b204cc1290131065e03d881719e21444685413983e201c4094818f00f6015c0d986a30796205c09c80990c4647ac2fb83930af6296a09cc07b02520f2c40b8055068604e488b8ce4827301ec02b810d22ad02660f88071031e124424a843480f704e404c83f300f6346c672829d032e01ec616809907e6346c1f38d0b0b72124424a803309ca084438f87df0bca188c385419780f630b404c83f31a360f9c6858ce50922124c0a2814b00660a743338135832e119422f8aa280f704d404c83f3107e124424b84e70082421c3b986d50e461bb431a828d053a0a3c67081dd1882014c1a3917100f605ec075825118d630446af85b11b6d07760f886a3031a0944635824319960b6c22082a8827302640c6883a826b02641f383f3092212546788cff0b72138c09a828d027230a41b0818d086a188c14b9087199a1dcc3b787230fbe094419685e1189e33ec3318f4908e632e209cc83f068e02641f98cff09c60c643b787df0ee61b5401a809907ce33c41f98cff0b7220fc22e849103ba178409c842b0f522cb20eec83f0c4604e6248849522e205ec385413581320fcc67f84e307ce33c42dc883f026a30a41a38035063207747c3876f19f6188c3ef92010cc61c2209ac3f319fe0f9c67885b9092212541b0818d086a188c2424099907e117410583f514ae026409a83b7007e0c9c09c8cff199a16ec40781dd189e0e3467d4139876e00fc0f886a314ae0b0c7ff83610272338465a82b104fa139c7aa427d8216125424987690ee61d0437a827d026e16dc0bd918d07c104e60f886a314ae0b0c7ff83610612125424984e31e821dbc3ef86251932016c09c810707c2130c2db84bb238104e63128f410ee61bd43b4803f0d6a04e404581af0372305462646259e821da43a0810b0c910ede0f886a314ae0b0c7ff836118f232546398c6f09c60a4c15890870b76125424987690ede1d043ef87010bca041c3118d0f07c104d604c81f108ba082c1fa8a57107e1254249818f0c4a04d463c8c95183a31cc27185bb068e0a4c7aa81dd1f0e1da43b9876f19261d0436a87df0bce198c1db8701020e0f842648d40876f0b348b8413594ae04d46148cff199a0d1c271835b076d04d652b8135053e0a44670413594ae124424a84930dd6041c08583e1184a33842db834702fe138c7a081350ede06bc3ef915514491bae3a187270dd61da409b8f4102fe31023a1cc2519c205fc38b47278e821c9c324c5bb0c92326a393cc41068e05fc3b3464989c63d0438b876f059a44b204cc1f10d46117410583f514ae0b0c41f83090926125c6728c7d1a36334414f810b0b7619243938c2d00a605fc7c5813705a61bac7d086b51002022c4118d17247e341c048809918a6435465e47278216339414f883f1ffe327c27d805b05621c043a187270431082e10580410c9300f463e46258c4a00fc01a8c1c8c4b31f40188c2c8417210463e83e51a160434672863f107e0c2424884950536192421a817b1f7618945d486eb0de2327c787871f00b63f248fd820b0d6a09341178d170116439c65e464985360d0c1b08c2d02fe1922420c8410bfd211631281070b920a9c143484386b614b2420c28d0c7e13ac0f88491092a1a8c27390870eda1f8c421829b052a33342df85cb0cc619fc67d8097108232e2421c28d0c7e13ac0f88491092a1a8c63c828f18e616fc2e586630cfe324c04b8c7110830b6c142835b058a10d45d48fba812f091404b483f9052340c67484e700823d543b9872307ae1bb4640829d07e634ba324c6250c9206c23b3cabb0ecd20f61a1916a907704147974839808a054a41bc5030a5120d6550837a8a4f16c42934833898240f21dbc3150ede1f7c3b986f5053216ec3e685e7035e198c1db483188be2a22417c03f026919ae01f8f9b02710ede248849303ca19ac230845f15610e6e24984950736471c1db8c86905b139414b92029053125424b850106a60ce240bc45d07e9204e08387168eb7145c547473f89b2311a39dcc25036e334238bcf41007e2aea385c35b08691c262d88ca88dcf040c13746e1868a45aa2ffcbb50b47139c82890868a23015c02a804f809e)) (q (ReplayFast.packedGroup 6 0x102c21a42ed80f60bb41908620907f0b8405380b690530b8402b4823849a0c442b5857107d2134a40bc67b00f5203e1d89256882301ac20847fb9b8634746d583451b690c8e73f87fb064636123fdc345068e361a3edc7530c811f460c480568f9b48346fa47b186420ae426684d2833b089c0ce86f900ad1ea620c8a2a8ecf1a6c3204765882e42ea3a1c59523051cfe204833a8e77136465047378316015a393c1950c8a42c238bc6fd0d091c4e2bf87928caf195c22946c189ca1b02387cad915ba1c2e56f8ae102fa2b52380c549229104e612481388de309242998486814b02a4052832c84ef09dc70a46ed86420a1a375c4510d691b463688e0704863a2a368c2450492376a2d5c5ab23411ad62a7837a8d4f195c22c46a38ca606b234ccf390b4a471a1bcc37908a9176e232845f1555146e25885db0a35104620890988cd347cc867466782d6015a32ec0e101ae0f22324cfe9069241a206dc0db00ad18961ec91bc8bc30b6c79c45d189ce421a071c0e304c9172612b85528b6f01a403280568063014c1a4817f006201f22bdc0a700ad159e30a86408abf191c7b3453b89d21c4c911420d89c20832016c02d0ff51466016909c8a0b00b42824511805a1f4227fc02d24e5017e016805e838f00b40e344f5805a3c6a266c02d2029125e0168acc892b00b42b34493805a322a1efc02d07bd12460168698890b00b45304473805a48e221fc02d1ea50fa601685d087c700b492843b7805a48f21cdc02d20150d86016925c865b00b47a14327805a13fa190c02d21010bd60168f22824300b409042a9805a1cda131c02d211508be0168faa843700b413141f3805a3c7a0eec02d0cb9045e0168f2a817300b408b4095805a3bfa03dc02d0d4d015e01681f280ab00b42e88cc6809b00b43fd833c806f14048a9402d843601340ee834300ae125c24a807b23920d1426c8055017200fc0388037005a02541f783e30e7e34bc69087690ee61dbc2dc810d0f321bd43ef92710e2e408c79e822f0bc9086e0ee834300f6124424b85b5144507760ee835d00f50776190807b0436124424a8435031a00b404a83e302f60774026803718ba0aa462241dd80f6077417a80b883bb013401b84e724163f9412481dd1a910c86217900300f50bd62da90ee809b086c629807b06ba013468d8037005a0254248849709ca0bd41e4837d071216546838d171eb209247b28f5685eb041403d41f1a28a1d9209ccf590072451208ec4c3097614a203dc11d00f600dc17a411d805a02541f7802d012a0fc403d8c2d18820d0c01b802d012a07c42488495031e10d41f18623186a16e4242407b806e00b404a81f1092212543518033009a04741a183f107c6063c21a86230c8220a403d84e5225e0c842dc83471a4104760268139006e00b404a83f122d631f468d817f027200dc8b584e52232047402984f486331c6c3ec918285eb45ac61642a989ce3f9213ec6b104a3065483f413983e230a409c8129031e09f41a1802d012a0fbc128427d99ca00dc8b5411d80660472128ccff006e00b404a8491092a1a8c1f183f1086a33c463c86230c8216e4672882923fe0d1c674422f83ea3bea10dc02d071602520eec02d071202520d9cfe70e21065e12491e8806f00dc0268cff054204e602a8c78820f008411f4099801e42d203dcc411a360d1c6974037805a025402683f1006d015601683f10129013601683ef012900de14d829d192900b601b83f3020e0134016817b092200dc04c8495086a0d0c1f3807b00ae136c0d986ed1a36342c31685b900aa147a083c04d00f6015c26d86ed19c9013603d803702520134016817b051a041c6278cff052e09446664107805a05ec24880370132125421a834300f6015c26d81b3059e147c3ee8771062a0a7468d405580f6015c26d87dd0fb61dc43ef831518aa346a01bc055102e295c1e5807b0d46190401b805707360ab426d8b0b0c5a1bb468d4055805a01ec05c803702fe05ec02b81b30922125424b83e500aa0b2416681070272342c26d803d07ae41ec086871b0686157c3ec84350372146c62985950202344a09cc07b0e1e015a083c07b00ae1c3c6164055806e01ec02b8055005a02e40bf81070e7e04d63b987230b39041e61684db07ae19a438c92a91a0500de083802d02f6124424a807b0172015c672873f0ed61f6401b8435068606cc26c851d0eda1f8c0f886a300aa085416291e90dda0a3414a8ccd0b960a147cf82db19f632e42ae8096820f01ec05c805719ca1cfc3b787df0ee61bd426c84910926205c67f8a57199a1f3414c85bb035e179c1568134806f188c2158ce500f6015c0d98827185244dc09c402d820e01ec02b803700aa065c6188ccd09b6124c24a91c719e2043489e86a303e2085416285cb051a0a1416d8cb9061a00f40168c2919ca421c33487690ee633a4787872300b63f24107822f0019065e08386a303e201ec01b8055042a0b1402b84db036602e402683ed1dfa313c6728cf1199a0c1c84392ad0b861da410d8cec820f01ec01b83e90d4607c403d803700aa0854162805709b60f5c14d913d0e42041c7d085190b92172c422403780f6015c26d845d006e065c094829b18620fd437682f4832f00dc016807b017201340cb828d053a0a3c6208c6b19c20634128419780f6015c01b86a30c82) (ReplayFast.packedGroup 6 0x3fc41e38595241225d44bb83b912ca25ec1a58131049a25e24bdd2131d8d25e651b8b2d138e2cc457790fb212a3bb24bbc5ad078e09a444389730762472a4bace83242125ce1348951108220a24b8cd671bd600d46e984f91bea1cec6f5496f95ca26fc56f8a7f21ca2baa4b1c2f905de258a389cae915aa2b944df871315bd22b645689d282630ee40988e5c92db0a5474d496b83ee26aa4b4c1ff03f2267a4b3c46317ed1c4e358871292cb47d475d483188ca20c24b1caf9164a275459f91c316a917be2f785f909a5084e2709187042525866d182a11ae9244e14e828f1b2924164828912857b006c15e495f938e02d4541495d965e157459948e983e623a24add1f11be90b1692b82c492b3048c1434957816a2a2a305cae515b22b844df8add0c162b7a4aac69b0c1e1c924a9cae915b20b2c56b495190fa01ea4a7cb31161e0b2c57f494d8a0221e211bc23704c9252e2c88f2501ce48ca2becae5116629fc5758adb0afa433a4a4c3ad15bd0b167f88339157a14241624947948628fc4d08a1b14723bb405a9204928b16444a2472b9f92458c395493384d224ca49fc93f146d18165968aef16322ccc3028a82928b039c132494396220b345a949419506271c5968b3321ca2c9a49fcb0f059a2cc249ec25705de08a249dc2690441203e1df880e9273298c1104937947e268450d8a451bce28e249ac91714c5215612b8c96858301ec2828620857b00640d685b684c32154160422990fa08a48d1826100f60af4414428b82460a2a499c2ef047117a67da838e8bc717a425685e29263157435587d291230544448492f8236436a07dc3ad1705025607d8094925b44545a2492b85e6450a482c90514860b2c5194905859e2412494c25b238924964928afe924f15e42a047d5816a1f52486c90d1661249651b82c9161d248e1b0892195ae28b41648ad8923f048c14445158a2a0a541508e6c91e31324478491992320cfa48ec6ad0f69246e54c819316dd24667cc8504922f072c02b4915896e3f8a489cb0b15f60b34518491185124654242490f961e43d45984475834611d40ea490d95fe0b3c51b467789da133433b85729217169479c4909a3ae048e091811f00ad241e585923715fd24161648b1492073db47c690fe92032ba47698a2c8a9f46541f1454b8a96153a47fc8070fd614aa3cac7950bd521ae1b0886a91eb010447a48fd968a2cec5a8839915e923ee30e903c8abf2ccc58c8b2d0abe2a0a47cc4c1097214a247bc6eb071d23d601c803d1b9523ce2bc91ee91e312ec2b948ef91de29fa3adc75b151923be5728aeb09962b6a44ccf9903e50ff624c83fc8f4f06347f7451b89ae146a345c4610f4d017e1ae805e812f138404b465b8d5e1a2a235c03b08d51896357889886f3196c31241a983520de22b6c3c7002915a62b68569078e005426948ed8a1601ea243c249090d1c961e380150e4923ae31582ac888f0044223470d83ea1c32455c2c322d21be244ec8ab04020afa1edc43507b643e2392c7251139185e30b807a8b0f161c28348e98b6e0892473c43507ce43e2472c65300f5238e30a9172827b051c09e802a8273023c09c48e18b061e52333c6671f023f2a0f8c03903e1237e0f9822291bb1304264862103b9176e282887883cb07942ed8ab108c22f3a3c0c78108a9113e22783f48c372a0c51b8b3315fe3e9c596450f8c36143a46cce6f048637aa46bc587240d23562f9868491a7010479b48d1848a09246ef45bf854e16fa0cdc4e70335233e2a8823a919b3aec6f582471cdd232e2a8807a9193092475d417d96062bec576817d1601231e11c884709251cfe016873f00ad230e3b3925b076d23064338323048e1fea45fcb0d148a0b3c5ad48bd9cf609241228dd682db05b431048b790fa141445b82e1009922e63fd824910cd22de11d82390982469a45ac61302f122c60fd89b8915f10fc36548ad859a270a455c855058522a642a8fd68a8b151433048a7814e34f2452c9d300f22cc2451c2db050a13243fe486387c6218a450c8410925227e0108238913b1554269489b89d2222244cc6b10d52300244bca7d14ee35cc6a28a7d14ee0d1c6b9447389d2492c914867b08e522560bf813a9127157461d43fd87fa119422f8ac48cb301ec0ee86589123050c015488f9d7636841a38ebe905320a4249488d8e6e32b2224c2e50892462a445c67f09da2226266857290fb154443e48878112027c1788238910b13e427b8e6291070f8c86c488193860b244d048478032211a43fc4e714ed1c36097870c90fb0b8c11d4879805a0cfa43bc5b7044121d633e807a90e7215403d48718d360b7c161486f965e2ccc5988aff1506308c596486790ce35ac1a58e0490db00b419d484f909e38f2435c1f3044d21a60fc81f7139d219e6fd8dff069235a2432cf03251a3f6a32cc65909a5185e30b861b09a513ce279807c908b129c20a884490c70fa41fa4017802e17aa430ce091c060d1c6b8484d847e1304426485f9c0618b46ff485d89020e3a42dc1d301112166282833c90af215c7238d7d068e392a42bc85706960d146bc48579aee0d2472048558c3a1864269485389920a2a2a7c54f00f521464828f14909f0a5474f484d89921882425c6af0d622f42424ca771ae60d2c5324847804205e2422c057092e05e409083f49083))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35f24cbc88b245218824beca9b12f9265659584611505165e2cb905893272bac2328ae4926b24d487d8a3e92d707d44b54991848a37824c7c0551fda0f824c6c5090681262e35684a49313130410e9109047e3e5218ac4d90629261e0fd8182930b27644f289a3056a278a4c1c1c902a50b061f482c086130c1c1848ecc91db1224246848f17b9141e11185071f3223b23d7c6af0d562b4a375c4db20f2147a25fc6ab097d08de24c87ae81bf037c11b430d81521baa067c30d019d0676100819c930307dc82046498d621922393c4630e4d1ec610287b092ff2d342308b5292fb2e445c484631531041e494810692f341b417985c08bc71f7c2f149778b4a194c85b80b6916f22dc5658ad308be2b1a4bac943094925ce5b48a9308ca2d9a21dc011087525c6494807a92df05340a0802a916f22dc232846117f925a62a48fde92cf0bcc05b495f9e4a09ba083c10700f50bae2c880e705d525561a88f24928707f44b44941898618648c749378ed23c741b44935a1f625a2497c19f015921d67818f2510e9248e7c081d492430724117490380263bba47bc06306aa2a7a3a8c4630ea1238e2bf85090f6521b650f886c8a9f153c7cf4665886a413c33248e1868a363a037c06f005523760659066910f15dc44348b792ce300a450cb5b16a61194547467596662cc457f8b2d0cea2a0a44bc1fb144d223e79c83f4910f1abc2d048818d6218ca43fc87f112d0bae17581ed00ad21d635e82210a0e01941d54861948a28f422f8a3e8f5f189435686b318091c4e50784631371038607087ae899b1334907807a8d4715e42bb8af085d7015c175891e8ccb458422a44319132089220fc431083e0cea32ad0fd16b118be0d1845484830dfc120460b8d56240a2bfc69b0d42185a174c9451e063c9216bc145031d09b611181f30caa088c110887703e6006400d86a2821304247788ed506923b82083c55105d2041c1ef401784da10bc00b426d802e0b5c136449b83d6176a136c62f04da126c2da80170cca182c2d982f912a60ec42bf460b802e09b4332862f093616d42d685b3003e1f341348343078e0f0c1d888610afe21d4203860a8c5f18bc136801705f21994216894e8ccb3f2c81f8619125e1cb2317c49b0b6a0f1c2ca862f077e1cc2136c5b304d915fe1a1888684db126c136838f077e0f0c1d883630afe126c2da83c704d2221c389457f87620f0c1df888084db0f0c22e83bf0762220424d85b5078e09a44438ae9137e29fc5758ad515ca2b7c35481f704da0c0c0648489073215fc3da87c70f862b045708807063e0d247f887fb0cca182456c488784d2221c44788b709520e5c1a582491b11223e12487fa910f219c45b84a9072e0d2c6ef82451c2122061e3888080e707fc03948818e622502430c3c7071e0efc1e183b106c6154c398888f0e251cc64af8adc8c5f1f34450449b8b66005c1e381bd002e411c7de83c7071602bc2da82690e5a3c5c1df83c307620e0439f849b0e62189c30581dd0c5e2cc2398c38b078e005c134872d208e3ef478b849b0b6a0f0c1df83b10e7e02bc4b781dd1281126e89f88dd093518be5418b2d036a2caa30dc6b10c5d160e1d3804c8b0300b402b804d01c200aa16bc3c7002a0b5a037c6ef00dd039607290468ac71cc42b1457d8dde063a2bdc0a30af508362b18f6504190c4e06080bd0ddd0b5e0a28169031d06f60c4816f887e42a2098c11b0909007e00f81bd0625005e1e1857d002e16d409883c7002a05ba0e6c01b01d2048a00bc5b304d2005c2be85ad039a04c42da8767124604c42da925b078e0efc1d8892511861fec0be829d053609244308cd310ad07362be801704d216b409885b50b0618ec0e38951124216041cb83c711020efc1d88925118201e416b8937003200b40e688f68b030f1c1df83b1124a077416b806700d624d216bc419067507763fd82450645005e2be85b502620f1c00a801702df4aac182861502de190453781dd05be23841b040178b6616d40988581002e0b5c2c1c679038d16062be858104d216d409883c70b5a0efc1d88971117a25442a986130c760e3c46383f109060b6c30d884902f916061e38cd304d204c42da80150b021d9c2f584ef0fb60e2c1c08fad0aaa218c00988868b0309a409886230b6a0f1c31d85ad077e25444b8897b12ca0ee41c984f91cb9005e1e380150b02160c00b457d8b6a04c447185b305de0be409882f704d216d44a1925b118e25542da8131078e0a342ca83bf0762230c2be88c1138e2ccc5968a831bce2c9a16bc2d70c8125563208611070241844aa49438bee04c224dc49b128525c656c8e83145a2b948a58aea910322044e0496383fe41c24a3c5350425218e20c8863217523365278a51143a06d452648cb939e26b44ea84cb138922b646587fc914325c46fa401f9d72007c6cb488f8f9a233444782471d8e0d2c6d0488f9cf20d2c6c04131877e04c421a8ff10b66241417b888f04d224fc69383c70b5a0be417788a1072e22b451789a1147e25a45228a1b019201ca456c0791159228645089509287154c1c7488f84d20f1c057893f1a4e24141d88947128622b463286ad12c504c62d98131077e16d421a8ff1078e16b44ba8269117a10d44a889731082101c051849312660bcc178861b0f9a092444741318b6602bc1df85b5086a) (ReplayFast.packedGroup 6 0xa6c718832d1bd22b0412186830e321c6c78c87d9046212bc28f8623031a2402369c061030e095c7368ea106323d341a184db04ba093466f8cdd0da60ab41968de91582090c34187190e363c643ec8231095e14f429c851d0dd618a635786290a5d0cb603f80ff1ab60cb2369c18704ae39b418c825d15ae090c2decde900fe03fc6ad873686333a8402180451bd238c415682430b7900e601c83188897010c0228de91c620a6c40a43198686136c5e487350ee20c6c754420182ba437a0f8c4db18120d2418c4187830e08042258d95207a449425b84c11151061e0c386e70896365489281f10ace2404750444b8dce3ac435e8ead03e23024807871b01d61b4a0f8c44b1bd2090c3a18e6d05c20b8c4744187855a07c44198d95030e231489241f1851a112c6f48ac10dce3ac44198d951f8e03ac177874303e120ce14686e71d6220cc0758f69158d20ce14686e71d62487438d86d38fb21b4a3a1c24904863acc8368e6c8da71b9c75884db0d7a3ab413783490e85112e4198acb01ae112c0e78fbf1cda09141c68eb288973a842258d950dce1b4c7584acb9d421b9c758844b1b2a2b34369ce310b3a1c843698aca959b025414691f91d5102560e7809519a506f606b81bc90671b9c758844b1b2a302439086d3106638c47508acb80622b1e35e8eac90671b9c758821501423654225d03d00fe449425b816b1065028602381cf18121c6478c8f1d0206030c7df80a11cda3abc8a790771012112c7d146e7958a37a42da86e6958b140c5628223207201a42b28408958b2b147598abf1e321c646084abf849a095c55f4ac18122023c5608eae958b140c2d884e90a522b141a191e91d512b161218e6d0b82095c26a4ac18b9239b255fcbc91cd92af67188abb820a45da2c1c583122d2ac60218d5b07352ab630b833e95573fc435e8d369543043c00b4a9b8cee3c9254cc4070bb52a563fe8a94900b201476d4a97820208bc21491da952b229c0ea4a9391ea3d5253ec3af14e129e632786848f731ee47aa4a778ece1a1253ac25b10e5298621383c894b707dc05a8ffa94af0bbc0d64a51848639e2519c5770af22e62514c1ff1e09289e7b7910f2195288e8698684943f0d545154a1d923e0a24010899e916b0d8445a49eb8af2473a4ecc7c903c6406a4e1d0ed03c641324dcc0cb1eda09ac36f415b82b61acc87b415b96a21abc5a9402981ae0f1c51b8b2f161e2cb40ad8028919323246f54971a1a625c202cc03b00b241d23bfcdc7048a37321a7c77f069d26ae3628eb68c4f189c2d282fc907f3c3407946838072083a2c2c9ab107e1a0c80c867b0cfe152410183f5138616141f489b90ad2008428289d8938726ac33f868307ea270c4d5883f0d06406433d85490406199c40b88731372094c160802113b33c9487349c38b2225e24dcc3e90c2e0f824d5c3b10b8110262da884285330a64651406b881201aa041c0130036020a4cfc05d01d1143e202850e932f07dc25f497f96662cbc4e38b270e6228dc54181f5097d25662048434812b035c04a46b58d621ad247dc3f1071d1ad63598b92883b1a5460c4341867a10741a046678cf615ac30b41798cce3bda035c06b02f11a9e31392290d4d173620a833a8a13217432f86b50d09103620685090b9a1882347c68f0c61231615f88fb1fad0cfe282833e913b25fc547486d81220db23adc75b150520d62738f84900b0914740474b840201b4015470b9cee09147614667848a3a3a2e7cdc11dd63da477b454f9df2468226ac2f320d90e761cb84a906962342173cadd22062b5a151c0a705ce46ec48f40d98246036206bc1050206035c0a28fbd1f7109f67e5903f0b9e199a0d5c80503563b8426e8ede8357135426b8ee282cf257456e413983f2249a06dc70b15b1035e08180d681b325648ca86ec81af041421481ab02ce0f1c216842f0a5a106c09c814b029204fc0c480db0fa221b406b80d921ce0e7444e88c482cf06ac217841b078e063c396837f04fa099c17c88f1132e059a13ec18f03560dfc39683b3078e10b4217852d01d6099c2a7827c83570f1c216842f0a5a106c07583b3106a052c396818f157a099c17c82ef05460df42a99209035617642af88670e3a0c8a0d5c14b07ea049c0d542a3906a052c396818f04ce0e3c1f781678546059c0a580490356214c3a54835827220d407e87d0906b0ecc217842d0836063c3968abd106a0f1c29682670aa6227456e894f117920d60c7842d07661cb41e3842f0a5a03ac1c783ef04ce09f6216841b157a059c024899f0e9605f4429887e84a30e5c25483470da104e621481051f7a0fc421783f3085a106c0a583e703d6099c0f488291bb23ef409483c7076604e41bf883513560944425886f16162d9c5b2827d152526ae229867b1f1109465988a8316560944596489d803e21bc4a94835876e0ce433d916c827337641e380eb071e0c341db868502723e2441a41398646219c3fd884b027121be191824310cd212e00f829d021120d64378a9516f62ddc5ba82519096094233bca2b04ca25148e8412587de0e3a054c1250151113634d8676815302a4226883490673f2c419889c932b2654596499f840a0a8c46291031175214e16d8853229109de121824504ed05f60be8afe8c732ba431c8adc91a323446c4499d837211b24cccdc50542)) (q (ReplayFast.packedGroup 6 0x39241c083fd1b9d13361ae845b1b9e040402181b51cb2085c72d8e491e9a489c0308e4d1c360d140f2445b842e396c12486c51c91110617c853b0e11085e10b81051afe110422d8e588883110410b81031b9e03ac72484e703e214941d9856b0e3a3894239867b0a3e1252220c3c1042f11046bf845b1cb213a41c68dcf06fe393c04880151c9201040f884c51c3601441ad852508e615ac33d84950ea616147128243042e47a41268347099a39322c2c4e90b0a147a262c35b106d116e1c68dcf1c920d2c0d88e3f23d245ac121828f1c4a116c0034441802a39240f8835d071a373c2208e4d00c623dc26283c907120dfc1c88e571c9e02442e7922922a639440ec8439126d173e2b8856b11c6205a262c8f706ba00540f883af1eba329c8e486672451110672481b51cb20d1426282431c4a44d43b487730ed63c3c39187d91c7e2f140da8e591c9244dc14782cb000e47742208e1a898b47a4724445b84ae1c020afc78d0e46057a1a7c1971b9d08067a787b283e316cc72d81f11c4a14d41008d7f0b2a091494e41f19c9216cc72d82011afe16542da8e59069606c40cb927f1b9e393413581f084030d3c0318200869f0d3c100c2011c9910c60219244869f39241e3834f1b9e010c2188343244d10c602081b51cb2165439d88d309e2386c1ae92af20790d3e1a783fd84921b12100ce49036a396426d8595068a080484d434f8b66396a196c1031b9d09ae122832d1c49080691687dc83cb38fc02084e706361da478791e922d647740cb8245051a0a3c1578dcf1c4a228c00341c3a5021e320dac5b521de04142178f2e8363386c724804f1c7d0606147800682f33a5c1218e1282b3205c17e4153945625149188676817f02fc20b804707020fc400a83e70d9600643c08343178e0d441ad8425013a026c3e8809f0042178c02f80af025202f41c68153077e0eb414682f905de06040d881590e1605e40da8ac918022ffc5fa896b0c4a18b426241b5928608dc4ba87c51ef2070c5688acf177e18b485f41b18362250c84882370f8a1f243f586e5036a3e942ae90e9252a2ad20dac1b50aee424c50c8a0d13fe26f4508860723b106d65f18ab9036a2f9a0d8c1b1142a29ec5f28bc117e22fe40fd80cb05fe066410041b18aba06c438985ce836306c425f81f7112d06c655b893117bd060653f88cd069e07d45c88b8f1712278c5c38b83171a2dbc48d86250c8a032c0ae86070aee0bfc7cb415987fa488205fc6cb013a026c3e88cd305f21b2c04e809b0fa2334c14681cf0362011c1c083f1002a0f9c00c87810bc6017c1f980af025210c453f80bf02b23d3c21a83af115e05540f2818114a629244d18a4d1496032c231826b0e06070a0f2cb7d16ea276c5b88463032a032c4c0418183ea060438381bb032a2e045c280f113c1060637d87a5030201e44ee89e5214a277a0acca7f069e21140f2815911990d3e11b8fa5203e2e2a0accb8d171e278c0ac8b6c817f0f0c1d88017086a0794466821524ae3d3c4c28079017e16d40798109003e1b8c401845b069d10c6365809d01361f44669804707020fc400a83e700321e0402f8629002e0bbc13484308c53073c365809d01361f44669838d008e0e041f8801507ce00643c0809f0bc6017c1778629082a0ebc48c897f10860772314c6cb013a026c3e883810bc60f24457895912bd079653f8b7d16ee07945ba86ad0db1178e20c842b0bc616d4689862900321b2a314d13312bd178e2178cd307e6011c0a78089071a13bc00a85eb0ece15543ed45bd948a2c5c1668b5a8b6300fc8ce452589d248a429d85248a7b035c00a83128a7718f444d453991a21b441a284a88a3f096c90b451d83d220a208cc119130513966d182971b1512be27185e684f30a3413c41738c2a304c17182db02e50e1e423857a865b095c07c806500d220a2071c021002208d407143279e820a7c2f1876e8633106c8e442318536225210cc28d23f1066e2029132830f1394019917e800f001c39087710ba23aa2003c187000e3ac40cd8de918223acc27485b5048639b42e0867b064e13a41ad85288337040c75484e70c6a0e3475982451cda027c3658e3107ae3a82003cea9000e0d141a58ead1b2a018c55e859d1d41001e754819b176a01040038e6109f2136c18d87690ed63c3c3ec8fb104623654750859d059638c410c804b22ed08c60038e61009e3a820cdc0071cc203ac0828d950696066a0c3c6351d510286029834721ad00e603086da800f001c7588503030e095c736825f049a00e46f480a11b2a08c475985b10a4e14ec24a423180661384122820f0e323c6440483811d5d028601c8de9030e095c73680610142010c1968eb31e9a09141a1920b1d5102860038eb11ffe140c2d885270a7605ca01cc007158a3ac2003cea10072365426d818704ae39b41268215070e091429a8c090e323c6455f82311bd2001c18c80a1185e38c21c3c18704ae39b4759838704860e346f44387807236540c382571cda093460487191e32202475783190e361f647598ea109b6337c66e83871bd22b0411884af0a7a14e428f86290a39112e1a88e0086330d2c7544039863201840c382571cda09741268ea108963d3401c85bc865b3a840c3825d05360cb4718431980c2136c0c382571cda09741268ea106323d341a186d3051a) (ReplayFast.packedGroup 6 0xd14715461383223cb45db46058bb2043c28a88570536007a28ac90d0a29164e5bd82cf148d156614e81168aa70be41798f390aa619fc1fa455385e60be42a990db14de29e22a9c1cd0c06048c0418259208e153c1ce890d1179153e74186391202367a0e6c91100420732295c4270786210a28acaff15062cc44e38b2f165228dc6d681f72429125e3fe85e888eb18e474188031b5110760fd9062865f460428b841c85673fcc3374275a21e3ed20b2c4df0e5e202202dc4fb00b6010426f8307226a234c13b91e922d61da42ac82450eea3c3c25a87ff065e3f248ee8ba7059609d40b2873d0565110678e8769179902ee05d8ab6869f095c43e851d11d10c2e014826e85cf1c8c36042e5951a02d457342c78cce19ba049c30b0122024a13bc4d92145036e06d872082fb0a947c041718caa2cca09cc38f075a29c206dc03b0ee20c7206ccb1f084a2c62014c3c10a56109c06c80290a56041417c82f70766040c13383c702e2155c192834f2452184c30a8339027221bc06d4139878e04e20b8c0290a5617dc0b84173a34625420b8c0d9005214ac17782f905ee0ecc081810504ce035c2b388c324b61c3c46388c10c090366014852b05de041417c82f70766040c13383c711f2110431f823b01b20a947ee842708324a2c38782510c090366014852b05de0f1c47c811d05f20ecc133854f092a198422081030c7e11c4163838e805314ac1d9810304ce0f1c014841905ca036408e88f90a9e18fc31e880b092a25440b882fd05be3f740be870f04ee14520b8c2f108ea198206cc2e5076614ac08284270052040c13383c701b2185416281730ace0d3c1f7838f06c6152c0b8847520ba07520b8c1711182164a0b8caeb15be2b54572866914fd056611188df22da21da06cc2670a560f1c1d980fd01b20b9408284190052040c06b817d092e1c3c17382f102e20562173c42708321c3c0be80d7078e0b9c1f7838f0aa605661ce815885cf230c17391030b27257409c449785ca0ecc2958105083200a41e380eb069e48a431d833910fd0b961d9852b020a00a407e8267078e03ac2f9848105ca159c32088c314ee0364129887f11750b96133852b076612042f98419005203f41e3854f0c7a239402a83f482b3249445e402981ae041407e80b90a5604a41d98267078e109c1f986490b260564461884b005105661e38267076614ac07e80b9020a0fcc32484270832035c1f88129020623e42a7863d251612544a882e502b20bec405849704a2036a24bc0d700532494014415985fa10ec0ac850885cb035c17882e50132125a324c5670c2a3f742a7807b05be24422c9c2670a5610641d9817c8a570f1413383c70b262bd42c983c716ae164c1e38b510cea3ca43e1878f1efe1f1c40386fb03fa1ac42c9852b0766099c1e38b3b11fa400482282150c923fc458946758b26035c1e38a408b2714ac33a85170d5e0ecc13380d70d461eac3f887a5100e164c59c8a3f15e642ac83480d50e722d0c6618b108b27099c1d986a30f561fb47bf80d701d646040fe8d6d0b2628bc51c82f123da28d233ac52b0766040c082826701ae0f1c5198a4302b62d4c59e8ae915ee07f478a8927239e1f0c2ab8f7f0f1e2e9c822822b06920e5a295c2670cee14ac1d9826701ae2cb45988b2715de28dc79487c31efe2e9c11682f3163114ae1e3852b04ce257433b452b8766099c06b83c70a562f5c5cb8bd314d62f6c5bd8a33201a07f45dd900908ca0bc4557452b9666099c33a80d7078e2cb42958b2f0d061fdc3e590cf1e520bdc510452b81ae243434386830fe21fdc3f788070f961fac2958f2914b11a1e1e38b2e8d072094577467781ae0f1c5bb8a4716f22d7431c81fd13d519d606b83c716ee291c5bc88f316b905c6467849302e6468c463817102ea22d44a842558af20952333c6870d1d11ae35b846b215e4592314c5c911a1185e1538a6e8a3b07ac28e45e381ce2a6a2c5c06519e50e4e0fc896a86130c2c18440df8b16037a192c3c70725033e19280ce8b9f11dc4bb4593945a035c4df4585981a038229dd1e91bd50dde26983770e49147e4ec90ec89ab243c57f43878d5e1aac5ed4203882a19ec2a4857104060bcc4bc80b714ea0e1a266c0b5040d0e4e133839282732cb45978aef02722a0a1c9d06d05de152411e801909aa48a41e083b3067a0e4c1e280a70042459c40584cd087a035c2ab810500ae147c425887d12a222d433a451f95da2a045188b09160e15e40fa8540899b099c178906c88b715c437e86168727150c2c9434f878e222c320432d85ee295a135c0f71f1a009210bc42f010d07c61228e7c83cb449c76e4127855a071409341b180a200d426f81b7069613e43b48f3722fa079c1c98f0f0b3207ec8c991a883370d1c3954117899a35fc72482171cb6137c08b834306b60d4489a8e591c9a1dac27b80530fb245ac4138e3f059e079a08bc11708b60cb208bc2171cb639240cd834f042e396c0cd8e49099a35fc8f481171cb209ac0d84117842e396c0cd8e4923d20914712809f125215d428f8e4f03e2045c24a8e4d03ca1e443e08e1a8337147c7278e49099a35fc1a583471cb2393422d8dcf0d8a045e0f8838b1cae14047c182171cb639241228e25013e15d4494811709723f7c3fe891705b6298c003819b255a394228fc2171cb6))) (q (q (ReplayFast.packedGroup 6 0x28245f785e31efa2e6a1f5c0fb06ce02042478489156e02d40148a0481f703ec247848907662e0a07dc037091a122407d83c906e20e3c5c3844d206903ee247848901f50d9e01b836707620fac2558bf30e2112ae01b83eb0cfe155c1b383b10bb21a5c349848b0d1a12245fa8bf90cde206c3f989a917110fae2418367091612241c7837116910d9e1b3848b0912123c5ef81a301160df40ea4367891612242478bdf034623b423c9288865300a41e4429991f21c42119c5af1d29070e04081c31a2a08cc3c4829884671e7c01b83f307ca4a1c63d41c38386343404080370916122411987bb08d206e4169c3f318f508ce040871f1821070e0e183891a29070e040837d038634120c3c6d72299022e1f98036808f0ca40238c38810300dc04083f31885020601b848f0916314401f808118ce0dfc62b83e518b6498c3ce879f0f0e1dbc1b384ab1ea90206628803f006e0c743b4879924c60f9462d405f868a119c3254047891e123492f4037806e011c04084e3006a017c7aa82d30ee61c8c0c3405f8466020401b803509ba022c02f8d4e85a7011c04583eb19f102a67a082e70ee5020602380a918a2022c68a8233010100de11980a90116011c01b8c511a2a020668692610702341201bc4fb0466022c01b8d4f0082017e16983811a6900de27d808b008e017c01f83eb187a022c023803f07d6135c0408d5706be00e4657812909c633e401b8d290d461dec39183d6806f08cc01b83f48103010c023803f07d6005404584e11a520d74031808102f6062c21f8cf900560a7c409405f89f6022c023804107d6324402f8c3c89f708cc02084dc89af13ec08180a909ad13ee11980a909f614fa1f5c4e307d513ee01a84fa8a7f040c62844fb8206137602384e30152022c6338c5f07d71ee493442d394da499a119c0a90116011c1c5837d18ce314462b92670f123c743cf87691e82310c935926e8153011c05484dd0a7e00ec7fc8f5509f61dbc3dd9269046634c41be8d3e846714fc02380a909ba13ec35b823306fa0fac6414233807613747aa876f0f7649a43b987230ed23c647ac828d052e335c79c85e105a608cc66046b7808e02a429f803b09ba3d543b987230fe914fe29f8d050152011c35b8d0914160df468646b786fa343433692690f7e1eec3de87230fca20047ac8821105a0a3465d85e1199d14fe02380a9091e46ac3c487bb24d234341b180af0116122c244885d090611c423d8bf915862f7c1d883b30a7e2e22351c48f091a40ba29fc55d016a284a054c08b0a7e3452016c405073e0cec054802c8a7f00ec02384e3011614fc6a3919f24d514fe04592750116011c245848925061dbc3dd846903720f9c648432b8492302214cc37f24ca3412045c32b008e0a641c68c51011631ec93287890f3e0f9c647432b8532011c27184fb01160e34023832b1885135e0828c16865717443b4879924d60f9c62d429981160dfc1c6804718ae341464192830ed21e6493583e71a61022e1bf838d008e122c244808b0d6e011c1c6837f0656135c04584fb0d81022e247848b18a2315c7a087690e823c7429f836906ce31240458531047e0b4c16d829918950cae3518c5118ae318c27485af07123d0462f87690ede3c743dd853f0656312433185c08d47122c24486a30d6f34141c48f411a6a1adc3b746a38d461b0624584890712499493e8d0c8d6f06e493c46a389c613ee9539264822b138c08a8f870ed612c478944e1868a2fa2233cf5f06510cae245848908cd08ee1a28328808f011c6ae8d19047634ec1c68c6924ca3c7495a423b808e0dfc6ae40db89be0c6a023cd19008e0ff46344047808e1c6478e926709f50226247848d00a60d1c195404781b600cc270820f020613840448047022e0f5c67e41c3891e070c8d540db987e346411d8c6901b608ec6088c688477346411d84fb870234ea11dc0430202123c245848d0a660d9c3c28f1d0eee1da489a8343248a1b6c696804b00c20cc427d8cb28113123c2458489048a0e046648d3b0112216c29981af1aa649ec1b3417385b63f2a0b6c23b02e6124c26084c902d605b2347c84d12e11a1e0fb8726830b01e40fd87c70f921bec372818503c61072341c55d201119de43986ec8ceb09243bf4027804e19a608b8295000d009e14b80268ccf4acc1508e1f0486372231cc57b21a5184e0f4818b0a31154e12c91ca8a130dc4792447f8a1211fc1788b1888ff1424596847f138e07fc599898b0c8e2cc459787c50fd618e418785df05ee2bfa284c47f138e2cbc5998b2d0eb6407456e447f965a035c51b81fd165e2ccc11b8639094a1f243f982670d05080e5708ae715be48ac57440f185f60be41e280f10f4e04a41798427075e11fc1e183bd085210541f983e7017e026421d833b0a1211cc101854f10de24345418b290e6228dc309815d202503c607883c5077a0f0c17d847f075e109c29585530cce0be41798429082a29943ad810f10922f0c4868b27165236b458c89c7146e057463a819303ee2372333c2f90c0b109c1d783c3077a105457f851596162c24580922b160503c61e283bd07860bec1d784270a560be4214841501e20ede087854e81e319e41db867f0bb20be4302810f0a2a1fec1248a31160627040788b008cab0d1436846058cf20edc17c86048c930a3c14d8e2d1c52) (ReplayFast.packedGroup 6 0x27345718b3716962d3c9498a88843f344c10f82d9139a2c145a68b4b169e28f40fd82cf0d5e177c79842d9a0862bf44e28b25146a212c0fd8c3b01b1087e3af87f3043e2c2c58488871601087e3b087cb0eba1bec425821f077a056c16c89a1147e3bb452142d98ec21f2c3ae86fb21f6060c25282cf16a5087e51b890d130e271a109c549114e25a402b843d064a09bc12d82fb05e60be433d8817016e3ed422c840b002201541fa87d109e9030e74982431c1d022e3e187c90eb21b9486382d8804b46fc012407f907e3bb2005c00b005b0efc007c3c71561002e00b85b50b5a16cc045838b07620e041e183bf078e002c3b3802d001e006400d80c3017e40dc431400b801624ec1f985f700ca018403485f30bb216540e3807f09821f0448b821280ff09a4111400b8bea17dc2f985d9078e005430a842f07e601fc005800f0032006c10f88ab0cb229ba005c361078e165407c8269044a002c109d16d05fa189c16f836f10ae00f4109436f96562cb454190bd1665084e0ee801f0ff60c8c29a864904250d9e32087670c2a237a0f2c6b103c9022e1df83b124ae0f1c00b808b06a7108c8e443318b5a01ea176c5690d0900ce01991fc845f010c8ed8d5b045d0b4e14d8558852f164c5b0428789c63d5212ac1c3090a008410d812284770a3414b82a11bc6372416d811b0386121211ccf7f0eb2430c12a4227929609ba102c3c70615079e0f382870b960a9c7c080fd00ae0aec04483c102ee035c1e384fd078a47ac21a41e78cfe172c0f3801321b5079e2fc85cb054e1a0411c838f040a19e414382270476079c17982d301e20f22169c2890036005c9578a1c850f0a9c49541e78d0208e41c785cb054e3e0433c83ad03ce450c1438a2705b60084415837b038e130420b82ec83cf08e43408351077a0d741ad8343071e172c1538f8105f60b4c1f283f3085a105c11d8f2d027217649048935066222f446884a9072e1b4402780530ce6079c0bf867486632b945748901197e2b82169c6810cf2235211cc2f3047108ee33c820503e60ae42a585ee8473172c15382fb0c060a22118c1f30449089e3a4837310e5086e12c8238841f0ae4285822700360f7a105cf0d248d07861d283388387096c8d140018002165a088c0010a5d0406000906681f7000486f40e980021b1a04ec0010e09026e0008714811319e403d407d843623a2023c5490af608fa01fcec5052e3a7201bd16b10bd00b63b3886a80570de42bf400b802a030405e802b01d21242004c5c709fd000e0e585828003000400183530a0200dc27585290b6a000a000c001006e070c0008d01006e17443b4879924c6082a001c0010016340401b83e50002002c6928003005a0e04004400b807e011c0018037001633d46a1823107e63232005c351007e011c001848f0696026c004c34b006a123c245848d011206dc8fc87690ee61dac78e87990daa1f641e983d10016002425984b100fa0dbc7d882cf19d5026e1cf8b26811334c404d809c808f00dc02383e51a11011e688800309b6338c02382d3006d011e14d817f0221000e0238001005a00dc2458089184e339c031838122f233ac63b838d07ca33e4677800324c50226023810109b203ec2d1803707ae022207dc001006e03ec0f0820b87e631fa0f0c101000203ec01b859d0e321e6493181c387ca347a07dc0fb00590406000802d1a4a03ec61c4047800200b46158d0100c6011c8bc878d18f6338c391859d1a2103ee080843081770914604409ba5321e0c933408b86aa018c8ed40818066083a000c03707ca022c000802d006e34241a283471a8630cc0408ba91a8e329435187790f0e499c1c08d308117000401f8d09011634c404d809d805a0e346a3409ba4ce1e0c89a408b870200b202fc63f0811011e016838d070234549338d04807f0f9401b4005813602744464001800a00dc169800524c61e843cd86f50eee00041a1835b06ba011a000c6a3193a123c246805f1a2200fc27b817b0662000414d8ce280bf00dc27580ba807f1a8c64e802d091e34448d6807f1855001600287690eea1e64931805e800b122c246803f07a60f4400284ad1ea902261f98c1a807f1e6c3bb803f00bf08ec351803700be02245d483f318d902260168c8d041632aa02fc0890116306a01fc79b0eee1a8c044803700be00fc61c8c1f09d60d6c05dc63f1f9d00fe01f879b0eee0d74351802d0072020418e8cae81030e34016c0fb06fa03ec04081c30076122c244846703c202ec0dc84690f6e1eec3cc876f24c62f3418b834306fe03ec694802d1a8d02ee05d80fb0116070c01b85d918fe0e7c1a88e0106fe12ac6368c91183606c464684152515078604081c301f6022c01b836703c232341bf8c91179a0fac3b441e18102070c245848903c112ae1ae80bb01f60e7c20a91c888cf022c64480fb0386020401b83e51a7e498c3cf876f179a0dfc6a743eb8eea02243518c1b175231b21b3c1c309b2020401d834508ce0c6a07dc08101f6499478e87690ba2070a07dc0fb0116070c040848b091234d464181e1837211a43dd876f0ba103ee23d80bb8916122405d83671586123c5ef80810766283c05a8b88817711c407d83c706ce02042478489076202ea07dc03701f60fac81483ad06e20ecc1c7844d216e114c05b83d90d2607842468489177a)) (q (ReplayFast.packedGroup 6 0x5a41348af705ae07fc0388a2905f61b945ad82618f92262a129c3b11679085e20a8a3a83c329044e88079165d076692c8afe82ff07e4232855d0d061a4483e40cf879a033a09ec397117a05fc0cb41059c1a090c7484101896e130410e826081eb1a6c43882c3054a04c2054c105042d0296052813c8143094c03d403d807a00d2048c42f021e3582046c4f704ed014e7bf875901e900fe05d803e809718ec444403b917a16cc14880a9053223641218e7700764acc38883ed06fe14c473a8e7303b21e0c8c4403b917a0a6446c80a90522090c73b92830ed23c741598a51007614c42a38e7323120b1a01dd2830ede1f7c3b987230daa1da43cc82430b660b5402584c309761344478864f06fe198c739882d095e39ac146811b0baa19dc73a803b087239c41e8835107ee0782025cf1d04860f9c73a803b1ce20d441bf8e73012210e495683691cd60e4416280fa80771e643ba8243196e00ec094834509ee46e41fd804b011a014c6c080a101da45c4077810080a704140c6804506ba1a7c65680151ed60aa414681188097012c0298abb1b010b562dc82c787ce39d2159c5b309d20d6c29284730cf616ac24a4299806a22f414880a911b2139c607877305320b9c9594299806a090c73b81b90b66113427687110cfe150c1598e6b02160a542d8866b09b20d0c14c8a508567071c2df4291871222f2054c8bd071222f4148837f1be637ac6eb8def015200d42e887691e3a48d41f38df0815337ac0548df8852313b41bf8def0b660e246f9844d1bd619fc8bd81c70b7e0f946f192ad1be1093e356824f005206144df428784d20bc4555426b84ce0c2a127c24f040b09ac10289be84d7099c4df424f8d5a01e488284bd0f861f2453f87590dca10740ef81e310a20a44178910b15b506160c2910484771f2c883421f834a3cfa10cc37f12bd084e05286be8207040c05f42078a120f220fac1c900ad043608686f283632acc0c741978cea1dfc1218e22820f15ec0834181892a46420b2c07b05be12120afc245128d03ee1528d2a81b7032c07d40bb853a060204bce21048a3952040c8770346141a02cc1ff04d5010e06480f7200a420a01cc6890ce500d67198039006a0e2471e40358072081c01a8e3b008606dc3b987230655010e0218039010235d408280351c7600e422e853300b238d41aa8087012e46ac1c891c90842204424340978076057a02cc0910076137c1a280db00b21da43b98f1d0dba0db48d591af032a0e5412740358b6a00d40828441007233dc1c8837d235638da040c37d1c6d016e1a28f36807300e46e480430d8a38ca021c249032e38f201cce3300720d0c1c68e3d0086040c020805b06be02041c08e3704de3c841268e1f048a059202dce3300720d0c1c68e3d226a1dcc3918d75006a38ec05d821e80870efc01cc38d012e040c71981b11c7600e405d8d74807338ec0219245007238d41a2805a836318fc6ec40979c66010471c8e3d022e19b414387730eda1c8c3f180971c3e07d45da4035806a35d20cbc2430022387a040c3551c6a38cc1a1805b9c7a385c02d8e3a806b06c42da8e3306860d1c71a8501006a3a5471e40359c66139c01a831d0ee61c8c0408245032e387a0d8c1971c3e017c7198035036238f406d82450ee61c8c10986ce836338cc0cb805f23d245ac1c68666832f017c71980350362065c0088e3c836316d47198343068e38d42808f83093a18e424a87911fbe229c02b41979c66036c0cb87731b921c8c10f40bb8bb201c471980bb1c3e0d3c70b8017087a06c471e40bb817638f410c863b0b66222a10cc23b04320fe211dc67f0b52086444140bb869600d406d90510175087e719863522d609140fa8e1e8427045c71982450082009c13885d10ee61db436e87e3012e19b471c846b040f0e2c6e441f5804e0a340edc2db0ffa027c264821b123d05560448914829f0b4c4b040039f06000a093c98b0d5a0aca07ac193045a03d2071c15d03f601e44dc40d98d56036440382c70c62206c34a859a81b31aac3f88819252101565468a85135a2a2c00ec1ff252900462d9832504de096c12b838d0a9225a4453843d0712015c0aa821324520dfc00880e305c60bbc17885a512e21804205805507ea04a43e880b9013222d43d98f2505b2036400e8ad715d628b43868ae881b326b45478a1b151a2a1c5488a810f5e177c0fd878a803b03645ac89d1161200745ab40d981b227545868a4516b622fc05a81f70d5e08ec79840d9926227044d0870d13a500462d98549064a0e24109837f101648a447888a712d2015c21e826f04b6095c1c68557016e004400c8613114e015c0aa822b029e1a6c32187670cc211541ec83cb07ce1e5c3d982fd1e4a0a34156812704e240fc0ed82070196087c06c8a41151a2c8417281f505fe064c07d421f88ea0ef44774207967a2cd459f8b1b0c0e10043b182d481b315dc06580d916b6419454740d9819615dc35780d91f22181c54341db93a226fc4e588cb1392274c915842512fd053e02b815500f61164300840b00aa1ecc1fa8f2502521f44689821f029e0b640ed89d513a226b44e286ab0ea1076e10381db15d62c942668a90840f2b9c59082e5040d076e32286ab01b22b7c4988a8481b315dc87f81110fe21fdc0ed82ff0f4a1f2c2528b1d164628d485580d885b3) (ReplayFast.packedGroup 6 0x291c4ed8b7d019207f407b41e580c60cfa0f0c5910615077e1c98943116106ee0f88eca830b06144708d92830b0d1c1a58eaa80b3032c2bb805882c70e041d5413b8226002c13483bf05f616d409d85670bda0fcc1f789231566159209dc3c7010e056400b411795ca28b456b8aeb049e2b72089c11716a200a44e8811316b204ec0118ae6827704ec17b8a8c82772a3409d802b022e2d440898b590d5a00a44e88b0902c60b3c1658a4116260514396807100fe441405787c505e2104c3f58bbf1696117c7d9416382262d64584813b0056177c08b8b510d5a00a44e881ff02c629040c28b2f197e105c5a24163827600ac0898b591612177c01489d1022e2d440ff841b197e2d1209dc0290276344c1d6811316b200a44e8811716a207fc0b180f781ee1b941304163805210bc0f0413b82262b9c01489d1022e2d445ac8023151a120c0f180c901962bd459d85910276117c5a5902906e22f841d68207164218bc321831f07960f645a28a2b07fe1d8c192413b805227440658b3b01922bd42c880c502262b9c08b8b5116b2008c54684830d5a07fc25087c30eb204ec5a581a320520dc45f08057075a081c590862f0c86103c51583248277045c5a8811316b21ab401489d103fe12843e1875900462a3461d82f116420914821402388ca008a089c2fb02260bcc5908a8d03260be4573802913a210ac217874d03c2296a089c113148210b417d8029022e00ac5a88b2f05f22c2424089d102b644143e486e50f8a3de429681ff151a2b9c17287d503ca01fc8498b4b018a077c0388b3b06e20f740dd9029236e04a448f83e51091044e17c817b02760bec08b8b510e9a044a09dc11716a2056c597802913a2319417d82e4822f00a44e883bd075e2cbc59d8429148210540b141138856105c0158fb7125903b630785d681d715dc3598792800f001c071c2491321017648190c9124220e2003c8351dc6001c70a810f031a045c7658d2307ad001e1ae86db0226018473480631de60174087817b0e6e3b2c1698117106a3b8c1eb813b0e323bd478791dd055e0ac400385d511d63dba05bc0b702a502660fa809881ab4a347814037816a00da013c027053a19a2067d12504760aa2049c2bd0461022612683110e8e022203ac2cf00550036238848115c629fc5728aeb0d5a19143458a7f15d600341028ae500ea43944a4407588ba2b940fc86ad09421f0c3d691e70f921fcc3c7800d040a035457080b301620efc1d68ae715be207c87f83650ab6033a006c20501aa2b843228ae50d5a06540fc845d15ba128422287c70f860d8c3d287ad23ce0f3c0718a2d01da266c05980b115ba2b9425087c90dca0d8c3e387a501da03dc03a899b01d600341c88399079209a456a400d916600343c68adf01260dac1d885371aa22b9a076c1e30192032c56a8adf1e4a0c7c2018607085e00aa071c1f90d5a12843e187ad23ce0f3c3e486e50f8a1fac0ca8645088a3194071841d0166031c04990cc81ab2b9422e837d01aa07e435684a10f921b9410280eb01ee105c20d8e8281ab03b456f80cb01aa26fc1338ad481db07e435683b307620eb44df8ae715ba032456a8f25063e1064015834d01da407a1aac09f12e10cae324801e864b03140ef8f3b04c9041608282450492377218ec39f071d067612e85b703390c6634d8a988453095c1144101898e0402189c5f30cbd086e051821a8067010401942a383d60a8a0c0c35b03010b9e214884485c715b41bb42d986b20c6216ac3e9131d0b1e2b5845a857716d426242b386ba2a5a000c59900010aa60b588c48533163c4c4428181fe2ac2135c2fd221e25f2129c281057d035e06b810e84771bb415c8164845b0bec17b82f1090a0a242d484bb22f507b615d805681af10b42d9842901ae09bc1e4837f0022106c2f140098b8a00220e4d15f0b3900be05d802e832309b40ac407380e629120b1c0e3168901ce4ea8b3f01c62d1a015c07315d200ac5a980f116b610a41e183c5075e290c5ab89d3167a07ec452855d0c1501ce01583bd16a500ae5748191093200ac4508b5b151e058c5ab83c713a6008e03990cf03be008c3e2416380562d6c0c88a8f02fe2ba2015c2f30055014e05a881d200a424a015c48103222a3c5918ae900a62d5c24c88db039222743298c0b0052274c61b8af7045a2cf45f583710b22039c1d581ed08a61414015840d075a126446d88230e2e10d41f681630e5908b60298b5703222a3c57481d5816a4a920e4c191151e2ba40298b570fc209ac4e94053878e274c0c88a8f15d202d41d88b3d21261b7c06582f31646014c14c419195d20aa45ab83c713a609a41788af7164608b40c880af2336094a0c8c2a916ae0bec1788b2304d22bdc24183c713a607fc5ad8191039207520c8c64715d206440d1906b169a08ec3b042a985520bec5ad42a995d215741548af704ce274c0ff82b305aa0b1c7dc42d583fe2ba42ae88db015e0c4c25f8b3d01ce015c163c1a318762d32159c2a915ee099c4e981ff0d662ba452182b3015e12fc6328b3d075a2cc2159c2a915ee099c4e98ae9204e274c0ff8ae90aba117422f8b4d034607541f392950c5e0dc459e42a995d240341788b22853309a457b42918ade197a0e4c3c713a60f0c5a98291029a0f0c1e381c90a3209a400b86bd10ee0efc473429191b6)))) (q (q (q (ReplayFast.packedGroup 6 0xd1601489fc868300a450343338052271a192c02913b50c360148a0085db00a450142e3805227ca16cc02913f10b5601489ce857b00a44d042af80522782154c02913bd0a4601489b0851300a44ea4287805226ca13bc029137509ce0148a1684db00a44db4257805226d2129c02913ed092601489cc802b00a400a423d85de1982106c7fd0a9a22b204ac28d025e025401a420982822d3c4188b4883cf3f6c92b83330681064615e884e82db16242c6879481270d8c84240878b660c2a007c269001e079c04380930552043a049c269001e079c043894105e619e417d85b3002e0d3c04981f30bf20b8a043c26905f609b400b800f0be616cc0f382f90356198c2ca810f06ba06340038ad711ea254c42780350ac625b2007c5b5001e10bc00782690b660bcc0d5816d010e22f4468802b0c5a038e0718272810f003c17d82f907860bcc53f829108362b6c0158ae315ca2b5c1048ae0801f0be4007826905e60bec1e18087032210d41da85b30cbe0f1c2d6810f05aa005c1fa867d012506461b38aa0810f09a417d82f3078e2aac1368017082e021a007c2f9001e16cc277826905e60f1c00a83f10d0a1fa4328813105f61f6c1e1801703220efc19241ab8902198c2d983c7077e06ac34285750b6a0ec4140801724ae083407b826905f624e2106c5b30b2a212c3fd81dd041906ae1e383bf0356111c17d8c14835719e41e382fb04d2005c5318230830b06147538ea3069236320d0d25306b20dea07bc3c315ba03dc2d681a102d6001c39680f500f6187430c816f16660fcc1f882ec81ef165407b82f7027606aa07bc0f702df00a44e38a83165a008c56e40f781ee2ccc17c890d0c2a16d48f540f782de068407b816f03570bdc143843481ef05bc01482fb085e08f41348e8301ed05be0b7842f02de00a411e89db035629fa11ec00b0076185411e41ab82de1854005802903563a0c01d823d84d216b44a841ab82de00a404386150016359c13485b5016a47ac07b416f965a05bc54141738a3e3ca20b7c029138e05bc0b980b503f206ac5358eed0f921b94839826914a906ae0158f290f921b94839826915dd05ce01489db148e2dec74186b1138505be014826902e62b740b58007007605bc396417382d60d3c0b98492834305ac01e82d6831716cc1d78240830326fc56f801d15c904ce21587a881ff101c4c6405b8aba16f2022c42b1201001607f800521b900f61df82f1001e05141e38083007a120c17b8a6f111d00f6007842f000e00f400782f712a609a4154403d8906011402d83c70106111c00382810762003c0a2803502f60bdc0d783c7002a16cc2ca851123c20e3c01e81a1061a20ac1bd8531098212e426481810512482442785610fce09dc7d090331d4a04ca066c02700c7071c7f3405b800e0bdc1e18071078e275c5b382fb07622da448e8b62808b10b4007c3bf06c9001e003800f0b6a0d942d983c70316234413483b100b5001e022800f0b66033400385b3001e0d940c680cd0952065c031829f0c5a16cc02285b5035616547a083270ede1dac3ef87d90a361792066c365078e033439b839b0762154a066c2690a39016e2bd899f10510116007805b019a024402283c7088e434c0668929038d03361e38083088e176400785b506ca0f0c2d980cd047a09a417b82f905de157c29c9053244e07948a88737065a1124228838e847b03341e38447126503361e3844706ca09a4066816d047a0bcc7f340cd819a018c00785b506ca16cc4a7853907620b6202dc18d06c9011600780450b6a0d4c02d40cd86ca05ac022830504ae094c066826902d903360228365019a0abc00785b50b66165412442578b6616d402283651f960334157800f0b2a0724124c8d100721b448ee8f0f0fae09249049182849316d42d9804506ca0334007853883930b6c12a404580c21b6c1e3804500c2095c22391b2808b018c2da85b3241201842ca88d109523d34022819704d240f435e84f10da20d140e44063801e00ec2da80630b66256c1b488c91bda0d141248ebe86d316cc46480630b6a16cc4ad834f110a165435c435386ca0ec41a94063878e111c2d988bd21a6018c1d8885880b716cc46885b30b2a12a4368805b00710d961e3808686c307f40ff89a686bf0e1c1af86a907862f5a1afc3c317b10d661d8852c869702bc4cd41b1828a06c206ec0dd1dd20d2c76841e586b201ec20381e486af3b5c6d286bb1c850d1e1c688668677359c1218d80864b3d3c454843486230e2c2d24235846a25c2172c62d005509be572855d16a902b632e80ac838b0ab40e2889f10a5050621b921f1062118454840fd8a2e00aa033c02900cd02fe1cf88fa80cf02fc0a0814d002a019c07e826f0efa0d441e483a5073e23ec0088265125e1d2a07ec0bf0282053400a8085002e49fc35e874b0efa112c497406780ce0d4417880fd1f0607d207ec351094e0bec28283e71f3218bc0d1839f0e7d019e0e7808500ce0e9c1a88a9f06ae495c20f83410676216428784c11fbe03f425381ef05f605141788f9901ea0bdc31783c3076e13541bf839c84c301e4130408f811e1b0c5e442cb903a43147c742bd85360a3c7174009a1b200240d942b186e60eaa13bc41b07c1099e30482cd110109860ff8f1513b22142122c4f904ed07c64d689cf08ca275207bcb5d16ee) (ReplayFast.packedGroup 6 0xd8c1a5838e813b145c357809d0ff2203431b409d8dd21bfc20e81e30a45023e2328f8f0f8a1fac7bc87c30eb21f3c35682ff223e44340c981c10c8e3d6c05886710b76055c04e80e9018e023a0efc5f30d0a0f2c53b41bd8b660fe20d3c5b31111067e03681e683171a841074181828a06f20bec5b322f500be153802e82a305ec0ef41438b6648a207ad003086102de22e826a814309e401340878d3a03d2026c91309c9012e0a28436809307ac2114029877a008e2d980b70652035c008838d06fe0e240258023009200a42038405074a0cdc026888b07e901360118405080e02842d9922911e2012c0a8814307ee10041ee81a7009900a62d980b7065200a4043414783f207dc1b3404d8a8a01ea024c17503d240ac02683f70091038670182431d0d02de20b802281430be4025c0230b6600740618219066a0e9416340238142008c061403786160d440a9402380960eb401182f7009610ac2d982ef014248a41a1828d0a4e00da025c3890046051c050804b028605440a5843501ca1d9c070833f0032021c17780b681cb16cc29240e18b661904194861101c20d02025c0230142067c5f6818a804702842d984ed0bee0fcc2e0802301ae10d41c680e500960ca2011c02305ee02840cf8208804716cc050842d0bee067c2ab811300560eb40c082ef05ee0fec02a802302fa2d520f0c20b1db9051e050844081cb051c02440a1843e0eb433d821f03c2039421a83a90141039610f81e101ae03920f0c21f0b66078433d85710ad616cc120841300320c2c4b38152833f16cc185819f03da087e17c801c83db0dc41d685cf0bc5067e06184710b660c2c177819f0b8245ec2b988890a8e49dc20781eb04ca083c1f383e50315067e0cf83ad06860bdc177828d09da13a4215803780220e342d9855711de0fec02a802b006e00ea0cfc5b30616067c0088152833f16cc103830a83170ab4061417d8b6618942ab87d31691008e1c985b30c4a12843e28f7902fa155c011819f04e64a540c58434833f30ec12440238fc21f540118bfa82fb0e4c2d9855715ce2b940be8d510d223fdc575417d855e30ec1b440c3803a0eb400440ad817203ec0b2817d03d901360f4902b0765012e7de818f20560ed2004c5b300120074043804b00222512025c01d0096021c09980288097013400e83af009605ba026c01d075e004402580d70b660e241c68525009a0374425886f12e5013600885b3009a054c185404d8b660c2c20385b3009a00741d383a524523e0c008837f04ca21d4161811b01dd013600e801106fe0e2402680872272178a026c04b003a0ebc06b85b307120e3429280290212007c43380dd10ae0a7c0dc8aa705222a744b9846f1549012e00e83af01ae0dfc2d98389071a06c421a804b00520c2a025c5b307120074202833707ea10340cf801101590026276804b001100be33f843c803b00bc00e867f070d00761c68011003a00ec02685b315ce155c0c0401d8b660134194842d06fe0e24017821f0782030c08d822d120216cc2ab802b0226007402a82cf057a28fc2d38a3c81df097c11d40c3809a0dfc1c485b3065200bc1fa84170d31013621285b3009a10e4239404d805e0e3406180f105fa0b7c02680ee818708b408d8338809b16cc21c802f0b660dfc07888f11f02129c22c9229009a00441c680d7109600ac56e8a8316562ccc2ef8463018510f62d9844d09da45ec0e391e4870f16cc1e091e48673129c2d982fb11e2248a0d9c011007500be21e8445005e03be57f85b3078210542d98514805f10f40788445087a06cc01385b3071a10541e0842900ba149491483391096044c1c38011121a009c02e8129005e139401d832516f6291c5b9925501de45d20d9c5b30cfe0f040d9443d887a111622285b308560fe2222c5b30226155c1c683bd0302004401d80bb003b2c041b6801d160d11062d988f0887b16cc194441f8a2e42321b7cb4106de2d0c5a383c988be409a0b7c16f16650d062d98241056213b42f542ed814e107a142c2ed172a2f2c5dc847d16ed00a62c880e70051087e485821e85070a0c142801b23690ac61b283c9056103267328eb7222e367204ec303019202720c5c3ad068105b620a8152802b00540b640298052062a0c0c0290301039600a80e486c300a41b041d9805207620efc02903bd07c601481f080bb00a402e406f802a01ba050c0150141029600a80a480e700a4039443980522982109c015042508660148218840f00a410342278052089a117c029045d01560148054848300a412041cd8052073221bc0150af910c6014854e858f00541634423802a161220fc0291119104e00a8aac810700a4041440f802a1a9a1c9c0290725103600a896e880700a44ba4401802a1e021ffc02912690fee01488ca81c3005407043f7802a22421f6c0290c050fae014873087c300542f743dd802a16021ebc02914c50f4e014886887a300543ed43cf802a195a1e6c0291d050f2e00a8520879300543a443c7805243ea1e2c0291ab50f060148d1285eb005417a4169802a05a21dbc0150df10ed600a86ee87670054352439b805227ba1ccc02913f50e5601489f086f700a44f64379805227d21bbc02913490dbe01489ca86db00a44e0436b805226b21b4c02913cd0d9e01489e286cb00542694359805226ba1a4c02913d1)) (q (ReplayFast.packedGroup 6 0x7fc35986470382447c7ea8f5b221a3c9c7d480b302162f2413d87350e663e843ef81370bca000415a403d9f1e1f147bc81ff011e04b47ea40018c120c047c787c50fd61f1c403874f0df61f0c35982cd0d9a3fa424f826720d216ec085851302c21ca43ef87450bce09fc000911e802f005c56b402d81961acc0584017960e005c0d7811302fe00b41cc82fd0fc211742308baf205216945d2836300a500b65838113002e07e4011802d007a01041b883130cbe11dc8db8b0b0bb242443e38807075a0e5432d83d906f1010601e8b07002e044c3f0802306262c2c329845d0d0a17640169243075a02a201ec02d05e62c1c08986b3002e00f41cd82530326193443d868b0f860d8c3ac906b20860d241158f25128a0ba41d6807d145500f63f08461160900b600b802d016a0db2016c36d160e00b43e486e521262c02016cb07248e044a00bc04101360194178800f01ce005c0d1847906e20eb481d80571e4a490479c812102d204040354017801e026c01e8b0700ca0bec01682f10086010400b845f0332258c3e187590f5a442c821903104e208ac1b1894505d23c94286806d040101265f0869d08f2068c81d8371181a0694024409b81362a0417d8b0c8137026c0208b070cc6157461d836d204e11740798aa320520bf2079cb0706da409c04d855d18760104079800f160a039c22e81a323c214f402b404980920bd41d540f385e22bf404d836d00820eb43238b070046076480190910f92022c372822b01e602bc1cb409b960e07fc1b64041960e010401e82e305221acc2bb82fb05e20e641cd89a905fe191c3fb87ed01361f2c3ac86012122075c0fe910b06ee076c1388fd70c1a0dea020c04115022c0408981a1015e2c1c0118479071e0d8c07541a182260bec58381ff097e2c32020cb0703fe078c54082fb0342010c0208017005a191c0cc80cb0d5a441c22f8c3b0f86266c123908883432c1c0d08ba507922e820d0c57703ce1fdc0d089a9175d079e58386b3049506862bb8b070d661d843fb89a921fe2e7c82182470341078e17882f300ca2a8c4498aa883b70ddc20d8378811b301c12886d111a2023425441cf928a003a028c16100a213ca0e6c8bd0536065a0d8c2cf1e2106860d0802c83571f8454841a187322ec49528ba482eb2ccc2ae811282d70e3c07ec37100d101ce03981668127024c37b403781fa044a003c007006d059e00381668227001c089415f800e2b9a0adc0070d690566003820682ab001c1134055800e015209dc00708fd0476003820281f3001c0e640f5800e03d207bc00702b50376003875a819f001c11b40a9800e241a04cc0070239020600383c080d3001c1944065800e2a9a021c007173901060038ba2807b001c16c402d800e2eca00cc00717fd005e0038bac801f001c185400b876e0afa003c3bf0b6a006417b803d0786002c2d9802d000e005c78188551182003c0b7402d807a00640168043002e09a411080690082349c0a5818e8083010c00b803d1e06002c020801f07d500f604c803c808701c4021403d87620b1407b8019051a002c2d98595180e005c3fd815f069e0c8a00cc269007a02a403282b70572006401683c30d7a10d469b88710661019601e8019005a0f0c7a78434807b006480180a9005a24142c380e903b200f4032802704d2088c285815480cb00641e1802d086a02a449d817500c900f601680192006241407480a9001616cc14182db117a0f3200cc0a9005a002c2d980cf007a003c13482fd02b20d3c407872d02d6021c11888e911f600647c482dd0342020407b403d890600f2067c0a90106235c13480ce8153005c04cc071000e010e01683c30056081457286b10f6a0ec456f402d8b6a10bc06e8269076202a404c800f0786002c2d9859507fe05bc01687fb10ce0f34378804281bb165417b842f027502661a9880f002d020600585b30b2a301c3fd801f030a0c8c147815e807b00f40d8406580ca0262021c20515be010c56a402d801616cc45c400b805a002c1df83c3002e03740d5826905ee0bc440781cf010234dc396843481bb0f0c13483d7020606ac2d9838b070216d41df83b1002e495c112822101f2142c39680f70cca03740ee897c83630b5c29e81b083730e0418841b38bfe3b7a0b8cda9133217fa020cdeb0f9a010401d8adc808337d4008834f1ba606cc29d80111bee01047da824511a6188c2ca855d05e605c20d9cdf51ba613e46fb804109b20c1c6f7831b048a45ac29d88d30a661da4311855d0b2a0e3c25a81710bba1a046fc417786ba03a20abc06104263162074cd9701d236840ab847b0045055e0748da102ae0a341c681b31005055e0ab80e9018636820abc1571b4636740748da10046126433181771ace4a0c3b787df0f76267401a882d1b160a941d7801c82af017c6cf84d902ae36740748da109da12041c18d9b02ee359c60787691e3a297c6c0833b20ee200c1c8828d0039055e0ab817781d20e346d0415781d23684276805f1b3e13646b38c0f0ee61b743b787bb02ae0fcc01a41579ace03a46d08023093226740dc866314be360419d83ba81d3365c07483fd1acd03a66cb8557020600d42ff86c5051a0a541dc81db1b1501f67a781770c3e01f416f85d30f460bac555407d9e9e05dc30f807b00fa353416e8d36818f0a3c0c240b18596) (ReplayFast.packedGroup 6 0x3c40a180150c463f4c06b83471f06011c00ec00f004600a40b640158046001e213802a800b012c0788007000a050c00a80d7075e007417b819f077a109c293886f005f0fac03e40158022001e1a7805b000a22f400a804b084e37640034015800a0d3c00a80e307e600541a78005095200bc45e85f1032d00be1a18005069e0054071805f00960e7480185390842287a00ac05300960ebc030805f0052495c00a80d7068d0056029806100960ebc0149257003a017c02580f109da2974298801506120a34002916b1bfe37ec26d84f7005e0aac6f288f51ed61c6425a83e50b8637f2030c04b01e20ebc00e828d00a60d3c00280e1033e382441e80e50dc205e2029c00500a601841a783f301c5018602580f10286014c02d80090466035c17b83af0556495c08483ea80b70ef40254053800a014c02d806101c6172c1538f81001e097c12e826312110186014806100a6172c02580f107de109c20a806509da050c0be81a70f621882032c005002a0e3a030c053009603c4002805b01c60384072800909ce05e41468a930ee61c8c5e2405b85b608a2029c04b01e2014c14680c300a600141a781cc80a700c400b82f7009624f402f8005075e219402980d70a720ef41f5405380be001443783ef000a00541c7802907d5012e0258623081200141a78023117a012c468862d00b6038a025c04b0046001400a9130809700141a780230096065c45e8053051a018403282d10eae1d5438f810d23f63a341218e0a80cb00141a78023009605ec087813c80c3012c00280910055016e0118005002a0492029c01700960d3c0118005002a22f40cb829f024a038a025c023000a005447d400785ca2342002c00f0716012c1c680450452005412f83e5000a001c0e582fb017a030431788990339001e02282fd0cf207cc2aa83e0800b012c2fe80450452012c02f838d05ee001400381dd05f2016c1de81751666109c1af80151e4a0a3412f83e507c60e2c2ec842900c2087449f805280c3044c1b283cf0aaa190c187881b0fe616842cf857701ba2cac498830c80b70114114804b00be0e3417b8005000e077417c82a7051a0f941c58103002a019402d4007808a08a402580d5000d016e02f8f2500d201842168113006648248b5821112ca20141ab87190412050478e81a9079e453c14c805b1d0901962fe804a80c3020420c842b0bc5014e1dc896523f225ea025c00f069e040c022825f04ba00c40c5807b024603bc1ef82b704c610fc025844f0659012e22483c480630ab4010c027002d00561bf83810029000e17b8002802b00542e488bd032e00841cb8d61027a0df408284a908961b4412883170ee61b54018862900be10241ad80e3106a188c213829f064e20bc07e842f08c629a2010c5c9002a065c45e81b5095223449048135152500560ab8021002e0dfc2e48381002a22f422584a911a20e5c0db87730daa301c368808d059e4612010c37f0b920e0400a88d1117a0a3415580e30c5a008403080a501a5008646884a9073a301c08a40158b920dfc1c0805f0a060aec007858b097212ec204835b04be02e42138495002a03f417c823c803701d400b4015917a005c11d80ba80270bdc00b823b004d000e027805f0bb2074c0e582fb002e011405783e500a609c430b802f2286004c00d8123023e03140018427085e10ac18282551e9a085412e813301f2005481d81c70c8600840af804b149e0a145af836716de107411c86de8097057c0f082bd06d2093c192402183ba05d45998113050a0d84093400380a6013c022861705f6005c7c98003085a0ef4480802b117e044c167855d057a218451f8a671fe9000e027804500a6185c17d8fe70ffa24548a1802f00be072c001802108520acc07a81dd1219008600d802100260f6c7a6804a80a7013c02f82fb002e040c03281bd122a06440358429084a014c00180c702ea0a5a035c04f00ca0bec48a806b085a030405e81cb001e0674005890480d7000c03483811e4a003a032c045083218ec215820d070202042f1800e809f074c00b8103008a223c0134045820602bc17882f305de0fb41eb8017000a01142ec805f009e0024032800f00d601b4047809500fb01f454140958b22039c0b1408f83ba0b6c195407d82262c9c5998997066501b617782f300da251419e8081122901b6170831906a901ae08980af14fe081457586ab0d0e06e45714065801e0bbc1798009002e01ac0c8816706560194781406b85de03ba032c2ef145603bc7a7404f85e2001402282f3068600a4032803500d61094027406b87ca0e12027c05f04120fbc7228e531af6013c8f48e19069e025a032c2f1000a011401482ef05e601941f783e5084a443c104806b13560d3c385406b8536005a032c3430bb2005c21583ef07ca109420b802b221e082414d811313563b0c064836f07aa09ba002c35d000901161778017001e0bc417980a107da009c0778945003a011403282d3054206ea032c2d3006901161778017029e0bc453f806502f6025402283cc80cb0bc453f82ef002e003c17980a107da009c077894505ba0f5c057820515d62b7c51690e50e5a411c1738ae48093044c0248a1a80a70d741174049944a0af43f08a7b126229ca021c04906e202f41c740178c0a005a020c03d0256133a000cf8f0f8a1fac7bc87c30eb2))) (q (q (ReplayFast.packedGroup 6 0xbdc48040218686400c01b83cd01d1007e011802e803307fc2bb8793252a061c4364015804611c40b5400b83261aac23284a3008100262168015008a0bbc00c802105b6002c00b800901c6065c14f88bc8017005401082db05de005c179800b08560114001800907e20f9c887801f0209008600c801505de005c179800b08560114001802107e20f9c887803f003f1264004801e8043006400a82ef0041007e45b8a25059e04e401d4019802a0bbc00b82f300161264022800306ba0fcc1f783e5221e00640048191041200c200cc00905b604f402440158856006400a80030012197c00f810307da12041fa87650fd20fa200fc01505f210b400a8019001e12040048fc50fd217a4002803b04ca429c4824019802a10b400585f30bf6005c2ec81130d66000c007801f011200ac30084030f8e201c0d882bd1436075451c40158226006400580030932157400a901d004f0eb402a40158016000c2168d6d0032157494a842b019e105c013801f02fe0a1c13b826d06b2191c00a4027868a132c12b40198512002c0898019016a078406583ad167d00660018a90802b181c2bc83030221002e2128027001610ac00c400b804e002c212800f082e00ac16a8b4307a6005421980b516aa28fc0ae82f3003e2c7c59c82ff0326036a013c027084a10b451f40278c46002c2128417000600240a8802702261abc16a8b4316aa02d4303815d05f2005c097801b1e62404c2ec81950cbe2d22013c113002b0b5405a84bf075a2ce2005c4251516000e01b82f705e2000c0e18255002e0bec00a8551019a000c002800f002a037c4b884c909820bdc178821b04aa07d4205842b029a002c310401585e20bdc0018009002a074424b401584aa005c01383ef1529000e007801106ba093400a82f7002e000c0048005117a00e40718397053e065c41a80670da2066c2544015801e017c0018009049a00441a1835d11a20fcc004800500720e5c6b0813d00a1000e17d81af001202bc0818045001e004400f834306ba00cc17b800303a6013c02f811300862594385897b062a00543b7855d0f7611b459f92a50511010e12d809f0aea018c11f40378022003a00fc011000a25147da8954802b00440bb8343049a00240028ebb1cce3b1c26c86c90635004600380150052188c6ec801f02060024468801107e20f9c47d827514f9007e00880f1000e188c01b801f1fce24542149003002e001c3118dd9002a105402181c9114e21e41954043802a00240a981dc803f004400380150052188c6ec800905de0bdc00f804707ae0ebc02185cd03b9010e00386231bb2005400880f10226002412c820d008603fc3fd84150aba01ca023c00911a23ed40684037806e0b4c023801f800e005401486231bb20024140801f11a1011e00386231bb2004400a8113005200240b883af008e15740d94047822603c459f8289245601e42148216806f001c00a80290c46376401a8ec9054217fc75c4011800a0044003862304b2011c21a804b006e027c1aa8841080e015c48b815907da06b2025c25905c208d44208056808f09640038623003e00dc021c103008a027c7de872d1e2e1a3a01bc0070c46376400f8015005200244ad88b9000e00a400486231bb201a4089839f071e117442e803705de0bdc0188e1107f6107c4ab4037802e07241f780ba802b00540ba82f9002a05d40788b2d066601a42c88005128a044c003862305f62a0c3f0845d132a194c4728beb01fa05648db84110546415415f82c0802b005401b800702261abc00480050666010c0788069165a251492381ff04561f1c3e18541100e1d6434a86330bb2197c1798b2b20862c62021c015006e005c00381130d5e188c59985df01b204ec1d78b2721fe1fc447f87ee806f001c3118005129e243413e80e7085201a200ac2f905ee00540b740298c4600da00fc029000e188c00f8043047e400c0a282fb05ee005c0e48fe7004d010e178801f8052434c12d82592006020c39b81e505c206b42148158803b007c08482930309001e0238043003a040c0158427000e00240da8251017e01a2023c007003a040c0218047001212a40158641073a234482b8654808f002402f839d010a14e2021c01d07e600ac02180090c82183c30884ef1f82007408188fa80870074081802b001218f44b880ab11f500be18e8068803b00bc01585f3084e0014007863b003a25c411a825b014e02ac06f81c707c60f9433083ef08a900c6089855d04de06ac144402f808e0bbc017800500a600c47f8894d0056109c034800502a900c6018804705de00bc02181ef0095010e015802f0c7a00c42138005020e010a029c0310056011c177802f000a07a40f583050097026414540478056005c01381c9000a109c021c1cf00d100be0158427001217ac3b3925b0c82159c307861109de00c41e8862b0bb601a4158837301ce15540e281c88053028c176401d800a0042003c007003a0bec5998175022600241998b2d03fe409c61d929508ba2cac0218b26803b00ac0b782f90be6003c002842f003a00c40e48010803b0be400b85f300120bcc08183f108761fa45118131017622f2008c94500d1002601180f10052002417b8011002b0ebc0174011804603c4014800905de011c0578011004603c401480d7028600543118fd3003a21ba023c0290046) (ReplayFast.packedGroup 5 0x400580111521004e21580068023000c575400b8002002c00e8aea8017003c008800f000e007c089801d15ca22cc0058adb002610ac0154013a3aa0bbc00b401182260b540bf8204801f0ef4003c007001e00dc000801f022605bc5728a7f040a22cc5758993022e093c3598261025600f4772400f800e00dc00082f7022d001e213800680030be417d8000800b00dc56e400181e2007c2408005000200ac00d8017003e004c00a8dad001229fa002c01701e2008c2f9800f03be004480183cd000a053a00fca2d003b002401b4015802e04bc1678013800a00d2003c037001a2b72002c013000e06040c68145002e0fc41f98429027e052400a801f004623ec034837507461f4401081ad000a0bcc4be82dd007d004e2168007800e00242158901084a10ac20b8009075a008c081815f0252004c5278367170e2e0c0ae81fb11f615dc06580930305004e081812902b6004c1b188fa8027057c00e8443002500760af82a901d62dfa003c02f004a0f9c1f883f3084e10643b3802311aa00a40f584570c46001c3b380170252159c320849b0c1e0174695801d16fa2ddc5238b6b16ea0b2422f849e805300bc213802307e200941f9876711aa0f9c3118007002e00a42b386410c1e03ec05b803e80530f9c012802f07e61d9c0a68427004617ac20c84ef023200a432085db01da18441588068805f009401b80f4804b14ac012800e80530c84056402586b60fc4081802300be20ec00b8dd9002218f41e6804d023605941c783a100d1008609f806e8027292407582bc801b00041a18037082a0ebc08e40018056004c000800d068600dc0af8a7f028e24041978021013a293a006c3431bb200ac014800120060094009803705f229fc00689931b7d00960008343006e0f32000c01300560d0c01b8001022629fc5728147065d00860af8a7f028e0cbc1b3400180420d0c01b802f0e5a000417c8952800303dc1a18013005600dc5728343022600a401b800103e2490c8828aeb0cda401a000c11300520d0c01b81bf004a1f1c34a8579100e186c57585df002e0bbc53f820515b2000456d402f805e052c00b402f868600ac01481890226004c0118037051a254c043800d040a2b9492185d90bbe1a145754021831a0d0c009802b0052376401b802105e60bbc53f800d002e264c14d8e528043004c015800f0686044c0388029006e093453f8adb040a2b940a39091239e01fc92187c90d220a743f9808b102a167a009c02b00520d0c01b8021028a057c00782f100620814572802f00b207fc0418adf069a490c2c8831f0bb2004c0aa403180e200be0a28169031d00861a18021006e)) (q (ReplayFast.packedGroup 2 0x6007800100122b92000c1130002002c0078007000629fc2ae802680070bdc08980030002004422f86ab0016007c00783c7000e00241d68adf0196004c015801b02e6078403b80188013002400340038016000a008c00b0022000e1b5800304090046005800f0046001c089800914fe120c01689488003) (ReplayFast.packedGroup 0 0x18005085a0002001c00d085e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28277 : (runProg 6 (evenMask 217) (s28277,get4 s28277 0) p28277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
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
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h82 h84 h86 h88 h94 h96 h98 h102 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u96 (R u94 (R u88 Z1643 88) 94) 96)
  have u80 := (R u96 (R u94 (R u88 Z1646 88) 94) 96)
  have u128 := (R u96 (R u94 (R u88 Z1647 88) 94) 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s28277 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3848,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4860,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2212 u44 44),Z5870,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,(R Z6999 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z189,Z4108,Z189,Z189⟩,⟨Z1262,(R (R Z5059 u20 20) u84 84),Z1262,Z1262⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6136,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u94 Z3222 94),(R Z7449 u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4304 u86 86),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5227 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6535 u98 98),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3445⟩,⟨⟨(R Z587 u44 44),Z4700,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5392 u86 86),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2834 127),(R Z6781 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z964 u84 84),Z4911,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 Z2275 108),Z5968,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3068,Z7078,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z227 65),Z4170,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u18 Z1308 18),Z5109,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2477 u44 44),Z6260,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3257 127),(R Z7577 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4392,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1770,(R (R Z5255 u20 20) u84 84),Z1770,Z1770⟩,⟨Z2681,Z6580,Z2681,Z2681⟩,Z3495⟩,⟨⟨(R u79 Z647 79),(R (R Z4734 u20 20) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z2006 104),Z5561,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6827 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3706⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3996,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1075,(R (R Z4934 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2313,Z6028,Z2313,Z2313⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7128 u98 98),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4206 u20 20) u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5182,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2530 113),Z6335,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7682 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u106 Z492 106),Z4494,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1817,(R (R Z5298 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2724,Z6660,Z2724,Z2724⟩,Z3553⟩,⟨⟨(R Z695 u30 30),(R (R Z4770 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5704,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u49 Z2930 49),Z6879,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z4976,Z1167,Z1167⟩,⟨Z2352,Z6088,Z2352,Z2352⟩,⟨Z3175,Z7331,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4252 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 Z1481 94),(R (R (R Z5202 u20 20) u84 84) u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6448,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3393,(R Z7767 u98 98),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z525 15),Z4634,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u108 Z1864 108),(R Z5330 u86 86),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R Z2776 u38 38),Z6713,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3595⟩,⟨⟨(R u15 Z734 15),(R Z4794 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2135,Z5830,Z2135,Z2135⟩,⟨(R Z2986 u42 42),Z6945,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z882 18),Z4890,(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u108 Z2224 108),Z5882,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),Z7008,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z193 u84 84),Z4118,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1286,(R (R Z5068 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6155,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3233 63),Z7458,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4312 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5232 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6547 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3455⟩,⟨⟨(R u108 Z595 108),Z4710,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5408 u86 86),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u127 Z2846 127),Z6791,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3885,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z969,Z4919,Z969,Z969⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5984 u92 92),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3080,(R Z7097 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z238 65),Z4178,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1324,Z5114,Z1324,Z1324⟩,⟨(R u49 Z2509 49),Z6280,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7596 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z459,Z4410,Z459,Z459⟩,⟨Z1786,(R (R Z5271 u20 20) u84 84),Z1786,Z1786⟩,⟨(R Z2696 u84 84),Z6595,(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3503⟩,⟨⟨(R u79 Z659 79),Z4746,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2013 104),Z5573,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u88 Z2889 88),(R Z6845 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4012,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z1095 18),(R Z4944 u86 86),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2331,Z6043,Z2331,Z2331⟩,⟨(R u63 Z3136 63),(R Z7136 u98 98),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4222 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1397,Z5187,Z1397,Z1397⟩,⟨(R u113 Z2534 113),Z6347,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R Z7686 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z500 106),Z4504,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1828,(R (R Z5303 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2733 113),Z6668,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩,⟨⟨(R u94 Z703 94),(R (R Z4776 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u104 Z2081 104),Z5775,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2946 113),(R Z6889 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z5016,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6099,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3189,Z7397,Z3189,Z3189⟩⟩,⟨⟨Z349,(R Z4264 u86 86),Z349,Z349⟩,⟨Z1491,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2568 113),(R Z6460 u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3399,Z7791,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z543 79),Z4642,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1893 u38 38),(R Z5339 u86 86),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6721 u98 98),Z2781,Z2781⟩,Z3632⟩,⟨⟨(R u79 Z747 79),Z4799,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u106 Z2168 106),Z5853,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z2991 u42 42),Z6970,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4897,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2235,Z5930,Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z7034,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4128 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1291,(R (R Z5072 u20 20) u84 84),Z1291,Z1291⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6163,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3238 63),Z7484,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4332,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5243 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6559 u98 98),Z2647,Z2647⟩,Z3463⟩,⟨⟨Z618,Z4718,Z618,Z618⟩,⟨Z1977,(R Z5414 u86 86),Z1977,Z1977⟩,⟨(R u127 Z2852 127),Z6812,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3976,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1046 u17 17),(R (R Z4923 u20 20) u84 84),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 Z2285 108),Z6000,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3093,Z7106,Z3093,Z3093⟩⟩,⟨⟨Z249,(R (R (R Z4190 u20 20) u84 84) u86 86),Z249,Z249⟩,⟨Z1343,Z5156,Z1343,Z1343⟩,⟨(R u49 Z2515 49),Z6288,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),Z7631,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z473,Z4438,Z473,Z473⟩,⟨Z1791,(R (R Z5275 u20 20) u84 84),Z1791,Z1791⟩,⟨Z2700,Z6607,Z2700,Z2700⟩,Z3519⟩,⟨⟨Z678,Z4754,Z678,Z678⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5583,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u88 Z2898 88),Z6850,(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R Z4950 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2341,(R Z6063 u98 98),Z2341,Z2341⟩,⟨(R u127 Z3152 127),Z7162,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4236 u20 20) u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z1420 u20 20) u32 32),Z5191,(R (R Z1420 u20 20) u32 32),(R (R Z1420 u20 20) u32 32)⟩,⟨(R u113 Z2538 113),(R Z6412 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z7737 u98 98),Z3355,Z3355⟩⟩,⟨⟨(R u106 Z505 106),Z4568,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u108 (R u104 Z1849 104) 108),(R (R Z5307 u20 20) u84 84),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u113 Z2744 113),Z6696,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3577⟩,⟨⟨(R u94 Z716 94),(R (R Z4781 u20 20) u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z2104 u42 42),Z5783,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2955 113),Z6917,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨Z1235,Z5046,Z1235,Z1235⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6112,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R Z3200 u30 30),(R Z7425 u92 92),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4282 u86 86),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R (R Z5214 u20 20) u84 84),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨Z2594,(R Z6472 u92 92),Z2594,Z2594⟩,⟨Z3417,Z7795,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z551 79),Z4680,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1899 102),(R Z5374 u86 86),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2796 102),Z6730,(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3639⟩,⟨⟨(R u79 Z753 79),Z4816,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5859,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨Z3002,(R Z6976 u92 92),Z3002,Z3002⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4903,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5956,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3057 127),Z7064,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R Z5084 u86 86),Z1298,Z1298⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨(R u63 Z3247 63),Z7488,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4368,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1735 u38 38),(R (R Z5248 u20 20) u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2668,(R Z6567 u98 98),Z2668,Z2668⟩,Z3488⟩,⟨⟨(R u15 Z634 15),Z4726,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1996,Z5486,Z1996,Z1996⟩,⟨Z2870,(R Z6820 u92 92),Z2870,Z2870⟩,Z3697⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z3984 u20 20) u84 84),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1070 u86 86),(R (R Z4929 u20 20) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2300,Z6019,Z2300,Z2300⟩,⟨(R Z3097 u44 44),(R Z7114 u92 92),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4196 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1382,Z5171,Z1382,Z1382⟩,⟨(R u113 Z2526 113),(R Z6304 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3319,(R (R Z7649 u92 92) u98 98),Z3319,Z3319⟩⟩,⟨⟨(R Z484 u42 42),Z4468,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1812,(R (R Z5288 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u49 Z2713 49),Z6620,(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3536⟩,⟨⟨Z689,Z4764,Z689,Z689⟩,⟨(R u104 Z2064 104),Z5668,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2920 49),Z6860,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3745⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1158 88),Z4969,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨(R u127 Z3163 127),Z7171,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4244 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1471 u30 30),(R (R (R Z5195 u20 20) u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2544 49),Z6436,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,(R Z7763 u98 98),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z517 15),Z4588,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u108 Z1853 108),(R (R Z5311 u20 20) u84 84),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2757,Z6704,Z2757,Z2757⟩,Z3589⟩,⟨⟨(R u15 Z728 15),(R Z4786 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z2110 106),Z5787,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2965,(R Z6936 u98 98),Z2965,Z2965⟩,Z3794⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,⟨Z1242,Z5052,Z1242,Z1242⟩,⟨(R u102 Z2383 102),(R Z6124 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u94 Z3210 94),(R Z7431 u92 92),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4296 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1539 94) 96),(R (R Z5221 u20 20) u84 84),(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩,⟨(R u49 Z2598 49),(R Z6487 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3433,Z7850,Z3433,Z3433⟩⟩,⟨⟨Z562,Z4692,Z562,Z562⟩,⟨(R u102 Z1906 102),(R Z5379 u86 86),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2815 63),Z6739,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3645⟩,⟨⟨(R u15 Z762 15),Z4823,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2203,Z5865,Z2203,Z2203⟩,⟨(R u106 Z3008 106),(R Z6981 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4864,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2214 u44 44),Z5871,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3019 63),(R Z7000 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z190 u84 84),Z4110,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1282,(R (R Z5063 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6139,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u94 Z3223 94),(R Z7450 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4306 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5229 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6536 u98 98),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3451⟩,⟨⟨(R Z588 u44 44),Z4704,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1958 102),(R Z5393 u86 86),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2837 127),(R Z6783 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z965 u84 84),Z4915,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z2278 108),Z5972,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3071,Z7080,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z232 65),Z4172,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1311 u30 30),Z5110,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2478 u40 40),Z6264,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3258 127),(R Z7588 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4404,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1782,(R (R Z5256 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2687,Z6588,Z2687,Z2687⟩,Z3496⟩,⟨⟨(R u79 Z648 79),(R Z4735 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z2007 104),Z5563,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6828 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1082 18),(R (R Z4935 u20 20) u84 84),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨Z3124,(R Z7129 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4208 u20 20) u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5183,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2531 113),Z6336,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7683 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u106 Z495 106),Z4496,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1818,(R (R Z5299 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u113 Z2727 113),Z6663,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3555⟩,⟨⟨(R Z696 u30 30),(R (R Z4771 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5762,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u49 Z2932 49),Z6881,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4054 u20 20) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1174,Z4977,Z1174,Z1174⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨Z3177,(R Z7334 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z343 79),(R Z4256 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1482 94),(R (R (R Z5203 u20 20) u84 84) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2549 49),(R (R Z6455 u92 92) u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R Z7768 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z530 15),Z4636,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1871,(R Z5332 u86 86),Z1871,Z1871⟩,⟨(R Z2777 u38 38),Z6716,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3596⟩,⟨⟨(R u15 Z735 15),(R Z4795 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5831,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R Z2988 u42 42),(R Z6959 u92 92),(R Z2988 u42 42),(R Z2988 u42 42)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),Z4891,(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u108 Z2225 108),Z5890,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3036 63),Z7025,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z194,Z4120,Z194,Z194⟩,⟨Z1287,(R (R Z5069 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6156,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3234 63),Z7459,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4316,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5233 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6548 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩,⟨⟨(R u108 Z600 108),Z4712,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5411 u86 86),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u127 Z2847 127),(R Z6806 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z4920,Z1023,Z1023⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5991 u98 98),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3082,Z7098,Z3082,Z3082⟩⟩,⟨⟨(R u65 Z239 65),Z4180,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1333 94),Z5152,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨(R u49 Z2510 49),Z6283,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),Z7602,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z460,Z4412,Z460,Z460⟩,⟨Z1787,(R (R Z5272 u20 20) u84 84),Z1787,Z1787⟩,⟨(R Z2697 u84 84),Z6596,(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3505⟩,⟨⟨(R u79 Z660 79),Z4747,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2029,Z5577,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R Z6846 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3724⟩⟩,⟨⟨⟨Z88,Z4018,Z88,Z88⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4946 u86 86),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2338,Z6051,Z2338,Z2338⟩,⟨(R u63 Z3138 63),Z7142,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4224 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1398,Z5188,Z1398,Z1398⟩,⟨(R u113 Z2535 113),Z6348,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R Z7687 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u106 Z501 106),Z4510,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1834,(R (R Z5304 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6672,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3564⟩,⟨⟨(R u94 Z705 94),(R (R Z4778 u20 20) u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2083,Z5779,Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6891 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4064,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1218 88),Z5019,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6100,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3191,(R Z7411 u92 92),Z3191,Z3191⟩⟩,⟨⟨Z353,(R Z4266 u86 86),Z353,Z353⟩,⟨Z1492,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R Z6463 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3412,Z7792,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z544 79),Z4648,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1894 u38 38),(R Z5342 u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2787 102),Z6722,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3633⟩,⟨⟨(R u79 Z748 79),Z4807,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u106 Z2169 106),Z5855,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2992,(R (R Z6972 u92 92) u98 98),Z2992,Z2992⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4898,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2241,Z5938,Z2241,Z2241⟩,⟨(R u127 Z3050 127),Z7035,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z206 1),Z4132,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1292,(R Z5074 u86 86),Z1292,Z1292⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6164,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3239 63),Z7485,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u1 Z424 1),Z4348,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5244 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2658,(R Z6560 u98 98),Z2658,Z2658⟩,Z3464⟩,⟨⟨(R u15 Z621 15),Z4720,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1989,(R Z5415 u86 86),Z1989,Z1989⟩,⟨Z2855,Z6815,Z2855,Z2855⟩,Z3684⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3978,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z1048 u17 17),(R (R Z4924 u20 20) u84 84),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2288 108),Z6007,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3094 u44 44),(R (R Z7108 u92 92) u98 98),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z258,(R (R (R Z4191 u20 20) u84 84) u86 86),Z258,Z258⟩,⟨Z1364,Z5166,Z1364,Z1364⟩,⟨(R u49 Z2518 49),Z6291,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),Z7632,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z481 u42 42),Z4440,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1799,(R (R Z5276 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3522⟩,⟨⟨Z680,Z4756,Z680,Z680⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5585,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6852,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),(R Z4951 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2342,(R Z6064 u98 98),Z2342,Z2342⟩,⟨(R u127 Z3153 127),Z7167,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4238 u20 20) u84 84),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z6416,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z7739 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z506,Z4572,Z506,Z506⟩,⟨(R u104 Z1850 104),(R (R Z5308 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2745 113),Z6699,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩,⟨⟨(R u94 Z717 94),(R (R Z4782 u20 20) u84 84),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z2105 u42 42),Z5784,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6920 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3773⟩⟩,⟨⟨⟨Z146,Z4084,Z146,Z146⟩,⟨Z1236,Z5047,Z1236,Z1236⟩,⟨(R u106 Z2380 106),Z6120,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3201 u30 30),(R Z7426 u92 92),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4284 u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z5218 u20 20) u84 84),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2595 49),(R Z6480 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,Z7796,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z555 79),Z4682,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1900 102),(R Z5376 u86 86),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u86 86),Z6735,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3641⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),Z4818,(R (R (R u79 Z757 79) u80 80) u95 95),(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5861,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u106 Z3003 106),(R Z6978 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z943 u17 17),(R (R Z4904 u20 20) u84 84),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5959,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3061 127),Z7067,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4152,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u18 Z1302 18),(R Z5087 u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2470,(R Z6248 u92 92),Z2470,Z2470⟩,⟨(R u127 Z3253 127),(R (R Z7568 u92 92) u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4376,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1736 u42 42),(R (R Z5250 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2669 u20 20),(R Z6568 u98 98),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3489⟩,⟨⟨Z643,Z4728,Z643,Z643⟩,⟨(R Z2001 u40 40),Z5495,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2880 u40 40),(R Z6821 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3986 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1071 u86 86),(R (R Z4931 u20 20) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2302,Z6020,Z2302,Z2302⟩,⟨(R u108 Z3100 108),(R Z7115 u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4198 u20 20) u84 84),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R u113 Z2527 113),(R Z6311 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R (R Z7650 u92 92) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R Z485 u42 42),Z4476,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1813,(R (R Z5289 u20 20) u84 84),Z1813,Z1813⟩,⟨(R u49 Z2717 49),Z6627,(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3538⟩,⟨⟨(R Z692 u30 30),Z4766,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 Z2066 104),Z5670,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u49 Z2921 49),Z6871,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4044,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),Z4971,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2347,Z6079,Z2347,Z2347⟩,⟨(R u127 Z3164 127),Z7172,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4246 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 Z1478 94),(R (R (R Z5196 u20 20) u84 84) u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6440,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3378,(R Z7764 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z518 15),Z4626,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u108 (R u104 Z1861 104) 108),(R (R Z5312 u20 20) u84 84),(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2764,Z6708,Z2764,Z2764⟩,Z3591⟩,⟨⟨(R u15 Z729 15),(R Z4789 u86 86),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u106 Z2113 106),Z5788,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,Z6937,Z2966,Z2966⟩,Z3797⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4100,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1248,Z5053,Z1248,Z1248⟩,⟨(R u106 (R u102 Z2385 102) 106),(R Z6131 u98 98),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u94 Z3212 94),(R Z7432 u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4298 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z5222 u20 20) u84 84),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2610 49),(R Z6488 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,Z7852,Z3434,Z3434⟩⟩,⟨⟨Z565,Z4694,Z565,Z565⟩,⟨Z1923,(R Z5380 u86 86),Z1923,Z1923⟩,⟨(R u63 Z2820 63),Z6744,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3651⟩,⟨⟨(R u15 Z763 15),Z4825,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2204,Z5867,Z2204,Z2204⟩,⟨(R u106 Z3010 106),(R Z6992 u98 98),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4879,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 Z2217 108),Z5872,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3023 63),Z7006,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z191 u84 84),Z4112,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1283,(R (R Z5065 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u102 Z2394 102),Z6140,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3224 u128 128),(R Z7451 u98 98),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4308 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1659,(R (R Z5230 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R Z6539 u98 98),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3452⟩,⟨⟨(R Z590 u44 44),Z4706,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1959 102),(R Z5403 u86 86),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2840 127),Z6784,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),Z4916,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5980,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3073,Z7081,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z233 65),Z4174,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 Z1320 94),Z5111,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6271,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),(R Z7591 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4406,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1783,(R (R Z5257 u20 20) u84 84),Z1783,Z1783⟩,⟨Z2694,Z6591,Z2694,Z2694⟩,Z3498⟩,⟨⟨(R u79 Z657 79),Z4737,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2009 104),Z5565,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6840 u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1083 18),(R (R Z4936 u20 20) u84 84),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z7133 u98 98),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z300,(R (R Z4214 u20 20) u84 84),Z300,Z300⟩,⟨(R (R Z1392 u92 92) u95 95),Z5184,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2532 113),Z6340,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R Z7684 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z498 106),Z4498,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1821,(R (R Z5300 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2731 113),Z6664,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3559⟩,⟨⟨(R Z697 u30 30),(R (R Z4772 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5763,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2940 113),Z6882,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4056 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1181 u95 95),Z4978,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2364,Z6092,Z2364,Z2364⟩,⟨Z3182,(R Z7339 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z344 79),(R Z4258 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u94 Z1483 94),(R (R (R Z5204 u20 20) u84 84) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6456 u92 92) u98 98),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3395,Z7773,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z531 15),Z4638,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1885,(R Z5335 u86 86),Z1885,Z1885⟩,⟨(R Z2778 u38 38),Z6718,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3613⟩,⟨⟨(R u15 Z736 15),(R Z4797 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5834,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z2989 u42 42),(R Z6961 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3864,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),Z4893,(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨Z2229,(R Z5914 u98 98),Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z7032,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4122 u20 20) u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1288,(R (R Z5070 u20 20) u84 84),Z1288,Z1288⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6159,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3235 63),Z7477,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4320,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5234 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6555 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩,⟨⟨(R u108 Z606 108),Z4714,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5412 u86 86),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u127 Z2849 127),(R Z6808 u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z3959,Z35,Z35⟩,⟨Z1025,(R (R (R Z4921 u20 20) u84 84) u86 86),Z1025,Z1025⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5992 u98 98),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3086,Z7104,Z3086,Z3086⟩⟩,⟨⟨Z244,Z4184,Z244,Z244⟩,⟨(R (R Z1338 u82 82) u92 92),Z5153,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u49 Z2511 49),Z6284,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7604,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z470,Z4420,Z470,Z470⟩,⟨Z1788,(R (R Z5273 u20 20) u84 84),Z1788,Z1788⟩,⟨(R Z2698 u84 84),Z6599,(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3506⟩,⟨⟨Z669,(R (R Z4751 u20 20) u84 84),Z669,Z669⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5578,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6847 u98 98),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R Z4947 u86 86),Z1129,Z1129⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨(R u63 Z3140 63),Z7144,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4230 u20 20) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1404,Z5189,Z1404,Z1404⟩,⟨(R u113 Z2536 113),(R Z6404 u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7733 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u106 Z503 106),Z4512,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5305 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2739 113),Z6692,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩,⟨⟨(R u94 Z707 94),(R (R Z4779 u20 20) u84 84),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z2095,Z5781,Z2095,Z2095⟩,⟨(R u113 Z2952 113),Z6899,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z5042,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6107,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3194,Z7422,Z3194,Z3194⟩⟩,⟨⟨Z354,(R Z4274 u86 86),Z354,Z354⟩,⟨(R Z1499 u95 95),(R (R Z5208 u20 20) u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2572 113),(R Z6464 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3413,Z7793,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z545 79),Z4676,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1896 u38 38),(R Z5348 u86 86),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,Z6728,Z2790,Z2790⟩,Z3635⟩,⟨⟨(R u79 Z750 79),Z4813,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z2172 106),Z5856,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z2994 106),(R Z6973 u92 92),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z4900,Z917,Z917⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5942,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u127 Z3051 127),Z7036,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z207 1),Z4136,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1296 18),(R Z5078 u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6168,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z7486,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4352,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5245 u20 20) u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2661,(R Z6563 u98 98),Z2661,Z2661⟩,Z3465⟩,⟨⟨(R u15 Z622 15),Z4722,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1990,Z5469,Z1990,Z1990⟩,⟨Z2859,Z6817,Z2859,Z2859⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R (R Z4925 u20 20) u84 84),Z1063,Z1063⟩,⟨(R u108 Z2293 108),Z6008,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨(R Z3095 u44 44),(R Z7109 u92 92),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z261,(R (R (R Z4192 u20 20) u84 84) u86 86),Z261,Z261⟩,⟨Z1366,Z5167,Z1366,Z1366⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6292,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3317,(R (R Z7643 u92 92) u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z482 u42 42),Z4454,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1808,(R (R Z5286 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3524⟩,⟨⟨Z684,Z4760,Z684,Z684⟩,⟨(R u104 Z2062 104),Z5627,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6854,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4036,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1154 u24 24),Z4956,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2343,Z6068,Z2343,Z2343⟩,⟨(R u127 Z3154 127),Z7168,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4240 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1469 u30 30),(R (R (R Z5193 u20 20) u84 84) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2542 49),Z6428,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,(R Z7740 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z512,Z4578,Z512,Z512⟩,⟨(R u104 Z1851 104),(R (R Z5309 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z6700,Z2750,Z2750⟩,Z3585⟩,⟨⟨(R Z719 u80 80),(R (R Z4783 u20 20) u84 84),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z2107 u42 42),Z5785,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2958 113),Z6930,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3774⟩⟩,⟨⟨⟨Z148,Z4090,Z148,Z148⟩,⟨Z1239,Z5049,Z1239,Z1239⟩,⟨(R u106 Z2381 106),(R Z6121 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3203 u30 30),(R Z7428 u92 92),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4292 u86 86),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u94 Z1536 94),(R (R Z5219 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2596 49),(R Z6483 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,Z7842,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z556 79),Z4684,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1901 102),(R Z5377 u86 86),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R Z6736 u92 92),Z2806,Z2806⟩,Z3642⟩,⟨⟨(R u15 Z759 15),Z4820,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 (R Z2187 u98 98) 106),Z5863,(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z3005 106),(R Z6979 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z4905 u86 86),Z961,Z961⟩,⟨(R u108 Z2273 108),Z5960,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3062 127),Z7069,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4160,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u18 Z1303 18),Z5088,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6255 u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3254 127),(R Z7574 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4384,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5252 u20 20) u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2670 u20 20),Z6572,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3491⟩,⟨⟨(R u79 Z645 79),Z4732,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2002 u40 40),Z5529,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2881 u24 24),(R Z6825 u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3701⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z3988 u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1072 u86 86),(R (R Z4932 u20 20) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2303,Z6023,Z2303,Z2303⟩,⟨(R u108 Z3105 108),(R Z7116 u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4200 u20 20) u84 84),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1387,Z5179,Z1387,Z1387⟩,⟨(R u113 Z2528 113),(R Z6312 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3321,(R Z7657 u92 92),Z3321,Z3321⟩⟩,⟨⟨Z488,Z4482,Z488,Z488⟩,⟨Z1814,(R (R Z5290 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2718 49),Z6628,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3540⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5694,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2926 49),Z6873,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4046,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),Z4974,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2348,Z6080,Z2348,Z2348⟩,⟨(R u127 Z3165 127),(R Z7295 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4248 u20 20) u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1479 94),(R (R (R Z5198 u20 20) u84 84) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2546 49),Z6445,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3380,(R Z7765 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z519 15),Z4628,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5317 u86 86),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2768,Z6711,Z2768,Z2768⟩,Z3593⟩,⟨⟨(R u15 Z731 15),(R Z4791 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z2115 106),Z5824,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2969,Z6942,Z2969,Z2969⟩,Z3799⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4104,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1259 u17 17),Z5056,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R u106 Z2386 106),(R Z6132 u98 98),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u94 Z3213 94),(R Z7433 u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4300 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5223 u20 20) u84 84),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2621 113),(R Z6491 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3437⟩,⟨⟨Z567,Z4696,Z567,Z567⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5381 u86 86),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z2824 63),Z6745,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3652⟩,⟨⟨(R u15 Z765 15),Z4841,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2210 u44 44),Z5868,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u106 Z3011 106),(R Z6995 u98 98),(R u106 Z3011 106),(R u106 Z3011 106)⟩,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u18 Z881 18),Z4882,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨(R u108 Z2223 108),Z5874,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),Z7007,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z192 u84 84),Z4116,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1285,(R (R Z5067 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2401,Z6148,Z2401,Z2401⟩,⟨(R u63 Z3232 63),(R Z7452 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z406,(R Z4310 u86 86),Z406,Z406⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5231 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6540 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3454⟩,⟨⟨Z593,Z4708,Z593,Z593⟩,⟨(R u102 Z1960 102),(R Z5404 u86 86),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2841 127),Z6790,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3884,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4917,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5983 u92 92),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3075,(R Z7095 u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u65 Z237 65),Z4176,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1321 94),Z5112,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6272,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R Z7594 u98 98),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4408,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1785,(R (R Z5269 u20 20) u84 84),Z1785,Z1785⟩,⟨(R Z2695 u84 84),Z6592,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3500⟩,⟨⟨(R u79 Z658 79),Z4741,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 Z2010 104),Z5572,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 Z2888 104),(R Z6844 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1086,(R Z4942 u86 86),Z1086,Z1086⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨(R u63 Z3128 63),(R Z7134 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4216 u20 20) u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1393 u95 95),Z5185,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2533 113),Z6344,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R Z7685 u92 92),Z3327,Z3327⟩⟩,⟨⟨Z499,Z4502,Z499,Z499⟩,⟨Z1822,(R (R Z5302 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2732 113),Z6667,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3560⟩,⟨⟨Z702,(R (R Z4774 u20 20) u84 84),Z702,Z702⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5774,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u113 Z2943 113),Z6886,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 (R u88 Z1216 88) 96),Z4997,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6095,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3183,(R Z7341 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z346 79),(R Z4260 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1490,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1490,Z1490⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6459 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3397,Z7784,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z539 79),Z4640,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1892 u38 38),(R Z5336 u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6719 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3620⟩,⟨⟨(R u15 Z741 15),(R Z4798 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5837,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z2990 u42 42),Z6967,(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),Z4894,(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨Z2230,Z5922,Z2230,Z2230⟩,⟨(R u127 Z3045 127),Z7033,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4124 u20 20) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1290 18),(R (R Z5071 u20 20) u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6160,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3237 63),Z7483,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4324,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5237 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6556 u98 98),Z2645,Z2645⟩,Z3460⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4716,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u102 (R Z1975 u98 98) 102),(R Z5413 u86 86),(R u102 (R Z1975 u98 98) 102),(R u102 (R Z1975 u98 98) 102)⟩,⟨(R u127 Z2850 127),Z6809,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3963,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1026,(R (R Z4922 u20 20) u84 84),Z1026,Z1026⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5996,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R Z3092 u44 44),Z7105,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z247,Z4188,Z247,Z247⟩,⟨Z1341,Z5155,Z1341,Z1341⟩,⟨(R u49 Z2514 49),Z6287,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),Z7611,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z471,Z4432,Z471,Z471⟩,⟨Z1789,(R (R Z5274 u20 20) u84 84),Z1789,Z1789⟩,⟨(R Z2699 u84 84),Z6600,(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3517⟩,⟨⟨Z671,Z4753,Z671,Z671⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5580,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u104 Z2897 104),Z6848,(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4030,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,(R Z4948 u86 86),Z1141,Z1141⟩,⟨Z2340,(R Z6056 u92 92),Z2340,Z2340⟩,⟨(R u127 Z3151 127),Z7151,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4232 u20 20) u84 84),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1410,Z5190,Z1410,Z1410⟩,⟨(R u113 Z2537 113),(R Z6411 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R Z7735 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u106 Z504 106),Z4558,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5306 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2743 113),Z6695,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩,⟨⟨(R u94 Z714 94),(R (R Z4780 u20 20) u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2096,Z5782,Z2096,Z2096⟩,⟨(R u113 Z2953 113),Z6900,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3764⟩⟩,⟨⟨⟨Z139,Z4074,Z139,Z139⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5043,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2375 106),Z6108,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3199 u30 30),(R (R Z7424 u92 92) u98 98),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z364,(R Z4276 u86 86),Z364,Z364⟩,⟨(R u96 (R u94 Z1527 94) 96),(R (R Z5212 u20 20) u84 84),(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩,⟨(R (R Z2593 u82 82) u98 98),(R Z6471 u92 92),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3415,Z7794,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z550 79),Z4678,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1897,(R Z5359 u86 86),Z1897,Z1897⟩,⟨(R u102 Z2793 102),Z6729,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),Z4814,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5857,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u106 Z2997 106),(R Z6974 u92 92),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z940 u17 17) u20 20),Z4902,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5955,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3056 127),(R Z7056 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z212 1),Z4140,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u18 Z1297 18),(R Z5083 u86 86),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3244 63),Z7487,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5246 u20 20) u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2664,(R Z6564 u98 98),Z2664,Z2664⟩,Z3467⟩,⟨⟨(R u15 Z632 15),Z4724,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1993,Z5471,Z1993,Z1993⟩,⟨Z2860,(R (R Z6819 u92 92) u98 98),Z2860,Z2860⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3982 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1065,(R (R Z4927 u20 20) u84 84),Z1065,Z1065⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R Z3096 u44 44),(R Z7110 u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4194 u20 20) u84 84),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1381,Z5168,Z1381,Z1381⟩,⟨(R u113 Z2525 113),(R Z6301 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7648 u92 92) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z483 u42 42),Z4456,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1809,(R (R Z5287 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2712 49),Z6616,(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3531⟩,⟨⟨Z686,Z4762,Z686,Z686⟩,⟨(R u104 Z2063 104),Z5667,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2912,Z6855,Z2912,Z2912⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1156 88),Z4967,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2344,Z6071,Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z7169,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4242 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1470 u30 30),(R (R (R Z5194 u20 20) u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2543 49),Z6435,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3372,(R Z7745 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z513 15),Z4580,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u108 Z1852 108),(R (R Z5310 u20 20) u84 84),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2753,Z6703,Z2753,Z2753⟩,Z3586⟩,⟨⟨(R u15 Z726 15),(R Z4785 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2108 u42 42),Z5786,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2961,(R Z6934 u92 92),Z2961,Z2961⟩,Z3793⟩⟩,⟨⟨⟨Z152,Z4092,Z152,Z152⟩,⟨Z1241,Z5050,Z1241,Z1241⟩,⟨(R u102 Z2382 102),(R Z6123 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3208,(R Z7430 u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4294 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u96 (R u94 Z1538 94) 96),(R (R Z5220 u20 20) u84 84),(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩,⟨(R u49 Z2597 49),(R Z6484 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z7849,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z557 79),Z4688,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1905 102),(R Z5378 u86 86),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2814 63),(R Z6738 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3644⟩,⟨⟨(R u15 Z760 15),Z4821,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u106 Z3007 106),(R Z6980 u92 92),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z963,Z4907,Z963,Z963⟩,⟨(R u108 Z2274 108),Z5967,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3063 127),(R Z7070 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4168,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1304,Z5096,Z1304,Z1304⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6256 u98 98),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3255 127),(R Z7576 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4390,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R (R Z5254 u20 20) u84 84),Z1765,Z1765⟩,⟨(R Z2671 u20 20),Z6579,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3493⟩,⟨⟨(R u79 Z646 79),Z4733,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 Z2004 104),Z5531,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6826 u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3994,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1074 u86 86),(R (R Z4933 u20 20) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2304,Z6027,Z2304,Z2304⟩,⟨(R u108 Z3111 108),(R Z7117 u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4204 u20 20) u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5180,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2529 113),Z6316,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7658 u92 92),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z489 106),Z4484,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1815,(R (R Z5291 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6659,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩,⟨⟨(R Z694 u30 30),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5699,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2929 49),Z6878,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),Z4975,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2351,Z6087,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z7305,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4250 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1480 94),(R (R (R Z5200 u20 20) u84 84) u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2547 49),Z6447,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3392,(R Z7766 u98 98),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z524 15),Z4632,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 Z1863 104),(R Z5323 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2774 u38 38),Z6712,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3594⟩,⟨⟨(R u15 Z732 15),(R Z4793 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u106 Z2116 106),Z5828,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2978,Z6943,Z2978,Z2978⟩,Z3808⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4106,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1260 u17 17),(R (R (R Z5057 u20 20) u84 84) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R u102 Z2388 102),Z6135,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u94 Z3221 94),(R Z7444 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4302 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5225 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),(R Z6492 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3439⟩,⟨⟨Z579,Z4698,Z579,Z579⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5391 u86 86),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u63 Z2826 63),Z6747,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3654⟩,⟨⟨(R u15 Z767 15),Z4848,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2211 u44 44),Z5869,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3013,(R Z6998 u98 98),Z3013,Z3013⟩,Z3847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28277 ok28277)
