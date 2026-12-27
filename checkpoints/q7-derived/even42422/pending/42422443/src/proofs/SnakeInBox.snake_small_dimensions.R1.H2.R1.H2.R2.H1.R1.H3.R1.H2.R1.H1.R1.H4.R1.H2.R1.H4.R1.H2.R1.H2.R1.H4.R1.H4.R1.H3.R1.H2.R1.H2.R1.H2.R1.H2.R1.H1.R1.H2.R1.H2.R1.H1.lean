import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s37851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 882808887433527356) (lf 57349)) (node (lf 1826977) (lf 1409187) (lf 7248216084) (lf 1826977)) (node (lf 1597507) (lf 8855401009271242670104) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 9298239982621621616704) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001325703) (lf 3506487) (lf 1044950569250971730) (lf 92919001325703)) (node (lf 2751782949) (lf 1135012667535679552) (lf 891820483057057828) (lf 2751782949)) (node (lf 1843407) (lf 9298122869240100470812) (lf 1843407) (lf 1843407)) (node (lf 16040911055) (lf 1004423672310235144) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222791) (lf 3490145) (lf 7748398197666958622728) (lf 11745222791)) (node (lf 1071961176664260750) (lf 927836090902626320) (lf 990889780730855474) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 837769597792239670) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130743) (lf 111055640977428) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846101) (lf 878287699444989976) (lf 846753699786588172) (lf 48932092846101)) (node (lf 66524816023593) (lf 9297861658262689251352) (lf 8117540277710028996676) (lf 66524816023593)) (node (lf 16980353181) (lf 117659421818926) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245757) (lf 1004410480183771174) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335431) (lf 3326229) (lf 990899682979577924) (lf 1335431)) (node (lf 2214797329) (lf 138551552737404) (lf 909835981346619412) (lf 2214797329)) (node (lf 1613957) (lf 7084306414808068325404) (lf 1613957) (lf 1613957)) (node (lf 13282160193960349040680) (lf 131956428636256) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033385995) (lf 3178821) (lf 1044956072647655516) (lf 5033385995)) (node (lf 3825541129) (lf 981897981551394894) (lf 111057922768932) (lf 3825541129)) (node (lf 12470512451469747699730) (lf 6862972514117985091624) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679251) (lf 860280996711710732) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 3285391) (lf 7969876220142187741192) (lf 10805715081)) (node (lf 1369155863667081232) (lf 100065222246416) (lf 990899676335603768) (lf 1369155863667081232)) (node (lf 15101272217) (lf 12886310976) (lf 15101272217) (lf 15101272217)) (node (lf 66527500640313) (lf 134153237331988) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 118757994471560) (lf 1008895936929988632) (lf 7453367388276404027404) (lf 118757994471560)) (node (lf 138001394393243) (lf 927836091439497240) (lf 990902975944425546) (lf 138001394393243)) (node (lf 106390194929471084095537184) (lf 102266795671606) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 1098983323579875366) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 1004418178912763974) (lf 4630683653)) (node (lf 8265006124671490523280) (lf 1116988373153112110) (lf 91263223513124) (lf 8265006124671490523280)) (node (lf 50033081278475) (lf 1135001674567352348) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 9298276037806919712880) (lf 8255283307) (lf 8255283307))) (node (node (lf 1206980094371930122) (lf 3342667) (lf 630578717038575624) (lf 1206980094371930122)) (node (lf 96218878664843) (lf 1117015863829921888) (lf 882796790993584166) (lf 96218878664843)) (node (lf 16443400389) (lf 8855274917277769089064) (lf 16443400389) (lf 16443400389)) (node (lf 9224480056519836713138) (lf 1004421473555382284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 945853788618670227) (lf 3391869) (lf 1098953083654602760) (lf 945853788618670227)) (node (lf 16443220147) (lf 9298023783451228373008) (lf 115455969345592) (lf 16443220147)) (node (lf 138003542139083) (lf 1117005968829251662) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410180968664) (lf 108858027065380) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1286173) (lf 1008913529384468508) (lf 9002983962463372509196) (lf 1286173)) (node (lf 12685107357) (lf 6863008534118911098904) (lf 12685107357) (lf 12685107357)) (node (lf 1892581) (lf 9150512902146787754038) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1004410480989077554) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 990902975072010314) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 981891933633462330) (lf 97863783039012) (lf 88859811084653856798556166)) (node (lf 14832722117) (lf 7600923335263932383260) (lf 14832722117) (lf 14832722117)) (node (lf 1639371844329750628) (lf 105012487716872) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 11611119757) (lf 3211609) (lf 74774038609928) (lf 11611119757)) (node (lf 12617883818) (lf 9150287701274697891856) (lf 8560280133385698639910) (lf 12617883818)) (node (lf 65426781003847) (lf 8265123222106065813544) (lf 65426781003847) (lf 65426781003847)) (node (lf 2040053) (lf 91265840758804) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546404981246148614) (lf 94568939913232) (lf 909804095509135372) (lf 84023517546404981246148614)) (node (lf 93696104730989123407757334) (lf 9298167898639304491024) (lf 7969939299124273365052) (lf 93696104730989123407757334)) (node (lf 1567305453124927516) (lf 100067235512366) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 9298289549712696230074) (lf 127558314950692) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 1008913530189774888) (lf 846767993437601812) (lf 103914654638221)) (node (lf 516155) (lf 7896071238244798824472) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 119859653066816) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 122609103093816) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 90119) (lf 3195149) (lf 1044940129527726140) (lf 90119)) (node (lf 1826971) (lf 117660831809622) (lf 909830483788398612) (lf 1826971)) (node (lf 680003) (lf 9150566928849641881624) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 123159127523406) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001391241) (lf 3391803) (lf 1098993770618060882) (lf 92919001391241)) (node (lf 3825541159) (lf 14362894422) (lf 990899676335603748) (lf 3825541159)) (node (lf 16174932113) (lf 819749701456150568) (lf 16174932113) (lf 16174932113)) (node (lf 1974385) (lf 74774039224328) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3228003) (lf 846751500763332616) (lf 1187857)) (node (lf 3154452497) (lf 1116987275252531216) (lf 9002920932959310135346) (lf 3154452497)) (node (lf 66526426882073) (lf 963870387358842934) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 122609640030228) (lf 16577781943) (lf 16577781943))) (node (node (lf 84626873552489231146975240) (lf 107213927677976) (lf 945832893065134092) (lf 84626873552489231146975240)) (node (lf 1531963) (lf 6862945483724127797272) (lf 990899677409542212) (lf 1531963)) (node (lf 778327) (lf 138550143057966) (lf 778327) (lf 778327)) (node (lf 141304224522429) (lf 1004413778718703654) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3522841) (lf 1044942872669577284) (lf 1335443)) (node (lf 6509830161) (lf 11677319203) (lf 972888576092618772) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 8264898035527627112476) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835915945) (lf 138554572243056) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476770955) (lf 3293509) (lf 120953527591004) (lf 11476770955)) (node (lf 128104447402121) (lf 1135020368882270286) (lf 115455969345572) (lf 128104447402121)) (node (lf 14430134419) (lf 9297942731852075089960) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 882782499154460684) (lf 8255332403) (lf 8255332403))) (node (node (lf 1812111379) (lf 3277173) (lf 7748542312855034740744) (lf 1812111379)) (node (lf 11289920813158002606098) (lf 9297978747454954586128) (lf 909835981346619448) (lf 11289920813158002606098)) (node (lf 1794139) (lf 1008911881190768704) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 122606686879780) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959644171) (lf 1116999920173121560) (lf 7748524300655548481548) (lf 3959644171)) (node (lf 9224227824150620029098) (lf 1080958478770372632) (lf 990907373990936658) (lf 9224227824150620029098)) (node (lf 17248821465) (lf 105565330604086) (lf 17248821465) (lf 17248821465)) (node (lf 2056415) (lf 882798991828877354) (lf 2056415) (lf 2056415)))) (node (node (node (lf 107761535877253) (lf 3260709) (lf 1004423676470984774) (lf 107761535877253)) (node (lf 417827) (lf 878307492667850806) (lf 972868784883023908) (lf 417827)) (node (lf 12175328519691862294538) (lf 8043564128240474112028) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266891) (lf 127558314950719) (lf 8255266891) (lf 8255266891))) (node (node (lf 9731940491) (lf 3490127) (lf 7453115184498247565320) (lf 9731940491)) (node (lf 129204227498123) (lf 1135043458626453624) (lf 990883183661088806) (lf 129204227498123)) (node (lf 16443482309) (lf 8265006128515753967656) (lf 16443482309) (lf 16443482309)) (node (lf 1675407239156768882) (lf 1044940126306500620) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1243008891927830546) (lf 3383707) (lf 882782497342128140) (lf 1243008891927830546)) (node (lf 1999026) (lf 123154966773776) (lf 1098997064119550008) (lf 1999026)) (node (lf 138003407790235) (lf 1008926174841929818) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 122609103093796) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521685) (lf 94569274605603) (lf 91262015537172) (lf 51129505521685)) (node (lf 12953559213) (lf 8043600154838469885976) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 105565599039546) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 972882534818578482) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 1044957722653294666) (lf 13355901063)) (node (lf 96218610196615) (lf 12885426211) (lf 108856349229092) (lf 96218610196615)) (node (lf 1613965) (lf 9150449837458353291292) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 882780300131205128) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3391835) (lf 882780298319003656) (lf 1140973575)) (node (lf 12617883788) (lf 6715371526736136437776) (lf 1044928579018096682) (lf 12617883788)) (node (lf 103367511432038939215151126) (lf 9298167911833444024360) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 122607492284436) (lf 2023543) (lf 2023543))) (node (node (lf 14429659287) (lf 878304191582781456) (lf 1044912086343516172) (lf 14429659287)) (node (lf 855784546461073558) (lf 6198808653873847435288) (lf 8560280145480326545468) (lf 855784546461073558)) (node (lf 139103322218715) (lf 7084387489496965791790) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 134153237332004) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 990879889489084556) (lf 1080971124227833896) (lf 1098969576328445972) (lf 990879889489084556)) (node (lf 1564859) (lf 9150449835259330035736) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 138551351017536) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 118753631862840) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 909834889686761540) (lf 77978150488493595035746308)) (node (lf 1564815) (lf 131952938975267) (lf 1044938474622779412) (lf 1564815)) (node (lf 1728707) (lf 9298167903037351002136) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 123159664394326) (lf 16040911047) (lf 16040911047))) (node (node (lf 756688309946753158) (lf 3522875) (lf 1004423677678944344) (lf 756688309946753158)) (node (lf 57728185999399) (lf 15033983072) (lf 972886377069330468) (lf 57728185999399)) (node (lf 16175079569) (lf 927836092513239080) (lf 16175079569) (lf 16175079569)) (node (lf 7584194665) (lf 1099000913752653832) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140957193) (lf 3211625) (lf 972852292208754696) (lf 1140957193)) (node (lf 7583686673) (lf 7084333429808762830864) (lf 882808885621522488) (lf 7583686673)) (node (lf 12691900407449987498008) (lf 1116992774689718326) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 66528440393833) (lf 122610311200788) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107194376) (lf 878307490654584856) (lf 76973062160396) (lf 84628054252200188107194376)) (node (lf 94905178124558541550665770) (lf 8855193843688383250456) (lf 8117477228414757322822) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 8855401021365870575662) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345000124) (lf 1004421475300212774) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 872488965) (lf 3490077) (lf 122608700719172) (lf 872488965)) (node (lf 10805813393) (lf 927848737299611694) (lf 990907372917112852) (lf 10805813393)) (node (lf 127008023109831) (lf 783720903631814684) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 8265123242996786741326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3227975) (lf 127550597431391) (lf 11476885643)) (node (lf 127554691580040) (lf 1080981571400237142) (lf 118754504278052) (lf 127554691580040)) (node (lf 120410953375891) (lf 8264961092519480180776) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846332147) (lf 909832137485139980) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 3375481) (lf 9002920909869565952008) (lf 5570256915)) (node (lf 16308953267) (lf 9150422809263519252496) (lf 945866977925742648) (lf 16308953267)) (node (lf 67626072694859) (lf 13825835086) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283609) (lf 12818251812) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 107213927710748) (lf 8117477196528920117260) (lf 12550643867)) (node (lf 1548349) (lf 7084333434206809341976) (lf 1044956067077619804) (lf 1548349)) (node (lf 876645) (lf 9150449851752004452406) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 972882534281707562) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764803079) (lf 3211559) (lf 108858899685446) (lf 4764803079)) (node (lf 1315073083908046852) (lf 1008913531129298998) (lf 1098969576328445988) (lf 1315073083908046852)) (node (lf 14698504331) (lf 9297942725255005323292) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 122604673466376) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743109) (lf 3277139) (lf 630578721870413832) (lf 95117487743109)) (node (lf 129205167022219) (lf 8264825971336519286800) (lf 8560136018197622521894) (lf 129205167022219)) (node (lf 134154915823812) (lf 117659019165736) (lf 134154915823812) (lf 134154915823812)) (node (lf 16712114419) (lf 122604942622732) (lf 16712114419) (lf 16712114419))) (node (node (lf 1237015) (lf 3539327) (lf 972854491231715340) (lf 1237015)) (node (lf 31339772796967) (lf 8265069165716397735952) (lf 127550597431352) (lf 31339772796967)) (node (lf 9224371956933029609626) (lf 1080987067414872160) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 118760074313764) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 783718705078321192) (lf 108856349065236) (lf 51131384569877)) (node (lf 139101174472877) (lf 9297978751853001097240) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892515) (lf 131953878499386) (lf 1892515) (lf 1892515)) (node (lf 17249050865) (lf 1099000916571226162) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 1098989367538212938) (lf 22541666230281)) (node (lf 100617059360903) (lf 1008913531800387648) (lf 120952453529636) (lf 100617059360903)) (node (lf 1695823) (lf 119857237147676) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1004413776705437704) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301723143) (lf 3244381) (lf 990866690986508296) (lf 5301723143)) (node (lf 3154436111) (lf 8855193839290336739344) (lf 7969876238833885413418) (lf 3154436111)) (node (lf 135804250415303) (lf 837765199745728558) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986896983) (lf 103358321360916) (lf 7986896983) (lf 7986896983))) (node (node (lf 14429642887) (lf 13087408144) (lf 6936723446222775697420) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 6862891440528599253016) (lf 7969885260326791331908) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 9150422825756193669166) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366109) (lf 1004396186532397094) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 990895282853224588) (lf 107214062059566) (lf 990889780730806292) (lf 990895282853224588)) (node (lf 4362575929) (lf 119856968712216) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 8265105220901695832128) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 127556167467064) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3178773) (lf 945863680263340100) (lf 1335429)) (node (lf 2214830105) (lf 136350985551907) (lf 972885277557686292) (lf 2214830105)) (node (lf 1459221259480481796) (lf 774711505353768988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15503777959) (lf 123159932829786) (lf 15503777959) (lf 15503777959))) (node (node (lf 1812045835) (lf 3440961) (lf 118760074477656) (lf 1812045835)) (node (lf 7046766629) (lf 16644333688) (lf 945866977925742628) (lf 7046766629)) (node (lf 50033618214931) (lf 1080958479844114472) (lf 50033618214931) (lf 50033618214931)) (node (lf 140753663541480) (lf 105012755988492) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724190736521) (lf 3244397) (lf 1098953083654176776) (lf 79724190736521)) (node (lf 7583834129) (lf 8855220860888101011472) (lf 891820483057057848) (lf 7583834129)) (node (lf 14564384921) (lf 1008908582655885370) (lf 14564384921) (lf 14564384921)) (node (lf 66528306077785) (lf 7248273428) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972865490711134344) (lf 927848735823216664) (lf 7969840193544191967244) (lf 972865490711134344)) (node (lf 103916399648923) (lf 819749700382408728) (lf 8117540281008563880010) (lf 103916399648923)) (node (lf 53332555800609) (lf 9150593962542034059310) (lf 53332555800609) (lf 53332555800609)) (node (lf 115457138689183988937637950) (lf 1044957720237375526) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1409392645) (lf 3440927) (lf 909835989198389318) (lf 1409392645)) (node (lf 12953329817) (lf 1080959575597105187) (lf 120953527566356) (lf 12953329817)) (node (lf 1035945575395639430) (lf 981879287236476956) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465768) (lf 9298167937122211463254) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1155085) (lf 3195211) (lf 1099005867393450088) (lf 1155085)) (node (lf 32438747488267) (lf 1008926176385433690) (lf 127550597431332) (lf 32438747488267)) (node (lf 14564352197) (lf 7084387486198430908456) (lf 14564352197) (lf 14564352197)) (node (lf 16577880243) (lf 945832893937762316) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 3539321) (lf 8560262102494514708488) (lf 14161207443)) (node (lf 102816619585683) (lf 8043645186436697161744) (lf 111057922768952) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 16107536496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315284712) (lf 107764957872164) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 13087506460) (lf 945832894810177548) (lf 12550627467)) (node (lf 68723839311901) (lf 8264925054926368129048) (lf 68723839311901) (lf 68723839311901)) (node (lf 942183) (lf 123157516910646) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1044957720505810986) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3162411) (lf 972888583004946506) (lf 4765048839)) (node (lf 1315106069256880132) (lf 12482797626) (lf 990885382684229668) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 9150404801462079504412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 1004396184519131144) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11611021453) (lf 3424599) (lf 846751500763037704) (lf 11611021453)) (node (lf 8633913990596238000266) (lf 85771570872336) (lf 8560199068592405823526) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 138549740404776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980582645) (lf 12818087956) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 123158389325859) (lf 747674506507878412) (lf 5838675991)) (node (lf 30239992635415) (lf 8265123208911926280208) (lf 7969876248729490063420) (lf 30239992635415)) (node (lf 53332555816989) (lf 1135039059036438640) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 120952655151140) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 11274616867) (lf 120952453365780) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 9150422813661565763608) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990851) (lf 9150666026733141884986) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 108864469516344) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 9740061028098951421958) (lf 3309875) (lf 990907379560972370) (lf 9740061028098951421958)) (node (lf 8486285992611741450374) (lf 1116998268757737507) (lf 882808885621522468) (lf 8486285992611741450374)) (node (lf 12322920488879339913230) (lf 138548935098396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 972882532000006152) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745239183) (lf 3375457) (lf 747672308692598792) (lf 11745239183)) (node (lf 96218744414351) (lf 819749699845537808) (lf 9002956957358282653738) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 1008901985586118702) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113038991888536552793096246) (lf 122608700391444) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 31337759301653) (lf 1008913528579162128) (lf 7748398199865981878284) (lf 31337759301653)) (node (lf 31339772715033) (lf 8043483061248158040088) (lf 8117477227315245695044) (lf 31339772715033)) (node (lf 16980386013) (lf 8265006131814288850990) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658288700) (lf 122606687027238) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 107214867365946) (lf 115454224302100) (lf 1319067)) (node (lf 106115624304800) (lf 138548666662936) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547845) (lf 8855446067257749012544) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 7248535608) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 1004410481660166204) (lf 90117)) (node (lf 1269911) (lf 1409091) (lf 134148203675668) (lf 1269911)) (node (lf 565315) (lf 9150548914451132366872) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 9298276011418640646208) (lf 7047274535) (lf 7047274535))) (node (node (lf 84122371432581) (lf 3522871) (lf 1044957723190165586) (lf 84122371432581)) (node (lf 31338833174565) (lf 13826023502) (lf 909834881834975268) (lf 31338833174565)) (node (lf 1974479) (lf 8855446047466539712540) (lf 1974479) (lf 1974479)) (node (lf 16040911023) (lf 1044940126038065160) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706439) (lf 3514795) (lf 801715504221143048) (lf 13892706439)) (node (lf 1071961176664227982) (lf 963864887921655824) (lf 1098976173398360114) (lf 1071961176664227982)) (node (lf 1777753) (lf 864791195556511798) (lf 1777753) (lf 1777753)) (node (lf 16577880279) (lf 111057050353684) (lf 16577880279) (lf 16577880279))) (node (node (lf 48930482233353) (lf 94568200822808) (lf 882782497342423052) (lf 48930482233353)) (node (lf 66524816023577) (lf 774711505085333528) (lf 8560262135479863541828) (lf 66524816023577)) (node (lf 1826911) (lf 123156980039726) (lf 1826911) (lf 1826911)) (node (lf 139105067049149) (lf 1004411579695415334) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597575) (lf 3293463) (lf 990899676537126980) (lf 1597575)) (node (lf 4362346521) (lf 878301994572759086) (lf 990900775847247892) (lf 4362346521)) (node (lf 56630687948871) (lf 92369446043676) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196222757368004648) (lf 136354475212896) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5033517067) (lf 3195205) (lf 1044956066809110620) (lf 5033517067)) (node (lf 7046897705) (lf 1008919579315667022) (lf 1098989367538040868) (lf 7046897705)) (node (lf 12470512453668770955282) (lf 7084333443002902364200) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7852679219) (lf 105012756152332) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 3482023) (lf 8117450172732132589576) (lf 720655664502898824)) (node (lf 1466419) (lf 8264961079325340647440) (lf 1044942872669356088) (lf 1466419)) (node (lf 16711884953) (lf 927847087897952320) (lf 16711884953) (lf 16711884953)) (node (lf 113643749955258445950943320) (lf 134155384815636) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 7969876222341210996748) (lf 1269787)) (node (lf 102816351084699) (lf 963864888458526744) (lf 9003002010946742485066) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 8855274924974350483510) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 1098969576328912934) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 972886377539240006) (lf 4630814725)) (node (lf 303139) (lf 1116999921649516590) (lf 846767993437601828) (lf 303139)) (node (lf 12175328519692063694914) (lf 6715398554930970476572) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 14965792788) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206980094170578948) (lf 3359055) (lf 6124949611188743929864) (lf 1206980094170578948)) (node (lf 129204361732267) (lf 1135030264486920288) (lf 891803990382542886) (lf 129204361732267)) (node (lf 14832836805) (lf 9150422822457658785832) (lf 14832836805) (lf 14832836805)) (node (lf 2007157) (lf 990896930777956364) (lf 2007157) (lf 2007157))) (node (node (lf 15944596496403) (lf 3416479) (lf 76968230027276) (lf 15944596496403)) (node (lf 1540274) (lf 113259361976336) (lf 990910671452045368) (lf 1540274)) (node (lf 138003542139035) (lf 1008923975818674262) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 122608834625572) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 1080971123422527516) (lf 8560280119092047478796) (lf 33537051025429)) (node (lf 16980091067) (lf 7084369463003828371480) (lf 16980091067) (lf 16980091067)) (node (lf 1925349) (lf 9150593966940080570422) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1004411580500721714) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 1004423676739420234) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 1008913531397734458) (lf 1098976173398310948) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 8043645193033766928412) (lf 13624713357) (lf 13624713357)) (node (lf 1639378441600868458) (lf 74773166489608) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 1098953083653881864) (lf 6346382602072256233604)) (node (lf 11611226252) (lf 9297861653864642740240) (lf 1044926380263669798) (lf 11611226252)) (node (lf 47834326425623) (lf 9298140890235679752232) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 122606686879764) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893331) (lf 107213927612432) (lf 945832893064970252) (lf 10268893331)) (node (lf 93696104730988573316399126) (lf 9150666003643397701648) (lf 8117513251714218213436) (lf 93696104730988573316399126)) (node (lf 1567320846287716380) (lf 8264961095818015064110) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2072701) (lf 12818677796) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 1080956277062172707) (lf 909818389160312852) (lf 121508719763613)) (node (lf 516151) (lf 8043645190834743672856) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 123158187999296) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 115455096930360) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 891820491177246788) (lf 155655)) (node (lf 1237135) (lf 119859855065178) (lf 945859281344233492) (lf 1237135)) (node (lf 1614019) (lf 9298140881439586730008) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 131955220676686) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 3440955) (lf 1099000918718709842) (lf 684626317392527492)) (node (lf 2751782921) (lf 14630469699) (lf 1044942872669356068) (lf 2751782921)) (node (lf 1974497) (lf 837764099965665320) (lf 1974497) (lf 1974497)) (node (lf 7584211053) (lf 122604674187272) (lf 7584211053) (lf 7584211053))) (node (node (lf 1140973581) (lf 3260771) (lf 882780298319167496) (lf 1140973581)) (node (lf 7583686697) (lf 1135001673762045968) (lf 9003001997752602951730) (lf 7583686697)) (node (lf 66526963769369) (lf 981884785868357686) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577650871) (lf 118760074313748) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054144109948558278664) (lf 878297595049787416) (lf 972854491232010252) (lf 84628054144109948558278664)) (node (lf 33539064487979) (lf 7084306412609045069848) (lf 1044942872938086468) (lf 33539064487979)) (node (lf 778319) (lf 8265069182209072152622) (lf 778319) (lf 778319)) (node (lf 139104664395965) (lf 945860936248999974) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3375389) (lf 1044957722250641476) (lf 1597587)) (node (lf 6510092321) (lf 11678277678) (lf 990902974870536212) (lf 6510092321)) (node (lf 12027736546106338197510) (lf 8855193845887406506012) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803301) (lf 138555109113976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624254603) (lf 3342661) (lf 122610311331932) (lf 13624254603)) (node (lf 11342758024) (lf 981902379597906006) (lf 1098993765584617508) (lf 11342758024)) (node (lf 16309248211) (lf 6863008542915004121128) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 1004410478438940684) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 3309941) (lf 7969903241739952013320) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 7084387473004291375120) (lf 972886377069330488) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1080969475228827712) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 105014769303588) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 1135014318682636312) (lf 7969885229540465754124) (lf 6107389979)) (node (lf 9224227824150620029082) (lf 1116987275789402136) (lf 8560280160873489334360) (lf 9224227824150620029082)) (node (lf 15101272225) (lf 7600923349557583544374) (lf 15101272225) (lf 15101272225)) (node (lf 2056383) (lf 1004410480452206634) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3309861) (lf 1044943978019749958) (lf 1105927)) (node (lf 1368227) (lf 13087719478) (lf 990883183660941348) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 8264925057125391384604) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266859) (lf 127556167467103) (lf 8255266859) (lf 8255266859))) (node (node (lf 95118293049483) (lf 3539279) (lf 7748263089678137262088) (lf 95118293049483)) (node (lf 102816082649227) (lf 774702708455309328) (lf 1044926379994841126) (lf 102816082649227)) (node (lf 1098999269854691524) (lf 8855301938875533361192) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 1675405039932162148) (lf 1044957718492545036) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1243006692703223812) (lf 3408255) (lf 891789696731086860) (lf 1243006692703223812)) (node (lf 16376103090) (lf 131951059927056) (lf 1044956066809086008) (lf 16376103090)) (node (lf 9224371956933029675210) (lf 1080983768879988826) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 115461539381284) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129505521677) (lf 94569275613224) (lf 3758391316) (lf 51129505521677)) (node (lf 12953559197) (lf 8264961083723387158552) (lf 12953559197) (lf 12953559197)) (node (lf 1925351) (lf 8855301948771138011194) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 1004423675128807474) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 111063493083210) (lf 13356032135)) (node (lf 127005338443943) (lf 12886237248) (lf 111055640920100) (lf 127005338443943)) (node (lf 1810573) (lf 9298023790048298139676) (lf 1810573) (lf 1810573)) (node (lf 7584211023) (lf 1004410478170505224) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 3440987) (lf 909801896485879816) (lf 3154255887)) (node (lf 1433647) (lf 7084306408210998558736) (lf 93465736577066) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 9298239969427482083368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 12818251796) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 864780748316999696) (lf 76973061996556) (lf 12282159251)) (node (lf 1107989974220161190) (lf 774704908015468568) (lf 990895279363031100) (lf 1107989974220161190)) (node (lf 123709890977949) (lf 102266258800686) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 134148203995172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 990895282853224602) (lf 1134999476013858856) (lf 846770192460890132) (lf 990895282853224602)) (node (lf 1564855) (lf 9298023787849274884120) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 8265069192104676802624) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 122610042732600) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 909834883244310596) (lf 1106053)) (node (lf 1826959) (lf 131952939393136) (lf 103361341259796) (lf 1826959)) (node (lf 1613893) (lf 9150666008041444212760) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 131955757547606) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309946753156) (lf 3350935) (lf 1044953873624399960) (lf 756688309946753156)) (node (lf 57727112241161) (lf 16107044899) (lf 990900775847247908) (lf 57727112241161)) (node (lf 131956429406352) (lf 963864889532268584) (lf 131956429406352) (lf 131956429406352)) (node (lf 8657969261) (lf 105012755857420) (lf 8657969261) (lf 8657969261))) (node (node (lf 2214731789) (lf 3309929) (lf 990866690986672136) (lf 2214731789)) (node (lf 4362412049) (lf 95667175669776) (lf 990895278289027128) (lf 4362412049)) (node (lf 1549304248486510616) (lf 1135007173199233078) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 66528440393817) (lf 127556167467028) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 119307280507017) (lf 10200834072) (lf 1098955282677432332) (lf 119307280507017)) (node (lf 94905178124558541550665754) (lf 9150341748868272947224) (lf 8117513257211776352326) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 9150548926545760272430) (lf 1827023) (lf 1827023)) (node (lf 1153060609606779068) (lf 990896932522786854) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 1098986074036666436) (lf 1409359877)) (node (lf 12953329821) (lf 963877534318641198) (lf 115455969345556) (lf 12953329821)) (node (lf 1035945575865442498) (lf 819749700650844188) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 8265123247394833252438) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 13624369291) (lf 3260743) (lf 127558314983528) (lf 13624369291)) (node (lf 127554691580040) (lf 1117010366271782998) (lf 1098997064119549988) (lf 127554691580040)) (node (lf 133605361344659) (lf 8855256902879259574312) (lf 133605361344659) (lf 133605361344659)) (node (lf 16443662547) (lf 909804096918732812) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 3424633) (lf 945830695786921992) (lf 5570453523)) (node (lf 12550824083) (lf 9297996761853464100880) (lf 972888576092618808) (lf 12550824083)) (node (lf 50033349713947) (lf 14362706006) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905641238745) (lf 6375800868) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127515) (lf 878297595318222876) (lf 909804097791148044) (lf 14698127515)) (node (lf 35738222026781) (lf 95667712540696) (lf 1098999263142969436) (lf 35738222026781)) (node (lf 942181) (lf 9298023804341949300790) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1004421475568648234) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617368583) (lf 3227943) (lf 1098987168514957382) (lf 2617368583)) (node (lf 1315106069458231330) (lf 1080971125167358006) (lf 93462246801444) (lf 1315106069458231330)) (node (lf 15772246155) (lf 6863008536317934354460) (lf 15772246155) (lf 15772246155)) (node (lf 16846250187) (lf 105012487553032) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731940485) (lf 3293523) (lf 9002641686692668473352) (lf 9731940485)) (node (lf 6862972516324592599178) (lf 6198808649475800924176) (lf 7453367402570055188518) (lf 6862972516324592599178)) (node (lf 134155184259268) (lf 123156577386536) (lf 134155184259268) (lf 134155184259268)) (node (lf 16712114419) (lf 1098983321835044876) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910035) (lf 107212852977692) (lf 990868890009632780) (lf 1677910035)) (node (lf 65424767508531) (lf 9150512881256066826256) (lf 1099005860212703288) (lf 65424767508531)) (node (lf 9224371956382669815962) (lf 1117015864433901664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 118753631862820) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 878297596123529256) (lf 111055640756244) (lf 51131384569869)) (node (lf 12684992669) (lf 7084387477402337886232) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 136351925076026) (lf 1990891) (lf 1990891)) (node (lf 17249050849) (lf 107764957872184) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 1099000918181838922) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 1080969471201902627) (lf 127550328602660) (lf 127005875364007)) (node (lf 61028197556295) (lf 123155772080156) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449731119) (lf 945860934235734024) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 3277149) (lf 1044909887320260616) (lf 5301985295)) (node (lf 7449468967) (lf 9150341744470226436112) (lf 8117450191423830261802) (lf 7449468967)) (node (lf 119311441649815) (lf 864786797510000686) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 122608163454996) (lf 7986798679) (lf 7986798679))) (node (node (lf 14429905047) (lf 927848735286345744) (lf 7748380185467472363532) (lf 14429905047)) (node (lf 35737953558569) (lf 7084252369413516525592) (lf 891820485607211076) (lf 35737953558569)) (node (lf 14832853149) (lf 105564793733166) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366077) (lf 860285396503117862) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221207) (lf 100067101294627) (lf 103358120001556) (lf 221207)) (node (lf 4362543137) (lf 123155503644696) (lf 4362543137) (lf 4362543137)) (node (lf 6778560549) (lf 8855401031261475225664) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 127550328922168) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1004418178778546244) (lf 1597573)) (node (lf 2214830097) (lf 136350985904248) (lf 990899676335603732) (lf 2214830097)) (node (lf 1459221259480481796) (lf 6420223628153316507676) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908841) (lf 131956025983066) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3506497) (lf 118754504335448) (lf 2885787659)) (node (lf 31338833158153) (lf 16644595832) (lf 972888576092618788) (lf 31338833158153)) (node (lf 63228026183699) (lf 1116987276863143976) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 76972189581324) (lf 1990771) (lf 1990771))) (node (node (lf 9731956873) (lf 3260781) (lf 7231970428395444469768) (lf 9731956873)) (node (lf 1369129474180055056) (lf 9150368766067990708240) (lf 909834881834975288) (lf 1369129474180055056)) (node (lf 123709622509721) (lf 1080966176693944378) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528306077753) (lf 12818677780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118757994471574) (lf 963859940656201752) (lf 8117414146134136815628) (lf 118757994471574)) (node (lf 138001394393267) (lf 837764098891923480) (lf 972888577434910794) (lf 138001394393267)) (node (lf 70925010313249) (lf 9150666020136072118318) (lf 70925010313249) (lf 70925010313249)) (node (lf 2105595) (lf 105014501408806) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2483134469) (lf 3473695) (lf 909835982755938374) (lf 2483134469)) (node (lf 15100813465) (lf 1080959575597277230) (lf 1098999263142838292) (lf 15100813465)) (node (lf 8486466157489704943750) (lf 1008900885000749084) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621449384) (lf 9150666042126304673878) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 9887580933094851559428) (lf 3244363) (lf 134148204101727) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 1117012567442522202) (lf 134148204101668) (lf 10994736874783047434250)) (node (lf 16443449555) (lf 102265856147496) (lf 16443449555) (lf 16443449555)) (node (lf 16846315731) (lf 1004418175020449804) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013756563) (lf 3187075) (lf 972852293551194120) (lf 12013756563)) (node (lf 133602945163411) (lf 8265006115321614434320) (lf 1098989367538040888) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 16644407416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284696) (lf 107758515421220) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14698111115) (lf 927848736091652124) (lf 9002956940865608237068) (lf 14698111115)) (node (lf 12953559227) (lf 8855220865286147522584) (lf 12953559227) (lf 12953559227)) (node (lf 942187) (lf 131953610063926) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1099000916034355242) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 972888576562495562) (lf 9597689991)) (node (lf 1368103) (lf 13087752250) (lf 1044928579017981988) (lf 1368103)) (node (lf 1663173) (lf 102265050841116) (lf 1663173) (lf 1663173)) (node (lf 68727060930661) (lf 860285394489851912) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049477) (lf 3490135) (lf 882780298318872584) (lf 95118293049477)) (node (lf 8633913991695749628042) (lf 8043483056850111528976) (lf 8117513239619590307878) (lf 8633913991695749628042)) (node (lf 65426915254343) (lf 8265105207707556298792) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980582645) (lf 6375637012) (lf 16980582645) (lf 16980582645))) (node (node (lf 3691175955) (lf 136352529055779) (lf 76969572335628) (lf 3691175955)) (node (lf 65424633159703) (lf 9298140877041540218896) (lf 8117450201319434911804) (lf 65424633159703)) (node (lf 68725718605853) (lf 1135043457082949752) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 122610311200804) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 11275624488) (lf 7248052244) (lf 85837127663781805736280076)) (node (lf 9298023808194401632412) (lf 9297996766251510611992) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1990819) (lf 9298276008120105762874) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 108858027065400) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740061028098951421956) (lf 3326259) (lf 990907373118521426) (lf 9740061028098951421956)) (node (lf 8486322021408760414342) (lf 1116998268757762112) (lf 972880879511109668) (lf 8486322021408760414342)) (node (lf 13893198023) (lf 7896134290838605381660) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 1004421473286946824) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892722831) (lf 3408225) (lf 7231871349203642138632) (lf 13892722831)) (node (lf 131403384971431) (lf 837764098355052560) (lf 8117540263416377835562) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 1080959579624177710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130803) (lf 108864469516308) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338296188949) (lf 1080971122617221136) (lf 9002776796880513089548) (lf 31338296188949)) (node (lf 66524279136297) (lf 8264843990133075312664) (lf 909834884116725828) (lf 66524279136297)) (node (lf 15101304989) (lf 8855301942174068244526) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672121417788) (lf 860290894061338662) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 105564660326464) (lf 118753161838612) (lf 1319063)) (node (lf 140750441922748) (lf 9150512885654113337368) (lf 140750441922748) (lf 140750441922748)) (node (lf 134155989721284) (lf 9150593972437638709312) (lf 134155989721284) (lf 134155989721284)) (node (lf 3178761) (lf 14966161464) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 1004418178241675324) (lf 155653)) (node (lf 1269903) (lf 1597612) (lf 882808885621522452) (lf 1269903)) (node (lf 581699) (lf 9298122867041077215256) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 117661569302606) (lf 7986798631) (lf 7986798631))) (node (node (lf 92918464454789) (lf 3277113) (lf 115455969452114) (lf 92918464454789)) (node (lf 22542605918217) (lf 14362001443) (lf 945863679390810148) (lf 22542605918217)) (node (lf 1695889) (lf 9150666010240467468316) (lf 1695889) (lf 1695889)) (node (lf 16040714415) (lf 1044909887320743944) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892968591) (lf 3539297) (lf 7231925392399170682888) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 1008900884195442704) (lf 882803390747803698) (lf 8781505959233624260750)) (node (lf 66526963769431) (lf 12215222326) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880247) (lf 122609103093780) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092911641) (lf 94568939978776) (lf 891789696731381772) (lf 48932092911641)) (node (lf 66524279021593) (lf 6420223625954293252120) (lf 972885278900027460) (lf 66524279021593)) (node (lf 794719) (lf 131953073193006) (lf 794719) (lf 794719)) (node (lf 141304224719069) (lf 909832139229970470) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3424537) (lf 1004423676336767044) (lf 1204363)) (node (lf 6509830169) (lf 878304193596047406) (lf 108858899480596) (lf 6509830169)) (node (lf 47834057990151) (lf 7895963154052764991516) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 138553498501216) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9597722763) (lf 3227973) (lf 1044957723861254236) (lf 9597722763)) (node (lf 7046766601) (lf 1080977173353726030) (lf 972892974139195428) (lf 7046766601)) (node (lf 14698602707) (lf 95668786282536) (lf 14698602707) (lf 14698602707)) (node (lf 7986896979) (lf 122604942196748) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 3391859) (lf 882780301003620360) (lf 1204243)) (node (lf 11289668611578869858322) (lf 8855256889685120040976) (lf 107759387836472) (lf 11289668611578869858322)) (node (lf 136904298930329) (lf 963875884916981824) (lf 136904298930329) (lf 136904298930329)) (node (lf 113643749955258445950812216) (lf 105014500835364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 1080971123154092056) (lf 8560172032700990390284) (lf 3959660571)) (node (lf 138001260109995) (lf 981879286968041496) (lf 8117540285406610391122) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 9150422830154240180278) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 1099000915765919782) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9463472261) (lf 3195173) (lf 1004421477447696454) (lf 9463472261)) (node (lf 319523) (lf 1135014320159031342) (lf 882796790993436708) (lf 319523)) (node (lf 12175256455500754599946) (lf 7084333436405832597532) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 122606687084582) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930116) (lf 3408207) (lf 6272523563778688778248) (lf 1206980094371930116)) (node (lf 102815948431499) (lf 1117024662070427760) (lf 909818389160460326) (lf 102815948431499)) (node (lf 16443482329) (lf 9297996775047603634216) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867123) (lf 990868890211549196) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15944596496389) (lf 3539325) (lf 76969572204556) (lf 15944596496389)) (node (lf 16376103090) (lf 117657408552976) (lf 1044953867785797688) (lf 16376103090)) (node (lf 138003407855819) (lf 1117010366875762774) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615731) (lf 111063492804644) (lf 8389615731) (lf 8389615731))) (node (node (lf 51129237069845) (lf 1116999920441557020) (lf 990868891083964428) (lf 51129237069845)) (node (lf 103916399599773) (lf 100065759117336) (lf 103916399599773) (lf 103916399599773)) (node (lf 1990885) (lf 9150666024534118629430) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 945860937054306354) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 1044946177043005514) (lf 13355835527)) (node (lf 88859811120685952352403462) (lf 1080971125435793466) (lf 103358120001572) (lf 88859811120685952352403462)) (node (lf 14832722061) (lf 8265006121918684200988) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441399517284) (lf 122604673761288) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3293529) (lf 747672307484622856) (lf 1171471)) (node (lf 103365704237196) (lf 774711504548462608) (lf 882798990016839722) (lf 103365704237196)) (node (lf 65426780905495) (lf 8855446054063609479208) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072821) (lf 122606955347988) (lf 2072821) (lf 2072821))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 972854491231846412) (lf 10268893319)) (node (lf 100617327796375) (lf 9298239956233342550032) (lf 8117540273311982485564) (lf 100617327796375)) (node (lf 15101305051) (lf 8855256906177794457646) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084829) (lf 7248535588) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 1080956280485314600) (lf 990883183660941332) (lf 121508719730829)) (node (lf 516143) (lf 8265006119719660945432) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 131954281152576) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 122609640030264) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3260685) (lf 891820484734795844) (lf 155659)) (node (lf 1564823) (lf 123156846370912) (lf 972880879511109652) (lf 1564823)) (node (lf 1630403) (lf 8855446045267516456984) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 136353267253326) (lf 15638257863) (lf 15638257863))) (node (node (lf 756683911430455428) (lf 3473723) (lf 990910678095855704) (lf 756683911430455428)) (node (lf 7046766631) (lf 14631329882) (lf 107759387836452) (lf 7046766631)) (node (lf 1843345) (lf 864785697729937448) (lf 1843345) (lf 1843345)) (node (lf 7584211049) (lf 1098983321566609416) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973577) (lf 3309923) (lf 909801896486043656) (lf 1140973577)) (node (lf 4362461201) (lf 6715398548333900709904) (lf 9003056040948131495986) (lf 4362461201)) (node (lf 1549304248956297302) (lf 1008906383632629814) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9150697582724241866934) (lf 122610042732564) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210772) (lf 878301993096364056) (lf 990868890009927692) (lf 84628054252200188107210772)) (node (lf 67624059232299) (lf 92369177608216) (lf 9003056050843736145988) (lf 67624059232299)) (node (lf 1843423) (lf 9150512897748741242926) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975708) (lf 1004418176765280294) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 107764958199876) (lf 7158066364012550996100)) (node (lf 87046201075363972785569808) (lf 11677491246) (lf 111057922768916) (lf 87046201075363972785569808)) (node (lf 12027736550504384708614) (lf 9150341751067296202780) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789388457) (lf 8265105228598277226574) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3162439) (lf 1098999263142862940) (lf 11476787339)) (node (lf 15570641062) (lf 1008923975214694486) (lf 990910671452045348) (lf 15570641062)) (node (lf 14698569875) (lf 7084369471799921393704) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395719213236274) (lf 891817738975625228) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570207763) (lf 3252619) (lf 8117477194329896861704) (lf 5570207763)) (node (lf 12550856883) (lf 102264245534736) (lf 990900775847247928) (lf 12550856883)) (node (lf 67626206978123) (lf 1116998272247857216) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456473) (lf 105015306240036) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537361555) (lf 878294296783290396) (lf 7748542315054057996300) (lf 10537361555)) (node (lf 9224227824150619963546) (lf 1135001674298916888) (lf 990910672525819992) (lf 9224227824150619963546)) (node (lf 9445746397716005191840) (lf 8265006136212335362102) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 891817740988891178) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1044943972181205062) (lf 1006706695)) (node (lf 1400995) (lf 927848737836482614) (lf 1044926379994693668) (lf 1400995)) (node (lf 14698537163) (lf 8855220867485170778140) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 105012487421960) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537246859) (lf 3162451) (lf 7969624018563054534664) (lf 10537246859)) (node (lf 129205167055019) (lf 7084234350616960499728) (lf 91266713321510) (lf 129205167055019)) (node (lf 120960776290500) (lf 9150449844055423057960) (lf 120960776290500) (lf 120960776290500)) (node (lf 1675407238955417700) (lf 105012756578316) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1243008891726479364) (lf 3441023) (lf 909804095509004300) (lf 1243008891726479364)) (node (lf 1999036) (lf 136349106503696) (lf 120953527566392) (lf 1999036)) (node (lf 8191345281055680184474) (lf 1117012565899018330) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 115455096930340) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 94569274826792) (lf 103358119837716) (lf 33537050976269)) (node (lf 16980123837) (lf 8855256894083166552088) (lf 16980123837) (lf 16980123837)) (node (lf 1990887) (lf 9150449853951027707962) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 1044940128856637490) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3309873) (lf 111057922941002) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 12885450816) (lf 115454224302116) (lf 100616656707719)) (node (lf 14832672909) (lf 113260167282716) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 1004411577682149384) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 3539291) (lf 945830694041714696) (lf 5301739535)) (node (lf 3154468903) (lf 92368640737296) (lf 7453367404769078444074) (lf 3154468903)) (node (lf 119311441748167) (lf 9298275998224501112872) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 6375800852) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 878307490117713936) (lf 1098955282677268492) (lf 14429642899)) (node (lf 1107989974220161174) (lf 6420169582758764707864) (lf 1044938474891575356) (lf 1107989974220161174)) (node (lf 1810651) (lf 8264979110216524578862) (lf 1810651) (lf 1810651)) (node (lf 70926889558109) (lf 134155384815652) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414157133615939724) (lf 95669055676462) (lf 882798990016725012) (lf 8117414157133615939724)) (node (lf 1564847) (lf 113259898847256) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 9150512907644345892928) (lf 7315693605) (lf 7315693605)) (node (lf 3252619) (lf 120952655151160) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 1004413780731969604) (lf 1138821)) (node (lf 8191210140627507527822) (lf 131952938975299) (lf 891820483057057812) (lf 8191210140627507527822)) (node (lf 178127595151426) (lf 9298239960631389061144) (lf 178127595151426) (lf 178127595151426)) (node (lf 16577781959) (lf 136353804124246) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3375425) (lf 1044953867785855064) (lf 1138699)) (node (lf 3825541157) (lf 16107044931) (lf 108858899480612) (lf 3825541157)) (node (lf 1728595) (lf 981879288041783336) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 76972189450252) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214731785) (lf 3178861) (lf 1044909887320424456) (lf 2214731785)) (node (lf 7583834153) (lf 7895990169053459496976) (lf 1044938474622779448) (lf 7583834153)) (node (lf 15101272279) (lf 864793394579767354) (lf 15101272279) (lf 15101272279)) (node (lf 66528440393785) (lf 127550328922132) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 119307817394313) (lf 10939990040) (lf 7231970430594467725324) (lf 119307817394313)) (node (lf 94905178124558541550600218) (lf 9297915701458217795608) (lf 990900776921169990) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 8265123225404600696878) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 990883183862710310) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 1098986069003329604) (lf 2483101701)) (node (lf 15100813469) (lf 981891932828155950) (lf 990910671452045332) (lf 15100813469)) (node (lf 963883583311200390) (lf 864785696924631068) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 9298140915524447191126) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 3293511) (lf 1099005865245966440) (lf 13624500363)) (node (lf 15570641032) (lf 1117010368419266646) (lf 1044956066809085988) (lf 15570641032)) (node (lf 8929206034056095482002) (lf 9150404808059149271080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 945832893065191436) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 9002956938666584981512) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 105562780467216) (lf 990902974870536248) (lf 16308986035)) (node (lf 67626072629275) (lf 14631141466) (lf 67626072629275) (lf 67626072629275)) (node (lf 141303956185305) (lf 14965735460) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12550627475) (lf 878301993364799516) (lf 9002920912068589207564) (lf 12550627475)) (node (lf 68723839311931) (lf 7600842268271616311320) (lf 1099005860212736104) (lf 68723839311931)) (node (lf 827427) (lf 113261912113206) (lf 827427) (lf 827427)) (node (lf 1958079) (lf 1004423674591936554) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 1099000917913403462) (lf 2617434119)) (node (lf 10773348921001831055364) (lf 1116999922186387510) (lf 882798990016725028) (lf 10773348921001831055364)) (node (lf 129207314800843) (lf 7084369465202851627036) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250155) (lf 74773166325768) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293082253) (lf 3342675) (lf 74769206771720) (lf 95118293082253)) (node (lf 8633913991695816810658) (lf 774704907478597648) (lf 7969876236634862157862) (lf 8633913991695816810658)) (node (lf 134155184308420) (lf 131952670539816) (lf 134155184308420) (lf 134155184308420)) (node (lf 16980549875) (lf 1098955282677751820) (lf 16980549875) (lf 16980549875))) (node (node (lf 1677910023) (lf 13087637539) (lf 76973061865484) (lf 1677910023)) (node (lf 31339772698647) (lf 9298086833846011674640) (lf 134148204101688) (lf 31339772698647)) (node (lf 1810525) (lf 1135030262943416416) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 122610042732580) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 878304193193394216) (lf 115454224138260) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 102264782405656) (lf 16980091053) (lf 16980091053)) (node (lf 1925315) (lf 138550948364346) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 107758515421240) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9740061023700435124228) (lf 3227955) (lf 972892981051457618) (lf 9740061023700435124228)) (node (lf 6715398561535624495238) (lf 1080969471201927232) (lf 7248216100) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 131951865233436) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194347) (lf 945830694914506760) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731956875) (lf 3342685) (lf 74774038741000) (lf 9731956875)) (node (lf 61026049777679) (lf 9297915697060171284496) (lf 8117477213021594533930) (lf 61026049777679)) (node (lf 135804250415255) (lf 11678351406) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798647) (lf 107764957872148) (lf 7986798647) (lf 7986798647))) (node (node (lf 7896026202252887867526) (lf 963877532305375248) (lf 8560036924712169029644) (lf 7896026202252887867526)) (node (lf 35737953558553) (lf 85772107743256) (lf 7748542345840383574084) (lf 35737953558553)) (node (lf 1843421) (lf 7600923345159537033262) (lf 1843421) (lf 1843421)) (node (lf 68726792364093) (lf 1004400584578973734) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 100067101401142) (lf 107756703383572) (lf 188431)) (node (lf 96718788228421268288241696) (lf 131951596797976) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443580645) (lf 9150548936441364922432) (lf 16443580645) (lf 16443580645)) (node (lf 3318163) (lf 127558314950712) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3277077) (lf 972885278027612228) (lf 1138823)) (node (lf 4362346525) (lf 136350985551939) (lf 107759387836436) (lf 4362346525)) (node (lf 1459221259480481796) (lf 6715371533333206204444) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 136354072559706) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3522881) (lf 122610042896472) (lf 5033271307)) (node (lf 57728185999397) (lf 16913031292) (lf 990902974870536228) (lf 57728185999397)) (node (lf 12470512453668972421186) (lf 1135001675372658728) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986913395) (lf 122604942032908) (lf 7986913395) (lf 7986913395))) (node (node (lf 88520417976457) (lf 3309933) (lf 7453367386077380771848) (lf 88520417976457)) (node (lf 1369155863667130408) (lf 9297942718657935556624) (lf 945863679390810168) (lf 1369155863667130408)) (node (lf 136903762043033) (lf 1116994973712973882) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528305946681) (lf 7248535572) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 118757524684936) (lf 963877532842246168) (lf 8560136003903971360780) (lf 118757524684936)) (node (lf 103916399583387) (lf 864785696656195608) (lf 9002983996548232970314) (lf 103916399583387)) (node (lf 12987084341976450695256) (lf 9298276001523035996206) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 91266713640998) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4630618117) (lf 3490079) (lf 1004413780866187334) (lf 4630618117)) (node (lf 12953329809) (lf 1080971124630487086) (lf 1099005860212703252) (lf 12953329809)) (node (lf 1663051) (lf 1080958479038808092) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 9150666047623862812768) (lf 1925227) (lf 1925227))) (node (node (lf 9887580933094851559428) (lf 3260747) (lf 134155384815724) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 1135026965952036954) (lf 9002812839971183280166) (lf 10994736881380117200906)) (node (lf 14832787653) (lf 8043618178033072422952) (lf 14832787653) (lf 14832787653)) (node (lf 16846315699) (lf 972854491232067596) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161240211) (lf 3219847) (lf 990866692060708872) (lf 14161240211)) (node (lf 133603213598867) (lf 8855301925681393827856) (lf 972892974139195448) (lf 133603213598867)) (node (lf 121510733439179) (lf 16912842876) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933528) (lf 122608700391460) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698373275) (lf 963877533110681628) (lf 8117540246923703418892) (lf 14698373275)) (node (lf 106115557187757) (lf 9150368770466037219352) (lf 106115557187757) (lf 106115557187757)) (node (lf 876579) (lf 136351656640566) (lf 876579) (lf 876579)) (node (lf 8658067569) (lf 122607492333618) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 1004421477716131914) (lf 10134560903)) (node (lf 30239724216359) (lf 927848738104918074) (lf 97860293378084) (lf 30239724216359)) (node (lf 1810635) (lf 9150422815860589019164) (lf 1810635) (lf 1810635)) (node (lf 13429788193594314408036) (lf 801715506838388744) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3539287) (lf 909801896485748744) (lf 10537246853)) (node (lf 103915460059277) (lf 8264843985735028801552) (lf 9002956955159259398182) (lf 103915460059277)) (node (lf 48934106488855) (lf 8855401018067335692328) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 14965571604) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 878287698908119056) (lf 846753699786424332) (lf 5838659603)) (node (lf 93696104730989123407855654) (lf 8855446040869469945872) (lf 8117477222917199183932) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 6863008546213539004462) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250171) (lf 127556167467044) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 13087604776) (lf 134148203511828) (lf 103914386186381)) (node (lf 1564735) (lf 105563317338136) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 113262583201856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248952545) (lf 122608834625592) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 84122371432583) (lf 3359031) (lf 1004423677276291154) (lf 84122371432583)) (node (lf 8486322024707295297670) (lf 1116999922857476160) (lf 1044938474622779428) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 8043744272225569259548) (lf 16040714439) (lf 16040714439)) (node (lf 16040943823) (lf 990896930509520904) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222795) (lf 3440993) (lf 8560036922513145774088) (lf 11745222795)) (node (lf 855780147877691534) (lf 864785696119324688) (lf 882803388063350834) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 1116988376643207214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130791) (lf 108858027065364) (lf 16712130791) (lf 16712130791))) (node (node (lf 31337759285257) (lf 1116999919636250640) (lf 801717703244398604) (lf 31337759285257)) (node (lf 66524279136281) (lf 8855139800492854706200) (lf 9002920942854914785348) (lf 66524279136281)) (node (lf 2072797) (lf 9150449847353957941294) (lf 2072797) (lf 2072797)) (node (lf 114852675792886373586534460) (lf 882810541465698342) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 107215270019136) (lf 120952453529620) (lf 1319055)) (node (lf 1153027620231151776) (lf 8043744270026546003992) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892455) (lf 9298167925027583557696) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 134155384815672) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 548869) (lf 3178765) (lf 972882535489667132) (lf 548869)) (node (lf 1564827) (lf 113262785298510) (lf 891816085010481172) (lf 1564827)) (node (lf 614467) (lf 8265123213309972791320) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 119860592590926) (lf 6912794663) (lf 6912794663))) (node (node (lf 92919001325701) (lf 3359035) (lf 122609640243282) (lf 92919001325701)) (node (lf 57727112241189) (lf 14362632278) (lf 972885277557686308) (lf 57727112241189)) (node (lf 15101190289) (lf 783720904437121064) (lf 15101190289) (lf 15101190289)) (node (lf 8855513644349823500462) (lf 105012488142856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7600842263877932630150) (lf 3162467) (lf 9002812823478508863496) (lf 7600842263877932630150)) (node (lf 4362461225) (lf 1080958478233501712) (lf 9002893911361545863218) (lf 4362461225)) (node (lf 53332287348761) (lf 927841590339813430) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 115455096930324) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 94568201084952) (lf 909804095509299212) (lf 48932092846089)) (node (lf 11511308769138242404392) (lf 6715371531134182948888) (lf 9002983993249698086980) (lf 11511308769138242404392)) (node (lf 778331) (lf 136351119769646) (lf 778331) (lf 778331)) (node (lf 141304224719037) (lf 909818390569893926) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3490073) (lf 1044942878508122180) (lf 1597579)) (node (lf 4362346513) (lf 878307492130979886) (lf 945866977925742612) (lf 4362346513)) (node (lf 12027736550504854511682) (lf 8043537106642709839900) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 132506789404841) (lf 136355548954736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403029131) (lf 3260741) (lf 120959097733212) (lf 10403029131)) (node (lf 57728185999369) (lf 1117005970372755534) (lf 990907372917112868) (lf 57728185999369)) (node (lf 16309215443) (lf 8855220874082240544808) (lf 16309215443) (lf 16309215443)) (node (lf 8255332435) (lf 882810539720867852) (lf 8255332435) (lf 8255332435))) (node (node (lf 1543675923) (lf 3178869) (lf 9002893888271801679880) (lf 1543675923)) (node (lf 11289920815357227327522) (lf 9150404794865009737744) (lf 1098986069003108408) (lf 11289920815357227327522)) (node (lf 1117015867454570648) (lf 981890283426496576) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445145505848) (lf 91265840758820) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107144219) (lf 1116982327987077144) (lf 882782500026875916) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 1008900884732313624) (lf 972892975481421906) (lf 7010609527555859234970)) (node (lf 15101305049) (lf 9297996782744185028662) (lf 15101305049) (lf 15101305049)) (node (lf 2056431) (lf 882810541734133802) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 990900776048754758) (lf 13221568645)) (node (lf 352291) (lf 878304194132918326) (lf 909818389160312868) (lf 352291)) (node (lf 12175328513094792527882) (lf 95667980976156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960523) (lf 122609640030271) (lf 7449960523) (lf 7449960523))) (node (node (lf 95117487743115) (lf 3457359) (lf 630578718380752904) (lf 95117487743115)) (node (lf 129205167038635) (lf 1135039060579942512) (lf 972868784883171366) (lf 129205167038635)) (node (lf 16443449541) (lf 105564391079976) (lf 16443449541) (lf 16443449541)) (node (lf 13724936103172250681444) (lf 1004423672578670604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 846753699786293260) (lf 10182728842672787832836)) (node (lf 16376103090) (lf 119856431841296) (lf 118754504278072) (lf 16376103090)) (node (lf 120410684874907) (lf 1135024765385277526) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615723) (lf 111057050353700) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237069837) (lf 1135014318951071772) (lf 1098955282677858316) (lf 51129237069837)) (node (lf 139100906021037) (lf 7600878297068635340824) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876163) (lf 9298276005921082507318) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 1004418177570586674) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 1044946171204460618) (lf 11208417415)) (node (lf 100617059377319) (lf 1135014320964337722) (lf 107756703383588) (lf 100617059377319)) (node (lf 1810629) (lf 8855301932278463594524) (lf 1810629) (lf 1810629)) (node (lf 1639378441600868452) (lf 882810539452432392) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1140973579) (lf 3359067) (lf 74770549080072) (lf 1140973579)) (node (lf 103365704237196) (lf 6420223621556246741008) (lf 972870983906426922) (lf 103365704237196)) (node (lf 103367511432038939215151174) (lf 9150593959243499175976) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007269) (lf 97862910623764) (lf 2007269) (lf 2007269))) (node (node (lf 12282175639) (lf 878301992559493136) (lf 990868890009763852) (lf 12282175639)) (node (lf 135801968418983) (lf 9298275985030361579536) (lf 972880880853516348) (lf 135801968418983)) (node (lf 15101305051) (lf 9297978763947629002798) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084797) (lf 14966161444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 846764701413228684) (lf 1080956277062393896) (lf 91266713174036) (lf 846764701413228684)) (node (lf 1581247) (lf 8855301930079440338968) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 136352327729216) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 118760074313784) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 1004411581708681284) (lf 286739)) (node (lf 1826967) (lf 123158389948512) (lf 990895278289027092) (lf 1826967)) (node (lf 1663171) (lf 9150593950447406153752) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 119861129461846) (lf 15638257831) (lf 15638257831))) (node (node (lf 756688309476966532) (lf 3506491) (lf 990910671653404760) (lf 756688309476966532)) (node (lf 31338833174537) (lf 15033720928) (lf 1098986069003108388) (lf 31338833174537)) (node (lf 1974417) (lf 11544100904) (lf 1974417) (lf 1974417)) (node (lf 70926084186217) (lf 1098953083654496264) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 18143082815497) (lf 3342691) (lf 945830694041878536) (lf 18143082815497)) (node (lf 7583834159) (lf 6862972500923845558288) (lf 1098976173398786098) (lf 7583834159)) (node (lf 1549291054346977304) (lf 1080963977670688822) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2039929) (lf 120952655151124) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210760) (lf 878304192119652376) (lf 1044912086343680012) (lf 84628054252200188107210760)) (node (lf 94902964506261946789871642) (lf 8264898033328603856920) (lf 1098986069003436100) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 8265105211006091182126) (lf 1827035) (lf 1827035)) (node (lf 1153060609606975676) (lf 972882534013272102) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3440925) (lf 107759388057668) (lf 1089541)) (node (lf 10805813401) (lf 13087653934) (lf 1098989367538040852) (lf 10805813401)) (node (lf 98531217821735768159698950) (lf 9297915703657241051164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 9298122896727891165262) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3211591) (lf 127556167499880) (lf 13624270987)) (node (lf 127554691580040) (lf 1008923977362178134) (lf 1044953867785797668) (lf 127554691580040)) (node (lf 133605361377491) (lf 100066832859176) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577896691) (lf 1004411577950584844) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 3309943) (lf 909801898767892488) (lf 3422773267)) (node (lf 12282388627) (lf 8855274904083629555728) (lf 1098987168514752568) (lf 12282388627)) (node (lf 51133398212635) (lf 1135012670757371968) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283625) (lf 122607492284452) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10537361547) (lf 94568940011548) (lf 7969903243938975268876) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 6862972505321892069400) (lf 1044953868054364248) (lf 9224227823600260169882)) (node (lf 843877) (lf 8855301946572114755638) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 1004418177033715754) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617319431) (lf 3162407) (lf 1044957722384859206) (lf 2617319431)) (node (lf 1466531) (lf 981891933365026870) (lf 91266713174052) (lf 1466531)) (node (lf 15772377291) (lf 9150368772665060474908) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 74773166194696) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988683) (lf 3227987) (lf 8117197971152999383048) (lf 11610988683)) (node (lf 129204361715851) (lf 83572547584016) (lf 1098969576328593446) (lf 129204361715851)) (node (lf 134155184308434) (lf 9298023796645367906344) (lf 134155184308434) (lf 134155184308434)) (node (lf 1675407239156768868) (lf 76973062479884) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1243008891927830532) (lf 3506559) (lf 945832893064839180) (lf 1243008891927830532)) (node (lf 1499191) (lf 138548129792016) (lf 1098999263142838328) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1135026964408533082) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 122609640030244) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 107213927809064) (lf 107756703219732) (lf 51129237020685)) (node (lf 106115557073053) (lf 9150404799263056248856) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892547) (lf 123157785346106) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 1044957721042681906) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1122313) (lf 3326257) (lf 122609103372362) (lf 1122313)) (node (lf 127005875314855) (lf 13087801408) (lf 118753161838628) (lf 127005875314855)) (node (lf 120959836651660) (lf 117658213859356) (lf 120959836651660) (lf 120959836651660)) (node (lf 7449960495) (lf 909801897895477256) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 3178845) (lf 972852292208590856) (lf 5301723147)) (node (lf 3154468879) (lf 8264898028930557345808) (lf 7748515309948968140842) (lf 3154468879)) (node (lf 135804250415315) (lf 819750801236213806) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147447) (lf 14965735444) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 10939924496) (lf 747674507715854348) (lf 12282159239)) (node (lf 1107989974220062870) (lf 6715317487938654404632) (lf 7453376426261984362564) (lf 1107989974220062870)) (node (lf 14832853149) (lf 8855274920576303972398) (lf 14832853149) (lf 14832853149)) (node (lf 70926889492573) (lf 860280998456541222) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 990895282651873420) (lf 95669054890030) (lf 1098971775351734292) (lf 990895282651873420)) (node (lf 1581121) (lf 117657945423896) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9298086860234290741312) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 122610311200824) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3391763) (lf 945863686705791044) (lf 1204357)) (node (lf 1318945) (lf 131954482970736) (lf 909834881834975252) (lf 1318945)) (node (lf 178125514752004) (lf 9298275989428408090648) (lf 178125514752004) (lf 178125514752004)) (node (lf 16577781927) (lf 138552827412566) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3408193) (lf 1044957723592818776) (lf 1006739467)) (node (lf 2751766537) (lf 16107724912) (lf 1098987168514752548) (lf 2751766537)) (node (lf 63228026216531) (lf 1008900885806055464) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952553) (lf 122604941901836) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3195245) (lf 74774038904840) (lf 10035172900632860393480)) (node (lf 7583637521) (lf 8264925050528321617936) (lf 103361341259832) (lf 7583637521)) (node (lf 16711885015) (lf 12483657786) (lf 16711885015) (lf 16711885015)) (node (lf 70926621122665) (lf 127558314950676) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 87971199107208) (lf 13087473688) (lf 7305757406889440149516) (lf 87971199107208)) (node (lf 103916399648939) (lf 783720903363379224) (lf 8117513259410799607882) (lf 103916399648939)) (node (lf 70925010313305) (lf 8855446057362144362542) (lf 70925010313305) (lf 70925010313305)) (node (lf 1153060609204125884) (lf 1004423674323501094) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 4630585349) (lf 3408159) (lf 1099000917779185732) (lf 4630585349)) (node (lf 10805780625) (lf 1008913530592428078) (lf 118754504278036) (lf 10805780625)) (node (lf 1035941177349128326) (lf 11544002588) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 8855446079352376918102) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 1099005860212703327) (lf 7453250302387237781643)) (node (lf 1400875) (lf 1135024766928781398) (lf 120953527566372) (lf 1400875)) (node (lf 14832836819) (lf 9297978760649094119464) (lf 14832836819) (lf 14832836819)) (node (lf 16577880275) (lf 945860934504169484) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 3506553) (lf 8117540244724680163336) (lf 12013723795)) (node (lf 16308920467) (lf 7896071233846752313360) (lf 1044946171204288568) (lf 16308920467)) (node (lf 104575551798932480008470554) (lf 15033794656) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9445854497302812360920) (lf 105015977410596) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698111123) (lf 878304192388087836) (lf 8117513225325939146764) (lf 14698111123)) (node (lf 68723570860061) (lf 7895990173451506008088) (lf 68723570860061) (lf 68723570860061)) (node (lf 876647) (lf 119858981978166) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1044940128319766570) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 945866985240674378) (lf 4764917767)) (node (lf 10773348921001831055364) (lf 1135014320695902262) (lf 972870983906312228) (lf 10773348921001831055364)) (node (lf 129207314768011) (lf 100066027552796) (lf 129207314768011) (lf 129207314768011)) (node (lf 15772246187) (lf 1004393985495842824) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537279629) (lf 3359063) (lf 74770548949000) (lf 10537279629)) (node (lf 8633859947400709554314) (lf 7084252365015470014480) (lf 8117477210822571278374) (lf 8633859947400709554314)) (node (lf 1761367) (lf 136350717116456) (lf 1761367) (lf 1761367)) (node (lf 2007283) (lf 1099000914021089292) (lf 2007283) (lf 2007283))) (node (node (lf 3691192343) (lf 119859854393379) (lf 1098955282677137420) (lf 3691192343)) (node (lf 65424767508519) (lf 8855401004873196158992) (lf 7453367414664683094076) (lf 65424767508519)) (node (lf 68725987057755) (lf 1117024660526923888) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 120959097602084) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 864783498371137576) (lf 118753161674772) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 8855274908481676066840) (lf 16980091037) (lf 16980091037)) (node (lf 1925283) (lf 8855446063959214129210) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 122608700391480) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740061028098481635332) (lf 3277107) (lf 1004421478253002834) (lf 9740061028098481635332)) (node (lf 8486322024707362447522) (lf 1080971125838446656) (lf 134148203675684) (lf 8486322024707362447522)) (node (lf 12322920488879339945998) (lf 136349911810076) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 1004418174752014344) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956871) (lf 3318163) (lf 1098953083654012936) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 783720902826508304) (lf 9002920928561263624234) (lf 91277957943849737030778894)) (node (lf 135804116164759) (lf 927837192293302318) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 107758515421204) (lf 7986667575) (lf 7986667575))) (node (node (lf 1253401) (lf 981891930814890000) (lf 9002758782482003574796) (lf 1253401)) (node (lf 66524816023607) (lf 7895909108658213191704) (lf 7969903274725300846660) (lf 66524816023607)) (node (lf 15101304989) (lf 7896071250339426730030) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 105014500982822) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572614215221262) (lf 107214598930486) (lf 111055640920084) (lf 86441664369572614215221262)) (node (lf 141300197728417) (lf 136349643374616) (lf 141300197728417) (lf 141300197728417)) (node (lf 15638241477) (lf 9298140903429819285568) (lf 15638241477) (lf 15638241477)) (node (lf 3326211) (lf 12818677816) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3293461) (lf 1004421477313478724) (lf 1204359)) (node (lf 6509830173) (lf 136352529481848) (lf 1098986069003108372) (lf 6509830173)) (node (lf 1876165) (lf 6862945485923151052828) (lf 1876165) (lf 1876165)) (node (lf 66528037642281) (lf 138553095848026) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 2885804043) (lf 3547567) (lf 1099000919121363032) (lf 2885804043)) (node (lf 57727112224777) (lf 963883583041880142) (lf 1044946171204288548) (lf 57727112224777)) (node (lf 12470404365078690807826) (lf 6715398561528040243240) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255348851) (lf 1004393985764278284) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731940489) (lf 3342701) (lf 7748515291257270468616) (lf 9731940489)) (node (lf 1369155862459121680) (lf 7084369458605781860368) (lf 972885277557686328) (lf 1369155862459121680)) (node (lf 16711950553) (lf 1135009372222488634) (lf 16711950553) (lf 16711950553)) (node (lf 70926621024345) (lf 14966161428) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 972865490711134344) (lf 981891931351760920) (lf 846753703007846412) (lf 972865490711134344)) (node (lf 138001394393259) (lf 11543969816) (lf 8560280153176907939914) (lf 138001394393259)) (node (lf 12986944728738600517664) (lf 7084387493895012302902) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 122606687453222) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483200005) (lf 3522847) (lf 945864779774967878) (lf 2483200005)) (node (lf 15101075617) (lf 1116988373152940067) (lf 134148204101652) (lf 15101075617)) (node (lf 58829979639883) (lf 1116987276057837596) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976939) (lf 9298240000213807661152) (lf 7449976939) (lf 7449976939))) (node (node (lf 1206973497100812292) (lf 3293515) (lf 630578715964833800) (lf 1206973497100812292)) (node (lf 102816082665643) (lf 1080987068958376032) (lf 846767993437749286) (lf 102816082665643)) (node (lf 16443482323) (lf 8264979106917989695528) (lf 16443482323) (lf 16443482323)) (node (lf 16309182643) (lf 972882532268441612) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 3375485) (lf 1044909887589253128) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 9150449830861283524624) (lf 990907372917112888) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 1008919577772163150) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186392) (lf 108864469516324) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 8043618171440365453450) (lf 981891931620196380) (lf 972854492574449676) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 9297942723055982067736) (lf 12685107373) (lf 12685107373)) (node (lf 106994141370981130044981282) (lf 138550679928886) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 882810542271004722) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 990902981514461258) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 963877535123947578) (lf 882803388063301668) (lf 88859811120685952419553314)) (node (lf 1663117) (lf 105563585773596) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 1004400582565707784) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11610988677) (lf 3178841) (lf 945830694041583624) (lf 11610988677)) (node (lf 103365704237196) (lf 8855139796094808195088) (lf 8560262118987189125158) (lf 103365704237196)) (node (lf 65426915254295) (lf 9298122875837170237480) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712114405) (lf 105014500835348) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838921751) (lf 756694357259911184) (lf 882782497342259212) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 9150593946049359642640) (lf 8560199080687033729084) (lf 93696104730989123407855638)) (node (lf 1567320846489067610) (lf 7084369475098456277038) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846119099) (lf 127550328922148) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 927848736896958504) (lf 91263223513108) (lf 121508719730843)) (node (lf 532543) (lf 7600923333064909127704) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 117660629778496) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 111057050353720) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 92918464454791) (lf 3424567) (lf 1044950575089516626) (lf 92918464454791)) (node (lf 1384489) (lf 1135012667535654947) (lf 103361341259812) (lf 1384489)) (node (lf 8781650092016033906830) (lf 8265105201110486532124) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 990866691188293640) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706443) (lf 3473761) (lf 747672312182259720) (lf 13892706443)) (node (lf 1071961176664260774) (lf 11543904272) (lf 972875381952938034) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 1135002775152721966) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130775) (lf 122608834625556) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945329673) (lf 1135014318145765392) (lf 9002812825677532119052) (lf 48929945329673)) (node (lf 35737953443865) (lf 9150287705672744402968) (lf 945863681135755332) (lf 35737953443865)) (node (lf 1810589) (lf 9298023799943902789678) (lf 1810589) (lf 1810589)) (node (lf 139105067245789) (lf 882796792805621798) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1564833) (lf 1409059) (lf 127550328602644) (lf 1564833)) (node (lf 140750441922720) (lf 8265105198911463276568) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449944167) (lf 9150666030031676768320) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 882810542942093372) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p37851 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32b45c58377170d32b61c1837d19592f0e1c2837b07022f0a65ac79d0f4a1e3220dc4030082052ca3f841a972732d45c954b7835e032c0f354b58fa21e3aa59c40f0cae17721d5c3e9075536c60fc8203032d3336322809b0b7e0aec48788619126218265acccd06fe0dd465a4ccd999a0de46d84bcf8402083c0cb4b93979e2e4c1b98be8a96352a4117820303d552bea5594ad80be09eaa55c6170c261eda194c249065152a611781969afb0c446be54a78eaa0eaaa21c7d1288552965e2837317b9200e47b8802a94708dc0cf54a186de059c0b7808ea93f10343068436a93b092c3078276875b0fa41d6549b8cae02d416c430387da0c0aa4cc3e704660fe2a4bc5e50c4552565738aeb061e2bc2a49c2ff29231a0c33f85dc8a271364289548f848e026c15e548d8a12141c71143ff8fc20ffaa45cd871bce0c345a654898f4a1e6c39f548782d213f220cc03d0831521612380a3057922a647b88a8a90704b401f940729034ff40a5481f91ee207aa3fc8ab1043224c410547d8b9617343b0547b8b8617143b053c78c324f1aa3cc7e1047e0ff2a3bc7d507f951d63e083f4a8e716143e485a2a8e3100c20cc5eb083151be01a9430a7c717a49f1546d8bda1914123809b282a0aec42c8842a8d751643e787b6a8d3028c15d4871927621c2a33c30b062a2c42a32d4650be217b49c75465a51a17a494741a1852e0a2c922419d833a07ec0d05463827e12d21afc3e306bd51863f488a2a8bf00dc20c433b805a4f2c19d836c90c72524431545d91f620b64a1882ca8b705a40cf54598ea21d3c2ee4279849609e29e3c24b278d515e1f387db07fd51561f383fea8a7069c29d54518eae12ac2a7544f913624064818900a8971d340d58392a88f0fa43ae94438cea1edaa1bc23f07fd07c607c823d024507be0f781f903e11fc62df87f10cc95086095814c84af179c12b49198c0e016421647fd816217442e785cb05b606d401647f584aa01d43f6c8450fd324f43fe4741823e023212cc5df0e824d142fb926f263e090c02182590e824d1442587f5115217dc98f840324de010ca2147418fd24444937829f2896511c99985df268e190c12a88470fda24643a086910cbd1d063a09347284250dc9a447418fd2444498f926f053e090ca2594472666101c2ef841911521fd442582568e7b1d043ce873ca89700d49375447a88e100ca25544d8fa21e32a23d4472897116c98f5449a84a211aa23d44311521fd442587e92222177ca20926ea88b0a9488854438bbe1062a20c29f04a950e63b88664a83f1f9c45054118b8e170421b47e98fd2508430d94110bf51fc648a893b120d1fa6a1093490fd217242e3926f283e4c7c023802d28720a643f854398d421a8c99e813f25fd1fc693791fb007e50849a482430bbe095c42487f11252507c98f9439268d50fe3b886cca87b042404542538486094aa1dc29924dd50561219414a8731b34a1bc77108ce4d0aa1ac6430cc1507e93780430486177c20e88a90fea212ca0f543383820532a18c24304b11076201841ca85f1914330542d8472066aa15c22f03351fa602f92c7048a177c9378287268e1fa4129542988321994a13c8a5284b24b448c411d83c2047407147e980be4b1c14385df0fd124463b986cc8fd321143f4891100c24cac30094238d221882a10c5df0bf249bc98f84030086508442587f511521062a10d26f0bf24c7c02185df2835507e14c8256a83b2454330541b85320952a0cc7f112521b32a0bc70b02e60db245bc8b712762282a0ac03b04b1504693791fb282211a48c554138d221982a08c03f0bf24d2404a8243280e211c23387ed2686202ca07c1cf0185503645b893b1085502e2f7804108395026096814ca80f17c412c54058e1605cc27e5403843e07dc2d08835129223e2a00c4090d4204b425153ff829a4ff6424881d924220729fdc1f711d2250c41b53f9916e24ec40353f78e521cbc3db53f5839e03129f9c1590dda063c39393f1904e240c49b53ef83fa07ec18187ad06dd4fb633d8302a7d70f8c0ab86ef06c21c9c498c87d129224c2049c0a901c50246049801301214fa610081fb09fa1edc25386550bb94f9e31986678e5a1cd43db46638cce16c433153e58c8619929eec3ed06011e5e2c9868508fd1e563ca879b0f2d001e003800327b9215e0b381968ff31fe442b48b591ee22d2456c93b116d1f9e3f388ac90b324ec42c53e38ee619929f0c16904294bb6322864325d923463f888d0a7bf1fa448848778fe221da457c7e9115d4f763218446a7b722ec49688ce90a3214449e8872a7b322fc42f53d7916e24ec48a53d5927a214217ec3ed05f922fe3fa88bea7a7214449e885a90eb1f0c392484f9276213a42ec875125a21729e8c7bf0f9219729e7c8ff1027248c40953cd82da05c401653cb82de05ac01653c982ca058c01643fd87ce0ff29e3c06b04f54f1603f808500594f0e8c6811122254f060fd820303d94efe3d0879f081a103c23f4a778bc61c6c3634a3d8496008c2e7827c84ab090c12a4a278f461e6c0d883aa92db28f453b896d0622289a51ed3bf147a0c344bd4b0f861e0c6458753bf861e0c644b253bd80c6019c10a53bb861e0c6458d44178806105a9dcd3b9277600c401a9142a7774ee486a803b217d4ee60198039007e43029dbc22b07e9) (ReplayFast.packedGroup 6 0x516aa98c7e1288554be2d294df031d54b606e81e8a9271f24a499472922f4f7c48b552b80de096c157552985fa0c0c33f82d8aa4f17cca92c0432a47105412a9521909a22aaa8fc20b032d209e1fa8827031d54769e5836eaa3703cc23c46f58ebe154a068c0d1018e00b2338c74b034a0f842ae87bf043e161447c88fb110e20b44878395072607640ed877b0ef24fcc04d86450d4604ac330891510b221c441e82bb06521bd43388840aa330224a8bc237024554560b3836c928b0afc9ee483390662512a89c1ab0e9a0e52a88c2db05c5543e15b82e2aa1b059c1b7550b80be09e2a84c2d7075d541ea4985a2aa0b183c13c4191904a0642a81c66b08ed14ee0d3855b0e9214eaa80c5ed29c653fea248664a9ef087ca7b54fd845e07a2a7dc1bd0ebe1542a7cc0f927b953dea3994f5a8ba076aa79d44f0b4553c62fa8636a9db1f34a764827904e226aa77d45f011953b61bf88c8a9d719ec9ee54e98d0a4f72a73c5210b59539630794aca98717dc3068636a95f234445354a18e9214e2a49c77b2907243c47d547587ce08fa430c861107551a63fb88f8a8cf08cca2a545f80b6017410a54538fe620e2a21c23928a950fe0fb8908a87317bca6a5437819a00b2494c749125150a63df94218aba1682a03c67b05fd500e1ca93f5912224129f9c7790bd21dea9f4c24d27d133361238ccc86770fac19d53ef8b0a500a9f5c40328510c061258300a76f0faca504bc387da524a5c9c24b295d254628493f2929f00e49fa494d86fa4faa4a5c5e9287d25262f49438928f163ca6149438ea2510a4a0cbc3172524f618b946692770f7ca3a49358486520a497c40328bd24b632694689253161ca29492583fe4fba491c7dd286d248601f940684af090c12b411d808a0472481c041284123de0228740864b092419242518486094215ec24705790aee12382ba8897101c22545a38b0a168a213c405084d10b6202842c86c30f8c1b04263848a098a12fc24504bd0986122826084cb09141324447880e111a1b1c3e306c50d761f1835c87230f841c842f787ca0bda195c24906550c9e124832691930f7c9db43f587be0fd244fc041082d10562018414894310242504429880a10a2215c405085510be202842e893b102424e449f8812127a29bc5870a6d14ee2c3853a88ef162c23b4823913e208a44ec89f1139224644f88909107227c4414829913e20a20fbc90303ed20c648188309127240c464481592062052413c903104d0046449801090df224c437484d91262132408c89310212016449880490f7224c43d416191ee05823f9c8f70fe5239647b88e4901f23dc40748d391ee234a463c923118d219e491886691b324d446c46ad92861ab209ac9430269243e4a1894091d3250c474488992862222420c94910811fde4a487f691cf252447348d79292235a461c9491185221e4a4888690fb252443e422d924208b2486c921125123ce49088f291c72484471488592422212478c92d11e122ee49688ba90d724b4435480b925a202a470c93d11c121a649e8868907b24ec41e47e592761f92466c93b11991e664a887989217252c3cc4909929e1e62483c94d0f3121064a387988df324bc37c46ad924a1ab22dfc90b0b7d20fe48485be907b241c2df483b921e16fa41cc90d0b7d08b6420822c83ef20f40fb4835907607da411c83f03ed205e41c81f68fef20d40fb41619046058209ac817026900463fb80108fe71fcc00847ef8fde00423f5c7eb00211f963f28010a99311ec22c438f87c20e3a1c9c3e107250e561f083948a73161c29c44e78b12139a274c58909d113ae2c484ea88f3162c23c4445880e1112224c4070891110e20384428947102425145a18b0a16822cec5850b39167e2c2859e87ff08aca64423f847e0ffaa56c24b2959521e2c89486a9670934a5954a787d2529aa39c22928e552163269484a8c71afca31540b8806502aa71c5ed282950460309410a8970f84a254919880a2462a28c58f28a14fb61f693ec85ff0fb417f430587da0c1223fc59308fd0b4e12682d285af093416b42d5849a0b522a5c58f0a951166207845886d70fac1b5436f87d60dba1b8c3eb06e10ebe1f483ae87530fa41d443a787d20e9a13dc24b04f509de125827684fb092c13e42d9849a0b6225ac411096909d612582748873103421c45018b22140227fc59109fd13f62c884fc86d30fac1b4436d87d60db219fc24f067d0b6e12682da886f103421b4433881a10ca21ac40d086913e62c884f889f7164427d43fb87ce0fea1fcc3e707f116b62c685ac8aa7163c2a9454f8b1e153a2a6c58f0a9915462c785508877103421d549b849a526aa02c5912809505e1f59416a9c30634a6fc8fd104b24d4412430184ea09ec3098300a9bb11ac1714837906e07daa6dc04108395366a3f841c91b7240c46d487f926a21faa6bc67b0d315356365841d115224aaa69c23907f9534640f892a887701ac30c843aa99f040407e802ca99b173c0118278a9970fac380816706d953262c287cd0b415296a6494a5171a0dd465754a586fe5292a64cbdd1b520de466354c787da03e49f654c5834a0762a61c1bb01ea0852a60c21f120a0764419c89f106552fe11b81968b4b16142d254bd8c1e18daa5dc6770cea1772a5cc3eb02ce0da2656c8fd126724d44994bc39786)) (q (ReplayFast.packedGroup 6 0x9d2620c5091881584e1f0874b1081584643e8894ac1f093412582feac1b1f7ca21560b8fae18c434c55538d7a554ab04c74b0ef5581e19b81410d660d22abac02d299e55d2b02c03f04a1580e9ee8303058609ac2ee555781e6555ab00c79d0f5a1a62463c22901da231c2d255ff84720fe2afec0772bf71fb412a55f9a8c2105aafbc1bd0ebe153aafac7cf0db21ceaa41c7bf290557ce3ec873aabe303d407b802cabdf020c03e802cabdb0694af4c74b072557962ba85acab6b08f4a2b423f847a03e411f95b4abbf15740ed4c4182b21bb4274423f847e036462055dd876e54dcaed887f1115310662094751a6d572611e83f8a9eb0c8c361834a988308f4a2b95c901f208fc05495df18820adc126947728aa0fe43ce83b107960eec1e482d90b961754af295dd2bd2004ca7a55e990ae09eaaf2c04500be5784a5655c9847e0364ae455e387760fe2ae4cd3b2b9208f407c823f0152577c17d82b7049a5794a2a83f90f3a0eec1e482d90baa57a4ad295e2abd757ac152829724e557ae88a829921cd57a611e83f90762142c3df822504b6169447e88f910fe221caed8c572a6e3682af2c0d7047d5726af295c8abcf220c48255e5847a1ee4a2a55c9847a03e411f80a92bbe0bec12d824d2b925694a2a83f90f3a0eec1e482d90baa578e06995e1a79600b4197836cabbf0c0c3cf83fd07760f24a9455c9a8ee08f4a2a87db044a38ac28585a511fa21fcaed8dbe988308f4a2a87db07f208fc05487df079203e43cf830304d60eec16c85c3188218cc15a54f5a792065a620c11f047d1f86a7a85a0847f51dc07c823d07ce07c4ada87e12afa515411f83f90fb60ec41e583bb07923102a01c37d2b91310607c9519056e31046a98bab1ab6347461f82252a7e1d2c0d29402abbb2e6c5b58bad034a087ca9f874b2805310607c951900de34dc6208b9eabb70df4ae5c1570dde0d82620d5cb06fa34123f0c23d2b761f8462083f9079234daaebcbf3192352347084c4183e256ec07c879f060608f4ada8c4119220fe26a7c1d103a64542648c3e7047a1e84ae2841100be1e6c3ce824d07960eec1e48c911a9e020c016856d2b09353ea4d805f2b8215b42374c91ab8a017c648808f002a0b640df85cb0ba6085413d817309693246ae2805f2bba08540b48167096a1734a564c41890a07c4add87db01f21e7c181805f0f421e6c3ce87b9047a56d4a3b83e71922020c1fc83cb07760f24aed95dd042a05a41d895c32bae30e661c8d4f0ab2310261cc5570aba30e2aeec0b105b206fc2e5813b2a2a09eaaedd49b049a154c05881b705b2175401655d78b3a23e444382b71a7a34d461b8d170e92069c1ca55c39a7614146994c918fb61f7c31c879f0606017c3f0879d0f7256d415b95c1011e0054ae383f907620eec1e4949b05b2172c13d843708de1554aea85272bae3244ae195cf1c2a0e145f755c3ab9e3342648c5850b3a23e444395d92b86326c64e8c8b1922324c37683e10e9619ac42055d9852a0a8c95755d7abaa575c9a2926f0532323aaebd5cf1a6557560b98500aa5f0894a974b818aae2e02ae9c225031d5746ae78e150a162fbaae7c5050a0e2fdaae6c6ed0e49572e69d8b9f1a0a57260ab95b6ab8f0f2ca4c55c5827a04e410a55c3998233aca9b8c2aab83011c04755bf894a13e2adec167033556ee11e9454ab73005400e808eab6f1f14112850b2a5d56d69ee879f28a956ce11e95b18fbe5152a3bc3cd28ed56be2ad8448ab5b06c41e081e6ab5706c41d655a9982e155c60455998afe54b4acc802cab13057cac455a78c660ac231dc889112d18e631c85c10c7556960808271060520be02280e283ab129427e41898b0a141c0ac94690b4904360d283e1043604340ea810b0222205c4128188821b20bc41588250fee04340c455a3809e098aac6c6852b1956861058370ab3f195416c559d8e921deaabcd57903b1566e0b58368918f11dc46388feab3306b40f4559782e613faacac16909fd520e2d094830ef1564e25a84d2aa0f1efca835591a99e0c0aac3d587094a1e942a7558f8822103c2a6558d820a0c0aac5c1b103d550de2bf820302ca058ca7e952d286d562637b835eab0f12942a684fd08a24f32ac2c45103761542ac1c19d010e4f240cd48cb9046232aac0c15f0dee50faabfc1b7042955f6a2a957b8f3a1e7cab848339066076aabcc831111d21964448864aaef179420e557585824f72ab9c3e1110e1fdc1c9815106460db2ab7c26705fe0bf43d6956eaae3099c181956f84160dbaab6c61900d610e246bc3bd11ad55ae15f94e9820a53a23f9c7f310bd55a69ef88a2aacf01bc12d861b0565559605a82d6aaab0fa4aaa5563a9061682ab0c82d03b554eea90841c91af54f415f83fd03f207f4a9d47ef91ae23e42d241559202168a0a9c15502a60ca443b87eeaa6b0694a9a555f835a06bc0165535876e54d2a3bc23d28ed55763ce87a50f25556e408891eaab31c0c3db55578ce611daaaac7590756554e35c87b6aaa308cc3ef83fca9935324237554f9136553648085a4aa97195416d55498eba0eb2aa3c7e5108650c2aa2c1a50766076aaa1c21b2a7e55061db8670aa7f15743df85a2aa7b0afc3cd879f075a08144a2553b928a54e63d383acaa6f0694a9ac74b07294f862c893e0aa67243c44b545b8a36) (q (ReplayFast.packedGroup 6 0x409a790d4e312253a8672689131d9217b474180352cca3edc7508eeb852e0952750c09b1096203c749c111017d245e32286431f6e59948324913922e244c74c80391db13a36b1c86450c863a32489c913122e5a3c74949139d263b7cb0b8f631c9a3d7434885e107d60fb402f827d0bfa09fc31089131152105272dc4651e89245e48b8e5b1d2711a479c4e8d9d42599475849179c9a1ed43d183ed07ce3d7474c8f630bc2245c795864505c61a643488cfb1a5619841868e619d1a247248bce4d1eba1a44730827f1c9a3d7476f96511e7e59947a286430bc2180431089170cc13a3640796669cc33b7c72d8e4d1e72585c2348e531eba1ed410887a303fe5a0c091869907da0f9c15294949cb7104c7268edf07d60fb4730961700be09fc13e967b1eba17f472d841c9d0f0c4418c8d729cfb0c443304e79998e0c346524e618826393476f96512cf63d7479f8e530c020a944978e5b91464f7c31086911ec5393676f83eb07da527430782a904fe09f40258e4d1ca63cc476c954d02fa5a1c03b8801103a052a726cedf07d60fb4307827d0096527413f82a91ce6396c2f985f104a2212c73088031dea39347758f21098e3e4c7854e619dbe0fac1f6949d1cb639842f682a91ce6183c13e804b04fe212c74388032cd539861f583ed293a09fc1548e611cfa1fb4b024e5b87d63b7c1f6949d055239cc13f8e5b04a939ce01f954d1c99396e7398edf07d60fb4307827d003e5274154884b103e22a47498e611c9a3a3401f841d1cce396c2638e791df706040a54e5b825604b48448e5a9d27212c454892f1dbe212c4018e7d07d60fb4a4e954d0c1e09f4025827f2ca259c477d8ef5022211a47494fc5825a052a73ec3eb07da5274aa6827f2ca252147e24e7387d63b7c1f6949d04fe39ccaa682551ce6212c454892f10060fac76f83ed293a553413f96511cfa3f167e984691fb139f6424890d1cfa39cc76f83eb07da183c13e804b2ce23bd273ec4670d8639f41a49649099d39f62fb83eb1dbe0fb4a4e82a9041a07fc0cb860f04fa007cb2883e90f62140c25c85011cfa1c3c365869b067e3f1273ec527091618ca739cedf07d60fb4a4e827f0552393401f82551086212c42488cd103e22a4486940b1cce5a5c25c84c31ce639f4350812d28121b342ad84a2acfb190cb3e56998ee24f92b4bc3eb1dbe0fb4a4e82a91cf2398438e87a30f621b0c39d87ab08ce39f43c68e870ee238aab4ac7751e495a4e1ba8ceead2317ac7b1568f808600dc729568d9b520df46f3568b8e6618cab44c12d21130fa41f59649067e1ad48445687825604b479696491e955a167d3966520215a0e0888e98ad0300dc20e946100e952161f583ed293a3cc4430c0430be609fca91464d8c9a2184a42567f900a01dab37c37d0706340a749ce932cda3ab277dc07500f601440be8efa9fb33f6475180512cdd59f634486609f430b547d082d2acf759ec2f385e51e7159ee81385f31eb959e6643830d191959de9f8818caceb2434365567380a201dab38c03f02fa0a6cafe566f822201d2b36c0512cd705f403b566981520b6ab33c09b017d59961f483ed2cc7195c05a82da9f8b1a8c3508fc909723f12b30c6451079597e40f814caa9b00d40198ed891035534440565d8a1638cab2dc12d0d421282b2ac5e32ca959662f88254acaf162c07981f6ac5704acb1556558d465962b28c3eb07da593e30c806b04f9591601f817d2c553e862e5801d04f93c962f6943128924f9276fcf251dbd3e6e2f980432cad3e4e0c380769f1f0274b264f7d8c02109a7bdc4ed0873018421c4f77814619342244f6f813a030a792cf772c9e3df47c98f8f10922434792803f1096207c0a58f7b1ede59547d04f6f9ede591436583831eed3dee7bd8f249f1f3c9401f8f7b28613df679282431efa3e844908f7d2ca23e827becf25007e3e3c7be85f31f36212ca184f9b9e4a17cc01f96529f1f593c792803f098e3e3c7cd85ed1eee0604a409430aca3212448696452ca1596638c86caacaf54eca18565391521072b26c84b101e030a7b7cf251ede3dee2f68f9a9ee7079c23681ea9edf3b7c7b98f25007e50c442394251f363dbc3324f73ac9a3e847928edf007e50c4425881f2c9e0fa41f3814b029a594c7b98f7b1f170edc6e44f7386823ddc7b981810d563e3c25d8f8aaca759347d08f251dbe00fca18884b1152207c42188cd2c9e052c0a696531eee59560c084c51f1d594e76f964f1e4a00fc7c9855b083a128c7be84c11f1559464a58f9aac9b59147928edf007e50c4424890d1096207cb2656458d4659147b9564d9dbe593c1f583e72c9a36a2b27c12d02563e2cb248f72ac9b1b2c792803f02960df47bb564b8f762532b24c3e907d6591e09f86bf067d59161f483eb0d361a8419f813f1f153e1605c950e9edf19147c28f6e8cbf509432f564384a25906b1980be90bb000c00282bd10ba0caab1fcdff06fa36bab1ec3e907da58c2b1dcd2d06ea3442b1cc5e1282558de4a4955b018558d604d80c29f0b0fa41f6863d0c860b6c05a8f84ac67202c423563181520b4ab17c1cf029958b601f962b82964ff412b562980a210b2b13c03f2c4b052c9fe8254ac471804a4b562189da183421c561f8d5604cc250561da8621b2cb0dc90d1091586635186caac2f0fac1f6961580be) (ReplayFast.packedGroup 6 0x52542694c7d98fa16442c78e350ab2320263ec5910b1e155c2ae8c7ca8ff51fc0a348e18a1e2384451567b8f661e8434c567190161ffab35c889072959a640587eaaca70364a8c56518212124a648c70f0b1a16442858c90aa9b017c04754a785da0982a4ac41128c53abe757843b1d3d521603084348efb1efc3be546f8c863f662f58fd88d531aa43a5832aa847092c1564b818786529a5bccb7917022dea85ac7d70e7d42beab48620a14f179439082910c45428602c8260a12716ec2515089829a2074406507fa7fe538a835c94912362434350894aa0733e2c4698878a0672134a7143d987b20ba2810c2e305d20efc16d50178222402604e80be8263102409880990fc93e9e04e8643088d3cb630195a29deb54dc3e0863b07e93a3646a89119042052a43bd48129c52176371878e864b1c2caea42bd864a16cc129884310b221c415e4325864e217443b884904a10af619383250b76003415e405392223cb4029491180a607941ee8fbf1d4e3bd47d383dd050204ac01f8851206624447ff82510256210c4258871103e0ca40a686ab03a2405c25f9020922300fc09583dd1d1a097a428c5f10d46095419488711085097e488884304aa16cc2d7832910a2097a488c84f10e22442746cfad1d193e9e1a88fd288cb11947d34fb7a9fe09527d6c2dd2c793e2e0998f8a9f2717cc02194309f171aac2514f7bacae242279bc17f00ed3cb602185f320113cae42588a91dbf17cc76cc04308393a6632286649cb7227449c4e53921a246a43dc5b3083920ee195887b1075369e1458e5288cb0bb41ee409f8772347a029c1e51e7211947984011848a027c029801098a70fa41f583e71b3e369c1dc8c5288cb5a442324b878a56128a232ced91e5a3a642328e99008204ac1ee835105122e1c022841b1cb63b7a789c60d1ef5396e02580611e7e181c131965310a92e1e1ee828904b608340ff83eb1ca6065c155817d170d1196796804102560f741a8828908ca070406a814d2c7a2064795884f10e20bb4488c25f0b720ca2232c3e907ce0d0c1a480d90dca0f6a0f2c3e907d6119481c8f391d3207947b486b506823b6419f8f311e6e3edc00b801f12223cac72d83dd07d20fb41f382ed07e235a462283b70dca35fa72dced91e623cdc4888f2b03fe081c0f58e5b1e623b641ee820d03fe0fb41f38edf05da0fc45d884c503353b7e0bb817d0116394a72dc0d51e25244602083e907ce3b7c7b1863d07e2107445588a5104250940a68f8b0cc907962328f3920723a640f28ed900820fa41f5833f024a59247a586a120d61b2ca058f6311562444410814d029608647d68f3083cb3d8c0f296871db1079676c96491e961a847c9892b0d9a1d8c2e98edf1e560cdc2ec824f07ba096c10683e903fe0fb41f387730ee23cdc7ab81e51e620f6c14482ed019e396c0228e53032e0aac0be8b849cb70f7476f8f2b05da01042018245005a012c72d80a30fe624b2835cf93125541960be841aa097213c130503988ca5a4479c446588ca17cc2f6902ca0131074455884d00863c6c12a4fd9883a509c3304fcd81160aaa7dbc1252d113eb6361964906460fa41f583e706fa0e0c6cf81a509a615540ed882b110e0e4caf6869f0d9911962328f1b2a493e4e454940a9e370a041ee44659d4e3bd401f83dd05023c6c12a8847284a11947d382dd1dbe3ffc816863d1e4319943ba846b20412446350891088cb0f74140803f2c92405c78d825510922434425881f1086233442c812d048a0adc176892d20223c8435094090d9a128c2ad846520413c86819834105c13c6e1ee83ed2c7a3e9c1768cf49e270f741f683e705da0fc46794edf87d20fb4b344ec985562502750c71b0d953a361768fa69d0719144a44e4d813a14ac2244917804a0cfa489c2531107512433043dd910611a448b891307ba179c76f96511c9a3a3412a8e83108e5094b1c86450c863eb4b3290389d1b0f7414c89129d070f743008e4d122e244c2f38255108a39ce9ef94229c9b3b34441891712260f742f3829904aa212c407845b08ce41ac853809d0186073c78d4883922e244c1ee85e71dbe39347398e672c2e09fc4414e7387ba244c2f3829f1107095442394251105393648b891307ba179ca9d891307ba179ca184e4b853e095a48bcedf07ba244c2f38e4b2c2e09fc48b82529c9739cc4894917922600ec02183dd108e509444184691d1a3b32441c91307ba179c81694130c8a190cb4243dd922639341ee8ea1008600ec81384691d910f7676f83eb07da3a0c02f827d0bfa244c72690af0bda090c48b965120961014b0b827f04a6210c41e8847284a19943a286610d161a4c2e685cb1fe2392c10683e907ba1ec41f38fcd2c920cfc280907f004a1a8435282db216a1e641a0888305c240241f88d251a06057c1b14ea19c9a42bc48985ed1dbe3a0cb0b827f04a6212c40f8ff11d42424c789812b1df53a867268edf07d60fb4741805f04fa17f448990af0bda090c48b965120961014b0b827f04a6210c41e86ab20fe1a8c25d90b49d0739347418f931d42409c79088ab109a51bc4894ea188d23a827c9c9131c9a17b48574ea19c9a3a848574f21922600d420e4ea19c9a3b244898e83006a17b448b8ea120ca027479088431096211c456880f1152509422480c30cca156c8508467083a)))) (q (q (ReplayFast.packedGroup 6 0x20a441ccc770ab2388a414c58f1c391e662f184b91e121a844148eff0c021e62414c5910b2610cc2fe8799801e190c78f4597919611da087c03d0396043c05e452f90521e62007c52b080e393445e88bf11a220e400784a289b716442c986030c023e0421d900e88e716342c885830b1e164c7068e231c3a385423a84730b32165c297852d09ba136ca1f4f618b22164c7c8843b20893c5e2c885931f4a10ec82a4ef39f2e10ec8244ecb800e3c44782809d1d96233476e85e700762ff4425880f1152030c20e81d31df23bcc26083411e1200447744ecb90863b745fec5e7282900462958f8a800f00445fe9097000e39262c6859102ee38ce370852697c72294a1288a711e62f8c2b0855f04321dbc24c4be3844a4f4424c48178d422f8ca044011902e0044234902a902f42e4008902b102e425c5fec0071e2e06047fa48179d960804104858f098612e485290831e2e07a40e7881720d223b62958c70902f12e484184c3214a30247dc90b30c8a41aa008c01100863d82008d0b90bde1074453890d00221a8436590b90022205c78b48eb844a1f142d08891995a1c9a40bc58d0b22001c0bb870f0d4217bc20e88a1119a04b4250850917f9004640b90b90bde1074453890d114221c445580071c9216442c1858f21061044a318fcf1e2e1a8c41085ef0806240c09586cd0d9608640d386a906560ca42ad8539076e055c47588ed10fe224441195db002254da40bd0b90bde1074453890d1156208445088710806001c72485910b1e5384841841128c63f3c12486a32b52429478b890302561b2c10c81c50652205c2ae86cc902f16342c885830b1e164c7198e3102be310407788d9102d56a685c85910b1e1044a318fcf0d46229c48685ef000e163425b90970d961424b2e55338d461b32a70d0b90bde107445088cd0d42128c0968f16a9a3056411285070f7e53842d0547f8e1e149aa29c8b728e1001e0038f16a09f190c46788d11176229c224800328e1001e003902b2ca23c5c003902b0082413c45588210b22163c208946318223f3a827d0b3000e40ac7ccc5eb08291186092841a81e3013c3f2400781e2001c84194532172118483490b30f521e842c784c3214a1e345bbc52b0ee2387a078c007210603c45bb820f04023e6484b44238c8614ac2214007a166514c85c85e9081611848348643080e03c45bb820f0b2208042c794631f9e3c5c12486a3025612f425c90a50332252c63e89271256413c456883d103e108c003814aa8a7514c2609082a8a7514c2639096a8a703c45bb820f0402140c7ccc4d9209e066463ec5910b265212608c12b02952446061880d103a053a230c4611e2d13862e984b488c342cc6088ecb007230247dc809b0b22163c20784e12106518c7e7812b122240ac23090a5039e030c406881d028d24462018c111d9600e42c8858f081e138484194631f9e04ac4888418982316442c7840f09c2420ca318fcf025642cc231902b0bd6106a270c4e108be3b2a270c4e11e2d30262c78593180f02d432b845889c342cc2708bc908b640aa5e4c039025a1024a3f841889c32ddc0e790a509c242e42628bc889c3073c8528039025a13825e4cc09212d138623084e1205503c65e480f1212e130c25b84c51e2e40ac84190b9180704b4271c04109c32444a05449989c6138423a8473287d125e00e80e281e3140c5e48b770b22164c078840b099212f423684611e2e42e460190831d9642cc83484970812126426c8039013a190c2f4904f087610cc21a8f990bfa012c122945281e3140c5bb87a10f5e40ac07890b918061cdc2f78c070a0a26a420a88a7121a1b2c24bc5910b1e125c351908328c63f3a603c0f121721ebc28187a10e6e1634607871d1fe903c6815967b179103be07780f10fc9300e2c6858f180e2ddc3d087af212e1cdc6014c0989b230223bbd5330eed302e2c8858f2929302682785910b1e164c21984350b96007422c4c038a0a30225f1d4d10d992f263d487a117921e345f14bff86da0dbc198826f0bb92f8e852858d0f421ebc5e4873921723fd42c88bff18062f8c6074c038b1a163c5bc82010412155c0f480e117592ffe2c6858f0f421ebc5e4873921723fd42c88c0917c71c745fe4bc9a14a16342c78bc90dca2de65bc8be3180e15746054be38ab2156c6084bc99fea4294100820903d6083c3d7858f07ae0d041e5836d17fe2f245f183770dc230225ffc58d0b1e2ffc5f28bcb06ee1b846074bff8aae2fac5e883770dc256a25fec527212d2dde2c685910b1e31f45fe8bff180642942ac855716ee301437287a90f420f5c3c84c0398fa1e842c685910f5e300c26296858e72149a601c4672056164463e8ff50f421ebc84b873f18061c7485c967b897e3c5cb28d083008204b463fc89f122324444554c7d98fa119c8158c7f1d9642cc22e90692cf6100c20c88ab102200f42c685932ca2402263fc46b18fb16342c8858f214a31f4719968718fe156cb428e38ad0f16442c7858d18fa38cc5578f17214a08240e094fd08d2117c859902b20d201042f5841d0a5622ac841882128c6051c0958fce98fb3c5c852820918fa53f40e0858d0b26035c249846908be1a24859902b20d201042f5841d0c86228445588a5115a2084a1281470cba00342ab844898fb429463e96858f521e84372878cad07) (ReplayFast.packedGroup 6 0x3f5a324c711025a3cf401f85e702b6015c80f84d90b221b8470a8c9101430a64b12405780ae131c050903089cf00fc9ff82548143015c2638f3d0bce090c25d901b0142056c202815d0e2204b401f82551086139c7d586491d56117c80a80a30fca012c0288e6b008a047c46e96248c93015c26380a11e7a179c388803f0976406c12a884b103e04b40a681cf0c91139e01f84bb20360954425881f10862334456812d0486302480a8643107a1aac7e084e71d56144c324c4c52049139e01f84bb203604b41a09003029a074423590248143015c050829d098e3cf2239cbfd1e9d072614c8f4e80af186c29780570bca010420e88ab109a506c7b3405780ae0a8c050c2991e69015e2f2815d0c3614bc020841d1ce6228a007c61b0a5e3e7c2398f8d02b6003c7c088390bca107445080571f2202847cb84c51f4a1a840e48f89080a0574321883d04863ca20e4c15b080a05746048f7109ce3e7a050c15b001e3e0441c85e5083a2294a1288ab1042228446688ad08e63e3463d8e450b0619247c4852b093e128c2dd86a70892110c0508f9f17c6051c0e484990d1e1dbc32e4649801e3e0441c85e5083a22ac410845f18f658bc74f45138a56424c726400f88e63e3402b8f9102ba131c2618fa51f2e178c35084691d3e116c7c48f9f0c86003a239c0571f2212e47c085e5107212e47c085910b1e1044a318f7518f6163425d8fa50d46192420d40578c36015c7c08473021e11a474f40578c3614bc41c85e502b63914202815d0b1a16442c18593083a228445588a70fce2334410890d11c622fc7cb8c7b0e2e3e3426c849f150a3814708842d01de015c28981811ef1144e0a385130e3e069c10f87f711f2168a38bc5910b1e1044a3184bf0e2d31ee2c8858f025a04ac7c694951ee922fe41c815b0bca1074455882111421f9c0ae858d0b220804104858f0aaa22fc7078e11085a1564005804b00a231bc0a38e5703d2037406b88dd82ee022a45fc55502b6179420985030b1a16442c784d91f1a1044a318f7509aa04ac20d86e1291920e60218f288e6f000420e47179eea59547d244738a061e842c68591040208243d7858f0c361c5c7cb84731f12118c74f81e9039e31bc6398c710a0a155c41c8c790db21cda38bc15b0a061e842c887af0c36132439b88bf1c2a12f426c8f8c88e7056c7228591040208247cb84731f4a1c5c2608e9f03d23e340e784d918dd11ce28187a10f5e186c36187190e6e11ca38bc4631f1216442c7846d1f2e130438b8f8c917f3e9438c8f908e2f13642958e0e8d8f22d442544db806659b20adc4db02b519260bb947f29a9056e2c8859302b5136e30d84db0a5d191e455884d1c95136e32386c7053e136cb22864889b704b409588bf0e2e1afc26d48cba7fa17f2323cc7d1e86186c4658109023e191c5fe884b101e043c01c894f2012412422e903c919716342c984930f661e8430d8698917f16442c78125025a12d438b4829825a3bea40dd3dd04f9136e2c8859309b51e66b0d82548c031fa440d45fd807e052a0aec61b02ba14ba26dcfc308763dd20aec20f040205740cd86010c063d8432481810f5e186c3d0873f0e422fda0aec6030c0219242fe8c0b02ba1b1c38880330e2e04b426d47178b22164c7c6843b20811c4630d852e82bb1e842c685910f5e186c0ae968502ba16e62c685911c6505762fe8c0b0c0231f4820882902ba04b430186490b5e05dc0a5881d103e229c49585b90e223c5a2dcc5af0b723a822fec8290bfa057601f815c8bfb17f40ae44db82fa180430185af0b7241940a584db103e131c4958ea11e2d17f630186010c920a742d78255109622a42fe85af0f4216342c887af0c36149c39c8711898e107426d45fd9052083c3d7836d0c02180c2fe8177179e31f47c18fc3295a09fcb15815c8d8f16442c98e6d0876395a324c5910b263f7421d8f788c8f16442c98eae82bb16442c9815c8b7b02a416b459b8532001a297cedd021e3a5c003852d08d23be2296c5e700861074455884d2835139e12385e12cc1043e0878edc893755a4a4b44758ee21b1a21fc6a10d95043e087800717fa211ca12884b115200ec2f38c09083a116c8188fab0c8a504a215cdcb062235a2193c871064d0576301860102b73ca421d8f42821f043c78284671df200f400385e5083a2294a128f1f0c86504a097c7e5093620f2087c0b9000e164410082090b06164c7658f111e0a390c0f48f23080e02742f187991df200f420e88a11156228c42788ad100a20449ef84d50a0620a421584490b7a191c324812f1dfe10ec63e8ee31ca2013c08782930fca525c03b826302b61c4438d87170a5e0632097cf231e223be42f1803d083a2284456809d0172080410481e90a0610ac22486490c8e16f42dd8445080e16442c7847502ba383c2f1803d083a2284212812f0fc9057624a84d2825f05742f1803d083a229c479890d1c8616442c1858f1e121044a318ee9025e10fc37686ca887f13a446e88d91046241c0e5859b0ac110ae41485e3007a1074453890d11421f9c2038e430b22160c2c7852b0a5a3c2420894631dd2092435196190e221c5c41e8647087e242446d88bf09ce13a402b842a917f16342c885931c5a156463d48298b22164c30186011dc610ec77f47999e46001c3d0858d0f5e1e6478687370e32)) (q (ReplayFast.packedGroup 6 0x121483541918a0601bc93a869324ee0bac342826110aa214c454886b129a042418d822307ea2264a058190929b49d493b952d24e220143b89002830749d4349861b0556439c12d962f129a09640c18d3b1a425756aed961107e925363498503129a5752b17c2ab0b861704b17962b212158be835962b84ce3412aeac5031a5a088caea56238dce588ab12ca85173e022457f5623883e17eab0cc3771731580e3cf87ad0dbe18bc39c55ed806643a2aefc855116a2462aead45b1a5a553c2468d52ab2f088cacb53d1a7a22bfaae7cb9d06322b2aad4d5a9061e0c5464355a9991a0c2c67955978a16553aabfc20b0245513e1ff944f1191553e3e6954f119155d628f8492aad334841878cf4aa8b0144b40553fa22e04448c8552d8b4e124aa2dcd2d28230c6458453d1862233d293fc1112805496e2be878ca0d741ac188830f15f941ae679831915ed400e69783191615217eae284b490bb1e7c93f941107f61e9c42e8d2b2a5a0fc493985f50f1e400c93b485d8f3e0fec3d3952d10ba17d43c7885f1a79224644885a49feb05cc133836e90bf17d43b993d124ed2176a96879f07f61e9c93983f110be2174697485fa4e60fc43cf83fb0b86177c2e08775256a119c235845d251645a494f803d1fea0ab442f82eb06221a1c2428afc90bf33cc17d925b1c8a41ac42f4ff5a8b6323480482890616201c92688591fea391492d552daa5a49f2a9bc2672a1954b62fa834ca9c3203c80454db862e2b52405c80b10a553563778726818b1e3c69e40c1818a000c060549780c2527aa46d45b15fa0c5457254639a420c54647545b862e0c646465441a8c224baa1bccad0b49506e07c94158462035c0915413993a0c5c5855411a4fe0d342fa92b8a7ff03e417e527fa10649fa9fdcb0727d70c3467d527f8f3e0fec93f927527a30fc469050b985f61a1a859c01d011542be0fc82050245429e11881e6a14b018421b50978d0a2f8a849d0af083942462428686a1071a4469c507f88fa50427fac5c30b823fd2835c8a91e2d41a60a6800d018541961188122a07b04ac12b502b862634aa801c7731ab13fd617d8279003a0b5a7f8c7a70f3e21727f7c30b1a71244e2f689129f9f00ec83f4877807621da326c4070c993f0eb0795749f775244b014189844a062219dc5d906753ee62f593ea9d43178c75044758bd211d27cfc03f2c553e2610f95de9ef307eca1b4b93ac2e2e4a7bace5712c1251e10f89468e23156438840578a0a015a7b8c03b04a93d8601f82549e5b1794a6d4f298c06429a78bc03d08393bee291819a9d970f94b2b4ebb8afe54b2707c2a91c1d2b060b78ac093271c2c4c94eaf85263cb274fc3b72bd939ce10f953e9ccb08eca2d441988061062496c2471259248e1f389229243090c49048c98f9a232272bc3091395392e2f2892e9c8f57ac14a82a321e5391604d86450575390e2f7841c9c6754a41694e158e16565a707c5f50e6652f26b4c6090c161eda648c56f19210d7e377835e8e271c4c3bc4c91894a31ee0d9854e981f01a421a4bed840607ec0f44be38c2210da5c3c06504292b06136836e956708c407b8214950b0c64690499d8c0609824cdc3dd050e0a0c7f840fb8b2603ec10a4993abaa05cc25d84fe928f15642d048ed933626742ee45378a0a14da46ec8f1119d22fe5598507158119f633e85dc907303b43358478902f02a416c48058f3e1e9c3c647ef846e251caf7858f2afd1c7e3ed94428e2f1b8439e4711834e1972353c21f03b1197610f81da8c930874aa240ef81da03bc40380be8c430ddc1ba8c0e8a6f1f14ae64473807e205a230d07318123eea12bc6a30651056e2c6858f1c3231c42ae8e1e80af1f1411287ef1881003e100820900ae003c260825702b63b0483b84c903d2186c0879091039e163c22d88ed20b9056e00784c102b61184264907c88c3186c007852f025a132430d852f04ae056c7638f5b08c206047f74461807221dc855415b82b6095c23084d90aaa1644100820908e607a4637447389b216342c8858f1c1e1564708446184ae003c260861b1d76043c23081811fc9118612b861b001e130475d810f039e00e40a7881d109211ca12bc469001d02860968b86801f186c29780a10bca010420e88ab109a003c2308c0b0a6e04b47a78257053a3f9229bc5e50835118600780a10bca106c09281c9088304b40958fc6839316442c781998d6612d2007c00f0332017c050805702b61794020841d11464f7c2c8858f03921acc25a8017088205dc648808f04fe588a220c5e50082107445193df08c2110226ecfb318124172230c6912139072605080570bca010420e88ab109a0724a0d8f548883057431082991ea90726050815b0bca010420e88a327be110428484d90392588a220c58d0b2238442c8850b0dc238520ccc0a100ae1794020841d115621340cc84411cf651047aa4441830205fc732419980ae0804107819902b602842f28041083a22ac4028821114216342c8858f0b262fbc5f88bed17e6264c3248461088204b483b86e12b9d11062128405028e03bc3f2821f034e110426e8e7b054a59ca26ec58309ba136472393fb0a6d11862c785910d66118425a46498b22163c2aa8559099a051c35981250969028638880570b22163c324901b0d6612d479e81250bce00fc050901f0302) (q (ReplayFast.packedGroup 6 0x93412593fe884b5c2cb284075844a5bbc47e88d9104a142c376815909d656dc0c68425006601d2b87d3cd09fd5c2e14c970aae1b13a4ac4849506461b02b85c28125bd22d633d88b4ae13129ca4355eb8776322a45ac8b51a7125864b189610bb9391e72382a12bd55c1e584830d19f95bceb798b04ae0b5c1c67a4d238aaa15742ab8c351a4e035c0d981e88307060c2478d2303063484b829707861a2bfab82c67b19e95c0e10f8ad68ae315c42a8464d8c9a0bda691d6df1a455b8e0b4851903a95b86b718c18adb35b8464e459fadb2167ab80c74b0721558eab19608ab2f0e0cacb56f7adee149a87ec299050243f2b7fc1590f7e54bab7ec12d09cd11f623e90a5055d5bee25c8500adf3323c690830719e9348e691848f03055bde2528324854b0a9414582972499348e6918afead2333cc1c1959707620ed41dc8cf1186206c41d58323065a4fac6774d23830619ecb488cf5061a348267bcd23061a33dab7acb97061a2e72b79cd29061a33e2b3bd6770e495b9e1cb82d4ad23060cb73862d0cf617043cf87ad07f6515415a82ad03f6017c13e836d06825a42b78d6ef1ab639cc61f56ef8a165bb63e285a4ad235a442fd5679acf25bb457e830715ed5bb65729679acf20c4c1848cf2add70cb4a0b56e982e60dc2b73cc8f15fe060c33d830919e955461e59550adcb48f414c91dc8efb08643dd855d0a16558c3be56e395aa0c2461856e196160c2467f56df8f3e510a0c7c157104a24cc0c782a529a95b766a9837d1a1954aea959402a98353042d156dba8ba1682b6cd45d0cb95af61dd96b9867e0d22b01c813022d57ee0fc854eab531eb43cf87389b8b0e0c1ba8dc481f708c407d55659ab230f4a79c55d0772513aa6dc2670559523e0ab952ea7d7055c1af53378f9a53cc464532f8f8a22061128880a5d71f242d24881abb6142c44052e9a0d62c1c67dd3eb1a552546a6d95a91a560c1c67d494daad234e2483cb9d172e0c3c5d4487dabf601ca325c50b1bcd0e36377837d0e4d060e0c18d3883e704ec10a418383e6580c3cf96b92b7607cc9978089021209fc0c1866912a20ab412d894d173e348469d822307be0c3c3e5811f19ea4ba417d82670d223414b5e8ff923224bac377887d10fe2ff444a890710860fd4325838d10b2523a974c5c30bbe4d448c78f710076210c4258859101e391480492e9266e0becab249518f3e5ae4add81f3265e022403787ad0c360aa45cf8d211a76064411187cb12a234ccb658d052806123469b532fa65e34e2b6bc4a50a4d4cbeb5c810903e609fc0c185df0b821e7cadd82b5055617d42fb862f08fa2534997952522154cbe01a82551096200c454807500a24c64721932eadab0c3c67c56d399e60e0c5cb56d189ae149ab67c607085d5b363b88d3cad9705cc1b756c98c86244ab63c3bb2a515b1602f82acad87010c12a504ba096210ab60c01f0115539e2ba94e6ad7f348c18c8b00ad735ad4b5c8d38ad7b2e7caed8d04ad770bec15556b9a7a21a14b5bd4750925197e32f8846a79f4f3c08b50a18c0e4282b5ad07f1a715ac6681831915f107ce0f996b12b395ace1dd82d4ac5f58bcb1556b1890a170c2e0823f0d0d5abe434884504a95ab610e96ab877224eaaced4631a71225e4748896aa0f15fca7e54dbab523262a36c03b28da599aa49c03b018251b6b198254a827069c419959ca81b503422441f3830607cc81582430f3e0feca3a94551aa208cc61e83b1142a0eec1e68d1b1ab219c473941f3a9265234175902b0f3e0c5cb5594db07f651d4a2a8b05042e0ec41dd83cd15f6504c0d2874b0aba39cca8388f911f6221c416953528da3e220ecc1f303b15aae815879f28cd553e2aa846ea92740ac3cf83fb28ea515411983b1291a0bac81583bb079a3264a6d8ae5192e322ca09855d1ce606943a588f929ee524c443946d2a69536ea6d8c18a91b553c64c8b07061233ea815d48d193240ac58356a9886e040417e5097ad0e01ac84b56a787760b6271dc5071c755a9630380592bbe0982b51c39707b55a8629384b70a015a7e6f28dbb06ea2fd2b4ec1b527895a6e1cb8348ad2f019c13d5115ad2e445414690f8ad2f0a9414592ca99672e44665837519654396150828921c9209e1118826ac4b029cb125691808e022ab47c48d1c415a263b186ccad0f01ac13c50f3a1ca0a3487955d58f8e088caea4e5b87ea396c393567b8ada1294265566d87760f3468d8d592cc3157433885a0acbb0d042fd56578a163542b2ac6ef02ae50fab28d2af051a4922b22c7c5044a142c2d244978026125a0c1c1831a7158be28585091a8558ae5d58d530a0e3512b12c1dd01c5553eaa7830b062e2bdab08cb9706162e0a9e9d3d304c1553e5728311190d54b6115954e88fb11f40358436a0ff2a1457f41838f3e060ca3a95bb20fd42ce00a90b2a0ff124c34293d0916b323c42ec31715fd060e42e94630306589445a50038a36565245ac85d28c6580cb118183116a0aac4a6cd3b1a420c3c1bb962b19e922d6b1285f724ce09fc2ef82ab21ce22d43428269293e49a45429544916b170c2ef85c10d0e41ac23e81092a8a49a20c1d6232c060ec40c181919a760e0c69041838bee17d413f926703060aa483f924124d2181c02c894d05d60644130825910aa22d469d8509123125362e185c10d0e) (ReplayFast.packedGroup 6 0x8cc0fd82170f8a1a0403a81831422063c1be8955186627cc4fa9651079a34044d78d1292ab1f142858a1107621eb4a95836d142a0eec19894bb080225544d889f9135f19c4b77418f8d021f143cf83fb28aa085c119850b142207ec0c187ad031e273c4d889af29765bbc47e89331cae5c3461949cf8d021f143cf83fb28aa085c119850b142207ec2c280750306273c50a83bb079a347c67f8d1307c20694075815728d25bba50ac7ad2a560db41e68331144252ea4e7c6810f8a1e7c1fd9455042e08cc2858a11076207ec03a81830aba168447e88f91266221c4e796511cae27d450a4e578a161f14ab34a159a0227cc33849cf8f5a54ac1b683231d3e0eec4fc83312975063e34087c50f3e0feca2a82170466142c50881fb00ea060c3d696e11cae273c0c7970d297528461d88a11142a59b461e4ba38a0614145d184a709f9063e0c18075291a594434087a70f3e395c4e7818f29765b6436b83cd0f1d59463cf83bb2c5e58ee0fc83fc831f142c3e282250aba168447e818f19160edcb1d418f8612063c677563b9392322c4e68670939f27c418489ce9caf395c4f6562f8cea1e9c1d583ad049e0cd416b8027297558ae13e82aaab9b1bb4b0955ab8a3e1b84af95529876a54b29e8c7a7078256aca9481e69a4f0c3c69346818d024f42ae1ccef061e340a340c79f2b761a02abec1b1078255e619683aaaad315fc0f7552b8496093c1b555298ca216f23c8c7a70f3e15f43c841d98432168447e88fb104a20b40ec818ca8b73a7c1db81a52af150663048632a7a301d4ab4507f861e30c2801c6e10e751a0603a93d08cfb1a0433e4e658a461cea6a3c5192e11350619a83aa80eb01d433d8d3894131b4caf9407580ea12345044b03a00642947324a0980ea51d483f49f79266506436195cc92c309a4036476784ce25823a6c5171a8114d63d387ad094e1b5c36044e988221034504832513ed12be40380c280eb01d469b40c58d861b0203ac4af0e9a01d4062907f01f213ac5cf95190112281406480d32792148ca5140c580ea12bc06295c303061a0c33f84e90a6a1f24690822b25d623f447c8b031a7624cc1ef85850f4e1e7c33486ef06ee2104a96872507621b0c3b394190f1e351a581c7ad0e9a2e7ca9b8d0492c30cc41b5453589d628142ee44e98e9a19fc341868503061eb4a2d96bf2b9e2584a9b96b109d214146928319160513a637787c909d20c64115837716064bac47e893328321b0c39244e987c61f242c287a70cd22bf4692822901da231c0af92eb087a23f447c88d910821fdc27481a30a6a125450fc5531a4d031603a84af0cfe1a0c34281830f5a0314a9484eb143e140c6a055298a0619fc34181830f5a573cb848960818b12bc03a87c90b0a1d343d3879f0cd21eb46908b9f1a760f7c115953725d6341447e88f90dde0ddc49988410e4a54b436187670762031250fca1f1feb17740b48411081a140203acff51a1201d2a1dc79f0f5a50ea4b0c961063227ec4fe85dc9feb12bc33f86830d0a060c3d680750a06594483f84eb0bba35062538b9989fa13e40b8843680eb12bc03a8b991a8a060c6a0907e9a8b34841ba8d049a8313ac33f86830f4e1e7c6908a052a5a17741d886d3068e0cd468b83b50189342e208840d09f12e663a681830f5a099c1b5836f049e082c5cc407580ea1f243a6867b0d06060c68286331a7654ac4404a85acde58ea03ac2250f9212bc3a6827f0cfe1a0c34281830cd21eb41338d21140a28046988191150a34ec1ef95970bba1a6cb6580751a652e66198832d2922009ca944531849e104435f85dc895f12bc2988d370f3e510c3e48b9f173234262838d3297331d3441c858528ae085c2d288f91a0a1e7c1fd8669079a0eec6998d3d1a2e1bdcb0945319a6e12bc342874d10721e7ca2186690b0a1f242988d4517563504b158d1102b208941f186f70b4a23f447c88d9108213a424a8b992b762c225ccc5850f4e19a407688c70fee10f429a81a30aa63532298c23f0f9212bc342874d10721e7ca2185310b0a1e9c3348ba117322b2c5d183e302be1bbc11480ed0a0a169446388fd11f210f446c88410fee13a429a81a3092a154c5d245318f9212bc342874d10721e7ca21962f044a169447e893307f651540fc9717044a169448085850f4e19a46838d0915f2015c37688c7092a10f42a98d0b0a6224241f083bb1a0120e6abe8267124912be342874d0f3e510c33f868303061eb47fa88392b6a515c10b81fb03fa08cc1fd96c71a6e1f2425756c7886e007413496c6895f161427f85010a0610442d28a011a622e7c6828aff186e23e42ee83e302ae03b425787f7034e34d241ccd3b1a6e5c4c3d6874d1fea1e7ca218685173e56ec28587c3044a169447e88f91266230c41c971786fa559e44094032ace535241ccaf91072341ab89d7131a6d5c561e683faae27135c175874d04fe5a943e187ad1fea1e7ca218b9f1102341250fc9851312177250dca1b143e1772b86c33106d9518e022808ea8771b4c39c54198dee057c3d387ad11b221fcb8648018662545203ad6ef11fa24cc47c850b0b0a1bb403a95cd0e4e210440085e30ece50623a6c67b0e9a34e245ad43b26891d3645a94628a731d340d58538ae2317b412a48b5847e22d2b85c6bf09a15946208840d141e13e42838a0889d7))))) (q (q (q (ReplayFast.packedGroup 6 0x2d926bec30d17b935de6cd8b3799f635f258acd77166e2c525abcd9116ad35de6bb8311061a37ca6c8cd97063259826bbcd77063236425abd5d716b92cde59b830f16ad36666cc830d1bf537fe6be8d9b9d0e559a6cbcdf9061a365a6becb4b166a0c3c5894b6396c635f46ff830d1b3535f69dd8d7c96c757445b15661862235e2b28c22b2e0558fe2b684b509a158be5678bf506222ecaaebcb17061e2ceaae8d3bb167d5736a2a81fb06dd55fe6c1830d1691559e6c2830d1bc955965af8b670aba2b82ab1c2e900ad55161e982dea9cf03cc17b4b6f96e60ddc5b754d597a60ddc5e054b180ea0ddc4c64dfd8f7637f2a34c03b2e2133ee2478cfaa7a329f41ba8a549cb71574ab141f38f6a1ecc09b81f29caf0f4c1744e3d858a02da71dc1b92d3930061718651180138de3e583f49bef02c46924cfb80ae2dac1718651090a300651086870c260ab25f0c50b151d2ef6127813b27892ede3e383f496d7036402b4a19876a316a508cb6b1432284467d8505180128665b58a191c762ef25b5cb6b142233ec2828be1061e2eda508c50b0a1228425b5ca19177a141c5b54df58f8e396a6f8d3470d224d123fac0350fe92f365e6837717cd37166e2963e9b2717acaa24c33a4de4d1c619931e9b1f12a427e4d598456087c1128b729a872b04af04d258ca20b6a691ce151745347e2fa94189a3317dca0c4d138462035409146118c2210ca686c1fb2afd2fa607b816f00d92ef65de8c12943f170450f4bbd97d20c3c5de4d01861e35c267dcc0d17722f9267bcc6b0ab237da5dcc30f177132b65f983831c4530ce2f6952497475744aeb433b95820cea5cdcd0b2e1d273e5f2821918c91ad635a89ce970309341714b6b9b260c3c6fa4a15942a378a508ca111b1d2c1e54d8a910a0a2a2250aca151c412c0663a8af7861e311a56ac5051b012b2e2828dde9493361c1878e2694431ed43d387b30f3e35a4a0c8a1f8b861a1a50ec5eb2d0106be3da87a70f661e7c0d74a199c7a37ec1878d98942b0c3c6c14a119c6e0c3c6f84a0f814e029410a4a0d80ca10da4fec0b1042906bea55827c835b08bca5881eb010e02040d681af005a27de127834293eb14140af898693e70cb45c089ed84060db24e7c53109a126be2b6854a9323142c1c194f290cb096c19182f710ca0e3a4c3c559034e4fba4c1c4112bee2af2340c55d2db63e220c1c21f034a4bac9fa838e818b0df4062407593220df452440578306015c34080750c6219dc33a943b140a28042ee407580ea1e7cadd898280eb01d44c38cf48a6b182431a44ab8476539a02bc0570d0226bc255869501120ad2255c535095526be29a8982930f2bfc1848c8e926324c4a6a4985ae0a34824c1c0752df11a063408d3891b3092c15548c799de0c3457c48818452169229ad6df00ad0d7e2e685d30d0d015e02b835f091a12ae69080752e0911e618689f0879b055c377967686bf51d402bcb9f1a76015c0c7c6e50799015e0c7868100ea060c33487ad00ae35446948a0d141e355433a86790f8e0e0c11194bb1a7e162c1af88811a320ed41fa88952c261bbc3768d0d1a8605ccb86435f8b1634a411183830f8e355467c87a70cd230ec1dc83f51132226c44a887f10c611e468681570dde0d7c76596130646068c0d38d191a920ebc16b80b50956154a23cc0f30f4e19a43d683312e1a0dac0a8820304b63b2c17b81a5056e0ebc68c4057831e015c34081830f4e08942858535070659bc6958d2f11b208c4abe84788a6b063c02b868100ea231c1188535091e260a29ac1b127a111e63e285850cd227ec4fe8d231a2a52ec2d0833111f214d423c49839a56356468d83b52b2d25561b6836b02de09e2463c50b031e015c340848f118d236628587c5044a1e9c3d689fb13fa30d4a5d855d06621b5c2d085350d8223f4692849511b23102463d5651a5522060d883c12c5d11e6ae68d24879b1e9c3cf925a831f1e7cadd805780ae2bfa062c2252dde32b472b405780ea063c33888812de60894b3c827f0d02060c3348cfb0cf233dc07696ef11fa23e449988c308f2015c54283cd1cae0c34681405780ea2204b7982250d0233ec33c8cf72dde23e43e286690a16231c21e80ed0b0a060c3d387ad2a5603141c18cf313fa0f94a5d970d02a2080c0b987f71a4a015c24a8533143d03163d6952b00ea2204b7982250d0233ecb7788fd10fe142c0c187a7018a0c34a9689f12d2233fc1d894bb06621b541a340c58f5a54ac11296ef11fa24cc3d389fd29765c3419881731a4a015c29b849501892206b7a8aca8ce35c1c69643cd844a5bbc47e850b0f8a27c44f68cef297622044fb96a4831f1a0403a81830f3e063c6ab8a1d14322c245d58d53045251541fd8233076230fcb2883cd1a3a356c33896f0831f1a0403a81830f3e19a43d6818f1aa22c1467c8a0d141e2e9c33c822107ca52ec69f858b28aa0fec0fd8233187659441e68d191aaa06943dd874b2e1a34340ab86ef1ef5063e340807503061e7c3d687c528aa0fec10b81fb04660ec40c78ba9130a26244c1898716d652ecb2883cd17462e6cb308bac831f1e7c1fd83b128aa08cc10b87c50b0a1a0403a81830f5a142c0c78b0715ee2b5433c83e52ca20f345808afb161603cc0d2874b0aba16849f788f902ae55cc57c418f8a161e7c1fd83b128aa) (ReplayFast.packedGroup 6 0x590a594d63304a12c8e01f8f24963b17aca324647806e191c72549cf8dca496a464c8c9139d2a165428b9c9637389c1bb8dba962f0df46d54b15950a58645d54865adf6149a1e6c37d07991c4e3898864939f35644e74b1184460e0c3768df494e329c461e471387062dba310c22b04462fca23ec6210e260e0c5e5419183222e7a03ac07508f92c366d1837517ad1a9e0d385590d4d265654c8be113292b862f3946c94fb13fc5d14075a9620e0c03a435d8dde0d7253dc50b1bc529e636d873894e30ecc68d4a3faa562ffa51dcc730a162dd251ccd370a162e7a063c2c1018e0b8a464cd59044608745bd488d8952149a1e2c2bf03620f141d6486598b20dd45bf4715857e0efc17047138c42370a37ccbd906ea3692302c0d905d1137e2818b9a88fb4f444d4442bacc20d321c8c3751b8d0d6e04382b485ef4464088919282ab351c7fa41278406082c05b93c880ab29f423e80570f6a1ecc17482e3077e194416d8df7004a02b402a823b042a059c6b286951a3e50641a485c5067d015623e805705c6194417483bf05b637dcb3182b707622d4c53e8e570f3e510c67d86690f5a01540aa812708561a2433c835b0f76137c1f0874b072231946cc8d791bd654d42c5888d1112219c48582f70dde096ca868d7487231eec3cf94430f4e16141c888f90c0a15542ae85570aa2318a302c2290b450e463a587bb0cd21eb444396132a6a0e4437783232a2a315226fc79f28863722215cb572ba210ac1acd535111e240473941278f3e29f4a218cfb0f4e19a41ef830d044e0c643e083590cf20d6c0938c4b1ada362ca9a874b0b16221c4448895127e242c5db87150ef215542ad8bb4824f089c3d386691ad6049c2aa855d0aae561462441278e9616143e0812686b72d7cb368a3f1ce50d6618c830d16ae28ec51c8c4d1ade0586aa08e7282ab1e7c53e94431bd20c346c4405588fa015c17182b705d20efc1d88b5314fa395c3cf944319f619a40aa867906b2015456b8b3b16222cfc595821f2a6a15742c287bf07ca1d2c44788871112240449f890b0e26168202ac05708fa395c53e8b5305d20ec41df82e3056e055433c83590ca20b6c3cf944302ee33ec33487ad07be1f0402a8b2d0e96058456e8b1716a254d42c580f3111a2224433890b05ee1bbc12d950d1645058672b87a702c215542ae85572b0a2b6a0b0c79f2886395c17483b10cd21d2c3e085852ca2049e2d188f911f62414b09890f113a1de438a88c880ab1f041ef8b5f15c229ec58d956516621614b289535034a03cc3a5888f111a221c444890110623b2c433893f12161684353812705ee1de4302835b09be015434e81610df10d663cf8a7d288633ec33487ad15c629e45b08b41163a2d54599821f034a16141ef80f306b22254464837716525434432951486b319a43d68863110e1fdc17b838f04b60d64a868b2882ab11f402b82e30ca20ba41df82db004e37dcb3182b707622d4c72b8b810f3e29f4a218cfb0f4e2d8c5ab8d971b225944586874b162a2d9c5388b3716722b5c1ca855902aa223a58ac47d1802015a538ca710cfa107caa78d7094e31e7ca2187ad1002351c5388d65162a1bbc1bb861b0a0a37d26b8c6e706920c8c2d193f507212d9e2b68550961b2c345974b5387aa0ba253ec05708fa0ba41df805719f611f453e86750d2a0ad417190b305b529ee5a98d8d061a37b253cce0316cd290602c8262947f29e41868a41147e55046b84a7994f229ecaa08dcc9abf55cc47c4b25877e0ba2587c7bb0a165082586cb0f165529c66af8b0c88fb29f42458d770f3e5a74a21847d19f6015c5928979146e0c345384d9b8f8e37f26ccc0ed01d6362a6bacdad061a358a5afcd9916bd2e6e5cd8ba2976b15446ca4b379672069c56b4ad58a36066a53ec05714fa1e7cb378d9a94fb1e7c02b966f166d25b61df83ac88fb1e7c02b966f15aa35dc4b696b114fa11f456a8d7700ae25b4b58822914fa1f1405c85a511fe204c6ba8bb5022d35d633c80ed01d628c45924ad594fa2b5428585951aee5b1c4b64ad59aee25b433c96b1045229f43e280b90b4a23fc4098ad5176b01bc15a4ad58452045cadb80ed01d635d41c18bb488fb140c33c86770f5a11f4aca8ad5061a2b2ab67c55718c55b1e28186790cee015c3d680cf01be2e8c4ca847d173556de11481172b6e03b40758bb4ad7f08ac2d256b1ad3a35dc67d805712e22c92b4ecd7719f6015c06780df2d3a0ad40118e86ac070adc17b4d919b222d02adbc50b0f8a1694adb88ff03ea580a4b6c05712da1e7cb37569da8461eb46a18d6492db33ec6bb80570f5a25b46b2c2b5055a017c0d74d5f9abe0c646b241f383e600b2592c2b5055a02040d787ad164959b6634830d189d29f667d879f00ae59bc5b186771aee1eb4b368a7d2d394f3e9e785a29c0736741868e02ad3b0ad4156805f164a09f2448c7c50dda141444845698ad21e326afcd5f1b5d5a4650685009aef015c3cf8d772cdf0f241fd566d99f62d32b30c3bf2d71575e1e9834caba3319c1888c44aacf1e9c3d683bf13db0cb44f683aa9aef1a546bb53bb80b25b3a4b6c96d16493a1e022808a964b54ac06780df1a852c3658f8b0d1649357e1888d5e94fb29f41868a429be728bc1868a6e9b2f1f1c3e18b3c9acb0c346b24b0d861e2c326c8cb1d061e)) (q (ReplayFast.packedGroup 6 0x3b1c01d82551096211c4079425013a16342c980bf0212124cb3e90aa9de73b1c01d85f32a4510ee763803b04860a5c088843b209210147da9063013a02fc77988070fca3f2c7884fb598123ed4a36907d8bda42aa21dc2971de600ec2c8859308763e5c83e906318123ed41769762a0fb0274088803b017e203c42593eb21553bce2c88593009e014477947998be21e645bd4fcb825a04ac7e58c0b20f95d9e35084a2aec7026cbb15765836e0502bb1d7630b6216bc9e9d3d305755d8e12a904b108616dc42c82baa097412c12a57618fbe1a62bafcdfd020a5c7abaec55d043e520ababc1fb28a91b7637f84f88da31b7436885dc8fc3087c3f054818c1a10ca63dc1bb2ead20ce419877888ab5d542ee84550aa11aceb02803f02565202358c6b10d6631eabadc60d08715d669ed9736aeaf06dc01649af889e26ba37ac1bd0de95d563ab875b0bb95d162f79744aea72134a3457518b0e161470c574f8c161c0c2ee574d824a589aba3c58b0b0e5d1aba5c03d2e6e22dc20e572fae7e5cbc2af57498b0e16142b9857b1c311b1e3638f7cae8f22c43f388bb11421114001841cae6f162c2c39736ae8b1074a5785870b121a8424e48dd8b0e1624350855f11ba12722afc5870b0a157aba1c0a90059157e3b8855eae8316242c2817f0a1e5cc446688deae7f162c2c3864308853df62c585891ef95cf6471850eae770a747b0573997fa3b52b9bc09d08895cd6a579730ae67073c2b057318b0e1624096849eae5f22b4477572d8b0a162c704572b80a210a2355c6ab06515ca63ea83faa94701f4a5157278c861122193c51d00f50af6141835104a20af442185bb064d4cde1159336ae4b0fac38087b686c31ba43d683612e47096c181571f80d65c7a1ebc3d70f295c8631586250bb94ef69de827cae3f186421b571d8e0e13fab8dc4110952533ab8cc39f2b3d5c3eb8782feae2f172c2e18636ac3b17c4b0e5715803a03f413d93ec8d6f1aec35b87b6ae271c0c3db86bb0a015c3e07e82d8ae1b527c3068a0d00d64fb2b57d6af06395c26307827a8d5f1ac435787b6ae0b148cafa4feb87721a9a7f3cfeb1fce0852b81c6fd0df61772b7dc7db28cd5bd60b3823b03355bc680493f91f4d5b86380953691031f244404ccb8f9e1e32653c3eb1282266c798407b8dfe13fa03cc07b000201e2578c0dd03dd2b9e5738ca715e20c346655643ac8608d42bd81e909165b7cb6581ef17da0f2c24694a92dc2021c81556e1ad8e5b8481556ef9ad218cab70c0812abe17442e486332845328eb36863895cf328c18c830f15cd328e651831115d51846ab683030d0a1842b6fc7d90a4a16b2b6dd60f005a533c02f8302a5970a0414a92caadb3092c182496181022582b65c3d303dd5b1e207840b08dd5ac63d6836eab4f092c2e885c92b4d5a7604096878bb2176cb03802cacdb0aac3078632acc3183431956518cda2102b21c48b01ae0384a9896b4ac332804502802caba31734506419989aa066426655b780c20232ac3c7a70f361a62ab2c6e50afa1e52aa7c0e103dd546e1ea8794a96318ac3129458a88b189c3169458801f003c00354278be650860969626829f04443f680728293053c0028148a7eb183431a53eb852e51a29f4d5b103fa4fb29e8c6432c71306e60d8c2b061e308260fc3b5183d4bee1e49478a5bf308466783b719712e6e17d8b9aa59f1f243df8e00a4b733a42ad8c28a1ff38946f183b918e543ce019841c88e717c4239496d858a25b267dc65119f52ed62f98bb49b371f146cd50b98faa5c5284bc7052e191d9e38287669feb0df49f54ff18ce6546a765c0371c85200638288009c071c2cb654dfd8c325a1a6fbc1ff27d104be204812e8933162c24c40ef812e03ba2cbc58b0b2d20ee124883a9beb563cac3415382ae054a6f8c04128dd34ae6958df106f60e046d446138c26425a6f8cdbd06e6379a6f5c5010a4d371e3e285a09b87509c20a4dad85120a8c96f4dab85220a749254aada5924d2c1439270934f005c00f808e917f2ab445f89a6955b36ac4d08509155936ae285850511d93696030808e9b4718242fb86349b33047c1744d9781620e8c09d81be9b230064010808e9b1b3e6c9c14d8b80c22f8a570cae125f535e6304868696cf2d9c6bc8d85060e37926bcc30b062a35ca5cdc05f173535de3d387ad0a0235d6101854e91e323c4452496d837225b26b8c1cf029a003405e4c4998920dcc1c08dc29adf03e40914d6d8c2609da6b2d4452689351e6f88cd49a57331c66b8377195d346e6638cd707062e325c5cb9117160c3c5c24cfb8c2642e2646cc8d19360ddc6444c63991a2e0c1c18c9a851f318c93a828f21e9318e631828f050643fa631d117050a4b32147c29b051e493a625cc89192e2e0ca018c9a989337ec1bd8dac98033324658837719cd2ffe115821f18bd29c65388d2a97c30a6c14292ce97b34f24a5f47ed8fda09425e5c38106f6340a152c2a521fa43ca5e3c29f050a4b2a5dac5eb0bca4ae25d8c5e70bda17cc9c54b9b8c2609e25bfc90d16f71a843664b6f86162ec25b3cca5198e0c3c66a4b638f4e1e7c3c78ff10daa52ea5afccd719a614146684b57932a137a5aaccd719a6142c5c64b5186ee2f1a59fc5ed0bc24aba59cd1d702fa49ba0f9c24f03e52cde06c8b5296670104a1c4b318136) (q (ReplayFast.packedGroup 6 0x1474b3c819b1bee0b8a573c48901222b9ca469463ac1a59e2573c061091202340228b250912518c030808d15ce0b9c2e584832149518e24496d901211226244974300c25daca31977187920ba2bb7d4f3184512262448c8eaedb18543858438891312246fe9058aed71214bb54e3d837238f2bb5d4850a3208dcbb4c16903355d8e28c948689135d8c31c8489292d5d8e09094572e87123c5b3573d8c2a1bfc21c57298caa0e7c16d4447915a11c422351758b76127258cd17505022c628bad175053245626c5c54509a5279633c8d8a93af2c9417349d193ca274418789d69beb15b46fa56edadda2542b83c50b02ae0df4ae94ad3a9e62b4ab7cc13b00595bb681596e980ae54625b2cb6506263802813c2bf204d2d765ae83131bf159ce36f85faacaf07f43cf93dca82315d42664d8f8dfe363a5dac7ad0f3e1cfa5d8cbb1176a4a342f0928a879f0f3ca4c4f978fb63e5a971d65717514b6669694111aad4b2e16b82d30caa0eaa95cc24d00c210340229742a53f4a7c1468299249d4a7e95c828125c5493637f84fca0b341641519672a0b34164965924ca0b30a24b394d7b9af60a6414092d89af74a7c1469246967b174c82c4b19851a45a249ec93d16320c241838b3c96332c641898d7aadb30f24aff56958d460caab3ec5e50c06424aaacc40d04961864aac93c6ace74b2c920828d24e558feb1f84d4a5970a6496540558cf60152574caeb06ee2ba2b24c2e901520b82b19c0410256060463f5559a12e17729fed3fd2c0954ee14a9526857700f404d80bf100e204442c88ab057616c420e5523847256f2a8cc0f9060554460b486ff0a3a13f2a78d41f1dbd536611496eca827059cb4b53fba9b20522855c0570d3142666478aff00e22e7a846c70b2dd1126e24d8e4aa0eb0b1c3ae83aea0b30b0c5e14869830e59ca42dc85b10d20c7a803c121032a42ca7e4c47b2e3d3ec6315970291675cf44594fad8b9a17143194f5184f6527403193dc9e1711ec21b4ef3903e052275fc00b028d314e133830296831c04a8641db834a0edc0ed438b8ab6504a173c015008a544212fc25f15ea0c6466742bda7561a449d6425f862a0c5c5a042119e163d4412f8fc92c9241d415e908d05ce401c0e8812d07ba083410881ff040e00fc0a6881d10923f9c141960485cf097c7e49649057a0d0426742bda156119c029425f9ea2097c7d68ef3057a42ac029846d05cd0af615e838b00763afa1c5c25f200e3bcc7d8838b1f5a0f7410687ab04221e8c0ff82070f263f9c0708c52857b07fc12f90071de63ec41c583dd041a084410382bc9de7097c80390ab00a60f741f483ed2cc64164779803b1d7e42642f6828104a6211ca12846d211a1dd49f24ef387da0fa4b3190592132097c80385ed2d2a50c4846884b101e42ac029846d1d7e02747798f0a9f5b097c80390ab00a60fa41f68fad1f62598cb1e909920b23afc01d969508ce42327d6c25f200e0f741f483ed07160bb4678425fa7f63eb47a88f0b007e4264171812b04bd3eb67a88f0b007e42ac02983dd1f5a3ec484c828105da5c444218859125a118c82c53fb8646083410881ff040e0fac1f38fe703360d243708a84857b0af47f353b5807a17aca9d94e28f6b0bb4722425f9f5a3afc1f683e92cc641641ee820d042207fc1038f511fce0a0c1a887b504bd314e1a88c52a1573e6c7a8507d8b225562835c63729ad418e2e685c50c6d41260708e56a05b554c19f5027877e0b7a812c1b7095a1532808c399067d304e6e28c12a0170f8c0ab88229b4f369c1ee4fff84060eaa7e9c7db07f527d63e289f49f971f7c1fd4d418eb235027dfc3d12e51160607c93ff27ba0854341969687af16041eb49fd85a602b44fe4fb58db61cf27cbc7010e7d1aae09986aa9eb718a431785dc962b17442e48632950b2c545424f398bd617942f793b4817700eca18963301753c862e585c30c653c4612696d89d4f38546fe8e028fbb0fb43ee867b0f6d399e380836c9b5f0cbc1b44cf3aabe079a12ed4bb0d31079628f873c80a7014c12e81e5163f02e4171446588f6525a12ecf3908ca3a9c67981111cce2c7c12e83ed07d2598c808902d0c860f74a348d0310861a4442788ad204e42847d3900b08e2525a679ccf3163f0f741408f3884bb0f741f583e71e220c24183830b04ba36bc2478b1e9e230fb41f49663202240b42328ea70c8633cc1888d031e713bce01c81cd0185340e2f6888328d133ce2328ea707da0fa4b319011205a3ce4a34803b122f538442547b58c8651a401d891310960c44a70446587ba3ce41408fad1ffe40b42f68253108e50941f683e92cc640443218f2083cb3f4c48b8ef30f6a0794247846483cb3f4c48b87b507ba08441f583ed19de0d441ba8fbf172e079405c951888cb3f4c48b87b504220fac232830f2c7a343ca8c88c786ea2ea23dac7b507da0f9c83588c72c164fea48bc3dd07d20fac1f683e719e6340c232835105aa0b4c7df85d3122d231e1f583ed2e0e0ddc4634ef387da0f9cb7c4b1587de2c52763c73329e12b46111822715a13a0638f94550fbe18e221dcf5b08763e6c23490248b3716442c99480887710ec7cd9024887710ec7408ec704fe011c2cd848f011a0a0402f8f968b373b1c2cd85f704fe18d430782811f2d3b1e77990251d8e116c8314ec7a0fa) (ReplayFast.packedGroup 6 0x571c4c096d913610f460c48a6f12e20f4420684110a360c9441c85531056270c4f48ab12df60f2ca33807102b22b14a3c87b90a120e14a978abe90570c5cae389ac8aa7009c2ea867b1f96278cad883bb03fa375a1e8ca6f03120f4428dd5c713690f465378839031225c416f8981135a08e4ad8831713850b7eae38a6e831329bc1e889710aaa37dc502851b05be235c597840d08224bec2a98aa914ce295c56180ed07c2069419289e3156e2b1c3e481888aa7154c97d83c91056294441c89e313c120ae10d8e7306b223ec15b882d05ca208e05c81da8aa7235c523883913c6275216fc51b140a235c4b8821b0aaa2cbc207841107c6055c1e492fb10460b7c52e8a630b1603b473988f90fee068c0d38a610aa61e6cb3742df82ae0f8c10d8555165e06941db82df15461efc41593ef02161a02415c50b0a0e2a9c6858a9e85bf06940ab83e30436162c07687f703ee20ac44781db2a6a02e415b82de90470f2410d8aa914ce2b0c2c580ed034a402c48294731f962b1a28dca0512e22cbc28d80ed2db2266228dcb2f0a36281446b89710436155441196d9135626344c7874b076e06941e492fb13c60fec4d189a50f3a357ca394823965e146c46b8823034a5b644c7451b881a10442c285890b162a8c4cc8a9f0a3631f2411c823120a5b644d592fb1ce6268a411c3e30436208c0a8815f0bb2171c2ea85cf081a1044b6c88ed0a021e74b374e3f8056008c013801b2c3137e6207841114b61bd45464df7a17229ba4bac9090dde1bb44b3832512e90f464b88a6f2b8e0f42685c5171855320e2058411099929961e583f88e2337dc56143d194de5b1c05c80270036038c4dc871128ea342c5328b2f0926320c54e83d10db21e52532c8d707da17642ea840b08221d8c3b08ab90876299433d87df29ae320c9fb86670995342e6fc82dd1c7d320e2e385cf0fbe41aa532c21b1906076c4eac9d5062e2992641c82d11f639cc4f0c9e1062e2afa388d2fb1072086c46b80b9165e4ae46418a5d148e03b438890b914cd1c462c28e7311f624144168711076257fc6fc898f14c2069c80547119f121c446854c8399064c8c2ac90b9079237e455e532391ae00ac2ec8839067e4c8c1d88342a647069410d865d105a23ec2d187b92cdd320e0d2840119060edc739835929ee091caa052b99072086c46b80b9165e2a8c5318a510b1603b41f081a521722b0c64181db10561fdc0ab96d913454a7e3ed966ea48726d419289bc9c7f103c208958f0a9608143d393dc9bf3103c208958f0a9607e43cd83fc9bef156455e4dd785b24f72685ca610346563a660c1fd29d5320e20784112cde1e6c2a58ab99906156c2ae8ab8990727042ab89be98fb05a427d4c2b8dfe342a5b2c2b706b10d1619683448ad715ac56f4b5d84765b7a597c685081a103c082847e96571034207867908fd2b7e0d9958e88f311e44b14797820a1e5a56bc70106da07eca2b4a758b821734312825c94e708cc1e581ea93cf089458795e71fe9278e1e48fca8c975a6c1a644478c962f7212fcaff062634820aac15504be120cb8f425f888e055412f80612b1a2c64a6384370416024430a89e30a3213f24f1c155088e097ca638061163207f4105809109da066a28ec3131bc510e631d96ac84bf55b4ac6948482ab097c0aa86390c1a10e422394972b1a5394b9e810529d24fd42e4851d0b865bac16c451d80c2103400a95b918fa56da12fc44702aa525ca74958d29ca183421c8639282e0cbc95c96eb05d2395c5a983c91906024428e96f504be37dc4f389e319823394615816119d5097ea7482b704be2d945ae94e9056e29cc1898adf06b22cba539ca7314ea372c0b08c6684bf0c5418b825f16562b5c1ac8b3a990705549fa8447292e53a4ac694e50c1a10e431c9417065e4ae417483c907622d4c72b96eb056e1724082973d00c2103463e848717c6320c18a8de31bd2317c1ac8dc89907320c63a8e2917ea37446f295350c7653b2641c8c9181a37e471f8dd719060dfc77a4be399a632ec611835919b105562238155012203e403089e5163105562238061081a0554ac6810529d2092cab68619278e504cbb68c7d2a2a0234022804717c640ac16195592cba0ba25f1c44702aa5634ab693c70a32548a0aac44702aa018421b971f17c6172c58c82ff01fa03e474096d92d4e57fa740ccd51bef331c18c8aec9b1b005c00a81df037d35ee2be84d298fb0fb411b808327c202c4b7c9514963356345f1830295cf3634957415582aa416404889e5890a5c7a49ec32d1ccd184e9398f9b2645055682c956d0a320552244c48916960c4c6f24155a0b255b49e381732eda111cb8f94e90c265d7c63e840d09fa24f4a168154927b0fb411b8083042a571405896da82ab4164ab693c702e65db427e84472e3e53a430c824b00c202348158015008a011c16181d502aa17ec25f94c8851b49f4146924289130c5418b8b34888f12240488ae7088e24f4a4649d786162c4a49ed6d91279111e24480912c1a37f42448061011a011457389d72cf20ba434489e5008e011458c929f17620b8c17396630c7a172c6bd8661214a0274223891493cb12241df967893af0184244808d008a02444f297171bee275cb3c4df784723a024f2c4890122183421c816913ca01840468045081a5cf438f862b0fae)))) (q (q (ReplayFast.packedGroup 6 0x1aa658389371272240444e894707ea260c1d98a6683871b0c58387bf23e2320c0e181890d521d144c0920b07061c9449b89012d7d1d16583840f08220ee4a79855d1de20e0c3a187490a96267a354c40f082227141dc855d1de21d0c3a4854b1575070e35491f119061efc3618595160e103c20889890a960f440e18a6f1ab20ffc47e88fb120a24cc487889d0e8a271455d83b91f711d1658387451302482c1c187248e8b0ee4b558fb90706267a0e1c411081e152c3df86c30b0a2c1c3a283b110561e743ef81c31352267c4c0898b134a1d244a383b707ca19b447c88410dda1bbc52e898c83871f7c1d88411081e152c20587bf0b0a2c1c2ec85c70baa173c11285a111f226fc1db81c313f2286c5218ac5062225f406c846e93f32c1c11285a111fa24cc3ce89f90a6e1c943778a4b14bb1034208832513da297a519c40d0822288c1928a3293f31e741be817913f228944f68a2293f31e7458383e527de039407993bf14ba27b452649bf938a26cc4df89c324160f943a49650905720ac36187450762009c2ea83b72cde0ff416b89f903f20eb24c4c6c30b2a1d0c3cd8f7b2b1e0f447789231130226241dc966f14dd48c636187431de20ec43cd87bf0b0a2c1c11285a111fa23e4499923107720fec53752318f4e1d0c58389c513660f94905872510821c8c1c1866d0c3629bcbb089c2a417103420886ed0dde490a7bdc7a70e861e943df8585081a103c20881a304060814280847f1ef615744c089c5136626f44dd822507ca0564376877c9ef710343d28411040614040fc879b0e861b0c5838ef11ef629bc1ff83b911fa26044e289bd12660e0c29b4f7b87620ff23bec6731ef51d16205840f08223bc43a1874b0e921d142a58a61157626fc4cf83bb0efa050c9ad935d26c6413c25151f18afe482c5025039836229ca354cc830d522b7c8f8921b241e0f4c81c521b95be155c505920b81c25b2a903caab064a293a8f8cadf20720ec4aa750398816282c2ab921a99072c1c55cc4c5082d1aa6361859508222ae41d8834119060f4491891f102663bc43a490390d513bc6583975d290608944c04c838f7e2c1c206840f0822563c2a582030f4a1d0c280836d2eba26f44da8981138a0564376837d044a59da55cc7bf0b2a10342078411190648249038ef12416483c2ae8ab91302563c2a582250346080c10287a50e861e9c280847f137a12644dd4c838b2a102c64183d12437486c7cd91d89907103c20886f52b1e152c0fc879b25720ed464152b9936e0ee4641c3fd14dd30ae9908f9b24e11f663ec85ac960f2c1c2818c82960f30ac2ba8b070a064ae29acc7cd0f822b0a991c74b0e9229821dec2e905c60ef416d52fb86320c440c48a6f13161c7c5214c2b8a0631f46158575132e2a442858a9aa5ab080c0cd52b98816104437084d0a4334bec537506b8f9e1b6c3c74b2f95062cbc5174fff8dc20d327dcc7490f821de263ec40d082231f26fbc52d2689375e14a82892491357e2f996c29a171c041b54b7f86a21aac43993d5131d2afe5bf891a87e30ec41f84a51848600ec04e954693d31efc4c343f187e257fc53748859be625c220bc9e9110a105c02091d6943b5c9c9584417829e27a450e9165023e104495288850046475c0968417115620840a581771d0d28764f48411254a103c94d8885029e008c00d803d013a475c096841711562084408814b017e05dca1e49e99f3622160158023004e006cb0c840b250e22144f4829513b927a6205931e910b102c98f840b250e102c9c2827f0816103c9bb840d26e2053c2e385cf0c8617b448982530d121a444219383109e18cc1548a4725aa4d6485083c9061e29ba0a7c5c70816173c20789e926ee287413f814f250e0ad431986892d924e121c3c0350bda220c12a414f829e0ad450e414f8e1e28744f4840b0c624a1c98f82ab148e4d6420589e9224200d450e827f04a22124442814f03120e1c1a78a3c829f287413f840b13d2448401a82511096200c4218859081a4dc4028840f26ee2944039814f06320c348d18a17125a0b749784a5182fa486250ec40b13d244844ee8297250d27a60158023004e006cb0c89e914de0f2450e860512e128764f48a6f031228bc18889e3152d27a655f827f13d2549c93d83f124dd27a655f827f13d2549c20690ef252245940288111143a4ac24f4ca511bf20ec455f827f081e1044502952701b20384877929b254a25c44dc853313d1294652889b9157e09fc685855515be2a34a93840f08224a6c29592a49a1729444dc8abf04fe15fca9392ac94a329448778861157d29460d283b1157e09fc20789e912e238fc6859527253602745284d0b81b2549c8b249e9843a2afc13f89e9081e0c640889527152e4a6c958848b0c863ee45488ac78f7e1a0255fc9dd06260c544b8848f152d2ad6189830914c706245174a51807a02fc40888ab082d291e1d883f11fa629ba520c32d06d60da43d28ffe93d300dc02190ee925f17ac49749e18bde5a024eac40f08221e6c3ea854b157926b6a20807693471e943cd873a931f181c52048ed864a2ad23cac3ef1be51c4652b8325156d154e372879487a32ae438889c68313062411f8a6e831329bc0c483d10aa655444dc455392e2154cae389c311da0c5c4d648eda8ea270406289c50fb620aeb3789b08aa7) (q (ReplayFast.packedGroup 6 0x15ae02684e906fe15ac3ca84e881e703cc27485ff86ea292a079c4e906ea0dfc079804d0ad70cb4685826713b903ce2b580f301ca013401385d5081a103c07580ed146224f419686a481e701342b5870101ca17fc3eb8b2b0d5203cc35389de8d5301343eb89d30d4f18c4337c6e10e7117fe2b580e5009a009c2ea840d081e19bc4b2893d065a17fc352c20308fe1a063d395672a1119be2428a2f0bff03cc1878aa48ad7288c07580f312ce1214526440b960e25fc4f4840a8a6f1c041b745338f7e168228dd5b5009913a653783bb1fa6013223cc037135911de1878a2e8817103c20889770dea25a2200c3e50ef90fc63aa83c729690d1e37783770e490d164438e9f05eb0c8c1a4404d809a1b9420584111af50ae6a6f8dc682530f841f28a2481e303e4629404d8816104402680f10a425042078c04d152204a454e82b91c7e0bd4078822b0f7e2c1c54d8a89068a168447e88f91266221c1a3944f06ee292c16f82672ade296ca5c82b706465c021a3c3b107e20d34361853685eb0fbc17a8884868b15542ae921b13710bd601185cf046e022442b962a85bf0efc196834285730134124ca6f04720fe453783c91409070e04494be82532a7454881c313ba2a6c026822f049204a41158a6514dd09261c0837b031229bca6694670f3a54345254129809a03c454480750f7e2c1c2058411151a155c2d088fd126614dc3618128838726e454d8a910b9e171c31b89dd160e06a40c494cd20b106a61c094f281e3146463e40758ade2b7a026c04d1522123407889b9160e008c00d808b029e145454e848b038615ac2bb81a900ea265c110848112e5070e3de87bb158901d62b581a9081a103c15c820500ea19a423f8a8280eb15ac0d4807512e203ac59740758ad6070c12481d700ea2a6c3768a88857308d40f583d30902281a130c3c12b1509261ef83e107ca062453790391449075e2c485871555070e3a48a8c80eb15ac0d482351082225403a81a3287e12044cc8159153d01d601385d514e607ac53783b107a60f041fa82d9205611e4ab780748353162c4cb8a9b152e2a244b88a8d02b21eec376866b01da08843a481a9121250fc46d8893188214cc23b41a987be0f9453140f1809a03c4548418b87065ab2078c0f1091a122c90c8a9702a70c644b840f18382009c00d80f1091a038a078c40b081e15d4237404d932e2a7402681c301e206a40c48a6f160e15743df821f0b4223e444381c10b0a10040c58abb12ae28d41f281d7028a09249918a61076e3a7ca9a81a51de21a8c15c8a0b02a60f243fb95c901d625da124c3bb0492293c4f38323068d09261dd834483af2c1c2ae87bf043e168447d882d11fa2094206841103ae2984124818d29a2055c903424987760df41a28a4e83af0edca62418b881610440c541a9960e102c20894f307062aec0c5c56d09a503c6583855d0f7e087c2d088fb121e23e447384010e92069c494818b028605140788a6f07be0ee4a7986810ef60e0c4ad81a901de042cb7840f1834e15743df83ef03120d341e482490aba1efc583821f0b421d240d383ef031224042c281d712c603c42478a1683af0fbc0c48a4307ca06a407980eb154e12144be41a9960e087c2d089050b0a103420893ef201605644768a5483172c1c2ae87bf043e168447d882d0bb2171c2ea85cf1fd61a9c0c48a6f0762062c5218a1b2b9225f418889e31589062e583855d0f7e087c2d088fd104a062c525815706fa06320c5c7bf0aba069c583821f0b4223ec4168feb03121a9c3a48a6f076206a412481d711fa20942068411069e0c944f1826102b204440c5426195620c445194249960e087c2d089050b0a27c41f280eb27de402c0ac84e8835306a4ae48fcb12f506a658387bf0b4224042c2840d082257244b283e50cda25d2078c9f107ca19b448486ed0dde13a2026c1c3081610440268129130101360e1840b0822013409489c4809b013441288fd2c89013654e81c308161034208804d064a03c40948595160e26f40ac95d300de149c0a740f18706062453795c701e225740d495c881e326cc07881a9879226c2078cfcb0622270a026c04d06fa146c03a404d844a1efc583840b0822134c2aa85a111fa24cc02697070afe26d2026c2250f7e161458384010816104443f804d01e209840ab86ef1fea0e34aed818d0e4a092409585e30526180c02780332812134c40c8555109e21c441e85a1133a06a447c866f2c2509862058411136a04a62bf84d281e31a943628724809b21fc5838225009a06340ab8a4a809b2c1c11287bf0b0a102c208803309a615542d088f9120a0134094814d103221c40788a8d0356292c0d4c6ef1fea5a5439240f18802103c20886f50ade26dc4a989b5035203c4aed404d91ce15540198b07081e1044a508a8d0dea15bc4db920b136a584c3938ff52016576c17a85ff025601341498261029a207c42a41c38d86070c4d58ac90d52591447e89330e220e0c16f46a983862b244d586c3160e271c55c87c5044a1614583840d08221aa40c48a6f148a0f943a289370e220df452b8325156e0564b2288f91056261c07280eb01e625fc55493bf2b7520ae1f28abd13aa563cadd81a312fe03ac3fb474592025912388c7c5160e103420887108d531f141128b07081a10441c186a90e231c9429b86ef0e21) (ReplayFast.packedGroup 6 0x25fe00d94b092fb006cb81497b803654724bcc01b2e4125de00d8bd883e7006c0f9497580362d8a093c01b024d25ce00d8a3e92e3006c71d496b8036350a4b4c01b177906b600d81ac8cfb006c33e47ef80361fba4b3c01b2bdd259600d8fc292c7006caf8496180363eea4aec01b2bc1256e00d959892b3006ca48495780363de2068c01b01a1254e00d9582928f006ca5d493d80362f0a49cc01b28d524a600d9458921f006c9e548ed80364f22474c01b27991aee00d93c4805b006c01645dd8036177229fc6bb0a7e12d246dc01b27ee195436848bf8ee2198a44ec2fb11270b8c02b4885929e1dc44068811121a247c433c6cd0b76252242ad4350cc64df43b8937888eb3a0c7298474907700fc41ac6a32c3920ae4fb83c912d5209654c8a8f0a0a2a1a3eec12b0d4620ea3cac3dd1eba0a4479845ff843e17fa2ecc5c50bb11df610f8ac68e83011c3a045db820225822e4c5c921f90cee2ed833a8b9f1bec2e7477b8a2e363a3a6c7cd2d7d1d1678d8da68e6319ec629472b827640422b8c7530ae11c9e2f78f168e4b179cb9d471382ca528a388c22b15a11bd62c687dc8de705ac6d746f18f9a4b3a094c0a902511ad600d82eb054a533a354c3e32ca91a9601c8d708d03087ca60464d84524f3a2ffc7bf1cb517662e686b48baf00ec59845d587de1c4a19dc7050675173e2e6874c8b930a6c5e345c784322c3a2cfc6fb141115de1ba95d48adf142cb2281d786fa075c47e456b836615bca7e451b8a3629ac18382a48a370a9417589d089d3093c1258d0a87fb07ec1fe44919eea0a96515824b049a4ffc1524477849e092c84685db0b92175c2e894b91a1622fa193c169064d105e0fe9454854b28ac20b82a50926092c1269406882f04143428f108823172412585d1055618d2152ca2b09d6583c125824d280e0bf40fe879f2bca00842e4824b0032147c290941901160a9415789da881b093c1a4440b8aea147c26743ff846a15dc0f443d184323a7c2ae888f28b624040c0853284931e943ce83bb2c760eaa0ebc6ef10fe24cc7fa94f50e49062630782a92959054e276956c829f19542de40f38e561cc43db40759c4a31cc2ad8e18809b011c046402780361d643ae9720804705cc38596a11c29006e00d8023091a2a4200dc01b03ad008e502804d00464a7c53740238046006e0a9801a804701341ff8b07004e54b41d886048037008c00d804d00ea2a5c3eb82ad29ae28f203ac04d01e6008e03a801b13ba2a5c4b8804d0fae008c2e7827b298e56ec5378307145d006e54b840d0036123c4ee831312e104a616e97188037013453787db0312006ca6697570a6d006e00d804d01e718c454b401b856a013453780f30046006cada808a81e72c1c20b8523009900ae1548634804f28140798027132e013401595b514de04a454b830f145e03e4b29412981e6013401389970056022431882b481e700ac013804d0e1e265c4b8824907de4bec6f98a970fae18c4a6b402b805625c403acab513b900ae015804d13ba292c1b983fe805701340138997046e059c77d40278252009c4ee837f0a3629ba013c129004e00ac2488a96805704a402695b514de0dd403a8a4b029e11da013c0f30bb200ac013833f08160d22013c1290a3629bc1bf89dd02520f4407980750a3629bc1118a91160e013401385d51c7e0aac13382db148e0c3c512860507aa0f4c52289b3034a157458f859e87a304a428d83d114de0dfc4ee840d809a1b843808a970fae18c439c43ffab6a29ba03ac129009a56d4537837502ee008c00d808f00ea0ab41ff840d29b6294c207c7d729ad103602680230b9e09f4380840b0e721f5c54b43ff80ea04a402695b514de0dd41ff440b8dc201321ffc1770036008c0478a4b29b611da03acb07140a105c0bb801b0046023c094804d2b6a29bc1ba80f30c620aa43998a9707fe1f2c5838223009a296c5258a911a16169403a832311f2221c1a683b107aa0e4c3a58a9c87ff123409441ab8f9e29e2094c1770046171c2e7801b011604a40d594cd13ba0dfc1bc8a6f07fe18d415243ff809a1f5ca2a81fb0a6e292a0d5c12903120dfc4ee41298046006c0bb808b025206241ba8a4b029f099c1554129960e008c00d8177011603cc206841102520f441928a5b12e228bc5448075044203ac2c481590fee23e40a78a910b4a1efc6f990b91539053e583814f0a3e013203ac1ab034a2a3403a89b887a317fc0ebca6f009a1f6cb378a0481e713a41ba8a4b0ad6013438080f309d20dfc1ef8411081e1bd4206893d065a27cc0a882030416342c4ee826703ae0f449ac840b08fe25cc35483fe8817013449e8203065a009c2ea868087ff2c1c5508aa3130e26ea1e8c04d0e0256aa0ebc56b009a1c04274837f01e62774ad583891bf201341968d0b04ce096c49e820302a21c044f983df07122c1c0eb897f12ca25e42ab867308160ffc4ae88f90782218cb0183a683af013438089f326b20cb4685826704b624f410181510822103c37a840d064a075c11183df07121a945578a3712b22b0c33987490d5227041e881a707721fdc41b8835080224fc47488670de21bcc9f9864d12511aa601385d507820e9c16b86a781aa395a352c04d0e0227cc9ac893d02a20f7c5838987009a0cb46858267127a080c16f80270baa0b5c1d383c11361))) (q (ReplayFast.packedGroup 6 0x249c76888cd08c60284837438b871611a40bc438b8ec615541048201147d0ca645688cd0a25095e14b952682f313742aa8a1109a6302c4398a4d04ae240c12b8041041e1ebc605836d031205e47e88fa506a20ca420e85f31ed90ca609585910b1e2284455884f10e220844c78329029609fc34d8177134e12d20bcc20f0f5e302c1b68189033e16442c785ef2816229c48686a302f2049425a85cd0d361714365870f0c6e09fca928f2e82f3502c453890d115620842f780410a061ecc109858d0b22160c2c7859309c605340bb817902f6073c0e281d10a4e1c3c36586cf06061a7c34e876d0ee21df41c58d95080238c2351d40b114221c40958a5484af083c3d78c0b06da06247778f231dd23b8c2f7835104ae3b6476e42578d4616442c788a1114e213c438890d131e095c365827f024a1c3c83184b4949b21cc10785551422134c605819f0b1a16441008197149a295c7918ee90d4651fca1c4a579816295c481cffd1f7a17bc4814a57981616342c8858f14ae049409584b51cbe3f4434d817d0bde502c9fd88a703822434b448b7894af296c52b88191142052ca058a5d82fa3a4252dce5f1fa205f42714a5790e2295c52ac6a314aa40f252bce9102fa31fa52ac5ef2816138c453837d2ce921ce10787af0aaa28442698c0b06da3f5c77c90371f8204ac3518a5710e639ac0be814b103e24ac4a5903090e704ac7eb84dd03123e04303805906a2095c43993d50512098a508ca1114aa295e77c803f1e79295602080431db929365268041006e3942526cef9006639aa508ca111e7a284477c819f0976406c0968fd70e6616342c8852702ee2f3c2fe8e0f103a3e0442482832e2240c2508ca1114aa17cc76c95251156208413f819f0e6617d425d858d0b22149ca5e8177149a11062fe8341088129560cf8733097616342c88f4f1dba04b4293817718fd293677782831dc527e62fe8149025a27e2525cf4f1f8a3b72508c6e50aaa080410481eb02b513762cd8f430b36403c2f99525033e166c7ee8555041e16443d7858f05060a6c7c18e6d1c1e0624b41836c833f083c100819b0426083c2c68591040208240cf8ba309ba3f9a0cfc19f142218c4522c48f0121137652284dd0f5e083c1b785910b1a2e8c7aa87a1040251544a0827f1f36407c2608469149929163d082010f5e083c26e859b042616342c882090e762e8c8228f911fce427c1448f550be2549480f87f1213a116c01f87711e4a41720cfc4dd04261e8410094550f5e083c1b7858d0b2208240cf8a4f17463b247f34a11949609fc52284dd04261ecc18187a1040251542c685910b26293c5298a111eaa124c084811f1d8200ec2eb82511f66212c604880f20124172529c20f0402066a527c7a10f5e400a526cec120ee3c3401d812d039e4ff40a64a4b89ba084c3d983030f420804a2a8b66948b13743d782ab0c7257d4109858d0b26293424944dd948a084c107858d04021ebc2c9860f14960aa40cf84dd0c66124cafa8a4da82a056a26ec27f0b1a164434486311746427473d8f55070e190c32284dc949729143d087af200652f2523c297070d29162fa85550bee1352521c5550f521e843c64a3f83d2056a51ec60f0c6928267128a0917f128de0e0815a89c3138422c4a358b96542a481c415114e243445588210d46240c36681c10ec6056a502c45b140928ce2ab8c2682b716342c7807502b615642ab8c78946300ecb0e4a2fae4e0034bb34a2b8be254ca512d01518123eaa3f8cf1f080a090c3d087a90aaa1e342c785ed144a12e47918ee31e121dc430386a11c3e3c242958f0518121fc47724a258f421ea42aa878d1e461dc45128f0c8fe319143f84a258b1a1644104858f145638d471c8559141232045128c0494571634104858f1c4a387c283855917f231e4512c4692a0d286e35086a314363d3a511c2531092211c48694250d9a16ec9f14a1b98163cba50cc2872a49285e4268d5e94172b8c56d855715b927764ee8c789413141c70b4a07a92a3f92356c6ad1215281682e852b20ed27ee00e808c93f3074480249f398163f024f8c57d0db232d22a0c5411b15277e3cd87a51cc9266e368873a8f2b266c3ca49dd9432317a4eac95913490ff61da944e849309244f6836d0f360ff24b7c3e70fbe1ada248c2ad0121006600c82a50612006413f84908033276c152896f06220c344ea8a13003227ea4eac2a512de0c344fb83c914d5274e36183488033008412580192c1a3f324e8c6ff0e75257e11792d529f9225e2ad889690573a649eb8f768ebf1b841a4449192be0a942488307105501a60348b86837b06f43af83bf2af1271e11880d70afe27164c181e8938702d432b82d6938308bc6d881e6937f040c0164897834e528444b96ac937b01840264917822200d448b93ea93770004005814a90b7216c72244a3825a128a4dcc62b004e265c0df49b798aa2dcc63280c518d126d633994e68a671d242ab884111f214ca4a1c5dd128618ca4d9c5650a2a16b40fd81d49363577c4c749ad8c1e092c46d49ab8caa1772015c60f005526a60198f368037006c53a49a5803656424cfc01b1f61267600d8b3c9333006c7ad46d180361b4222ac01b08a9265e00d9754931b006cba7425d803609724c5c01b18f5262600d8cf2930f006cb6d49838036557a4c0c01b2889) (q (ReplayFast.packedGroup 6 0x122c5ae8638804f0fa40138212941f04b40e78a0780720ca440c814c940b24e4010804700be007c2478da3134a18e4090945716cd27f604e8400907f083c0c984ce8b7f17a432184070a561a8441f85bf1176234451749f992c600b425a80c913e7262c22880b6935f456c93881cf239526b6228854c9273013449c86e1091e18e24b6d301025647f249cc04d008e19e42e8808f138e182c30785cd046e24e431c852316823bec4ef97050e7623b43ed80c912da3ffc1a483db072e26b24b6c8ed02c625b4b5c49ad88b6049a4d5cd3b1a66141469b496f8aba155c6384943837206d40164939891e013233cc04d0bee123c31a41038bee19e4023845b090a11fc081808c8cf319e429a492780623a4a481c1fd2a3d236e1f58167041d228e07f80f5092521ce11b80f9041d092619683bb0491217e25289ae908b0b2c0dc953927b915e63e985790b59206e11d816915a90c1635a83048fe7019c031820e8fe3142c3e2838d27e25c1a3dbc0b1041d1ece3a583b72eb91ebe1f38ad70b7216444d547a98f521ebc0c3817f23951ebe873818121a91ea659c90ee8f431a5c109473f8bda094a003c00712dd01a600380688e37001c4d646cd800e250a079c00701e5199e00386668d97001c4fe46b7800e40b22c0c0070b011abe00397128d47001cb77469f800e283a34ec0070d6d1a6e00386ae8cdf001c9de4623800e53ba2dcc0072e49166e0038ab28b27001c6b44591800e554a2c7c0072b89163600395548b07001ca2f452f800e52aa26ec0071725118600389388877001c9fb4291800e511a10ac00727cd084e00387b6841f001c10a4209800e1adc42f4201800e194446d41c9801a001405f415d807600e48e5410f872e0cb440d400788c20574003843b0b1a16441008527098a12dc0bb810f03923bbca9d8edc8393043c10481c91ed908267cd810e82bb0a440ae84610b7208060878213041e08041048fe72a763d520aec70f021e001c21d87a10f5e1cec25b84dd1e123c8c0ae86a11d2e00f4a1c44dd821e137459986a11fca54ec50d44dd821e3ff4a9d8f6c88c316442c684611746140c529447587724cda230c503149d0a4610782011df5051e3448a3c821f051c79e815d1d56043c81b8007087616342c985f10522124c22e8689202a40c4a718441a89250d2148c15d1d5600ec08790370be20a440849641286102ee0e680ba8803538c01d9640871717342e28634821f1b842c8858d021e2e8c003843b098a294a148c09d013628920e4cc031e9d05e614b87f482bb001c235843a82b7377c2838bdc828f001c233843a821f001c21d84c50992407a007c09b048e013c3f987b4800f043c0bb80070716302c1a44007800e3924087400782f214bc087814703023d5408781790a5e051c0c087af041e003c12d836f000e0a440ae858f0bce3d84422952527be407c2608a050c460df46db414782f2001c2aa81471fae17940ad84d5001e286479a415b821e05dc2c685910a4e05e43d087af0cdd051e087817702f21e842c685910f5e1004087817702f2084c10787a10b1a164410082090f5e1cfc5d18fe6821f05e42978179028e003c003810f050e179c7b096271096049440f81c9088227e20a3c179000e043c2f38555028e056c14e84611f3e134ca9289f282b7051c0bc8007021e179c7eb8ffd00863b64455884d053259620a3c10f02f214bc0ad8ffd08d23a940a3881d109224820adc1790a5e001c08787251096207c0a481c102b51006263968482b7290c0ad41478b22163c0e78039028e30440968a071f79043e2008179000e3cd479e84751eda11a450d8e9d021e073c7508ef3125511d60bc820f0f4216342c882010f5e131c39f819b17463d52200c401008211860bc852e880305e400385e5083a229c48684610802003a230cf3502f2001c3d0858d0f5e163c39c8f6d0e36286c70e8e230aae29da200cf3502f2001c2f2841d11464f7c455882102ba0a4479486231eaa1c6c7b684bb14950e2e0bc85550f4216342c887af0e72067e29384ce82f3100426e81790b363a2a0bcc461033e05e4263840109ba1a6c1c5858308ea1a7422d8f0488eb1184350819f0b1a1644100820f0802065c293870f1ce2302423a8e588d3b05f422d8fe08d373ff452e8f228b373c7c0be8ffa89bb067c0bc84c70f421ea42aa878d0402083c20081970b1a08242c78b7908d207a2230c201041e067c0bc8401032e12e426385550f521e847848fe51cee05f4230878d17f111860cf81790972131c8458771210d10060cf8179097210047a784010716160c26e4401833e05e4210841f0d3a12e4263859b08023f7482a8eff20823e0c01f838b05061e62200c19f02f2108420f869d0d3e1a6c1c5846108011a6e01f87af041e0dbc0cf81790972131c7f2908b1f1a421c2f882830ee209545118843109621244239005109e207c4869425131e1b343678a2b1d321a6c1be8fc71f5e17f41cb8125067d1a7e0cf81790842107c34e84c70fe11a7602f82a9297a148c04744618b06067c0bc84c70f421ea42aa878d0d3a41cc23084630c8a540476b469d946e11ca2c1c19f02f2131c3d087a90aaa1e342c7852b1c3d13760cf8179098e1e843d485550f1a05e42aa820104123d242318a3e88030e2c0cf8179098e42f478f86a11ece17c42398b7b039e) (ReplayFast.packedGroup 6 0x26645d183f3007202fc403880f115a212c1288a1d25350fce8e091af237a46fc1f991648bab219c17483c9077e2d4c72b8b8105c604bc0c28003292e17dc023846703fe046c090848d011201fc51b8349099e25a453984af041e17540898eb094e701fc04481370d760b245398e03066226642934a7394e62a1e28b8a7892d302c44b4411387ba3b4c7668eb71d86044c7564a378bee131c37086d70c66295c3f1896104221a8c3fe854d28f904c68d69161236604b409885ed236a589c2638181235d175604485f7146e2a1c26386e114ae17540e79398950f00e403f808904fe04241a484cf14e6145c53c8a870d7625a4092820f1436073c82f4a87812a02c405f820f101e3d14541c84b04a128de01c807f011209fc08485f7013a02fc407884b04a228dc263834914e6145c53c8a830d7602c410783dd1ed23cfc7a58f6302263d5a541c1250276286c10781cf1ead29e609b817494e718cc29385cd0c1614040b6833e946f133c3708a570baa26de0e792ac90cf0ba41e481850032219c51b89b71bfd28de2908492936f17dc02382e3058223b40cd81f903fa28dcb4e896090cf011c2fb81850eda022c00f82e9077e1fe44338349067e1734319840b0925219e02385f70122022c02d80190dae25846ff47f98982591c1a4476d895e01740b3808a8ecb07f44a945d58baa26da33cc5d518bd19966e28bcd182516fe6f683751b8116661e495c8895f14dc1b7860b0c650fce3b88b2286ab0b8c1ce82e8825f04bc13f81fe85e71dc41768d8885e349a414092c284c714a4a4a4253a31a10049a641cba67e073c8c4412f88b6119c09781850006525c0e5926b24e211a48ad89af24ea00e404e86432c6d072e1298245108e5094425880f007e072c9a6846923220274a0741cb8be2190c33281cb0ee211a48c64253848a211ca12884b101e207c421884f26524b1499a90a108d2461c99c86a5062222fa122c5f11ec104be0c2845b025d08b61268c070cae52ccafb86d128a2598c319820527d9071e1718c8e830b017c30782a90cf104be001949708ce071c26384c108d204bc994926b258a06149999331230e4ce401f80590c0e073c26c812d0bda51a4825949310860c444668d030b761282097c12f24d249c44d7915b24ea49bc936852b0072027426c8a67095d04be01f812f2322462c8c29189231a17b426c852b048a0952097c09d007e04bc9a0934d025a073c19484ae825f027401f82430bda190ca348843109622b440797270186073c99692c9267e0164303812e838f49dc99d934f007e11a48c99355013a51a40e7964c8007525c0ff827f0552000c116846908ce116c8fb91cb038e4512122ca67108508b600181ff055209fca4b845b23ee11a423391cb228a48040e5c643007651a468188431096211c427880f284a40244a48311265a4284964418588b64cd209ad1f9097a47f2098c5f1236246cc8d687710e7e586c5bd4113848a181c2df400383fe0aa413f949708d2119c22d800323b247448e491d32286476c30386430226477426384c123ae475426c852b1c9a299c53788c1117a201c48a87f911a250d4850849f06220722089c643048a1dc44a485bf0bd2246c8ea890d0972475c38e86ce8007090c001922123c648ac916914d00b2181c2f694690076210c42488472096213c486942505e60bc41318355022648bc3b8886682271f9c78084c7098248a491384d9026210bc2cb81850226072c2cc83f30459000e09a81c722ae452c8a99155098e13042f69151229e136400141c7838e17b453a9239244a131c26092372466136453741c7813a00ec12a88431096211c42788ad101e509453080c3038e190ca1a97270cca0c442ad8a82838f2334456923f2472489426384c1246e48cc26c852b14e504d620385f104a6210c4258849108e213c45688cd101e2434a128a7900760274b9b8a610186042c0898a87247248948f38f19038e01644c78a5106aa0d4441b81350a561a845bd849d088a1db43b28498950f190ca1a894906222a0e91190a123c929e68a9969922a928663448a1894ef512445f4a758bda17c491f4a73a2ea3932537c52b0b6216cc72693db0939000e2958a671086095400180052e4e4f6c24f4a67915a2334b93800d093d29965a2830d1bbd298e47484fa94c300ec8044a5f86ee2f7252ec8e30a19296e3d887a30e75295e3198ba30c1613e252ac6431a05294e8108a84949f190ca064a4d80320aa40238a4d0a4212ac11d879f12a600944d24a4d80320aa4023808b2166007c02d898705fa1eb43048d190ca2147c36895f288fb11f46f14a4b831e0f6a521cdd724de0a049634a3f862a0c2c6bf4a37a7da368c1814a2f99a2334c2838b8c944b2c4c59a830715d9286e01c9089018128461a4834d0b220e5c19f49b9803e008400e862513712816329845893bf2d0431b860b2a1924e63ba866283ff116c23384691272017c02e805b003e0074a4b85f7140a024450884930d2e4fb434a8a1b03fe277c31b8a250b25277e193852313bd2896171972905d1244604e81cf00722442511c9970aa128662f48771157e22fa0ffc46900ba00742fb81ff0f563bec50c82e29437281404884671422124c34b94431272017c02d93ed2cf1277e77d86e103f2133c4ef85510d3a12d250cc6372e2e164c1f482da9423)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfb43eb897d04252a5e1ba8cb69523140c6914a8d8a5e09ea544c7590bb917f600985fc94e741f438385dc89df13bc2694a579b52379cae58bdc94a7089456644f789ee083a526c69d09a528de3ae85dc943b526c2374079822201e235cc6b921c2060489d47898f12084a508c57d08dd1c2638487050bb927d617582a507da0b2c1ce88ed041d26de4cb898f931615424bac5d3067d255e3298212926f1b441a44923884200b2465c46b09a905d6012817489eb13d4293488d873a083a0adc15b1bc5219e6f28dbb1c4e15dc5fa483d93021e4a419c0ad020d1ff6701852689e710d485284f30ffa083a414c6bb12c602da40cc52103351fe64468dea8f4342bc853476fa0d61e940d541e7840a07f40f3476993ee1f444ba86988d73061c0be92368d5b096c1ee820f121e19ba352c27b1306243c10745fd803e261a0f5c20503fa07aa2eac7a50f361ce22dec0612e3e2c622b1c69b0b220d2a098c131030a56322a7c7df29a5144e0018155020511b60ba820e88c325f423043f78bca424a19ec193032a083a19dc6d12b5107fe4c1820e834f17ac6e186608227069c3a488328007000c370846903fe000c09895b500fe18a4089804706920d3412789c706760f6c1cb8333066a25c44b1802d1332114c05b433b8bee15f43e7833992521e32100c2010da104c60ff80030c62044c098419f932e2812098c49328ea0fda001c469000504be6f18db906ee388a049c8ed2855001e5908b4d06ee2cd2001c0930226061424783392c1a3f2cad890b303fa000c1dd8e328007011c2fb8003030a04bc08981ff0126189c247801906724fa43ef8007128e119c491960d011642cc22d833b0bba007cad8823303f60f9c13f94970cb21e943ad875d09be1adc1a487f9098e11b40988b9f033e0f940758d331a6e30dc6828d3b13ea34d20cfccef06fa33f2003c093067256c40fd960d0fbe248c1f3949708ce1a54003869b0d5e067a19cc185022607fc049848f0032189c2fb804706720fb4a03867b27da269410281fd0416016c056808b12a612e428c81410a26153c2e9833d05b1153e2ee86550f41144e35c832f0e190ce60c2812f022607fc049848f0032189c2fb804708b61a5419c90b301160cec542446d898e130427d433b80ba2b041b4833b0f4a177432c832d05a50ce6049869509161a5c22d8467030a044c0ff848f0032189c2fb861b008e020423683eb1c0652e40b3950d0b221ba43d285dd0cb20ce416986cb004a561410b9007096a133c37286c3135634ec6cd8723126e24042d28d3686730ce4168802c88db024c0978113091e11b2257c8cb2c0911b623684af19fa0c3469644af9a420ddc1868cee88db2bf457c837716110826b518348812717dc31985d1008e12bc68c81852a3211b404982090c16172c089812f08b6046c542836b06de25ec10180b7065a0b521e1c3e907860e7c3f18592895f11b404982090bee18cc2e581ff025e0614023876d2166294c526849288db08240ff81130112124c1fbca4d25d1024e10485f70c6617442e58d1903fe044c0c2846d07ee022404083f3008e024c2de8817045e255c4c1942b134a07ac25c839703890fde10485f70c66182c2e88113025e061402383f7019225ec54243f78eda2a12104d4750412572424942098bee18cc09794750c1617442e58d1903fe09fc08981850006525c02384af2d6e022403f951908d2119c22d811b0412131c25c85270a02080c47480b72dce0d22104c5f70c66011c1f3859307ee51d42e596b3021217dc319820914ae04c2104c5d10b9a163c01689f9016e080cb8e4131899e1b0c098929b22ca4a9450792ac82635814104884b0262207c40785d70d4a298497a44bd9316153a257d4750f3656ec2494499ab2a26aa1f9c2ff25d10e3e1ed834c86af56d4ad986388487265c2a5411388d2044a0e2c01f0282058c74341b7836e5d94a28820b12c105ee01c881f101e41a2098c03f04a2212c40f812d0bfa05ec0a68829108623344568131237a46fc8d58ebd1e4a14ac21181c50ede1da424c849e841300fc1288847284a210c4278243041204c48dc91b7235245cc75a8eb9080e3c942f686430c0e42844c7876f0ed2198441e866d06a20d5c3564209807e094442394251096203c40f8843109e41a40e7939725b64e4c9d49009214217b43218e7c8227119c22d84af0d120ba41e483bf1cae2e041d882e3056e04bc0c28003292e17dc023848f03fe1a5c245869504fe189c31884bd27da044c00e805d01024084b9488c9048218f428984c109721fe41a483eb1c060c8c104820f174614a40d183f30baa23d440c81cf0ac2158c3df85a511f2221c1c78c5a90334ab468193ac8bab00e44108811109a41a412889b68a27017400f801d0a9606fc2c187b10a02137c2938210822709fc17483bf17020b8c2fb8047011605dc2ea80250592177436b880114221fe40898513025a415c48890788bab09fc023802d11da1bcc3fc85d503f204ec4a984c706911756092817702820d042678195041e144c089c1130261144e01c814b1032207445688cd109209447a28f4b0a263d5a25ec2050416016c0569687020e26742ee44af88b6219c08482e9077e2e041718185000617dc02385d5098212f425c87f90692380c2578331121e07fc246949502ce0254164827f0a52) (ReplayFast.packedGroup 6 0x2a665228c2d1c6a024454c89a72b7237e41f694f92a322c7c38d8e1e9c6b172c2e18634985b1c5c54cc091148a26b424686391b8222d45ce8e5705d20b8c5a983bf056e30b45c68383198d26b65228639012205542468a9117462d5451c8a450a360554b1189ad20b20ba41718b532c2a52b41df87e30586185c54c8a729c3f0d24b85963e9c3b14d431c86df1591385e1a08e6695a30d34568834887fb37947148e2107fa37425b9c6f12a5e2fe45b9835917a537ee2ae8c5e86971954b8c834b05b137e681089509bef084ca8c972899cb56e44d38ce497b300f45ec4df3807600fc8a44ced87820902675c987198531366268c6699cf312c51c8424993f1e243f14b85861e327c1ba8b84995332a46674ce5930e2d9a654c30f195133761dc8dc898f731ec6904cc399ea3fbc64748b5abb222d2616cc2d19ce33b41ac8cc2972333746758ce52dfe2e426f6c9590605346e4d3890f2a9a5ac44c3496f92de346a6f5d5a512c91ff65cd87fc989b306c1838c4c988b306c1858c449baf12345d54dd5a8fa14ba180d61700be585407c83009b8b55349db4dc384e617726e0d26f1bee4c7a631c70912f5069e32181a6925b24b49ec8f7687530cb41d440278fae009a4c4c9f713112c7e1548b1e868f1f1c1a349a5ac1e26924cec5c3133926b613f8c628bb3174c2ec496189d6258249ec4eb127921ce10f942890bf1d6c42f41038206000a0ddc1bb1359211607e88448ef70fb443945db82ca176a0b6c16d0ef536f6247801889d713ac00c452f84b614ba653c5892b0129462038a508b030fb42c04c6387ce329a4aed52b12b92e765ce8c6298ff010463f4b13891e00645894a25944a0c241898d728e570d24395834c93f700544fd4db785c60b6c6d7c2e3072e0ba26d3c27327d925eea95897a9b4b0ddc5e84a7d8a0629f26cdc2c905c504ee09d820e9b2b316c6699337198d363e804955b2869266e31287d7133e266a692cc2319b20ee46634c69874a0d0a26fcc6906f63152047c08f00c2137a60fcd25183d363665c8cab06ee330a566cacd17d52a5e54b8b949a4b4b7c1dc83b31989307e6178c1f18410e9e19983a690b70bb442d44399c4a31cc6f184391a49362e4b88d588eef1f043bb893a9a4b31cca9a8dce835f349400e81ae86970e941a54d7f8ba6195459982129af723a427e4d7187663752589c947162535a604286bb11d2163c2804d5981620b6a0ccc4cd0b1e066229fc53f09a901b647484ed00d9350e69d8d2106ee34123c9c7d10f261314a5a4d2dae3e183470184329a470cc44a34d158242046c1074d118662342a539ca730425006e3eb801a8bff0edc2ff4d09973e3414a478d3699e732d4873828b248132de33d8d6c996b0a0414b829521f132c6933828125811fce3f982789907140c70a8c709903444414b926e98fb0edc68a409f8766027a63dcd3d077230da63cce61285d3106690837f173d0a361468c41053a0a0c9684abf8f4a2afa638cb9f1a1234da24cc5030931319646d80b312cd2f2e5e58d2d06e634424a1c3e912852f0e9928f9b24e92eae293870b10c92e765ce8d2d06fe2eaa5cec381070a2e725dec983178528e651c8d3a867719d433b833a8a5f0f742974b939a4254b469b42918b96174c38682908a83084c34e8541172525be5de8bdd07022fda03ac07512de31e42ac8e1e98b73364669855d1845314e26b947e98834afc14393149287023c4a1833c9317262c2a64c13840602dc4874c11804a02cc236437187d6243c016820f02760dc2605c175041d2b3666783791b65166e2cd8acc98132e3c66483751961301666f8b950a0e33a2236c58308d9300e196951497b301048a14bcf808e3692583c16d160d21f601a887c979b30b460e837718412f1e2c784d0875f0f6c19683ae978b008c29344dfab72137a5e1c94307b51166059898b08b123ae28588ea977b0e141bf8de69727194c3b04b8791da066a5bdc65504251ce63eb801b2c021a6439c8b638cea1b425a0cba315225c7c8464b3da55e0a9c8774b39996e333c1bb8cec8a7f14fc2684b338c161c32598c01d293d2caeb8a82d494bf2cac5fb8a5f17892cbe1d286b696575a341ba83831b792c8eb8e827c94f72f9453d8dfa963f055470a8188963b0d2408783da963314643868a4d8d362932589c6590bb92c3e05882d88ae715cca3e4b07895213ea4bbc9032a2d034e06980c912ed2be62f785f3163a4aea51bc5f50f021a8a3acc3af0eb228da571c5f506912b7e1558add8c1e19ba56dc69b0d3a134256ac17d284d2b4619683da959b03d44ad4ac98f5a1e7c39d4ac78eb21d744cc4ac5ae3e0aaa561c3e904262a261488a8895831ec410684fe957f19644c64135826a2af69a1817f22252aee3ac83ae95671e94559488d911a1b2a2a1c33d21650e861d085431b1908463d8820d14fa084255cc55d2d9d2adea0594af2cb52ad61b2875e955319545544ab38cb21c22277c4ef0a4d2ac63e88698955f06d41078137075d05d600e8174955715343b04aa9873e0b52553c23103d12a960bf91168f131e0c3c44aa383fa215a550c06304f517f600e85fc873b0e74a4d83db03be11ba54fcb5f153b331c66c976f19a52a6e663952d19a506ae38081aa93eb08dc07c83ed073a27d410780d30106343254cd5bf28f925f633d82eb054a)) (q (ReplayFast.packedGroup 6 0x4b1c145839d9cf22bb20b8c1150fae2e2c51786ff2005045621289e312de10944f1861b091e05c412c91110c6e52f430692c726560a2c66b8aed19a6331c08a830d11225a920b8cb550e8a2e8c21289e320c65c5c2478b8b297a183c0b886170bea19ec38a84a509520e7417c82c10d2e0d341ea83d30ec209040df84f704252f0e1618ac0977719ec4d24bb5a22e0a2c9664a778bda29dc12a4bab8c860e1a32fc65f04a92b36988952724c91096566842528ea56725cdcbcb191929165228c8e959b122c21242739882323a128cacd04a209ca5b1c62516c62b225c8c6550ec12dbeb8f8b6e840309341004af38f4a1bec5894ae995d22bca212c19d191e109454c84250e2e28e24e4c9c9192e273460c8c9d19162e3eaa08872948b2e7c1c28d3a884b10946478c81148a0a846404b598a5624b253ed26f14b73e6c98f4425991e2e2c51c86e118e21bfc39d87d71c6a1f6c52d860f02e229f431a8c831a5a5bac0b985f729d20b640588425090a2d641204b8b99e632d48724b858b2617725b9c70906dd2dbe7018433181e18541b74b3d96de2e3254ccd65167a0a7454c4b6f995e0df466b4b67aa9217725acc57f09a92c7e1dd8fca9583183c7a84a0d89a213542b69494873b4f74a74820b00c628341ce436b8e120daa55ac5f7147929764aa949c8e3304ec19f43a3874606fa367c8a70e3229721e1c3bb07851b2636785b30d911806300814893c301444f04ab398fe22ac005967e95330a6c89c4a9797c249da53ed3c72d2e01ea53dc55b16b1185ea0293c709f213ec30b9696948b0a5487741719d4e09d46fe827702e25c7251ac5f727e9284e2238a7a93971eb4ad049ad99b2331c1da8cba934f37a46f185571bc1255e1ea95648c7718eca89489d8c7a17722efc4510331078e178943083bf078c0ef820e811f02442ef808f0122123c4d395b9008a015c67543718e020dc20f0c48f2dd225420eec1e103ba083a433c58f14c5209e1f5813b2b351a4e3d68ab28bbf03640474549854a272c1858a12860f2e2c2a48bbb060e2f9a2e2c02d027704dc09d4549862a2dba18dc86b063514266478d3b0c3e34e226ec69127090ff632789568743172c1de439d94fa2a443ce87a515190d2e6998b9f0a1234ea178c0431be50b9e03d8c70851307f423f4265958229ca128c37f06e62f42124cf931be609420d5d1bd039a48d2079cc4d188a0c5460d408f81e6571ca3a83e7011e01bc04895b506ae572411f83c9077606acb0a9059189506ae0aa8527134e56e404896f702e606fc68a40f3811e2914124815501e6040c02384c72b523392079c249011e03cc3968a451c6a1cccadc80911bf203e40d5951905fa14d402b818f057e177c72b848d04ca529404881091b8a342c017832305122e346698c2319b20f4465d428985120a548ac924f24a249148e48419110a22ac925881108ba402492342658122023cadc8a4501e638d4124872d1bf206aca8c818f00ae395c39980f905fa0adc15f85350b8a123417483b10bbe0bac4d3842b02aa140c037834f1b8a14dc701802f02a22f0c1328b910d260b9c5c7882719910b9ea968b7284cb0bc46588f9b083a099492041ab948a56e40798e351bf20fb4124808f0e6a1ccc04881892a9a183c44e85b90c6a53e41a6864b06920d2c1ea836528f60e8468a40f3ab7236440488249011e2914b3981ab023603cc72b82e905c62d4c1d883bf056e0b9c82c839d04e6123460484dd07fa546226eccb318362e143fe439d891a3652173ca45011e092404895b9134e06ac07994ad0b9a1b842154273952e2b32079c05712a20fb4a7c9519295a172c16c864b01e65c6463441ab849259cc6c88091148a0fac0d587011b8a048413982e905c60b7c173820309ba2d9a139c091148a09246c883eb011e015c4a894f92a3209cc55a90971a2a17741ce865501e60d32132c8a100b2181c4278264874315241d0846e8ffb0d6465c42e78a6e425c3818a3505cd1c0e1618dc28d1b53a4a4d87968c270f543b745418e02257226ec425041613746858303068256a226ec365163e0d22212c20f05f214da1fed43b1bd909260478155148a146c04895b9049225042128b9d05d20b8c5a983bf07f91096023890f1bad0ff6048848d07d629142938bc50ffa1f8c19289930e1615042374249948a0924023954d2dda023cae0805d098e269c0488155091a149c4328bab0e0610aa124ca45049218e45e186910c2509265228155011e02442468d3905d20efc1d88b5305c6149c242824908de301cb3196d72dee35dca8c825b10cd0926281855507f9023e1248bcf02061c5c1248047179e040c03795c100be024404794752b7657243ce83c909b9023e12495c100be008400e8047179e040c522808f084a351c4a08d1b16cd023e12480912b82008402389ad0f5a123404744dd9b8a339a124ca4515322e6c1248bb50fb6515cada929f1f2e522426e81fd06065232124cc2d148a2a645cd815528ea42e403797711b82576464d8b831932325c6258c9d0f8a1614b2282491c2a23e46458c9307c21d2c37688410d161a349d74c2d953251d4bb88a38973718e4ada80909533291454c8e1d02aa2ed43d6879f0f4e30b44d380571b820ba41718941173638541b583411c3d30b60488155091a2a445aa84dd20b12c7e16182730da1) (q (ReplayFast.packedGroup 6 0x4cc60084df08b615744888295167125b610184630a9a01d2099d18b24de4cf497f91fb026621dc9a3482582d2209403a81bb11d91d0611b819b02ce0674044871302ee1d04695896c94a72d7c529496da4e225b49a691fd10ee4632129c25324e12ab69389301269647f45568f9e98774fd40814be5987230ea1aac3e906aa3452529d235274a4ab49d5812d2c591c463888a5296771c445f28221167535c664e855d192d03fe105814101fd35b62ad855d19c133de16382e097cb1c445298be4992b325464b855719392ae655c8cf69acb00fc33a41a1834243a414090fa9aaf35446ab8ba91a1e4b8c3e2948e9ab300942548d7a9aab099cac64a538452294a6a4d4eb15420bfa5efccff186233c42ff8cf8880b02940834403880610149b74b5196a22f7a6a3d52723e935162c285890b1638b2605c98300f514be297827c815b0b6c6ac80ad181534ce89b8111237934b617c88329a4b4364908829f2399346e0fe8cf38416066a675c98309f52c5e5e185368b7f2c5c2df4ce789d637b200dc5d100352676275899c96331e7458c422d8bea08b20dbc4eb036d13ce03084f28d4b092c352406d802601b252bca5f14ad20a604288288f5f1f6c3d745338b0e14ca55fc7ad157d329e3288d7e8933126451c4c65846e319251bc787146d044e2ad81128d5b092c356400f8062003a624c3e3194d30066248c00987735546a4855b187532d6ac692e88e131c2465a4b1787062c5a620c3fb2cae0fe24c1c203041631020f6c98303d933965e1836c87e7015c1f9495584ce380a382c5cd0e0a255266ec6b512b24f7265acbc312e52f86ad282710f5a25ea597c79d17c12a360b3870912e526fe4df8cfb165e2a32637cc7318de141c5ba404d80be01324dfd3c70f2e26fa488d1d7253624448b24c9384d2324a4b2c26912c932ce4b2827c995f16a43f14cad802e5b0262ccbbf061e3052308c0590c2131361dc8af7189926361608c988c230bb482545c1ac9e0416a7485c08203184408081050869170662c971f0b825aa22ebc5d7234518064c6959480ef180403b4c998d6a0bf2649c2fb12c915ee2bd81ee891312247404c8d806e010486a49e593ca01ea63fc24d04d60bec230442d89ae10b22e2c25b07ba093417c826905821712065c0cb01b600b2634c11122d93166a74971f127a574417e4c1984b60f724eec9dd183233741c483b713b931366f28e29077231d2625d5211e2d26fe6fe82751ada018c23f49098cda242207fc0ff137d311609d86b6988302dc4744c2d9bd236241878e289837375413c4c199ae237a2609c79d0f4a1eb45394c0faa4e4c1a5f0c7a50f5a1ec453943a98eba0ea25e6c1672951137e26f8bcc97a334946ca44df89be0e041b98c5896cf315c1bb8c768e474424088918088af115c016458d8f8a50dc3e2872282e316340b88b6691072f44441478f92521e3a5e9d3ed1309220e1e989c082df05bc48193ed0556220a5e8c0db01962f1647694a88f6f02b43db4b678b1a2d9a5e0c0dd019a23b25c8c37d1b3d05be245816e907b123c00c883c95e72604a2643f79f36439a0b7c16f07ee2bbe2478ad380321ce24e4c7d721550de64e4837f06f2367a4e4cbd306e62f024cfc3a517211bf66a28b9e8deb1bf4579416f87ee1bd429b820b27da0fac3eb87012b9a342c3158631091e00641988979128e0ff42dc86552cf205bc57780cf15a51bd64e483f70c6252941fb89c90c62267c37a83b117162a6a37ac3f70c621bd4399834c95eb190c52349c987ee4a7c7e583bb21725bec1fb8631133e1a245c589c895df082c0248c1295d705644f447938a2e2934ac943f787ee1e4c155896e95a7037c4ae479393c61e4a54ed0c305da4312522d1210222468a3c9c2ab148a0fde54e82b3222a2f144cf8aef15d62a7415991150dea149c701848f133e2f14ac386890f262b4c1fb8b8d19a6335c93f8cae95a755a45694aeb953a0acc88a899f178a2bac577c3b115352bae54e82b3222a2f1437a95870f26117c3448c8f01c2349498b8bd122112b4e5758aef15a62bd254eca9d07622f144cf8cf305562a6a54eca9d05d22f8254ec2ab15392f465e8926717564c6a5e8c5eb006e1074a3788ab142e49aa54ec99f17c22f442938bc5091e0064070846b019e037c474839d181e55746798a9c981f123c00c958d27da5c34b8d850097c30aac5f04b7bac7a2dec40b4be199e6323a5e2c9e3178a1f7c8554bc593c62f1242dc11110b52f165e885271c06123c1558cf317892f461558114979f32b46f143f787ee463a5e5c03d1fb12f1684c8c4a9787082c60943f7a18e460c01b916f0c06463c1fb9182939f273c1ed4a33898a0d32517c657016a067c5394a258aba28ca4cfc50305561bd60ce81152c02561c247899f28ea1bd41ce499f933e0454b0090b5144a535c3ef87d112de10946b28a9b076254f44d64a25891e10944f1839c933f067424581152c0242d47238b5491075834247839c8e8b036c065897a873b28941ce41158916045233ac5ed110650c230bc5f7297904560ce811482e30b1c2ee4115822a05c43708425253e123c00c899b0cea1f5c4d185b9294913de23482e282e305c408a848f0032006c21286950dc21f5c247801913461cec2dc899f178609da0b8c115091e0064212899b253e26740b89111091e) (ReplayFast.packedGroup 6 0x46c08f848f162a3eb4790808f055201fc042827f2b9228e43c887e32dd2267c3518c33150a318c52082d513e61d824cfc07d091a28e4ae4819104b11e4613f848f133e546468f8790933f1d8c03e8a39021206444bbd34724de4c7c8c585eb074651b432192e713864cca4bac07d1a1125b693895272641259e16e834c8637181c02c831a881b181c206495f92be30a46748cdb094a35b24afc95f0aba156466f84a519c5257e6128c2f094a28924aec0910849254600e8015011b023c03e808c9287183478545ad8aca12944d985ad0f4a57ea488c0352bf9241e978952724ad236e00b801f0119041e02d8106910b10c427f485794ca3602429cbb31afa2b3a1f1c3e307be36a241fcc7515b20c6462f4825966a0ee45a747fd98421ff466747ef8e963122364c7710d92394c9f247ab947631da2cdcd0d215e08c42cd90648f47233424f47958caa0b5a0d5c7951a9e06aa3cad20d2332073c9b2477b9a525b546a8468780fa28e2162c2e3091e36bc16282bf20ea1a1c6fb463b8c7638da18dd4a705da0c6c42945e3908a00b22efc07d0b03341469d8d37265e2e7a2a4c691063d151e267846709a114d69d692ad237a27f49cc451b890a33ea1aac355186914262c8899f0425140663e8d2e89c301f4247890689bb0c3c61883b319e11036176805927a50fae295882a87bb058c0cd43a38bda53fca34439795be0ad21aad07f18790a0e7158de906ee36fa13ad6bd069908de57c9464841b3a34a004207943e14d2069c25b07ba215c6d8866e81771ccc31c408986821d62041cb2f0a0101f606980bb011201f411b808301aa0f4c4c4408981a60224247854901a601f405d8083138d034e4bb80d7017702ec08f80d283873ce40e1938d0bd24e2a0e1c5e10bc64e3a093c4dd2705034e0ce85230176123c09386391c8e276c06941698a325da2093c19d0a4602ec24795a701a5032601b841d28c201ca05dc0bb0416049c0e180f92b925d0a05dd5170112049c05d95ff02d208dc0cd89f7010623b417282c12e8502ee0b482372b7a049caff95170112020c0b4812713ee032411b848f02123ffc0cd86390a122e6c4768bb124e6463c8ff9315012a02ea0b4c169024e0ba20b4c12702d2545c4fb80c914660d0c1aa846e82d3123ca8b80890106049c4fb807d1286064cae481692dd904ce2b6845108dd049e2468133046e0e5c10388db04ea0e5c1038599024d081e11b8cf2824f0e5c11b8127041a066a093c23704ea2e041cb89770112020c03e8133019234549f08b8707460fac71e846f024e15b415b82c1040e123c31c87e3183641645af828287d711742ef43a38afa177c5084397872e04cc4bb819307d634521cbc13312ee064c1cb83e71a290e5e4bb811b019225dc0448523091e18e4099833d07d2140c1cb82b72cca1e545088282872f0b8c13ac3a304ea08dcade4275872e08fc1cb8977011201f413a835711090e8e1cb83e712ee0224041807d0266123c2918193067a1decadd879d074603d44ae43a384ea18e4442439792ee04cc1cb83eb02ce34521cbc9770112020c09980c9046e123c1cb8d1512a213ac2c088ed13ea02d450883da872f1e8c1f48396840f1b845068348826704cc2cc823f215e02242478cc2826742bc1018237033614642478089010601f410382050192121428d87ef02662ef417180b1180e259c237813b04a713141a441338dca15f4099413d93e257d2099c4d308de046609e80b30a8e1382064c0c901ae032408c857f12bd046611b80c90232020c03e8133098610344e24119832e06742618bec8193094c06c848f104a022408c8253010608dc2a4819b019223b208cc25301b2209412981190112020c03e8133046e10341a4834d12860324016813b07ce1e8c1cbc7ab139d0a0e60f83a284a70a0c1298133046e066c0b3834d077e0d24b238467099d0a0e12988250266130c290852309720a0a1aac32f18c90a0e0c98503091e0224141808300fa08dc08d845b06aa36641718b8107620adc4c5859907aa0d246578397074641643ca813b137d0e8e54d8d8d1672137c1ac8c00872f0fac46d813b0745094e4128083026608dc08d846708b6094c101820d02ce20fc1a6840d0692049c1cb964684a708dc129819a9003521485287072ec5094e22d848d08ce209408d841f091e0224141808300fa04cc11b8109097210341a48943131620041f394770276259c04a8c8f00ea1d04151825290030d24041807d1316022411b848f110a585c0b4820f027620041d18cdd12a1221682c8c8e904b11a44bb47f5872e25d4b73475b8be21fd21d1c0b107451d063a091c28a9757dca4d82d90eb6152a3a0d2b5276227f49cf471381a23432180c5e911090a0e2fb8c3a82d30224b0a94ad06021dec2e58b0e82671324263813301ae257a099c4c7091a132426086e102661b942fc819d091e022461d95ff033a020c11b819b13ee23b40dd80c9012a059c0448075021234ac9899271269647f48c685e7017504ce370848f0bf2131c0ce80891876123411b819b02ce05a410180830e26132426081770e820d043728599047e09d4141882512da04cc6d6845b122125b62cc846320b224462a68c948507294c5568dab256a0a0c97047418dc2131c0ce8089091a08dc0cd816701061324260817706821b943a0882512da)))) (q (q (ReplayFast.packedGroup 6 0x114b1289fb023a188a0f0c1e12cf1197667a830915fd18863a293c106dd18464fb87cf0c5218bc3c7459d8f0a1dfc34d8b8487b303841ec453b88d620f2265c48f297a12ce048816e88b317b432f440d808a047c31144018f1a0d7c3a8874f13310f0e02c841c877b1204603437191e210721b5c2ad011d0d7e2ea878c858b2dbc19242bb80763e3c7b842b984fe023c7234265a7ba4ba210ad6352ab63a620f9c2b5084906360f781ab186d057613387310de62a8c0a1c0870d6904de13c816e81df142c11282b9031902c603e808e80b30bc45ec405380a6121400140538162016409b80532b6a01f437e4059826e07cc02c815d00a6048408d811f00fa023c058862f0c520b8c5c08d99090a0aec22e80ef07d20afc1cf8e3d058e1aec4cc858f058903be17182b72b6a37242aa83b107c216142478e57166e1bc42d188f9110e03bc6358c6118ce3154b80874b0cd60d4c42040ef891e1bc42d188fb105a24142c2807d06b2069432e8db317d637bc53f8a8120161a0401c814301dd04de03e808f055202c468584e9023601fc042812106e2047c09b8059016256d469041f3891a02c410a80598242046c08f807d011e02c4317848d0552123c02c8265134230345d382e303e62ee2132c059091a123c7108059091a34dc029837500b2048408d811f00fa023c058862f091a0aa403f808505c62e0418781f31ac609941b882c9133107ce03f808503e509966888d62826f0b8c164813680b301f404782a901620164274811b00fe021409083711a16047c2478265066226642298b17059234e2132c07d011e0aa4058805909d2046c03f808502420dc4685811f0c5e0c3c13283311332114c58b82c919e90996a8c876712b10166029807d016256d4247969f00fa023c15480530242046c08f80b10c5e01fc042830f054a01641718d99056e09940f9c3ed2a32256416087ad0f4e07cc35d858f0da61b02132c07d17660dd4132405980fa015ca8c8059172d0b1605886fb0ba601f40478d99023e0b8c31482a91b6e362c16d86c107d21cbc16242bb80fe021423780b52966301c35d819f096612f2132cb37077e395c6ae8c4306b2359a0aec07d091a18840ae848d01620856ada8de282bb01f405895b5045608945ee41378662266202cc137061e5a4a029c48500fa023c15480b10c52047c13f8109292e01640ae80531e620802029c62904fe549c029820082bb08540ae952725c905760ae85b10be6460c96093190137026c2064215a2b64904933925305da0aea02cd49700fa023c1548215021201f4047827f023e01620aed46d230645bc8c280430c0e184202cc26522b64904934925302ba599c30380591016529a132c265063651b4129431b8be217cc99342659f364b92129cf9b2305085603e808f042a25a41a44215849a01f40478121023601fc0428265042a00b41a4813b00a63e6c7984215849a123ca4b81210236047c058807d011e0aa40848095004a0b24160825313320d7c10a8d0b06350856090811b00fa023c058862f0c52123c35e85310662085436e846c84cb0d34325848d292e01f404782a90162048408d811f021238cc04a802504a60d2413283310637173c2364265849a18bc314807d091e266467386510caa085453e8c830fe9094e7518f3108023fda108d1832a4e456a09cc48f1c4104de03e848f118e343a058c48f162a3c8403e808f055201fc042811f0242121418d82e30162117422c80b5180e599468a802d11d2243c09b813904ca57dc05640b180fa023c08f831b05c6181424294970006048408d848f162a3eb4790848d055201fc042846f04a6149c10883bd004a02c423683c315c60daa1e1c3412c7d0ef603e852704220b8c2478b151f5a3c84016882702762ccc1328a21077a327c6fb4265891e546468f834884a701f4047811f06360b8c24294970242046c2478b151e421234154807f010a094c01688e904ca1fe43d687b12a32362c68a42658422219a129c02500fa023c1548e03091e3eb408f811b063638f419f848505c60b04510800308de525c58a8f21091a28442b6876104a610ac2fa85990fc6099218dc485292e000c2478b151e42123403e808f0552186c18d807d0a4e380c28184850242046c08f808f010a01bc1e183e72b9251dca2a87b90f3a1e7c6b495190266132c4ba83bb07960b544c1843d0bae30e42ce88f91186239c29d86a30fe22e5caab8ba08d47341caab8cee8a7735346ad853b187d175eb6e8ba68997047c03e8d152d4202cc23743c380fa123c5428d5700ae54643bd84e10f92523cae1431b80fa023c15496e90f221214a4b848d00fa000c2478f21011e0aa451c83c304b20c6c16a83bb03210c6e03e8a39023e023c13f84cb07de0c6a265c07d03210f0e03e848d1472123c2428a210f22525c10880030242046c08f8b151f5a023c154807f010a09fc08486330c160f0c3b194770f1228dc4bb846f150a270c701882713f2132a1e1c48d0f22123c3198f210bae0f0c16a45d7824201f4047808500fe0aa4246811f090a000ca4b82110f221a8c1f78a3904fe0c6e08489070636549c2eb431ba5220c6c92446a380fa28e42478b151e4209fc08487e30d462aa44cf8a8506d61c241a0845d138a2b424cfd34724de4c7c8c592e70bd651b23c8c485292e123403e82110006) (q (ReplayFast.packedGroup 6 0x157411587c71806545459683230e963a7c44788871202225449f8dc72d5a1c743bc43b981d606b4186868f15b237fc0b887d1169e1e743e6957f2916001ca798503060a142c4299487092a129444b8b46836337fc0b887d101d606b41868b4f0f360e744c287cd2afe522c3e3801907620ee41da964905d22b6459680db144e55f419981b1164106b66ff81710fa226140758d89035a0ec41dc82e901c2311a0d8c02d0ade214c0408882835b26140d69049188d06b60b8879b0f3a26140d68d6b077e06c44f68d60836303ac3e6957f1bfe05c43e88d890aba522c1bb9336835b37fc0b887d11b1203ac3e6957f145228b4344816082e30e744c280eb1bfe01540b8830d0d3206b46c48b5307aa14ea0d6c39d1bfe015434c862d01d605c4186868f188e28a451689850f9a55fca45868900320ee42ae8e732b2e4cdcaa0885306ee35ac6b083bf19ee2a320b8c98502e22cb40d881ad07b22d3a0d6c0eb0f9a55fc4c283d329160e7400c83b52b2e214caeb8883045e06b404394b7098a024a0d8c171165a37fc1ce898501d61f34abf822b15b206c45a783c78aba0cee739835911f60adc416882305c506c65a983d50a761da20b8cdff073a01544c28019077e05c456c81b106761da20d8c0eb0f9a55fc4c28b4f104a157499b82df000d05c64c283bf1bfe0e7402a801903621a64316862702e10cee31683e9078e0fc441e8cf70b3906f6037888281d706f4281833b291637fc1ce80551ae62cd44c2848b01c6122c6f186892092317c40980eb1bd21f4422340eb8d12412462f881304520f940758a6d14d209fc43988f92a82218c4618dc9077e0b8415b848308d6117c6ee94fb0ce63fc44da8de113d214cc27286ef1361204e5368a6916a60ba46f483bf0c9b215c43941bd873a261419d8dff00aa06f46f487d116a6111e1ea853b0d3106f619d948b0f7626146b98b3501d629b45348dff0d121f346f181bd088e2b2c0ce816900de08bc62f855d1ce61934aa080b9164a37220dec9851ae62cd40758a6d14d2522c6ff86890452536447f8813037a214c0ce806f022e02e472b82e918be0efc42bd5411b9106f6a458b3529b235cc1f280eb14da29a46ff8689130a0e740628da90d1e317caa08dc9037a5bac6f08aeb10ad0cee00c8dff073a582c318833a8f9b122c6ff468fa092261230ac52112a507b64fb822f03d91786700855d18cd13f6b3682b489f75c7c1b5449b849a57dcb31898a892301f4029836a879b03e44b0432b89fa13ec30a8436863f08bc4e240e381c61f143e38de281c7388c3e68de6805f00bc07193b8857712441594293969636141848cd4830b0d243259646809f013c01b85eb1c960a4c30188a12cfa5a0423c849b109e1a3c11083cd1d5d040e0c2810323b906168ee82970532276a081c9f123ba116c9178467247648fc2349157020629d415d4103863e040c87185f7030a09fc1428a3d23d10c7e19589e123ba48fc18f9469108622b491e85e7133d0c7e18f90e304fe02c42f042bb813a51a415d8a4e8bc30c7c87191dd247a09fc143804d23d10aee32182bb0ab60e8a18fc31f065711a48ab431fa47a48fc34885e1022200c46c789e0839317ac63c41859342438c4d99157022200c491f868923ba0a5c53a93eb1086212c4238871101e21ac18f82eb148e51b40e480bf0b7618f48f7809505b60b5c1c48daf065606124d9d1dd1342438c14b8a75006a09544239425247e1a244d99435245d26ce4d98463243d27c6a93921e93c3116c91749a193c2040c91e91dd0bce27cc4f89157243e2ff442188ad134248fa4f9c9f108d2487a4f8c9e12a4e47724f0c1032dc924460c3829b1221276e87181032479273e3338424937f17f404649bd873a2eec244410380a626f490f84690006040c22d9157247e11c413f922f1f4e4774ba988c0937b47744d9d53b240526a624180029343116c917899f8c86027415d83a30892119c2ad923a8aeb15d429349779662067a1b6c20b06da2a824bac8e9010525a62ae8a7a920f593c59149059ab21e943d68659165d23c63eb873a918f37a466c8313169d227e02982aa90cf014c68a8c1906d5209e743805f06d5202e1178523033656b403e801917811fe6a9390e724d2278493b47f58562109226ec4dd14e11fc653c834882eb05d43db476fa83255c2308c6110edd141660984f8860b2d345a2850516910b2e012801505960c12349cbc30d260dba0bcc05102f117060b985c08f630a6c56a47918c1a1e3e2fa968a8f1b07440a447898c7252f40b7478580a656da360ca61101e212cb024185a4c6061495e87850d824c1a3c2c185257a498c140846908b6119c8bf930f26124c2c384d4690bda190c04e82bb10860e8c45695ae8d830a04a934185830a4c343608691261d1b06987870908b64c243219263030a4c3414c8d030d811c269318185261a0a642f39525260d1b06234917e830b498c3c2917f0076061488382971506203c38493070f0a45fc0c291070222498c22d86c08e130614384406b80d6250a0c2c789030a1e349834789a4c60a5498147858f121e123c6d52724c51e26931829708d2303a3c2d1070eff0aa43a2c05f11ed1cc602889a88e13441c12b92628d83298498446b580662acc44f4103937a040a351c1cf057502ce05985428c8b191432192f68cbf) (ReplayFast.packedGroup 6 0x3e8a506cf2b0c0e5ce2059c0af0165181e30384692069181e30389fd88be41c2303c045023e162c2c385890c86110c46088b9109a22bc6af827f2b6e23dc829804b00be10bc3038fa2916f22dcb9f49f58caa199a108c21113ea04444fe926724d2364c93a49fdaa4e4c9498c89f98bda05e24fad10b2a4e439a498c591069109762e185d3136a0972069c0d302dd0d761ae87bb126107fe03e8019010e02040ff438b87161bec47849f38aba1b124f8c3c9069912c601684b109791b8e09d83488dab1b8c36a896093d303e413394db2a320bf402996ba93c346fc9d39237275a283c9cd49db8bda3eda132c05704c923ee13588fa87470e8c3cc86430206073c9d149d78bda275a409d0e1102643421c9c1a50725275e2f492768e3330dc10e821b15f90f9e1f3871881f70f9c07d417587ce05d22a1c3e70a85273e1f38c1081670f9c05947b787ce1eda206c3e7081914161f385048cbf0f9c32f459b87ce166a284c3e70a110e5e1f383968fe70f9c3f940ad87ce02b24e1c3e7188915be1f3856e8a770f9c29d456387ce158a100c3e7040126f61f38bc682770f9c09d41df87ce077a0eec3e703b90ff61f383fc83330f9c0cc49b587ce329a4d9c3e71a2926c61f38a72911b0f9c446446d87ce11b24d0c3e7146d267e1f38ada93370f9c526456987ce15a24c8c3e715b90cf61f3833c88c30f9c23046a587ce1a92279c3e709e501a61f380688e370f9c38d46cd87ce1b32333c3e70ccd1b2e1f386ca8d6f0f9c35b498d87ce41f2357c3e70d5d1a7e1f3869e8d3b0f9c34e469b87ce1a6a337c3e70cdd164e1f385928b230f9c2c8458f87ce163a2c1c3e70b0510ee1f3843a84270f9c109420f87ce083a4b5c1d5094a35d20edc55d043e39cca2e81da92cb014423c494d99ea2bfc1888d389203205c50e48ff84165a4247dd70f19cd140638f8fff00fa140481596e125d11406a6583410e02148c478409f986e027c2804875947e32a2416c3e7139d1f763d28a888e8f31c45c94015802a0094301466d802a19b21a3cff529ea0d1a375c383176d1b1647d882d11f2221c47f81da83ff0f9c11781fe8cdb00944c646158476185230ec3630cd20394b91460392ca26920a1d53704ce1eb415583030de6050a272c3590d8a1bac666447582ce50aa1f2c55d08e90e366408c3286fb19eca2b84e5198103be285887311fa24cc336890111f215742c287c306fa279c3778157265e0e34b09887507ca03bc301861d0e8e1f72484c7cf0db21bfc28b873a91ff3e14a9a476d808e1db240cc23b1031188e1f3807d032a188a149c27f05260c5c4eb489d9a364fb244bc12509c51ed6047807d11b626f2044c08907b51da62e9899b20c504c644b920508d2227490891cd112e481490991470ed24364001851308e20ba413f82a9026251a48f0884310b222b43da8fa711fd1da68e68297112e48143b48897240a484c8e6870908b6482244ed2130d22186c44e8d25239a484c4a692090c8624246819146929b225c22d9204913b473444b9205113a484c234845b08ce451c904920f0e1209fc143804d23c1242644b846924092276302889d240a4734484921100a6095c86c4909a39a2274296920491ff47ac4e19208913b123c69c92130d224844029846921b2451c22d9209122e473244bd1f32a7647320cbc081032d2216b048345127d1b7628b86dc87cb0f94484487d88d60b92431c2691931215e15f82c71af116fe2df8b5117f508560e7821487db0204043802c87cf0fb41f380ea8967123c25948538c1e2972382c24b128e19ec3828cb6907b014c0454825a15e2a9a03cc0792ce2249a411cb2f1af5204e0e7913c8fb304446c747d3a7da03aa3e3c17b12390836096820c8f5f11bc2418c068f2722747ec476d80c202323b4c467241d1c4651c86ff18e1097e12f8c8e8e0f346c18144e9ac4e002c43e4021803a00821cec6db073906c627481b08e0717aca1a43e987d22aba2d6c0171ab106b61f781ac87a31f4c1e843a78e0e221217dc5150b5901662098058835f0bec0d741b5836a0e9a347cb3b0b2a1c42339c0631a5904c602981308b3b014c0484403880e100a2b7c79309a915a62918b18836f12b40db453b849a28ba299c0530ed9147ea958ce480db0fb463f4021804201b2272c24d0f5d111e2758cdc87e3093438140eb81d6123c1f8860512990fc6075848f129a0f4c07581ad091e25341f883d51bd10bbe0d287bd07ca4fbc177835887e306b4075848f129a123450a80d918be0efc6e4950f06b10f661df8dc8861b147c3ec41ad861a06b217acb6f1c2906b6075848f07b230b403e81ad05ea29241c1894d142a1a9c28594f316010f66075848f166e25321e8c7530ad10e761ea861085eb0bd4075848f129a0e741dcc3d506990e7636d82f58dc203ac247894d0d4e0c341ce80eb091e285461683b9061e311c2ae933701d6123c1868a15185a0ee41878c47129a036403e81ad05d20efc17a8d6a877303ac247894d01b20c341ce8a15185a01f40d68c7507720ba41df82f51ba10ee62ae933685eb0bd41e8439d81d6123c4a686a701d6123c6268c2c861b123407541b18e0225aa0d6cbb3061e2fd2075cdff073a03ac0b8c63115a503ae6ff81710fa21e7407587cd2afe522c0d6830d169e06c43478ad907720f644c8885287b3))) (q (ReplayFast.packedGroup 6 0x12c2d7841d114222b422282fb052e010c7af8e0f1e4d0bee50e800a852f002c43088f68513002c3f3974711423b7c07dc45f1e8d020e235800a80d311a4005404f88d23bda005c28908ba0bec005837103c603ec17d400b852e020c2c3858507a2002c02781cf0ac223bc47988cd114e5cc420c828920a201a4842404f85f6140c144808300861b0c77e847b1f9211547708f1d1c9e013c78a85152901002e14b808300860e9c0058f151e3a10641de88a080170a5c041803d0b16161c2c48585039e158447788f511e61f9c41088a71e2e16bc217800b02990f4604182971e1e10c422a904700d6428c1e887e711421064854445585f60a2423d8515290910c673f8f591e1e020c2f984311fda0a6c7b04431852e312c04143d1808627f43938e7f1c1e3e521dec7e713fa1c9c7278e0f1dc10e9e04185e5052e00f4506841c85130a2417d856706e3157c17dc5870b0a38642b68083082614f423742898106104c2374235942e23020f1c2fb0f3a078a07dc58b0b1203ea0f1c79b12d5074e2788212839b17d434b843b0b2618da041c58b0b12161404181b39c2203ee2408e048107074c77b8297010603ec1de902281f7162c2c380fb0902159c70340fb8106161402181d31dee0a5c63981cd20021e2c712858b1c12117480984832e6e40bc71088c10cb63cec42681e281075d240e9858b0b0a020c34f8e0908f611ba041c58b0b0e020c11a81e903660f42041c1d3201a2fb414b80430b16161c2c28e191c122a3c35881b301f607a45a482331bc60c4c04185f5205e40a479d86c728d1020e22a85cb074e12ec04141d38086162c2c385890b0a17e40e983710aaa116c3678e191c12384454786b10366115433e81e908620a22367c1d30d3f08d40f481b30abf162c2c383d18902381a1b8c46703a6070414b8f0f0072116c830973727f23dba0e9c29708ce116c021858707a23c3c78184c12e6e0dc478388bd03a623440988f8b06823b9a1e8c46708b6010c2608371039e41ec83097592e610ef60e783718b161614636848118e50a5e74a8ecf052e3aa40209471115621342f581e31d350a5e02184c11d725cc446788bb08b63accb9f8ece80d72834796404380860ef414b8ecf00d6119c22d8ec52e5e3aca14bc469008504662c4858502fe22cc4fe40c9ae7e404a021c3d101920a5c02140c987a20ef4064806a80870f441de806b00860326754902f20465cbc22f901280871cdc1e880c921523d6402184350abd032639b806b11ba01041b88e89023201ac020837101921a7c858877f1f3a1b3c8288a1f0e4d1b3e1e88f1309a51a7e022806b00820dc400c86cf142a426c8288061011605dc0c981950d3e225c01648dd9db601ac02183711e391cde1e883bd1236010c74d40c981921cdc1de8e948e6f162c2c2848d090a036469f4297852e00dc035891b086a0dc42afc45f20c10dc62f7837089c7117c82d429780d63b2c455884d1eca0a5c6af40c9821201ac39b855f02fa23742f782a109c6002c06448dd8e6e157c0be810900d640bc2f482a109d23cea2afc73711ba0f442af8fd4943f507ca05455f806601ac2f78587083a22843f388cd13fa50047fc806b0bde107445388f3086a157c83d9061208e01a4847473787a21cdc020891b023e3a2421a8a1d88be39ba48dc06b0bde0ef47678ec506e30dc42af48dd87a2140c26a4737877a3aa408f8e688c0f00dc0208e4e889b162c2c485850a1e237c47187e7114e1cda21ad4532e7d0f461de846b08ba3b3c7548eb32e7e22b44508a1e877b0ef403584350bd25d2c1e8844d08ba3c0a226c03d0bd2107445388f30abe22ac42694e31eb10f460358435077a00f42f4841d1156213449088a711e6157c1e8845d1eb10f4601e85e9083a22ac42689212e963d1a1dec43500d628741de845b08ce3d1c8308f030abe181c49043bd943a01ac21a901311ba2874809843500d6162c2c48a2120461dc42af88f312363a0c7d48a29077a0f4422684a51c5d28a6ba8844d094a3512510ca1d1451237680c88dd1441287603584350b163e9c460884d143a538c79d4a1d88ce162c7d388bd11e6157c7ac858b143928a622e9012943b3e9c81988c08e4f162c2c493ba8a7b161c2c2972d089a386221ac435205e116c836809d086a40bc2c58587088a22f44798f1d143a119c8544435807a14f408cd09b00d616242c28e43114e238c286871d1ff101a6276847b086a351408c85ab00d114f601e806b0bde161c2c2974b2e8a41b4842853d21521c9c45388f30ac2073c78e453d8b0e16142d3853d1c31288622e9022943f3b7c74d47378e6e10a2367c5890b0a1b3a50ec5870b0a5cca50ace43141b507c7be46cf8d9e390a303c84d11e915262a48e55054e3d7a2a4c29d05363a12035c06b21750a1eb9f93d70e0501ae7b582870a9240d4035905329e227f2035c6071daa152481a82870bda549cba58285053e41c47d1806b216d27f62c585892e55181e3038843115a5cfc4fe4607850e00d42f68eea8a9315242348ed48a930a1c22d891720e10a1e747828700a642dc34880b104fe04243038ed5007617b412a884710d60c842a482eb03590a1e7478287216e283481a8607276a3b52506c6071daa116c233851320e242b413f8708850f181c76a8a0d206a119c22d90ad20e21c2413f8287009a) (q (ReplayFast.packedGroup 6 0x43fb40838002242a034c001108101963c387810425013e37283d6808708bc0f48bed040a07fc6d840218f9e1002007c2f90d49002e28182e714710016002800b0c1a120c852971f02dd002e30686950d2e123c00c86890bee11a44d494c304fe120ca4f94812e3e5c3400e84d709da13c4263821315860ce4aa5800b0042010c007809d0c86249c403881110b2247c0278e831c8a0bb496e404f92924be2021c689008646ec8b982f322f1010e2958a67122a22fc8bb917b05da24b2010c021218a2a745ac90ca8043003c89a90df220217a43b880390429003e321852b14de299ca0e400b89da190c203800b21e24964953924b23b2459c096800e8017340c1c390ce801317d434d85dc800b001430686950d2e1a24241949f214a5204b8f970d003a13c4109800908d24de488e92d305164a0c2f68387050a4bb44239729284a24e49ab40098d2a1a5c241948109e2084ca4f801d2e1a1834002848f003211bc2fb84c729862b0c13f80092a960b8a004c48f00321834a4084f1042624a4276949f003a5c34b8f90a50f2a1a24004800b2d9a46c496b885b25e9002e32291b51a064a8a004d3b9219244c4875912921ba44b43b883a308e5001630686950d2e123c00c845b1286119423d8fc9003a0194a40970d004213c410983fd0342067c502862d2bee117c16d81c68003010c00485f500021834002804f0e6618cc08c8083014d001600280692136010c00485f5000218340028069019203ec31a827f0016117c82d973f118221346af8f5281f70024021872f000a01a4344848f0c621a5400c81cd0d3625e4329828720b503260008009000a01a430680430bea002c3198689050e138a034c06900120004306804310c23b1a053c009091e0064000860d008617d4005858b0b0e161422f848b0906090c71840698012000402185f50c1a1ccc319868900163d9414380fa800300047a08001000a410c0218069097640fa034c001001611a48068edf11422334b988efc80130004005806900120004034904d0192191c7a0406982a6029c064806903663fcc84087b11e2906ce03480a70c8e0322034c153014e03247af8f4d00d23b6a0a9c0c900de00142c481b31ea63d7c79984ed02a60a9c0e041b3800a032403781b31532054c2e441c1856233420d9d527014d05260be9420823312ec02140c9814e001400580430b0e03247f4845f1fbe3bb425d8ff91fc6413cb9840c9814e032472a85492a4d032605380c9000a04647a9829d046a0014005845f20b65cfc84d41198192029c00081191dfa032400080a702323d04392884b1152029c79680c88233002c08f80a500320114021806108be56dc17d802d04fe05dc09284bb023201040a48f47086a3d9208cc00b023e00640228edb02323c1a0a4c5e52c4d032605380050002002c84a904d1d0a3d7c030811f008a17ccadb808b0032029413f8f1502ee5d3401640a78086013c2638f3b0192230477b8fd5109a1c948144069ae6a392a027c005001611a480e4005809e052400285030b0e16240ce87a91caa5d045f88bef094a3d32027c005014e0524731818100d206cc742860d008617d402784130b16161c2c48585052a1accb029427095e3974421884b1cea003429888ad11ca18f4288844b0e1e39bc14b8fc902dd029e002804f02fe029a0d9c149000a013c0e0817f0a5a39520a4c149001601a4002804f0082047c17d817708be06cc0e0c005009e01042c4858511c255da0d9d067086a42c20a4c00b008a01a4030878504fe013ca938069000a013c0208f65128610d47a3406b83820522034c001000a013c7a080a703023f6a027c00100160024002800b00d2013c7348045023e56dc06488c1109a3cec13f9604809f01a479d80051faa0a6c1449604800b002c002804e801311a48064005800a00240d985870b1216140358e108367162c2c38589090e0dc4702406b894a3862004c0091c9e01ac002858b0b0e06cc1b8c4a51c0d06ce0008efd08f63c0c78e88b7125d01ae2c585890b0a06ca004c00b00023bf417d8177014e3b6a002c0010016161c2c485851e0e3bf4004837105f605dc035850f000a1e8c46f43719c9e181c783806b030e3bb217dc0611d0d002678380011dfa002c02185890b0a123c08f86070012143438782971e2a14b476d42978bea598208cc0010016162c2c3858908be3b7c45088ad119a127c0068125088a00b4030903a814f16242c288e11dbd01ae2c485850a1e00262c3858911be238c46688a710f61272000c00100d63c547be82fb001101ae0048001014e0464035909482330024000806b1ebe002403580010be611340c08ff2801300040349029052e3df2000c0a700d2002c000901d019222e445787271efe3bdc08c877f1cd10006005845f00021f9c4508009116222ec2c585872e8e16c422140099f3241b2000c00b08be162c2c3858913fa1c9c2148427001200042d7841d114222b42228e6f0efe3e1a142c035050a0952144c843115a0322053c0690512029c73489fd052f22c445d80c98016117c064902e814f0a24034800b0086117c81790132e7e22e445787271efa3dfc7079028814b0294053854285130a5c2f282891ef90a5e14b82fb91621f9c45d88a11dbe3d94b9f8edf1e8e117c00542978b16161c2c489fd0e4e10a421380090002) (ReplayFast.packedGroup 6 0x714379802d016602941648692838b123c00c964704ba537426941a79b5e1ada07ec48b0d2e03fc154863100aa123c07e960d195a149c7018187963e1adc1a440fd81fa03aa083c483020d03f631386310c5a015415480ff13521a5c0c382ff27da03f407f86310c96057416c85191369061e245848f216632b4293898505fe56349f689870a7608140fe8ebb142211bc1048a3280ef5c7c02a827f030e123c00c86890916549c293899b0bba18f442f8913224a48749b99389264a00d40be805117e62fc42ac8076830f5c7c13f848f0d12061c0d39267250243a48e7828509b6149c3fd87ff09ae117c3f394252c524a0c2d79434834f015434481c508be00dc0d390ea838b123c00c868913361e4a0c3d71f04fe08b2069c0d32e3e0aa413f81c5030e0844116d27521ea4a548ed928d006e57e426d42118c6218b4154827f2e3e034c0e28627030e1ea434b8055045a439c1089266845b09fc31382a90c625c7c06981c5030e1ea45fb869700aa123c00c871d045a4a0494790e9239e136c02880090ff61ffc31e87e7284a08d2142d4750f9a099c52f42358d12198424585af085a2e8a116c6310c5a0aa413f86890c4e061c3d48055091e006410890f721aa0024020863d1fb108462f5848f00321a2410890f3114a50944cf85dd0c7a1982108c5eb12ca47420c3c211006a08b42f682551096207c4018235030e244443495271376485211ac0350bda095442588032a4e47d43989318845b08b4a939324845b00d4a93921d26e61fb426d4211845a0844a93910a842317b4a93912321b63d840c086b310961354882881f06821e3488d41c5ae3e0aa40e2411d801218f452340d388d6010eb8f82a904fe1a2402180d3046a0a14245811d0552012434b863100aa18b4313827f091e006451c8ba305c6267c2ee8211059227c425f8a628423297c10842858916034c021971f0c620aa413f8689050908d606980432e3e18c4154827f0d1208d424582859522047211ac48b08de034c021971f0d2e18c402a862d0552096c313827f0d121604171853b17460472069c0430d2e18c402a825b0c4e123c00c80d308de08d400483fd050a1c2c0f7428588de195c171848b0b0108d6069846f00861a5c31880550c5a189c2478019069216442ee83fd091613ba069c0432e3e1a5c31880550c5a189c24780190b4e131425b85270046034c3d287dd2d4223fc0fd820f93860d22069c6310086169c2bf845d2e3e149c01180550d2e131431682a9091e006410989b1131a13d455f867301a60904395820e81a718f411b93b904fe1a241f789f10c963e84175831d2d5e21b443788a9123e1074330928c80871a5c31882a90c4e010c069819d00aa1464498870d03ee0d22069c2a90c6218b4021960d1b621a5c02a8627091e00645618213132e2604a8383490a120b8c1c74043855218c40ce85032c1a240c34b80550c4e123c00c861b0d860024262846f00860ff432b86e905c653ac38c867101a616342d596f2845b549c89241ef8916149a0f5c26701d5073669b8d172a8634f20e3d0cd225643bc89d8709226d071613f8689023b04740e2952722424e14523864308be4dda0e2d0ef250e4ac401b8fd90c86117c94d411d823a4594877928725624a440888d92823b549c8909385148a27e49b840ff891e383c26280ff1f96071408e80a5105e07ac5e9411d838a073407f8fcb0c4e12ec2628e0f098e123c00c87330a061b0c30d81ef091611bc38c8055023a1a5ca0380090ce25bcc1fe86e90b19071626280ff2a9e0734b2482e105d23f2c31384bb091e006439985f50d2e1a54245845f090600241218343058e0b0c6cb81c7020e0cf474340ff838a03fc70782dd280e07861e480ea838f007c04082410a4e160c42f81be838b1314263846f039a03fc17186270bea1b5ca59411d88de120c11640ff89161ccc70780ff1c06149c1a094b881ff1b942fa8733091e12ec0e6811d038e189c07f81c52aa22a120e2c48f0bea073431387330976047407f81c70a061b0c5428b1f186e175c69e87b31a2d03fe25d84c5091e00640438081032a064cb068043177a083c36b83410112251c0a080ff0f6e261c419411d803201140529625023a160c01683410389071e0e6862704fe12ec2628e0f098e123c00c873312da0154237869709060024116863d089e501c4c29551186e2f944d7876305e2071a0e6c4bb098a383c263848f0e6617d4265817703c20d040e6865f050a131c2fa87330996383c4ef960d1a55073626385f50e66132c763960d0cee073402289bf01d5073639985f50dca07841e984c709961b0c70784c51d8e277c290960d06820ec40bb8677091e12ec0e68743046a0a16142915b135e49d4933926d1792472a142cf9b19624bf435991f4846b140c26f8c01046a5d7459c83131bd1078639990630bea1b9426384cb09763b1c70789df091e236c2628343067e57dc1a184cb0a9e182c33b86970a120b84a0381e0846b2ba459a837307022c9a10ac351042a4a04355975b09ae21e4469961e842b09fc5bf41ff84d203aa0fbc3670555071e61b89af2a4e276c99241c1a4de4d0c9a3918b0e124cca0d9c5f50b2618d20d0c2ad056a017c2974001800250fa0cfc0010d51054e0009612821b00040864119800255ca07dc001106d032600081f6814f))))) (q (q (q (ReplayFast.packedGroup 6 0x6404b8af30c62122c02a80a504fe1a2434b800508be100c42a891f284a2134050928921d2473c947925525024a0c0198771048e01441f5882b01464a1429487eb0d3a049493384b502fa14645d6904916f100be07e802e802303f4008802f8906010c05280fd02dd004625d80fd0d1209fc0528097005e0044081834124be052c3318915119a04720a5c0fd0682497c8e79285025a025c92a9289023a23544678821117605342ad8f770295053607e80a521d200cc0a6411d823a052e22f9282820717b40508843108e2334a12942f0cc6198497992ef23da16ec09684a30ab6139a017c09701fa0294316862704fe123c00c8689097600bc2f680a1108e509433080a98c7a040a050c2551ec200d486d402fa51243a48e79279250a00cc3ba81d1025a198cb2f891c802302a43188055012e03f4052862704fe123c00c868905ba02843b187d1009e0d043318009005e245422f88cd097618f422c92852512497c0089282823b4a2400892848143028416e848f0152122c04b80fd014a09fc00c84bb023a152c32b873f251243a48e79267250a4a0c5f2817d0a5603745e28ba48143025c07e86891086211c46694250976047431e86570cc216cc2f69289239e4a140509282823b18b424786270032040e36b85dc818303f4052912502fa4c9204cc4bb095e04b49bf409781fa0294318827f0d12186c25b84c5012e02642d382370a0611ac22e93b904aa210c4258847119a203c43594250206030408e91a726f60444530411d8cc250d433185bb26ea4df48d08773025a24d40888a3109422c4419040c1a43a50d490b409990c2025e22e80fd098a08dc25b80a504fe1a24241846b2772010c08e841d114222ac452884f119a20444379425012e45ac950901721e9025e9dc946f1fb2198c87592992546474c8b092470b6e190431f876b2cb6044405f8099012e0304ad18321043a312208ed0e9251a4a0c3ec915e8207436c88f815d224d036e06d804881fb040c20980a50c6209fc344814b09861a5c34a846908b6001425c93b901fa43c48678a55225903f607e91532456245c8ec40fd8c4e09fc34481ef023a101c32181c5070e16d407e9167254e4a4c804809d025a0144b34411d891e006434493a3023a4a720f7c5e9038a46c494e9391022201443ad41c58c8650d41c3891d01fa53848b3414b8986040c25c93a92472052c0bb92b7126a07120a5c10303de082425c814a8413130c91c41ef8206071626384c32765052e081863104fe122c29384c309ae4ea4350812d094223544268245256d040e2348211045a040c019820904fe1a2425c81c503de08240818211045a122c22d86310486135c2938177025a1a84019820d029614ac40f892b129604448d94243845a04b410886a10206122c24780190c4e18b42aa84b908b6090c3618af3094223544108075006650ca116c4b908d20844081820908b6189c3168555091e006412186c315e604448aa914f16ee4532108c1030412131c22d821108d231a2108c4b9098e040c10480a504fe1a242348111045a2eac8da4103814a09fc34484c70422118c25c825d050a040c87b91310bda11047b042858d12286489490df21da190c6b24187807e061a12ec27f21c2450489791330d42028446a884d04b908462638555014a09fc108881321c24504868803908b644bc7b7880f1096097612290f484231a2405284c7042209fc14288bf04ba247cba990d4850b43dc384845b2261097634480a5098e08440e787c7117d08d619488071edd084613f90bf21a617a445f891f109a3d848604209898e029425c8209091615543168627091e0064108825d12d208d4231824284bb12e4052820904ba44cc8708469025a286c868425d8422029425c82090ee2040c89a8469025a286c86942358aaa204c3b890d3039e040a108c48f003215545798b4e841312e42aa862d0c4e09fc24780190d1208242638af308d2116c24582430422282c11a877120922c2a11ac103046a45b457a91b4846b253c403880f109651a495592a3025a0ca2104c4b9014a0824263827f08d208b68b59155238e4ee40c391b8842325a45ad855916c1082613f80310422131c116827f0206476c2f88f711096203c530845b041108b609681cf143508469549233039e2ca40604209a542061c91641ef8222458a0e2c18702220914424890d23721dc44a585bb08b1061e122884b103e210c46687992802156ca04415d825a1a8449a84a102ee5b4207ec11122cd02ce4988274814b03fc2478019135203f4043808101660294235802d020f0d2409f84d2816703f428c86270c5a1a5c34a80fd010e020407f83490552041c2c880b3069a123c00c960d030e15fc18f40b3832606540408087091e0064a86815d0de60cb43d286cb005a02cc5894187891e0064313862d0bba18c41488b330d9a0f6a07ec2a901fe1a5c34a8107038a061c24789850bfa3a1c07e41879c06123c6568186838b18c40f74107891e041c65686950d2e03fc1548631038a0bec743805d03de380c357842a838b041c34a869701fe0aa4318848f03de32b470181a70691041e34a869701fe0aa43168627091e00640ca81c51c060d341a483bf0b221adc4e185dd004a267408341c58d2a1a5c4d480ff055218b431886270102021c2478019069a0d241df85910bba) (ReplayFast.packedGroup 6 0xd04733839680b7035c2cd405580a6123c3d3879f0366347c46c86090da1014624780510dc23462028c05308d242bc3d6848f1a32119c68695b5100a01441b7851b154e1e9c17183af2ac50146029848f1b4611a402b805100aa0efc15581af05c501562348609091e0b94328909080a317dc2478d1900a6368c233846911b256d44ac90af154e5aec171956314960cd455d40438afe2fb201dcbbb2a9500de01b8043139100de021846b08d2123c002869500a200ec01b93ed040a07f4206816e806f123c00c862b0c4a00143a2882d0f4a265c01b842506da145cb41403b891e120c02180050d2a0144312845f08d200ec24b88f7026d00ee002862b091e006406e80cd00aa199c0a7805b09662b0401d890f03ba0d3202dc48f000a518a02ac7d7091e257439d880b2c621bd2028c0190e662574212804511ee27ec049849680871b84577845f0fae010c39d862b12ce1bd2021c46b15de1a5406780df01c211a402186950cce00142ce88f71372188a021c667000a05bc0218051069a04a4560405184e21502021c16f091e006400d862b0cce265c3eb800504f2007c2b7403b80c6101201bc7d7091e006433d94d727ba009c5bd402f96560b62008c05b08fd0016318848b00aa00443168627000a123c00c868904fe1a5c241802f133e00dc2ee863d02de32b4852806b0076117c028802f090600dc0b7827f0d1218c400286270c5a004402a848b0d2e267c24780190bba18f465690a500d600ec0228e8708be42cc5d18a3916ae217c55f80e1058e278c0df82410b0500ee2378043296600ec92b92912492026c8b2406b84fe11742358043012e01ac02c8a3915223f640d3927524c258cc8ed4097a50e499c9228a3900762a440d3925f042a4a1425f81848087549c4899385264a487451c8a910302069c3599304805f02643168627091e006431880550d2e119c0028097099e1a742ee863d08b626a4234868904fe4ee40e380a1005e044402192b123ae0c0495940a1a37e0e1c8b2409988ce001404b84cf002218c42458ba300aa1a5c3168627091e006434e85dd08d200ec32a82130e1612a451c84210c0602cc075409788b626a421084830d2e18c42458055002218b43138005091e006400484c1012e2e8c51c8b99157e0b245628a62812f130434b845b08ce26a423486270c6201542478019001218f4002868904fe00bc4f0891323ae459494d8a0f254901de95895272709010e02191bf246e4e6c08886c080870e1c321939d14ee4e6201dc2e31471004601d8469000a067401d801101560014b06848f00320aa44a981fd0fa50046021863100aa00443138005091e0064344827f0d2e1354004863d00a30144035d52725364ac46f891d680a34a1c4899384808711ac01dc0430c6201540088627000a123c00c868904fe1a5c22d845d00764a1c95692b122ca10645e588a50c7a509400488bf256500ee24780190d12549c8d19385270200ec6818a770c7a00249c340438022001413f80432a4e01ac028937680d709fc021952700220014344806b237e468c321838713524332035c27f0086549c00880050d12014452a938480a300144d4819c80870044002868900864ac48b2929b0c862f2c4d492868023122c021808701020aa4028862d0c4e0014318848f0032015424184370c022c1c4d2802d0022033c6cd4051800a0674318960d000a123c00c82a9135603ac336876527d9010e002819c806f0014154819d01a500d60c08aa4805f48d49a19137275a4ab4699817d0bda13a2008c48f147258344c24005800a029413f8011005e43d48ed927502fa1ad487a402f800a02940088c8d005e18b4313848f00321a240548fd8805f010c31880a501fa0014008803500aa08dc02892bb21ea4a5401b841d114223343138483005e10cc95084d709da4aa4350852b0939014634480fd000a004401a80430c62015411b8051006e107445294250e0622fc951802f252d014634480a5000a004403580348087122c3188689014a03f40028011006a08dc13f8051008601ae87b88bf123a22a4a0590d480a3029407e80050022122c11b863104fe43d401b8051083a11e4b4088a102ee04443f3852722d61a5c24184d700d624649274035891600d2035c631012e03f4052862d0c4e01da01ac00501fa0294008809721e218c495b823704fe1a2401a92930087014401b841d1fb211e445085b702ee1f9cb689628806b00140528011012e43c401b863100aa4adc344802f28de4a72017c62d0c4e123c00c8697090610cc4bb81d2802309fca938005812e03f4052862d0c4e09fc002928d2712449401a921d002205dc0178237271e09540c388430d6612bc9bf84e9115a4c140068531022218f48d3845f26f614641318448805f00440bb800501fa4874946827f0131004600280fd243a18c4245928d04fe149c26b801109764dfc096802f0b66128446a884d2c0900be07e8005002212ec9bf921d251a0294892827f02924c92008c63101fa0014245921d251a02948928035012e4e2413f848f00322bcc11b84d304aa5b5c425881f018201ac5bc400581fa004411b848f0032025c318848b00aa0294316862704fe1a24002869713361774a59865510aa084c48a891f09de21c442680a1239e4a3c2b4834f03ee40f492f4005805e03f40088237091e)) (q (ReplayFast.packedGroup 6 0x3748c691872312462c8c2852b09b2299c42189151ec24f4413f8513231d0376006803308ce1304234845b01a6012e05380390bda011ca18884b108e05eca1281cb039e04b499a8a5110ee4f440258177107a4d2a069c0d324d90036361845b08d200cc053800d23224ce401c8467269a073c7b7880f1096248493a400d88ce00cc23480a70bd200348c693350072190c93894310cea210c34888ad26963e9c2388002801b03748c3800d101e212c490926a801b073c01c80c3001a3f3c93540dd8ee217a49f2891d123e203c426892122b6073c01c8f6e81b7073c11a40d3814e04b4938915b135e281c93540c189ce072c350843f18a61282019c03322324d540538467269e275c93b80c104fe0a642899352806749dc053803308ce4d3c069935308d217dc8c981cf08b64cec7b78811123e4d544eb8709286a09fc0a38a9681a7119c9a780a70bce0a7c060c45b267611a43519192814f029c060846723e9030690080a7018211ac8a240c1a76a472a053d1cb014e47fc14c8d472396029c8ff8299018245148fe92010e12036a053d20101a6435c8e580c1228a245c05380db88b647da069d1cb01a6144c7cd91f481a703048a291fd2402472c2f6827f1ee21c2442591f71152116c20c91f4818311a48fa80c123fe472c053952721ae0a043bf91de818311a48fa92010bd6105445294250d220302066c005011d0306381845f23ed029e12b91f481471e3c0028ec6811f030406680a3011e51d464b408f811e030406680a30fb6034c3448057014e3224ada945715ae3f4c2dc948d03fa08cc19183b107364f7461b8c8b056e060a053c0c1019a028c38f8b8302ae030406680a321723f4caf583e1018203340518c9d0e3e2e0c11280d30f92165404796fb28ae30dc11e8873034a35c41db8ae511f21f8408580a6811f0304066871f011e140c21240cd991e034c42e80db01a6030403e823d011e0fe421294770a060334b0880dd061633f430f838519fe27bc67c83b107960eec61b8cf117be06943be855d0f6617a427288ea81bb01f406980cd2c22023c2128503018208f4a2a879d07f20ec4a3b80db139a326c64b8c87193a08941e583bb186e322c07781a51ae2171c3a58c8905de23e40fa811881a7323c0698d39163e0302069c0d3186e571c06040d3818234e4b068b9f01a634e406d80dd0182583404780a300ae03ec1c2810115f62c140d287c517163f2c85c83b11616171c2ae85ff0e961df447c81d90072221cbb083950c2e072484c910a8203036c07d838500e20304b06808f0fbe028c02b8b8b0d32185c07ec3f7221503ee06087df01462c2468e8d53061233f4a2a81fd29d60adc1ac90b91ab5037624580c12c1a028c51c40dba8ea0302069c48f00fa0304051808f0c72391a066c23f0183097c247959c805f1f5c3158625105a35243ee8655005d028e13f871f011e391c051848304fe0304066929f2919033605180cd29d21f6c1fd827f0e3e023c94f8425105a0e7c34685170201033694f805681831214051c7db0182028c94f90aa81470304051929f091e1972051c7db28aa07f41fd80c10c56006c13f871f011e0df433d94eb2e2a4a7c05140c18fb602ceadd96b68157001423482e90849028604f81b91a82177416895488087174c101820b11d20f9c16883ac801f003c02182b52d8a123c0508e871cad02a6a6a83831721029637c8dcc81430284aa881908143003c5774043801e123c00c87390149003e824800f000a55445ce400f800a023c050816f0c1e123c00c800f12ba1cb4055862b000a023c050816f091e0064021894706621c12021c005091e003caa89679091e0064002808f014205bc307862b0fae16e44cb800f12ba1cb402780430b2214241978447006e0122021c005091e003c4ae872d0032009c3eb85b9011e02840b7860f1cce0db49ee8655102e010a007c0a9000a023c050816f0c1e013c0598695019a09c406082c101b6003a066c701000a033442940a98c56001404780a102de123c00c804f03f602a40598e671a460336380862b0fae183c24780190b72265c28480c1806e5512059c62b0fae001404780a102de183c247801904ee32dc56082c307a6158c2ee40a9800a023c050816f0c1e123c00c895d0e5a02a4055c277196e2b04b8a882d004e567a054c005091e257439981fb0c561f5c04780a102de183c00c8e67065e425c4a385b9132e15fc2b740a5aaa241245ce40a18142001423484672d965bec13940a3ae3220b2050c5f7000a52f4002808f0146029421285f70d2e0282052c5f7000a123c00c9717297a2dcc70182030a4e11a41ff40a3ab8e2502050d46712820f4c520804f0c6e182c2c985730c41026eab080fa813325fc333409793be023a049c9f5133101ae03e848509f5015602b80d9090a018c029848f0556081ca0d823f00aa014c6868063091e0aac31c8537040e03e417e82b7091a063c02b885705d20ec403e88c905561e7c33487ad091e2e2c39d850300d61bc42d288f9110e1ff4a96825101120d640a9970106a63072044cb8906ea32aa035c8c9185230246748cc91dea32fa031c48516d6123c67d889280ab015424787a70f3e06cc0298d1f0bea01443048b6b0db619fc328864f0f3e56ec46c90af08de018c03582e3011101ae43e805680c7343485782310f42) (q (ReplayFast.packedGroup 6 0x30dc97485590f2e56346a58619136d05769b5919b26ba190c7d388ad122a58e209fc4692ac504669b6919d26be4da4384927c822b131c1a640ff869a457407f9199098e3e6c8ca40ff822a0ba4154800500a603fc7e9862907e608041a640ff85d20454154917122ba001413f8053069a04448cf860b0c1a1cfc8cb8499108651e442792e905d6428205dc0ff017504562899195230254ec8ae41118bea0462008c0610021043e1888d86820f05a44d540c3856a001439985f51945019e5a68e270632379a031c6d10e7900fe01f911100c6014c45a806680c749bc0318a5a8183017c0878a3c80c700fc888806304fe0134521406780c630ca01fc067268a01bc060803f04fe018a060c06f0719019e30d806f153230cc54c806388d2119c22d81c0807f444408a846908b62ad431c918b08ce4ccc963803126864d1c321803f2692268c3b88ccb0516336201fc09d014e073c0618807115a3934260933c8067007cb84827f0312183c01f85f702321c3c0318033014e1c3c09282450be220ec2578843109205dc466890d00ce102c2a3846908ce0302033c13f0972440c0bf92fe80c749dc22d846724ea49ac93889d70d9100fe00f81892e1209fc053803f24ee439c933806300ce1fe4088915b08d6041a033d2672ada588426b8ab724d9018e93b92670bde029c09287a9083500fe00f81892e1209fc05381250636064401f84af1f3630cc0bf910a807f140c00f970904fe3d84424890d108623340c4803f024a096c30d84af09ce0864031952725fa04fc98e86a1030e1e6421f84a126420d7444885a71b71018e41a88512c9628aa028c16700ce183c02881a704f501460b38063041607ec002805102ba099c1a4813b02d505760b381ae80a3059c307817302ba18bc028816700c6019c105826712c20d2454385d882bb018c0fd862f00a2059c033820b0c1e05cc133896106921afc53c86dd02ba10842e2417383f6080c0d441678bea07ec30781670c1e05cc2fa80a3001218d20b9c0630bea082c4b085d30c1e092c368811880c705cc307806700c6001413d8365033505ce0338063000a043e004950480c7014403381b300c6069c3f8406382e6018c0d9810f04162b240fd89d10f9e515c033860f069a11a458e846717d905ce0fd810f00c606cc564820b0406069c4c893dd030a1342087c06303660144033820b0c1e18cc2fb825900ae0d341a5834902e61344087964683671b842fa817b8c1e0462031c08f0c1e028c0d3860f03663eb40518067041607ec1a4834d02760cfc0bd8063021d06ce30780a3041607ec125873500ae036c0d3820e835f07ec101860f035319bc0d3c3650691066e05183488323549c99341678232515c075415d8b8255b2028c60f28260aa40ce815d00a200140b1816700fa082c0fd824b069205ec39a805701b61ada0bdc3491f5a0f9c13a864b04c905762fa80510c1e504c002807d0416046438f815c80a3183ca09820303f60aa40b38397000a082c12580510bea25842e986d10c6501463079413040607ec1548167072e092c028860f2826059c0b1800502d73eb4215415d80ae1c6c13240419f1649b201fc041007e57b20a7c0ed009505362b281e28297172c2e1811880a3148c564801512a500ee399801b0bee0d341a4824f00760e6c19683350732199c0288da30cfa256400184930b560e5a066d47d0b2500ee01d80570ccd00ee3998349049e0d3439a801b08b611a43d386bd0076023c04982ab0a2e55b4066859b2b760f6a066d57529d211fc20b92e880771cd400d85f7008e00ac02985330a4632b435b401b800a023c2fb8dbd0d2a1a5c0a5803b0036265c4bf87a508d20b8c32a8509126d00ee00285f7297a046434a86970296116c2338469019a0ba4171839f0842131c25c814d204a06ec01d414daa3651f20a5c6670293164c08c4147ada633f209bcb4d169e2d2459a81a915b104b611889c482532fa408ec16b0e25046631b80050c65040e2fb848f0203014c65140a58152029207dc5f10bd24ada077c1fd12c10376ada80d281b72b1c33340d3aa3203aa055cab51715019602282e880131a5c0048349000a00bc33d85f500ca1674a5e870680cb019401785f5000a1e22032c009000a00bc33d85130bee11a430b80ab084a5c5c831863705c60c0c3058593057e081422d834900ca119c2608aaa8013001433d800901a6109406d801f027e5c240b780ab0682151a06dc5910e2a0cfa069c0050b3a062444e40098cf61644002802f091e0064ad280d312a2167428988f702ce5c5c46d819b03fa2494a758da706ce002410983a505b22d4c3b096e30a7d034e002802f0cf6123c00c971701a60c0c0b7820b0bee2dca069c005084a00bc33d94bd0c2e0d941b385f504260cbc6f580d3069a0b7402440d3865e17d408284ff0a7d012e0d280c9111e0e52017c40f0c4a0014247802f0e0223c410094eb280e0db468d834105c22572017c40f0c561894002867b091e00646a48201134625f4161802f12ba0624383400d801a00cc22d84690982119c05380d3007e036c2f680dd0eda09fc7b08843108e22b4a12804b231a461c8c4842327a211c4001918e8097029c006803308ce1304234845b01a600fc02580dba3224ce49a0934d025a036a06ec00d0066119c260846908b6034c26380a70bda) (ReplayFast.packedGroup 6 0x46c090806b282e09bc2ee848d0a4e1334051819880d7123437086e700a601f41b5825b0162508c04f8085023e1214237806b015e12ec293814910be11444ba4149823e01f460382e30b0102be08f846f0162046c090805300fa123c266858f0d76114c0578133016a2cbc1718d3917ca126415e409f816201fc042811f0242014c03e84c70bf2119c22d84c1091a12140a4817f0dc21b5ca1189c51316177404f834106d606845d18b4117322c1c675827d19261c420d0c10900ea14d2050c0b100a6508c03f808507b62ef43ac875d13660b34168890f0341027e0588085023e01fc090805328462714006807d2b92000c1748a850142027ca6d832d075225c4965417f829202c42fc84c1098e046c2e585cd0ba214140bf8961015b172c058811f0242014c03e82e9077e0b8c1b5826f015905fe23384c1016202142fc845b00fe17444c5811f0242271426381490b961414246827f00a601f408486e1174605fc11f95e305aa2f940d4417f80fa02c4370805306d600341378a848293014c0354011843e00420a0cb6718bd03360668634821f01040dd803f02fe029a080c1b908d62d7205dc14b0ea210ea051c9b7095a115a020c0bb000a043c0e084810146183c08084c50bea1ccca0c84bb098e16a42d581490082050416595f7140a11bc130882f1945050602081c1014602ec00285f50e6650647d6814b11f501062fa873301760014080801909763eb40e089610416028c307893d057e0adc10280e5283200540e2810f0b5205243a18481037e165426284c704fe412415581c7068605041d889a105ba0fb4066846f0a5210f40e48c2b0396158447788f5119a213412480408397029c4d781cf04a5072633285bf0cf20294a8181a52cd623120e3c33f0a4232b20e2c5f50e6602ec00281c10146182c3b741c1837e04043e6810e837f51d4087c61b0a061ccc08080bb000a1e4405185f52832182c30781bf021e07047108e0916920c440d58d8283831b0c0e08aff1686563407583cf15b2087c2c686ef0dda2c844c98b4483831b0c11481c10b1a1bbc3768dbb1326384a0e0c2290d860c442c686ef0dda07040d595711b6907066c089931ac1043e7068e27169a06ac08741bf817600140808471092502ee26380bb0e6617d43c44101891e1ccc2fa8100837703f4233845b2226443423480a7218e283c260910e8373036424941b38a4a167c68d8960813706940258f85013506bea6d956f0ece0b0c4cc41ab84d656320d4d3ab255a2b848de41a78ea21d3c4cc85d482cb08bc0b289c1010e26220cdc67f15921a0c368419792ae023a0c8c7bb0b8e142c0eb418d80fa00641e9822f296e254a0c4cc930555004e009801d04e225ea0c3c5991a790616187814681bb56a406e417585fa272c17f41739c4e0e0c6f24115965e208c01484a7022905b60928cad02ee589a0aec02d04d22692015c15d005505ae0098be082d31e6c3ee416582ca065a02cc01310c500e602c803882cf088c375415d80161382014c0290b59053628a814c827f005c482413187de1372094c413078502be05789ce82331f3c1af411589d62752020c04124b903a608a947881cf210c07480e70fc904561e4808e81ff1b4c36f896081b732141c18b7c8183052c8104097856e2f8a044c379011232e2046ce29169e0c446c4408b801603aa013c05300321f5c31280050c56236c04880270e661cb434a80990cce2b0c4cb83490d6e14241718500804f014c00280910116140446d85130fae00645b18769004e1adc3af40278032009c37f87292c7d022e171862b000a030404b805311b61894100838b0855018e08d8121092204ec6cb886706ca11b201cc2f122be00e48e74061877633b202fc1290a6d01765d18527007d015e03488f8808734f469b83e51a4100aeae78ba88017023c02b80f12a32096c021808f00ae03c4005848d2b6a01f437e89090e8e0ec401540478db215f4010400b8016023c02b951904b603c4021c48d0bbd002e2468043011e015ca8c94f909d6002c6b782b50e3611a402388ca801708c40fd808f00ae546407895b500fa1214b8f800a808f1cd406d872d16f5002e00586fd18f62e4a021c07d00ae5464047805300de56d413594f901e213ac0908043008e1aec0b68c710dfa34843e58d08808f05d4167851700c5010e2478d3880571b6c30840118d8a21ca001c1150022000c38b8011008e010c3b68061069a00ac26088010115010e23480470022000c1a685f90982132402180ff011a017402f828d02622d7c2468819012103fe023801100060d342fc84c10992010c13f8131001a116c07f8118826304c49b3927b26c206ac59f96fc808727dc531801d008503fe3908131030203fc0408bf681ff00ac023808b2bfe0ba44d5848b25b100ae008834d0bf2011c26484c100fa123403f86050056010c5d184690319010e4fb8325065613e428281fb0f4a010c1a1402b80225c7c2484011827e011c20f845b08ce11a424284830022022c0ae80ff26d200acaff82e9196903fe0ae804708d2119c09f845b0022121404581ed008e023413f811902d203fa0aec04708d2119c09f845b0022121404581ed08e205740b3816985d230dc0e7813082cf116c2338483090204fc0088485008e022c234847102ba107c8cf81ed13ee1a4417495ff1aa2)))) (q (q (ReplayFast.packedGroup 6 0x3aa031cabd014d017e24681391bc600e423480f90246085c857848d282a0adc01a845b1a6e31cc15f84391b9e15c41d9863b1c3100d601a8039056a00e401a848f0bee13f40518421006a002c01c84691a1a42bc15a80550bee180cb0383cc806b00e4212859900e6121401c848f16de00d4380952b00c601dc55a805f084901de01a95b500c6015407880ea80c700e415a8039084a00d439e84691a1a385c1744035890a11a401c848f006a08f405981f1215e3434091879d01ea0dbc02982b503e60e843f9403588d200e424780350bee2c540a580531a1a2dca01ac07d12de00e40f582b2806301f4018807700c600d403c896f13d203aa03cc03900f500d601a807708d2121401c848f047a02ccae481f11a1a048c3ce80f700f213fc5b7890707921fd203cc469007242bc233845b090a123c059879b0aa251dc01a807900c6123403e8ba300ea4eb201ac06300ee00d40188469090a123401c807d091e149c25c82c51a1a01ec059879d10ca5c7c1598b3c80f701f415a894080f3119c23480391049018e01c8063006201dc35c9489006a119c234845b091a01f48578551154e01e47da8b7880f3471489e93a1013a01e2031c07b083e018a03dc07708ce1b6c08c406380ee018c26395a880c701dc01c95b5056a11a42338039215e2a9c68680350062123403e807b011e01f424780f318422da4a7c8375183a425c031407b90262e3462d817d247101de233846908b600e402a85f700ee42bc46c81030c52288c010807b00821cb401d873505c614241a4407b88ce01542fb80770072236408180212b6a121403d971f01a5008631480210176118203dc103007211a4686807b08ce01dc46c845b215e17dc3148a2300b60154246807d02120aac03f8c7105c61c6c03a92b7276644f49ca80fb02f101fe233803100ee00e446c845b08d242bc2fb81030c52288c02d848d00fa4eb435c8b7880ef01542478357156a034a01ac039091e09fc01a8ab5051d01ce03e94a4806b00c401c82a3054244fa018c0350072123c0189351156a2ed4084803908ce01cc22d933908d2464403b911680e700d40399351006300c493a4073807201f4247805506ae2ad40879519060d00c623491910072445c0188109014e119c9a681cf08b64ce404e80bd101e212c5fe403588ce11a422d803900fe09fc0849117267246449a680a7013a00c40e780bd101a202440e87e9018600fc01a8ebf00e501fe13f846708d2116c01c8109222e4ce48c88077806202749a69355014e073c05e880f1096091493a406b8462344c06a820503d1018e1f8951880a717dc0bd403d84b6023c4a682670b0100e601c806b0236014c01e95b52b524f7407540578dde015a01ec03d0072047c171403d8162014ca118485091a00e4042811f024201bc03e800b01d62e7c69d8cf51a6e34c4a3b83f92b76061ca01964507621e743cd8d0511f2221c4619557087a00f428f8bc31a2e0c8c4d981a32bd100f601c80b1023e046c090897107d220a201cc077001600e4a3b80ea8073123c03b8d39001601f42468039007a0484058824d0972116c233807f010a047c029806328ae0fe451c8aa9057a263c4e28be480c701dc045403d80c6166403180b128ee00f403580530e7a00e4233845b010a093403f898b091a01f42478a391a720af4ae38be480c700f403580530e7a00e4233845b01620214126807f1316123403e848f00c6013ca8d8a39001634e43bd8355007e0af42ac8d27028d018e01e806b00a61cf401c846708b602c4042824d00fe262c242848d023601f407585bd00160b045318ba3023e1a9c0d0403d849a02c403f80850242046c24280af091a01ac029807d091e0dac67d80630a4e0c9404a80250692192c1f385cd0079025603580b100fe021408d81210159018e03e803908b6047c233824d016201fc042812d131601ac28b8063069100f613e8cb3001500e601e807700a6123403e848f001634e401c8127014628e201cc0530242046c08f80b1010a01fc03580a108ba01dc005809f0386093413f807d021202d42ba808b07f222344748095007102d600580a2807b027c03b80530242046c058808500d6070c246824d00fa042401e800b016a10744558811017e025416982d712e2172c4d986ad11d2037429340b5813e014c090811b0162021403f806b038600f41268109083a22ac40880bf012a26f401640af8b7a13ca051d5b501d5027e03b80b104fe047c029848f013e34e203bc121023e02bc05182c900ee03aa01cc039017e204440788ab123e212c094825525164a0c9e8928c813f02d4a93809e816b45a4348916a815f048408d80b1010a01fc035824d015b1b8c01640a38162093403f808502360484160802d027601ac1a440a1890a093423780a1016a301c3ab85450a96126c2fd83cc8143121423780b5180e00b42c784bc813f469434891a680d71b940354077847e5dc4af182d480d701ac08f82e92b92022a035c0b100fe02140299423138e123403584c5097e014c03e836b04b602c4a1183410dae1b84373809f00ee172c30c826f04d61414056858080ef014c03e836b0162508c03f848f0bba01dc13e83cd047e1f8c050407780a601f4058827f091e536ca0b8ba315ce01dc0f0908280d7014c03e836b0162508c1a086d70dc21b9c04f807f010a) (q (ReplayFast.packedGroup 6 0x12344648cd72b2e0f1c5b440338042004c1d88069003a01f40198039172900ce010801300aa01ac03e830f0076367460b89e9072200ca01dc06b0042004c03e83b1003a123cacb8c5913d23694019402980fa00ec0148ddb2b2e2f6a01dcb890073565c66b402980fa00a462e83e5014a27a4680402980fa565c5b883e5015227a41878bae8027004c010c06b079237a4010805f00fa123403583c9119200741e38c5e804301ac1e483d88027017c03e848d00d60f2446483bf00aa007401c802900a20f942ae830f0676004c02382ab00e62ebc1ba8d5c802701ac00e802900a2157402f807d091a0f24464833b00aa0c3c15283e5077e01a40108039194202243808013023a399c19780d1018e00ea028c05f00d2308c02a805f00720aac0398af680530154034805f007200a461782ab00e60c3c628402987620154035803900fa0144031804705560c3c0398029177d01ce134807680c70ec4028806b077e0f2400e80550f9201a402f848d007201f44f58251198a1c040d2806310ea004c08e8e6706460cbc0c180d12a1d018e5ca850303023014283940512be1a02028c069003a0084246807d2a5a4cdc281855900a230140318ce280a3140c246803900fa0ad41558a0900a2279202ac069003a01ac02f848d00fa123c66a8599119201cc03d83b1077e0154023807f00f238a203fc48f18e901e603e848f07ca157419d8b0c80ab01f424688c9091e015406d8079078e01f42478bd72b2e376203cc07d091e3054acb8e4080ab0154a96959700f101ee302806a80e70074247806b0b32017c03e848d1192380463385e10676372c03583bf0c0901a603d8073047e017c034801c80f70c54039823f1bd20c54035807301b2017c00e823f00fa12344648dfb204e123c37885a300f6372402f807d091a08fc464806b13e6007203dc05f18bd01ce03980ea80f3123403e87ab07ca38aa039c59900d501a603e848f1c5231d45fa8de506fe0f9202ac07d091e2df460a83e517cd00760358599091a378c00e848d19a60c54034401d80d601e4039801d004a036401c80c105690076035807900e6007401c82ab056a183c46c80d104fa123424787e300fa008402a814b20422f3c171805d282e1c2c0998508803b00e415a801d01b20302039c48d00d601f44f4847d006700e41558269056a183c4f484eb00aa0444019807280f300e415581ff00ef01ac0238039056a015415588d90c5218bc13e80f912c203fc0398337069101ce01080390c060344024404780720aac46c82b50c5e0084246848f0e0209b408e8e6712e60cbc06890af00760b24229804680d7123469b808b047a578ca2b8187091a01f451c805f186e087c2478d3925d623e44438d171d3e1ecc19189d280d3123cb4740638dc259ea02fc0d70072419407b80f5215e1a9c1188a0112b5016e4738538808f228c05b403b80921502018c039007600c41578613011d00c64ab818f0cce1b6c01c848f0822069c0188c8e8077092c0238196806309fc01c8b8b0f9e063c36d8021091e00ec333872d1c6a1d4c3aa83b900621e0c02d949d10a60cbc2b7405b80422404a7c403b8afa0462018ca330aa500a61ba8d66804300c401484670072123c047806911b201542fb8ca3004200ea018c46905d213dc01c848f006209fc055807d057100c601c846700d611a485782b70052116c246803107aa016c1df805f0972153202fcce1197a338c1ac8c2680b711a401c90af049a119c22d806900c617dc44f860f144500c61ea8529005200c4233846908b6123c084805f00c63354348874100aa18e402d839f0ccd018e01480690082227c031805280d300e415a405f8a5200e4233806b00521234247841f098e017c27e8063807200a415a834900aa1cb439a850880bf14a492d8a250ab230ba02dc5f70c721cd4066403597f22dd45ee83e517e500a62348485091a00e403e848f006a00fc02d823d016656d4091879d1746265407a80f70052248a02dc035007e1214246803900fa018c5b782f5152211dc0ad813d1412016c03e848d006a00fc242806316de2a4423b805f00ee03aa02dc3e500b631ba031c06300e6123403e806917e501de0cd94f880d3088c1ef8073006a119c22d8485091a00e42478a8f1c4238246dc87cb0cd601dc09e80791c4a384437b8069112a38dc02d90fe80d3054c0348dcf0e9253ec70c407780e612342478e21083e00e418a84fd19a501ce01a803f08ce11a4246807d00c601dc2858073147201ec71583e52d961eaa039c48d08d200d401f806308ce01f403c807280ef01dc09e807b806a00fc246807d12ae28e203bc06300ee00d401f845b091a00e403e8421083e01ec03c8995147204fc4b18bf907ca344c3d5407b806a00fc031846708d2123403e807398e25b2c039407980ee11a422d8485091e10842e7807905c6280203cc98318164934260873d13462b2451a86591331018e03b8035007e119c234845b091a00e403e8a1302b62f7437f8a6b084204f44c181d5134e018a03bc035007e119c234848d007201f4126805f00ee284c0ad8079084204f48578d0d00b637d49268ab9092a04d203cc07d17b901de02f80eb091a03e401c941508d234341268035090a01f4210841f00160b0c1608073165e0454b8f84fe80e700fc02e8c6f027a0f94504405f80be) (ReplayFast.packedGroup 6 0xb40038319007638a4009800d00561d2c00b82272d6a12240d683df008e36ec024804f2a1e01460d2874b2a6a012c447815f1062384c7c4881b1c41013e02483ef000620fc0168007063200ec7148013001a5ad424481ad003203b40ed8e0b1c421a1400a86148093001c18c83df035a0fbc24482270026003400b803b1c521d2c001883f0056011c6dd802d034a1f0454a8a9304fe0084b4f815707ea45f48ad810d113604acb02814501ce0322023c2671aaa55bc1b48e0b056e05440a7400387de001c009800d0632005cb5a848904fe06b400c83d3003e551401082c30006010eb4f817329b600f63b3899880071c8c0018acc805b001c08583ef0026003418c803b1c521d2c00b8a951526089cb5a8489035a0bac1ef801900560694aa18e21005a156c70d814d0902384c70580390096032415b892d1136165cb5686692ade005430a969e8073001c18c83ef091206b40ac815f0042050c6dd402d8e961f0400b82e3056e54d4443893f13a61de200bc3b5076638a40278c74800f0fbcb5a81ad000e1c54596400787de005c41f8007004200e45a596b5091206b41ef83b3034a00b405c803b169e037c067803d00ce06c4590837502ae38dc44c889b10fe20c40648f8901ca2d241b095aa807b0fbcb5a802d0172005c41f803b169e037c1d98007004212240d681671136225441888870c923a7ca9a85550ab60c8c15b8b4706921b9c36b81b7088d00ee1f789572d6900b61f796b5005a2d4c5a7402d87de005c41f8b4b0f96001c010802d0e960ecc01c803b00ce0e0c0b38777112a1b0c1a2403b87121b841a488850aba2d24ad5840b0e02591a016c74b07de005c41f800700422d2c3e580392d6a0f7c34582e3078e0adc5a49535110e222444a808303161ba4ad58066802f0fbc82496b4800f0fbc24496b5035a006401d801f107e005c00382c3010e0d6c02496bb0556067430780530e6a024c2c88936803f0f4c0b24007835a0fbc24496b5003e00ec5a98b4f003200cc59680170582001c016401787de5ad401d82e2800f050c1f78019056e0b0ca9a8887112a5ab40038017007a0ab413582f9126e1b4409d81950e7900f63148999066e24da00bc2b50c5e005a00fc01f0102180cb5d805880770fbc24496b5035a037c07080cf107e00f401d801f0102062201dc3ef2d6a00f416e80b9035a12240a1803b069a1b84003403d817206b41f784892d6a050c08294e90bb600ec08080068077006401681ad07de1224b5a8033165a0ecc4768143164200e45a58e371132226c44a887f1062221c324855500760c8cac4944b07262d145a38743096100ee00c81ad07de1224b5a8033165a0ecc5a587cb007200c41a48b4f0d86044c5a384ad2ec900ce81380df006500e61f7822b044608745a480212c862b6201ac3271c2500ce15f83bf036a01642f1403187aa0d0a015c323076606941c483ef09120c6411381ad0e9657a4445888f110e222443f88952d5a00ac58d81732af63554a6d802109560072015c7c107de5ad424481ad07be006401581af2d3d00ae19196e11b76591ca888e130dee057c041861d0191004e1f796b5077e0fbc0d696b5057e0b82006cdc906323742002c005004a03ac33d8ab109160094075867b000a536c015800d0e2a582c009402ba0920034002802501d60f04422867b003242ac513833302ba15fc578400d800a009407594db0cf600348248d211a7a345c1da8d371a420014ac3960b1a864cdc5c985571356324469a400d800a009407594db0cf605c40098015001a04bc5ff802b05060f1c0a0402b9b92374c1bb8da080531ebc171400d804a03aca6d82b5003209fc053800d176200a40bb83ed024a05b420d926680530ab412d82b5004a004c4ee8827006a0b8c15b8439007236fc6f485771c55004e6a18012804b0094aa88b1f0052278c61b4029804a51d434489e32172280c4ff81cd15fd0096b5b80252b8e42e4a3a8033253e0f24b3783f90f3a1e6c10b81f9007658bc046802b00620f1c01489ed07560c8c01e80430622389c4f38dba80872c840c88b4c807b361c4f38d60807756346aa956b04b600ec5fc8e2b1c4a4cbc6df403ba9d20adcac6825b1aaa00ec7118dcf18e62fccaee8db8807753a415b8d55007300e41ac8c7718ae03145ba403997aa374c0628da0806751d485c95c7004a253469b8d3d186e5634a74803d056e3f4ca2b835900c2345a012d5ff288654c43ea80252b8e5b641dd8c37129a34dc69e8d1716ca53a2018ce2116920c446c1402b95b231d41888c468053374459683111ad50096a2187d50f7254c411c95ff0e3e5b641dd8107129a34e46988d3715fe34f469d8d17107219ac44083e10e96015c682402197ba2fd418c8ace802f009400b89031b62058cb438960803b00142494013808630da005c00b12ae004a005c08f00262cdc014848d0d0e007400580211a41002e247848d00161dea010c029003a01f40158a8513d20082015c48d00fa00a43a680310a4e23f4499887f091e34e402f801d2a5a0ec4015800b061e04c467e96eb068e33ba018c03f091e34e4014801d00fa2a144f481848053004c018813c804303ac00ed0b9002701ec1d8805f00fa123403583c9119200cc00e805500d20efc0098021005200e41e3830f0f5654b433c89e9189e565c5b6403980fa))) (q (ReplayFast.packedGroup 6 0xc0008005001a25bc075808f0032007459a8b4d159e0f942858ad9078a004200ec01900020014003800f000600344b7868f0122096c00e971f003e00fc5aa83131425007e4b780e301d6023c28185a511fa21fc00f8bd115360f144d6401f80ba0c4c5ee8a5700e2008cb7b89a72225007624180008033561c000400f8002001400f8b48801b000407587d729ae03ac000802f0a06000c003868f0cf6001400c86250c56199c04c899702d2005c006800f00ea008400f87bf0b42007447c840914b2016c5454021966a2bb41bf8ace803f1474669401d80020014344801d062627646118b8f19750076534864d18bd003600c80eb000200bc33d8099002e199c315862502d201042818007006e0034008cb35169254a4596400d80020014003800301221a2417b953f0ee61dc454d93c3062615fc5348a6d1bc6003462f40038002122c00185230021005e0008005118d004600185190002001404780eb0006004c281867b002e34ac00e8bcd15462514008401d80020014047874505be395c008c01519b2334c6118c5b002232ea00ac0010d1204dc1898a6914da00546f1401780060004002808f01d6004c281867b0d1200743a2804d032626fc03282e3056e0afc17c801f153e005c09b401f83be15ac014401d80060004002808f01d6004c281800101d619ec002808f0d1200644418903153e53ac4a28137056e005e21c831314d229b400acc5f1b922e3c6f440138cf62ac402083b88007000c003c48b0001000e0758001005e00140478009000e004c695803f00062d7c189830480074f1c00140138002001404780090cf62ac401784751a360674a75894502aa0adc70a8be306260c1445a4007801219ec558802f0d12331c5348a6d1bce37a46f180071b5211d468d8c5f128a00360b08dc8800f00241a7837b278e00fc5658003ac025652000c0190006001c00680eb09125ad459a80011b52004c03387c3002e00cc6e4801d1a36063441f821b034a00546f183c71bd20f5436a834c802b03ac0198dc904760f7400f826b004200541f6819c804308ec3d686690d0a37742bc8b0301da37a43f78dde803f19b41f682aa803b140c0068003003203ac24496b5002e00cc6e480011b52004c03386ef166a148428c8de31bbe08a4a6c815f11fa21fc00e825b06c60c8c01883431bd20f4c1e3883e803b563400e82ac802f000c00680011b52004c03384890042005c0628de2802f0034b5a8957001a000c07596b50e2a37240008da900422cd4110801300ce0f8c0038de9003e0f4c41f801701da009200fc00d091203acb5a87150002004c52f827f05d241244ee84691599005e1db874b034a055c3e1804b033e0adc33594e91bb9004e00696b50006004c6f486db0771004e00696b5003e20fc00180011b52004c0108157166a088400b8dc907c6001c015802d001a007c41f96b5091203ac001855d1bc61b84ad581e5061a1bec31780ee80571d2c1db809b0d8a03b4a39802a805b0034b5a8489003e20fc00180011b52004c0108157166a088400b8dc907c615541ce8de913ba1d2c04d833b01da00ae6f180258902377200fc00d091203acb5a80e107a6079c07f95d68027004c00684892d6a038400f4013801a000c00b8dc9000236a459a96b501d6001c41f821b034a0094009810529d20c9c6ee8ddf01da19ac3098de90f7a1fba009c00d09125ad4012835b002e03ac009826b00020b0c17c8c9300320ad4368873d126e065419b83e6804b000c0068b35107e086c00b8dc900265ad424480eb055218bc48181b312c2378c00e85d3078e53a40368de8802f003407596b5091200640194013801a1224156800d01d65634b5a899d091200644cc86fb2b560072000c00d2d6a1224075801904ce267400096e1007a0aea000c00d2d6a03ac24482670cda006400980010de60f4c0b580cb0af50006000800d0912050c0754001801a20fc00180171b9206941f08b350436001c03387c3091203ac6aa8ddd0cd603b4b5a82670cda00844aa816b1bbe0aac0ac86ed1d0e00043a58b531bd1005e00696b501d6122413382bf065a05d2009c00d091203ac6aa801d29b500360038025011e00345768311194a235c07490b90792526404b8c40801b001c18b8025011e0a4c46b8b2d28ea3efc1e78b49169e2b645b283c91881001e0018de51a72009466a829311ae374454a8d39152651d47df83cf1c4238a40b08c74800700641f781ad09125ad400382270632004c0068017007638a43e0874b000602e4015888f110e222440a8895127600e401682b7058600d40218020806b382c0768017044e0f7c00c81431b76014463a81bd022d00b670580ed044e0f7c1f7956f006a5a7c0418669022e4f7403789028057000c0038319007638a41f78013001a5ad424481ad003200b401c802b2ade5a7c0808b1a806b0fbc082956f1b765a7c58d86f7006900ae15b9535005500e60d58d5529d22c6c16182dd0da20d32016c3ef000e004c0068319007638a43a58017035a00b41ca82b729d2382c07681ad07de12240038013001a0c6400b803b1c521d2c01695e90646089c3e083f511365ad41ef80c9008e00e40108e130686206c1e98e2107ca20fa023c0c9072a055c15b956f1b7500b6001800706320fbc009800d2d6a0694015c0e118e9000e1f78003107e) (q (ReplayFast.packedGroup 3 0x4002808f13c600040758005011e000ca0382b7057e001c0049059001e00343da80451cad003600080050006002482c808f01d6501c15b82bf000e003c9f681fd040a05bc1e98f72801303ac00080090a06001c002808f0006501c15f82b7001a1ed40228e57004e003c2458014801f122c5f1400d8012006c0b7400781d60004001867b000a023c5588009003605bc3da804516a5000e00080eb0cf600140478003002e2ac400980088007001c007800300020014006896f012203ac04780110012185c0208503003200746638bdd00e203f200ec08f062653ccaeb8c2280331d8c57695d7026d00463b18007001e) (ReplayFast.packedGroup 0 0x16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37851 : (runProg 6 (evenMask 217) (s37851,get4 s37851 0) p37851).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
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
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h74 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,Z6495,(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R (R (R Z4274 u22 22) u36 36) u100 100),(R (R (R Z7116 u74 74) u92 92) u118 118),(R u79 Z746 79)⟩,⟨Z1659,Z5044,Z1659,Z1659⟩,⟨(R u49 Z2597 49),Z5751,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨Z175,Z3578,Z6663,Z175⟩,⟨(R u24 Z971 24),Z4551,(R Z7248 u82 82),(R u24 Z971 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5182,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z2849 127),Z6016,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3762,Z6787,(R u79 Z343 79)⟩,⟨(R Z1179 u88 88),(R Z4791 u22 22),(R Z7574 u92 92),(R Z1179 u88 88)⟩,⟨Z2241,(R Z5340 u22 22),Z2241,Z2241⟩,⟨(R u127 Z3051 127),(R Z6137 u74 74),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z581,Z4052,(R Z6971 u92 92),Z581⟩,⟨Z1412,Z4920,Z7759,Z1412⟩,⟨(R u102 Z2394 102),(R (R Z5467 u36 36) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3210,Z6256,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3420,Z6554,(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4312 u22 22),(R Z7137 u74 74),(R u15 Z763 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5062,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2670 u36 36),(R (R Z5783 u36 36) u100 100),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z212 1),Z3632,Z6690,(R u1 Z212 1)⟩,⟨(R u24 Z987 24),Z4632,(R (R Z7270 u82 82) u118 118),(R u24 Z987 24)⟩,⟨(R Z2107 u42 42),Z5210,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2920 49),Z6042,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z3823,Z6843,(R u104 Z397 104)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R Z4828 u36 36) u100 100),(R Z7648 u92 92),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u106 Z2281 106),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3091,(R Z6166 u74 74),Z3091,Z3091⟩⟩,⟨⟨(R (R Z617 u74 74) u92 92),Z4106,Z6993,(R (R Z617 u74 74) u92 92)⟩,⟨Z1483,(R Z4944 u22 22),(R Z7813 u118 118),Z1483⟩,⟨Z2477,(R (R Z5588 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z6290,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z6580,(R u1 Z44 1)⟩,⟨Z810,Z4363,(R (R Z7176 u82 82) u92 92),Z810⟩,⟨Z1886,(R Z5087 u22 22),Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z5872,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3670,(R Z6714 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨Z1052,Z4714,(R Z7333 u92 92),Z1052⟩,⟨(R u106 Z2170 106),Z5255,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2961,Z6084,Z2961,Z2961⟩⟩,⟨⟨(R Z455 u74 74),Z3874,(R Z6883 u118 118),(R Z455 u74 74)⟩,⟨(R u90 Z1321 90),Z4858,(R (R Z7676 u92 92) u118 118),(R u90 Z1321 90)⟩,⟨Z2329,(R Z5395 u22 22),Z2329,Z2329⟩,⟨(R Z3123 u92 92),(R Z6199 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z671,Z4176,Z7030,Z671⟩,⟨(R u90 Z1532 90),Z4979,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2525 113),Z5630,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6412,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z6615,(R u65 Z118 65)⟩,⟨Z940,Z4496,(R (R Z7225 u82 82) u118 118),Z940⟩,⟨(R u102 Z1955 102),Z5140,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z5982 u92 92),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3726,(R (R Z6746 u74 74) u118 118),(R u102 Z293 102)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z4766,Z7392,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2203,Z5303,Z2203,Z2203⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6107 u74 74),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨Z536,(R Z3986 u22 22),(R Z6909 u82 82),Z536⟩,⟨Z1366,Z4900,Z7718,Z1366⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z5433 u36 36) u100 100),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3175,(R Z6224 u82 82),Z3175,Z3175⟩⟩,⟨⟨Z711,Z4240,(R Z7057 u74 74),Z711⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5006,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),(R (R Z5712 u36 36) u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R Z6464 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z6522,(R u1 Z8 1)⟩,⟨(R u79 Z750 79),(R Z4292 u22 22),(R Z7120 u74 74),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5049,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z5764 u36 36) u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z184,Z3591,Z6670,Z184⟩,⟨(R u24 Z975 24),(R (R Z4568 u36 36) u100 100),(R Z7253 u82 82),(R u24 Z975 24)⟩,⟨(R u104 Z2066 104),(R Z5195 u22 22),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2859,(R Z6023 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z353,Z3769,(R Z6818 u92 92),Z353⟩,⟨(R u24 Z1188 24),(R Z4797 u22 22),Z7611,(R u24 Z1188 24)⟩,⟨Z2252,(R Z5346 u22 22),Z2252,Z2252⟩,⟨(R u127 Z3062 127),(R Z6148 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z586,(R Z4060 u22 22),(R Z6976 u92 92),Z586⟩,⟨Z1447,Z4925,(R Z7764 u118 118),Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5472 u36 36) u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3219,Z6264,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,Z6559,(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R (R Z4329 u36 36) u100 100),(R Z7147 u74 74),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),Z5069,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2682,(R (R Z5787 u36 36) u100 100),Z2682,Z2682⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R Z6695 u118 118),(R u65 Z226 65)⟩,⟨Z1006,Z4648,(R (R Z7281 u82 82) u118 118),Z1006⟩,⟨(R u106 Z2113 106),Z5221,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),Z6063,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3847,Z6857,(R u1 Z411 1)⟩,⟨(R Z1259 u26 26),Z4837,(R Z7652 u92 92),(R Z1259 u26 26)⟩,⟨Z2295,(R Z5369 u22 22),Z2295,Z2295⟩,⟨Z3099,(R Z6172 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z632 15),Z4116,Z7003,(R u15 Z632 15)⟩,⟨Z1495,(R Z4949 u22 22),(R Z7838 u118 118),Z1495⟩,⟨(R u104 Z2497 104),(R (R Z5598 u36 36) u100 100),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u127 Z3255 127),Z6311,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3493,Z6588,(R (R Z87 u74 74) u82 82)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4428,(R Z7183 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1896 u38 38),Z5097,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2717 49),Z5942,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3686,Z6723,(R u102 Z277 102)⟩,⟨Z1059,Z4732,(R Z7339 u92 92),Z1059⟩,⟨(R u106 Z2179 106),Z5264,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6090,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3881,(R Z6891 u74 74),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92),(R (R Z4864 u36 36) u100 100),(R Z7681 u92 92),(R (R u90 (R (R Z1338 u74 74) u82 82) 90) u92 92)⟩,⟨Z2341,(R Z5408 u22 22),Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z6204 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z684,(R Z4189 u22 22),(R (R Z7037 u74 74) u82 82),Z684⟩,⟨(R u90 Z1537 90),Z4986,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2529 113),(R (R Z5653 u36 36) u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z6430,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,Z6620,(R u65 Z129 65)⟩,⟨Z949,(R (R Z4513 u36 36) u100 100),(R (R Z7229 u82 82) u92 92),Z949⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5146,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,Z5991,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3735,(R Z6754 u82 82),(R u15 Z305 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z4771,(R Z7431 u92 92),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2212,Z5309,Z2212,Z2212⟩,⟨Z3018,(R Z6120 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z545 79),Z4004,(R Z6914 u82 82),(R u79 Z545 79)⟩,⟨(R Z1388 u92 92),Z4904,Z7727,(R Z1388 u92 92)⟩,⟨Z2377,Z5443,Z2377,Z2377⟩,⟨Z3185,(R Z6230 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R Z719 u74 74),Z4244,(R Z7067 u74 74),(R Z719 u74 74)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5010,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),(R (R Z5716 u36 36) u100 100),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z6475 u92 92),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,Z6538,(R u1 Z18 1)⟩,⟨(R u79 Z754 79),(R Z4301 u22 22),(R Z7125 u74 74),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5053,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z5775 u36 36) u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3596,Z6676,(R Z192 u100 100)⟩,⟨Z979,(R (R Z4576 u36 36) u100 100),(R Z7260 u82 82),Z979⟩,⟨(R u104 Z2076 104),(R Z5200 u22 22),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u24 Z2872 24),Z6028,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3794,(R Z6824 u92 92),(R u24 Z365 24)⟩,⟨(R u24 Z1192 24),Z4802,(R Z7633 u92 92),(R u24 Z1192 24)⟩,⟨(R Z2265 u42 42),(R Z5350 u22 22),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3073,(R Z6156 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z591,Z4080,(R (R Z6980 u92 92) u118 118),Z591⟩,⟨Z1469,Z4934,Z7772,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5496,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3226,Z6276,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R Z6564 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4340,(R Z7159 u74 74),(R u79 Z786 79)⟩,⟨Z1808,(R Z5073 u22 22),Z1808,Z1808⟩,⟨Z2691,Z5828,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z237 65),Z3645,(R Z6703 u118 118),(R u65 Z237 65)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4684,(R (R Z7285 u82 82) u118 118),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2122,Z5243,Z2122,Z2122⟩,⟨(R u113 Z2943 113),Z6070,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,Z6862,(R u1 Z424 1)⟩,⟨(R u90 Z1265 90),Z4847,(R Z7661 u92 92),(R u90 Z1265 90)⟩,⟨Z2312,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2312,Z2312⟩,⟨Z3109,(R (R Z6186 u82 82) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),(R Z4128 u22 22),Z7012,(R u79 Z647 79)⟩,⟨Z1500,Z4955,(R Z7849 u118 118),Z1500⟩,⟨(R u49 Z2510 49),Z5606,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z6330,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3500,(R Z6595 u118 118),(R u1 Z92 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4456,(R Z7187 u82 82),(R (R Z885 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z5101,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),(R Z5960 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z285,Z3703,(R Z6729 u118 118),Z285⟩,⟨Z1069,Z4747,Z7350,Z1069⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z5271 u36 36) u100 100),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u106 Z2994 106),(R Z6096 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z512,Z3886,(R Z6896 u74 74),Z512⟩,⟨Z1343,Z4879,(R (R Z7685 u92 92) u118 118),Z1343⟩,⟨Z2345,(R Z5412 u22 22),Z2345,Z2345⟩,⟨(R u127 Z3152 127),(R Z6214 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4194,(R (R Z7044 u74 74) u82 82),Z690⟩,⟨Z1541,Z4990,Z1541,Z1541⟩,⟨(R u113 Z2533 113),(R (R Z5669 u36 36) u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3292 127),Z6448,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3553,Z6627,Z158⟩,⟨Z960,Z4540,(R (R Z7234 u82 82) u92 92),Z960⟩,⟨Z1977,(R (R Z5152 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u63 Z2824 63),Z6000,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3745,(R Z6760 u82 82),(R u15 Z318 15)⟩,⟨(R u24 Z1135 24),Z4781,Z7448,(R u24 Z1135 24)⟩,⟨Z2223,(R Z5315 u22 22),Z2223,Z2223⟩,⟨(R u63 Z3030 63),(R Z6125 u74 74),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4012 u36 36) u100 100),Z6921,(R u79 Z556 79)⟩,⟨Z1393,Z4909,Z7736,Z1393⟩,⟨(R u102 Z2382 102),Z5452,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3194,Z6236,Z3194,Z3194⟩⟩,⟨⟨(R Z723 u74 74),(R Z4256 u22 22),(R Z7103 u74 74),(R Z723 u74 74)⟩,⟨(R u24 Z1617 24),(R (R Z5016 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2550 49),Z5739,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,(R Z6482 u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3412,Z6547,(R u65 Z22 65)⟩,⟨(R u15 Z759 15),(R Z4305 u22 22),(R Z7132 u74 74),(R u15 Z759 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5057 u22 22),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z5779 u36 36) u100 100),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3616,(R Z6682 u118 118),(R u1 Z199 1)⟩,⟨(R u24 Z983 24),(R (R Z4582 u36 36) u100 100),(R Z7266 u82 82),(R u24 Z983 24)⟩,⟨Z2096,(R Z5205 u22 22),Z2096,Z2096⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6034 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z380,Z3813,(R Z6828 u92 92),Z380⟩,⟨(R u24 Z1202 24),Z4810,(R Z7643 u92 92),(R u24 Z1202 24)⟩,⟨(R u106 Z2272 106),(R Z5359 u22 22),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3085,(R (R Z6161 u74 74) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z613 u74 74),Z4092,Z6987,(R Z613 u74 74)⟩,⟨Z1479,(R Z4939 u22 22),Z7808,Z1479⟩,⟨Z2467,Z5504,Z2467,Z2467⟩,⟨(R u63 Z3247 63),Z6284,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3463,Z6570,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z4357,(R (R Z7168 u74 74) u118 118),(R u79 Z790 79)⟩,⟨(R Z1815 u100 100),(R Z5083 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2698 u100 100),Z5859,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z247,Z3663,Z6708,Z247⟩,⟨Z1037,Z4696,(R (R Z7290 u82 82) u118 118),Z1037⟩,⟨(R u106 Z2164 106),Z5247,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2953 113),Z6079,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3864,Z6875,(R u65 Z447 65)⟩,⟨Z1273,Z4854,(R (R Z7665 u92 92) u118 118),Z1273⟩,⟨Z2318,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2318,Z2318⟩,⟨(R Z3119 u92 92),(R Z6194 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4152 u36 36) u100 100),(R Z7025 u118 118),(R u79 Z658 79)⟩,⟨Z1516,Z4962,Z1516,Z1516⟩,⟨(R u49 Z2515 49),(R (R Z5613 u36 36) u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6340,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3517,Z6610,(R u1 Z104 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z4475 u36 36) u100 100),(R Z7198 u82 82),(R (R Z889 u22 22) u26 26)⟩,⟨Z1923,Z5125,Z1923,Z1923⟩,⟨(R Z2750 u118 118),Z5972,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u102 Z289 102),Z3719,(R Z6737 u74 74),(R u102 Z289 102)⟩,⟨Z1074,(R (R Z4758 u36 36) u100 100),Z7374,Z1074⟩,⟨Z2191,(R (R Z5276 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u106 Z3003 106),(R (R Z6102 u74 74) u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z519 15),Z3958,(R Z6901 u82 82),(R u15 Z519 15)⟩,⟨Z1355,Z4894,Z7692,Z1355⟩,⟨Z2352,(R Z5416 u22 22),Z2352,Z2352⟩,⟨(R u127 Z3163 127),(R Z6219 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,(R (R Z4213 u36 36) u100 100),(R (R Z7049 u74 74) u82 82),Z694⟩,⟨Z1546,Z5000,Z1546,Z1546⟩,⟨(R u113 Z2537 113),Z5705,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),(R Z6458 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3560,Z6658,(R Z166 u36 36)⟩,⟨Z966,Z4545,(R Z7238 u82 82),Z966⟩,⟨(R Z2002 u40 40),(R (R Z5156 u36 36) u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z6010,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3758,(R Z6767 u92 92),(R u79 Z334 79)⟩,⟨Z1167,(R Z4786 u22 22),Z7478,Z1167⟩,⟨Z2236,(R Z5323 u22 22),Z2236,Z2236⟩,⟨Z3042,(R Z6132 u74 74),Z3042,Z3042⟩⟩,⟨⟨Z568,Z4036,Z6940,Z568⟩,⟨Z1402,Z4916,Z7744,Z1402⟩,⟨(R u102 Z2388 102),Z5460,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3200,(R Z6248 u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4268 u22 22),(R (R Z7112 u74 74) u92 92),(R u79 Z742 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5020 u36 36) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2575 113),Z5747,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R (R Z6487 u92 92) u118 118),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z6496,(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4275 u22 22) u36 36) u100 100),(R (R Z7117 u74 74) u92 92),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5045,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z5752,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z178,Z3579,Z6664,Z178⟩,⟨Z972,(R (R Z4560 u36 36) u100 100),(R Z7249 u82 82),Z972⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5187,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2850 127),Z6018,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3763,(R Z6806 u92 92),(R u79 Z344 79)⟩,⟨(R Z1180 u88 88),(R Z4793 u22 22),(R Z7577 u92 92),(R Z1180 u88 88)⟩,⟨Z2242,(R Z5341 u22 22),Z2242,Z2242⟩,⟨(R u127 Z3056 127),(R Z6139 u74 74),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z583,(R Z4057 u22 22),(R Z6972 u92 92),Z583⟩,⟨Z1413,(R Z4921 u22 22),Z7760,Z1413⟩,⟨Z2401,(R (R Z5469 u36 36) u100 100),Z2401,Z2401⟩,⟨Z3213,Z6260,Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3428,Z6555,(R u65 Z27 65)⟩,⟨(R u15 Z764 15),Z4320,(R Z7141 u74 74),(R u15 Z764 15)⟩,⟨Z1782,(R (R Z5063 u36 36) u100 100),Z1782,Z1782⟩,⟨(R Z2671 u36 36),(R (R Z5784 u36 36) u100 100),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,Z6691,(R u1 Z213 1)⟩,⟨(R u24 Z988 24),Z4636,(R Z7271 u82 82),(R u24 Z988 24)⟩,⟨(R Z2108 u42 42),Z5211,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6054 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z3830,Z6844,(R Z400 u88 88)⟩,⟨Z1235,Z4834,(R Z7649 u92 92),Z1235⟩,⟨(R u106 Z2284 106),(R Z5365 u22 22),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3092,(R Z6168 u74 74),Z3092,Z3092⟩⟩,⟨⟨Z618,Z4108,Z6996,Z618⟩,⟨Z1490,(R Z4946 u22 22),Z7814,Z1490⟩,⟨(R Z2478 u40 40),Z5595,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),Z6291,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,Z6583,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4364,(R Z7177 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1892 u38 38),Z5089,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),(R Z5882 u74 74),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3680,Z6715,(R (R Z272 u22 22) u38 38)⟩,⟨Z1053,Z4720,(R Z7334 u92 92),Z1053⟩,⟨(R u106 Z2173 106),Z5256,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z2965,Z6086,Z2965,Z2965⟩⟩,⟨⟨Z460,Z3875,(R (R Z6884 u74 74) u82 82),Z460⟩,⟨(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92),(R (R Z4860 u36 36) u100 100),(R Z7678 u92 92),(R (R u90 (R (R Z1335 u74 74) u82 82) 90) u92 92)⟩,⟨Z2331,(R Z5404 u22 22),Z2331,Z2331⟩,⟨Z3124,(R Z6200 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z677,Z4180,Z7031,Z677⟩,⟨(R u90 Z1533 90),Z4980,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2526 113),Z5648,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6416,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z6616,(R u65 Z126 65)⟩,⟨Z941,Z4500,(R Z7226 u82 82),Z941⟩,⟨(R u102 Z1957 102),Z5143,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5983 u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z294,Z3729,(R Z6747 u74 74),Z294⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z4767,(R Z7395 u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2204,Z5306,Z2204,Z2204⟩,⟨(R u90 Z3009 90),(R Z6108 u74 74),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3988 u22 22),(R Z6911 u82 82),(R u79 Z539 79)⟩,⟨Z1367,Z4901,Z7719,Z1367⟩,⟨(R (R Z2373 u38 38) u42 42),Z5439,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3177,(R (R Z6226 u82 82) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z713,Z4241,(R Z7060 u74 74),Z713⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5007,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),(R (R Z5713 u36 36) u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,(R Z6471 u92 92),Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z6534,(R u1 Z9 1)⟩,⟨(R u79 Z751 79),(R Z4296 u22 22),(R Z7122 u74 74),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5050,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),(R (R Z5765 u36 36) u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3593,Z6672,(R Z189 u100 100)⟩,⟨(R u24 Z976 24),(R (R Z4571 u36 36) u100 100),(R Z7254 u82 82),(R u24 Z976 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5196 u22 22),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u24 Z2863 24),(R Z6024 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u24 Z356 24),Z3771,(R Z6819 u92 92),(R u24 Z356 24)⟩,⟨(R u24 Z1189 24),(R Z4798 u22 22),Z7629,(R u24 Z1189 24)⟩,⟨Z2261,(R Z5347 u22 22),Z2261,Z2261⟩,⟨(R u127 Z3063 127),(R Z6150 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z587,Z4064,(R Z6977 u92 92),Z587⟩,⟨Z1452,Z4926,(R Z7766 u118 118),Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5484,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3222,Z6270,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z6560,(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R (R Z4330 u36 36) u100 100),(R Z7148 u74 74),(R u15 Z768 15)⟩,⟨(R Z1788 u36 36),Z5070,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2684,(R (R Z5788 u36 36) u100 100),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R Z6696 u118 118),(R u65 Z227 65)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4676,(R Z7282 u82 82),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2115 106),Z5235,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),Z6064,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,Z6858,(R u1 Z414 1)⟩,⟨(R Z1260 u26 26),Z4838,(R Z7655 u92 92),(R Z1260 u26 26)⟩,⟨Z2300,(R Z5370 u22 22),Z2300,Z2300⟩,⟨Z3100,(R Z6174 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z634 15),Z4120,Z7004,(R u15 Z634 15)⟩,⟨Z1496,(R Z4950 u22 22),Z7843,Z1496⟩,⟨(R u104 Z2498 104),Z5600,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u127 Z3256 127),Z6312,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z6590,Z88⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4432 u36 36) u100 100),(R Z7184 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1897,Z5098,Z1897,Z1897⟩,⟨(R u49 Z2718 49),Z5943,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z281,Z3688,Z6725,Z281⟩,⟨Z1063,(R Z4735 u22 22),(R Z7340 u92 92),Z1063⟩,⟨(R u106 Z2183 106),Z5265,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6092,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3882,(R Z6892 u74 74),(R (R Z483 u26 26) u42 42)⟩,⟨(R u90 (R (R Z1339 u74 74) u82 82) 90),(R (R Z4865 u36 36) u100 100),(R Z7682 u92 92),(R u90 (R (R Z1339 u74 74) u82 82) 90)⟩,⟨Z2342,(R Z5409 u22 22),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6210 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z686,(R Z4190 u22 22),(R (R (R Z7041 u74 74) u82 82) u92 92),Z686⟩,⟨(R u90 Z1538 90),Z4987,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2530 113),Z5660,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6436,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R Z6622 u118 118),(R u65 Z130 65)⟩,⟨Z950,(R (R Z4514 u36 36) u100 100),(R (R Z7230 u82 82) u92 92),Z950⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5147,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2814 63),Z5992,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3737,(R Z6756 u82 82),(R u15 Z308 15)⟩,⟨Z1129,Z4773,(R (R Z7432 u92 92) u118 118),Z1129⟩,⟨Z2214,Z5311,Z2214,Z2214⟩,⟨(R u63 Z3023 63),(R (R Z6122 u74 74) u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4006,(R (R Z6915 u82 82) u118 118),(R u79 Z550 79)⟩,⟨(R Z1389 u92 92),(R Z4905 u22 22),(R Z7728 u118 118),(R Z1389 u92 92)⟩,⟨Z2378,(R (R Z5444 u36 36) u100 100),Z2378,Z2378⟩,⟨Z3188,(R Z6231 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R Z720 u74 74),Z4250,(R Z7071 u74 74),(R Z720 u74 74)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5011,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z5728,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R Z6476 u92 92),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z6539,(R u65 Z19 65)⟩,⟨(R u79 Z755 79),(R Z4302 u22 22),(R (R Z7126 u74 74) u118 118),(R u79 Z755 79)⟩,⟨Z1712,Z5054,Z1712,Z1712⟩,⟨(R u113 Z2633 113),(R (R Z5776 u36 36) u100 100),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3613,Z6678,(R Z193 u100 100)⟩,⟨Z980,(R (R Z4577 u36 36) u100 100),(R Z7261 u82 82),Z980⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5202 u22 22),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u24 Z2874 24),(R Z6030 u74 74),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u24 Z367 24),Z3799,(R Z6825 u92 92),(R u24 Z367 24)⟩,⟨(R u24 Z1199 24),(R (R Z4803 u36 36) u100 100),(R Z7639 u92 92),(R u24 Z1199 24)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5351 u22 22),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3074,(R Z6158 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z600,(R (R Z4081 u36 36) u100 100),(R Z6981 u92 92),Z600⟩,⟨Z1470,Z4935,Z7783,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5497,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3227 u118 118),Z6278,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,Z6566,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4348,(R (R Z7161 u74 74) u118 118),(R u79 Z787 79)⟩,⟨(R Z1812 u100 100),(R Z5075 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z5853,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R Z6704 u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4686,(R Z7286 u82 82),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2128,Z5244,Z2128,Z2128⟩,⟨(R u113 Z2946 113),Z6071,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R Z6872 u118 118),(R u1 Z426 1)⟩,⟨(R u90 Z1267 90),Z4848,(R Z7662 u92 92),(R u90 Z1267 90)⟩,⟨Z2313,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2313,Z2313⟩,⟨Z3111,(R (R Z6187 u82 82) u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z648 79),Z4132,(R Z7014 u118 118),(R u79 Z648 79)⟩,⟨Z1503,(R (R Z4956 u36 36) u100 100),(R Z7851 u118 118),Z1503⟩,⟨(R u49 Z2511 49),Z5607,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),Z6332,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3501,Z6599,(R u1 Z100 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4460,(R (R Z7190 u82 82) u92 92),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1907 102),Z5115,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2743 113),(R Z5962 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3704,Z6730,(R u102 Z286 102)⟩,⟨Z1070,Z4751,Z7354,Z1070⟩,⟨(R u106 (R Z2187 u74 74) 106),(R (R Z5273 u36 36) u100 100),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u90 Z2995 90),Z6098,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z513 15),Z3902,(R Z6897 u74 74),(R u15 Z513 15)⟩,⟨Z1345,Z4881,(R Z7686 u92 92),Z1345⟩,⟨Z2347,(R Z5413 u22 22),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z6215 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4196,(R (R Z7045 u74 74) u82 82),Z691⟩,⟨(R u90 Z1543 90),Z4991,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u113 Z2534 113),(R (R Z5670 u36 36) u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3293 127),(R Z6454 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z162,Z3555,Z6628,Z162⟩,⟨Z961,Z4541,(R (R Z7235 u82 82) u92 92),Z961⟩,⟨Z1989,(R (R Z5153 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u63 Z2826 63),Z6006,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3746,(R Z6761 u82 82),(R u15 Z320 15)⟩,⟨(R u24 Z1136 24),Z4782,Z7449,(R u24 Z1136 24)⟩,⟨Z2224,(R Z5316 u22 22),Z2224,Z2224⟩,⟨(R u63 Z3035 63),(R Z6128 u74 74),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4020,Z6926,(R u79 Z557 79)⟩,⟨Z1399,Z4910,(R Z7739 u118 118),Z1399⟩,⟨(R u102 Z2383 102),(R (R Z5454 u36 36) u100 100),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3195,Z6242,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z731 15),(R Z4261 u22 22),(R (R Z7107 u74 74) u92 92),(R u15 Z731 15)⟩,⟨(R u24 Z1623 24),(R (R Z5017 u36 36) u100 100),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2551 49),Z5740,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,(R Z6483 u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,Z6548,(R u65 Z23 65)⟩,⟨(R u15 Z760 15),(R Z4306 u22 22),(R Z7133 u74 74),(R u15 Z760 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5058,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2647,(R (R Z5780 u36 36) u100 100),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3618,(R Z6683 u118 118),(R u1 Z200 1)⟩,⟨Z984,(R (R Z4584 u36 36) u100 100),(R Z7267 u82 82),Z984⟩,⟨Z2102,(R Z5206 u22 22),Z2102,Z2102⟩,⟨Z2912,(R Z6035 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u104 Z386 104),Z3814,Z6829,(R u104 Z386 104)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z4811,(R Z7644 u92 92),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2275,(R Z5360 u22 22),Z2275,Z2275⟩,⟨Z3086,(R (R Z6162 u74 74) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z614 u74 74) u92 92),Z4098,Z6988,(R (R Z614 u74 74) u92 92)⟩,⟨Z1480,(R Z4940 u22 22),(R Z7810 u118 118),Z1480⟩,⟨Z2470,Z5506,Z2470,Z2470⟩,⟨(R u127 Z3248 127),(R Z6286 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3464,Z6571,(R u1 Z41 1)⟩,⟨(R u79 Z791 79),Z4359,(R Z7169 u74 74),(R u79 Z791 79)⟩,⟨Z1817,(R Z5084 u22 22),Z1817,Z1817⟩,⟨(R Z2699 u100 100),Z5860,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R Z268 u22 22),Z3665,(R Z6711 u118 118),(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),Z4704,(R (R Z7292 u82 82) u118 118),(R Z1046 u22 22)⟩,⟨(R u106 Z2165 106),(R (R Z5248 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u113 Z2955 113),Z6080,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R Z6876 u118 118),(R u65 Z449 65)⟩,⟨Z1277,Z4855,(R Z7666 u92 92),Z1277⟩,⟨Z2319,(R (R (R Z5380 u22 22) u36 36) u100 100),Z2319,Z2319⟩,⟨(R Z3120 u92 92),(R Z6195 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z659 79),Z4160,Z7026,(R u79 Z659 79)⟩,⟨(R u90 Z1527 90),Z4963,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2518 49),(R (R Z5614 u36 36) u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6348,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z6611,(R u65 Z115 65)⟩,⟨Z917,(R (R Z4476 u36 36) u100 100),(R Z7199 u82 82),Z917⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5128 u36 36) u100 100),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2764,Z5978,Z2764,Z2764⟩⟩,⟨⟨Z290,Z3722,(R Z6738 u74 74),Z290⟩,⟨Z1075,Z4763,Z7384,Z1075⟩,⟨Z2197,Z5299,Z2197,Z2197⟩,⟨(R u90 Z3004 90),(R (R Z6103 u74 74) u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z524 15),Z3966,(R (R Z6905 u82 82) u92 92),(R u15 Z524 15)⟩,⟨Z1361,Z4897,Z7693,Z1361⟩,⟨Z2358,(R Z5417 u22 22),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R Z6220 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,(R (R Z4214 u36 36) u100 100),(R (R (R Z7051 u74 74) u82 82) u118 118),Z695⟩,⟨Z1550,Z5001,Z1550,Z1550⟩,⟨(R u113 Z2538 113),Z5707,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z6459 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3561,Z6659,(R Z167 u36 36)⟩,⟨Z967,Z4547,(R Z7243 u82 82),Z967⟩,⟨(R u104 Z2004 104),Z5166,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z6012,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3759,Z6769,(R u79 Z335 79)⟩,⟨Z1168,(R Z4787 u22 22),Z7479,Z1168⟩,⟨Z2237,(R Z5324 u22 22),Z2237,Z2237⟩,⟨(R u127 Z3045 127),(R Z6134 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z577,Z4040,Z6945,Z577⟩,⟨Z1403,Z4917,(R Z7746 u118 118),Z1403⟩,⟨(R u102 Z2389 102),Z5461,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3201,Z6250,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),(R Z4270 u22 22),(R (R Z7113 u74 74) u92 92),(R u79 Z743 79)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5034,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5748,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3351,(R (R Z6488 u92 92) u118 118),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z6512,(R u1 Z5 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4276 u22 22) u36 36) u100 100),(R Z7118 u74 74),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z5762 u36 36) u100 100),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z179,Z3585,(R Z6667 u118 118),Z179⟩,⟨Z973,(R (R Z4565 u36 36) u100 100),(R Z7251 u82 82),Z973⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5190,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2852 127),Z6019,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3764,Z6808,(R u79 Z346 79)⟩,⟨Z1181,(R Z4795 u22 22),(R Z7595 u118 118),Z1181⟩,⟨Z2248,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2248,Z2248⟩,⟨(R u127 Z3057 127),(R Z6140 u74 74),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z584,(R Z4058 u22 22),(R Z6973 u92 92),Z584⟩,⟨Z1414,Z4922,(R Z7761 u118 118),Z1414⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5470 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3215,Z6262,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,Z6556,(R u65 Z28 65)⟩,⟨(R u15 Z765 15),Z4324,(R (R Z7143 u74 74) u118 118),(R u15 Z765 15)⟩,⟨Z1783,Z5067,Z1783,Z1783⟩,⟨Z2678,(R (R Z5785 u36 36) u100 100),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z6692,(R u65 Z221 65)⟩,⟨(R u24 Z989 24),Z4640,(R Z7278 u82 82),(R u24 Z989 24)⟩,⟨(R u106 Z2110 106),(R (R Z5212 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2926 49),(R Z6056 u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z3835,(R Z6846 u118 118),Z406⟩,⟨(R Z1256 u26 26),Z4835,(R (R Z7650 u92 92) u118 118),(R Z1256 u26 26)⟩,⟨Z2287,(R Z5367 u22 22),Z2287,Z2287⟩,⟨Z3094,(R Z6170 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),Z4112,Z6998,(R u15 Z621 15)⟩,⟨Z1491,(R Z4947 u22 22),Z7833,Z1491⟩,⟨(R Z2479 u40 40),Z5596,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z6292,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3489,Z6584,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4368,(R Z7178 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1893 u38 38),Z5091,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),Z5890,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3682,Z6716,(R (R Z273 u22 22) u38 38)⟩,⟨Z1057,Z4724,(R Z7335 u92 92),Z1057⟩,⟨(R u106 Z2174 106),Z5257,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2966,Z6087,Z2966,Z2966⟩⟩,⟨⟨Z470,Z3879,(R (R Z6889 u74 74) u92 92),Z470⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4862 u36 36) u100 100),(R Z7679 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2338,(R Z5406 u22 22),Z2338,Z2338⟩,⟨(R u63 Z3125 63),(R Z6202 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z678,Z4184,(R Z7032 u118 118),Z678⟩,⟨Z1534,(R (R Z4981 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2527 113),Z5650,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z6426,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,Z6618,(R u65 Z127 65)⟩,⟨Z943,Z4504,(R (R Z7227 u82 82) u92 92),Z943⟩,⟨(R u102 Z1959 102),Z5144,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z5984 u92 92),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3730,(R Z6748 u82 82),Z300⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4768 u22 22),(R Z7424 u92 92),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2209,Z5307,Z2209,Z2209⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6112 u74 74),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R Z6912 u82 82),(R u79 Z543 79)⟩,⟨Z1381,Z4902,Z7723,Z1381⟩,⟨(R u106 Z2375 106),Z5440,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3183,(R (R Z6227 u82 82) u118 118),Z3183,Z3183⟩⟩,⟨⟨Z717,Z4242,(R Z7064 u74 74),Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5008,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),(R (R Z5714 u36 36) u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R Z6472 u92 92),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3376,Z6535,(R u1 Z12 1)⟩,⟨(R u79 Z752 79),(R Z4298 u22 22),(R Z7123 u74 74),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5051,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z5766 u36 36) u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3594,Z6674,(R Z190 u100 100)⟩,⟨(R u24 Z977 24),(R (R Z4572 u36 36) u100 100),(R (R Z7255 u82 82) u118 118),(R u24 Z977 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5197 u22 22),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u24 Z2866 24),Z6026,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u24 Z359 24),Z3773,(R Z6821 u92 92),(R u24 Z359 24)⟩,⟨(R u24 Z1190 24),Z4800,Z7631,(R u24 Z1190 24)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5348 u22 22),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3068,(R Z6152 u74 74),Z3068,Z3068⟩⟩,⟨⟨Z588,Z4072,(R Z6978 u92 92),Z588⟩,⟨Z1456,(R (R Z4927 u36 36) u100 100),Z7767,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5486,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3224 u118 118),Z6272,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R Z6562 u118 118),(R u65 Z34 65)⟩,⟨Z784,(R (R Z4331 u36 36) u100 100),(R (R Z7150 u74 74) u118 118),Z784⟩,⟨(R Z1789 u36 36),Z5071,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2686,Z5824,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z6699,(R u65 Z232 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4678,(R Z7283 u82 82),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2116 106),Z5236,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2935,Z6066,Z2935,Z2935⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z6859,(R u1 Z415 1)⟩,⟨(R u90 Z1262 90),(R (R Z4839 u36 36) u100 100),(R Z7656 u92 92),(R u90 Z1262 90)⟩,⟨Z2303,(R Z5371 u22 22),Z2303,Z2303⟩,⟨Z3105,(R Z6182 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z645 79),Z4124,Z7010,(R u79 Z645 79)⟩,⟨Z1497,(R Z4951 u22 22),(R Z7844 u118 118),Z1497⟩,⟨Z2503,Z5604,Z2503,Z2503⟩,⟨(R u127 Z3257 127),Z6314,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z6591,(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4440,(R Z7185 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1899 102),Z5099,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),(R Z5958 u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3697,Z6726,(R u102 Z282 102)⟩,⟨Z1064,Z4740,(R (R Z7341 u92 92) u118 118),Z1064⟩,⟨(R u106 (R Z2184 u74 74) 106),Z5266,(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6094 u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3883,(R Z6893 u74 74),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92),(R (R Z4866 u36 36) u100 100),(R (R Z7683 u92 92) u118 118),(R (R u90 (R (R Z1340 u74 74) u82 82) 90) u92 92)⟩,⟨Z2343,(R Z5410 u22 22),Z2343,Z2343⟩,⟨(R u63 Z3140 63),(R Z6211 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,(R Z4191 u22 22),(R (R Z7042 u74 74) u82 82),Z688⟩,⟨(R u90 Z1539 90),Z4988,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2531 113),Z5661,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6438,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3550,(R Z6623 u118 118),Z139⟩,⟨Z951,(R (R Z4515 u36 36) u100 100),(R (R Z7232 u82 82) u92 92),Z951⟩,⟨(R u102 Z1968 102),(R (R Z5149 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),Z5996,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3741,(R Z6758 u82 82),(R u15 Z309 15)⟩,⟨(R u24 Z1130 24),(R (R Z4774 u36 36) u100 100),Z7445,(R u24 Z1130 24)⟩,⟨Z2217,Z5312,Z2217,Z2217⟩,⟨(R u63 Z3024 63),(R (R Z6123 u74 74) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4008,(R Z6916 u82 82),(R u79 Z551 79)⟩,⟨(R Z1390 u92 92),Z4906,(R Z7730 u118 118),(R Z1390 u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5450,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3189,(R Z6232 u82 82),Z3189,Z3189⟩⟩,⟨⟨Z721,(R Z4254 u22 22),(R Z7072 u74 74),Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5013 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),Z5730,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3322,(R Z6479 u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z6540,(R u65 Z20 65)⟩,⟨(R u79 Z757 79),(R Z4303 u22 22),(R Z7128 u74 74),(R u79 Z757 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5055,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z5777 u36 36) u100 100),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3614,Z6679,Z194⟩,⟨(R u24 Z981 24),(R (R Z4579 u36 36) u100 100),(R (R Z7263 u82 82) u118 118),(R u24 Z981 24)⟩,⟨Z2083,(R Z5203 u22 22),Z2083,Z2083⟩,⟨(R u104 Z2891 104),(R Z6031 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u24 Z370 24),Z3810,(R Z6826 u92 92),(R u24 Z370 24)⟩,⟨(R u24 Z1200 24),Z4807,(R Z7640 u92 92),(R u24 Z1200 24)⟩,⟨(R u106 Z2269 106),(R Z5352 u22 22),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3075,(R Z6159 u74 74),Z3075,Z3075⟩⟩,⟨⟨Z609,(R (R Z4082 u36 36) u100 100),Z6982,Z609⟩,⟨Z1471,Z4936,(R Z7792 u118 118),Z1471⟩,⟨Z2454,Z5499,Z2454,Z2454⟩,⟨(R Z3228 u118 118),Z6279,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z6567,(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4352,(R Z7163 u74 74),(R u79 Z788 79)⟩,⟨(R Z1813 u100 100),(R Z5077 u22 22),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2696 u100 100),Z5856,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,Z6706,(R u65 Z239 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4688,(R Z7287 u82 82),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2135,Z5245,Z2135,Z2135⟩,⟨(R u113 Z2947 113),Z6077,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z429,Z3861,Z6873,Z429⟩,⟨(R u90 Z1268 90),(R (R Z4849 u36 36) u100 100),(R Z7663 u92 92),(R u90 Z1268 90)⟩,⟨Z2315,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2315,Z2315⟩,⟨Z3114,(R (R Z6188 u82 82) u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z656 79),Z4140,Z7015,(R u79 Z656 79)⟩,⟨Z1504,Z4958,(R Z7852 u118 118),Z1504⟩,⟨(R u49 Z2513 49),(R (R Z5609 u36 36) u100 100),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3261 127),Z6336,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,Z6600,(R u1 Z102 1)⟩,⟨(R Z887 u22 22),Z4464,(R Z7192 u82 82),(R Z887 u22 22)⟩,⟨Z1911,Z5116,Z1911,Z1911⟩,⟨(R u113 Z2744 113),(R Z5963 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z287,Z3706,(R (R Z6731 u74 74) u82 82),Z287⟩,⟨Z1071,(R Z4752 u22 22),Z7357,Z1071⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z5274 u36 36) u100 100),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u90 Z2998 90),Z6099,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z517 15),(R Z3910 u22 22),(R (R Z6899 u74 74) u118 118),(R u15 Z517 15)⟩,⟨Z1349,Z4882,(R (R Z7687 u92 92) u118 118),Z1349⟩,⟨Z2348,(R Z5414 u22 22),Z2348,Z2348⟩,⟨(R u127 Z3154 127),(R Z6216 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,Z4208,(R (R Z7047 u74 74) u82 82),Z692⟩,⟨(R u90 Z1544 90),(R (R Z4992 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2535 113),(R (R Z5671 u36 36) u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),(R Z6455 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3557,Z6654,(R Z164 u36 36)⟩,⟨Z964,Z4543,(R (R (R Z7236 u82 82) u92 92) u118 118),Z964⟩,⟨Z1990,(R (R Z5154 u36 36) u100 100),Z1990,Z1990⟩,⟨(R u127 Z2834 127),Z6007,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3749,(R (R Z6762 u82 82) u118 118),(R u79 Z328 79)⟩,⟨Z1148,Z4783,Z7464,Z1148⟩,⟨Z2225,(R (R (R Z5317 u22 22) u36 36) u100 100),Z2225,Z2225⟩,⟨(R u63 Z3036 63),(R Z6130 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z562,Z4028,Z6929,Z562⟩,⟨Z1400,(R (R Z4911 u36 36) u100 100),Z7742,Z1400⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5456,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3197,Z6244,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),(R Z4263 u22 22),(R (R Z7108 u74 74) u92 92),(R u15 Z735 15)⟩,⟨Z1629,(R (R Z5018 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2569 113),Z5741,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3326,(R Z6484 u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3417,Z6551,(R u65 Z24 65)⟩,⟨(R u15 Z761 15),(R Z4307 u22 22),(R (R Z7135 u74 74) u118 118),(R u15 Z761 15)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5060,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2658,(R (R Z5781 u36 36) u100 100),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3619,(R Z6684 u118 118),(R u1 Z201 1)⟩,⟨Z985,(R (R Z4588 u36 36) u100 100),(R Z7268 u82 82),Z985⟩,⟨(R Z2104 u42 42),(R Z5207 u22 22),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2914 49),(R Z6036 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z390,Z3816,Z6840,Z390⟩,⟨(R u24 (R Z1204 u22 22) 24),Z4812,(R Z7646 u92 92),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2278,(R Z5361 u22 22),Z2278,Z2278⟩,⟨Z3087,(R (R Z6163 u74 74) u118 118),Z3087,Z3087⟩⟩,⟨⟨(R (R Z615 u74 74) u92 92),Z4100,Z6989,(R (R Z615 u74 74) u92 92)⟩,⟨Z1481,(R Z4941 u22 22),Z7811,Z1481⟩,⟨(R Z2475 u40 40),Z5508,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6287 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3465,Z6572,(R u1 Z42 1)⟩,⟨(R u79 Z792 79),Z4360,(R Z7171 u74 74),(R u79 Z792 79)⟩,⟨Z1871,(R Z5085 u22 22),Z1871,Z1871⟩,⟨Z2700,Z5869,Z2700,Z2700⟩⟩,⟨⟨(R Z269 u38 38),Z3666,(R Z6712 u118 118),(R Z269 u38 38)⟩,⟨(R Z1048 u22 22),Z4708,Z7331,(R Z1048 u22 22)⟩,⟨(R u106 Z2167 106),Z5253,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2956 113),Z6081,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3868,(R Z6879 u118 118),(R u65 Z450 65)⟩,⟨Z1280,Z4856,(R Z7673 u92 92),Z1280⟩,⟨Z2326,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2326,Z2326⟩,⟨(R Z3121 u92 92),(R Z6196 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u79 Z660 79),Z4168,Z7027,(R u79 Z660 79)⟩,⟨Z1528,Z4964,Z1528,Z1528⟩,⟨(R u49 Z2520 49),(R (R Z5615 u36 36) u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3266 63),(R Z6404 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z6612,(R u65 Z116 65)⟩,⟨Z922,Z4484,(R (R Z7215 u82 82) u92 92),Z922⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5136,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R Z2774 u38 38),Z5979,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3724,(R Z6740 u74 74),(R u102 Z291 102)⟩,⟨Z1110,Z4764,Z7387,Z1110⟩,⟨Z2198,Z5300,Z2198,Z2198⟩,⟨(R u106 Z3005 106),(R (R Z6104 u74 74) u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z525 15),Z3980,(R Z6906 u82 82),(R u15 Z525 15)⟩,⟨Z1363,Z4898,Z7708,Z1363⟩,⟨Z2364,Z5431,Z2364,Z2364⟩,⟨(R u127 Z3165 127),(R Z6222 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z705,(R (R Z4216 u36 36) u100 100),(R (R Z7052 u74 74) u82 82),Z705⟩,⟨Z1553,(R (R Z5002 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R (R Z5709 u36 36) u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3298 127),(R Z6460 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z172,Z3572,Z6660,Z172⟩,⟨Z969,Z4548,(R Z7245 u82 82),Z969⟩,⟨(R u104 Z2009 104),Z5178,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2846 127),Z6014,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3760,Z6776,(R u79 Z340 79)⟩,⟨(R Z1176 u88 88),(R Z4788 u22 22),(R Z7568 u92 92),(R Z1176 u88 88)⟩,⟨Z2238,(R Z5325 u22 22),Z2238,Z2238⟩,⟨(R u127 Z3049 127),(R Z6135 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z579,Z4044,(R Z6959 u92 92),Z579⟩,⟨Z1404,Z4918,Z7747,Z1404⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5462,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3203,Z6254,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4272 u22 22),(R (R Z7114 u74 74) u92 92),(R u79 Z744 79)⟩,⟨(R Z1656 u88 88),Z5042,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2594,Z5749,Z2594,Z2594⟩,⟨Z3352,(R Z6492 u92 92),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3372,Z6514,(R u1 Z7 1)⟩,⟨(R u79 Z749 79),(R Z4284 u22 22),(R Z7119 u74 74),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5047,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z5763 u36 36) u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z181,Z3589,(R Z6668 u118 118),Z181⟩,⟨Z974,(R (R Z4566 u36 36) u100 100),(R Z7252 u82 82),Z974⟩,⟨(R u104 Z2065 104),(R Z5193 u22 22),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2855,(R Z6022 u118 118),Z2855,Z2855⟩⟩,⟨⟨Z349,Z3765,Z6817,Z349⟩,⟨(R u24 Z1187 24),(R Z4796 u22 22),Z7596,(R u24 Z1187 24)⟩,⟨Z2249,(R Z5344 u22 22),Z2249,Z2249⟩,⟨(R u127 Z3061 127),(R Z6147 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,(R Z4059 u22 22),(R Z6974 u92 92),Z585⟩,⟨(R Z1416 u26 26),Z4924,Z7762,(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5471 u36 36) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3216,Z6263,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z6558,(R u65 Z30 65)⟩,⟨(R u15 Z766 15),Z4328,(R Z7146 u74 74),(R u15 Z766 15)⟩,⟨(R Z1786 u36 36),Z5068,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2680,(R (R Z5786 u36 36) u100 100),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R Z6694 u118 118),(R u65 Z225 65)⟩,⟨Z990,Z4644,(R Z7279 u82 82),Z990⟩,⟨(R u106 Z2112 106),Z5219,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2929 49),Z6062,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3842,Z6847,(R u1 Z408 1)⟩,⟨(R Z1257 u26 26),Z4836,(R Z7651 u92 92),(R Z1257 u26 26)⟩,⟨(R Z2293 u100 100),(R Z5368 u22 22),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3096,(R Z6171 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z622 15),Z4114,(R Z6999 u118 118),(R u15 Z622 15)⟩,⟨Z1494,(R Z4948 u22 22),(R Z7835 u118 118),Z1494⟩,⟨(R u104 Z2491 104),Z5597,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R u127 Z3254 127),Z6310,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z6587,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4424,(R Z7180 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5092 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2712 49),Z5930,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z276,Z3684,(R Z6719 u92 92),Z276⟩,⟨Z1058,Z4728,(R Z7338 u92 92),Z1058⟩,⟨(R u106 Z2176 106),(R (R Z5258 u36 36) u100 100),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2986 u42 42),Z6088,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z3880,(R Z6890 u74 74),(R Z481 u42 42)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u92 92),(R (R Z4863 u36 36) u100 100),(R (R Z7680 u92 92) u118 118),(R (R u90 (R Z1337 u74 74) 90) u92 92)⟩,⟨Z2339,(R Z5407 u22 22),Z2339,Z2339⟩,⟨(R u63 Z3126 63),(R Z6203 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z680,Z4188,(R Z7036 u118 118),Z680⟩,⟨Z1535,Z4983,Z1535,Z1535⟩,⟨(R u113 Z2528 113),Z5652,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6428,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,Z6619,(R u65 Z128 65)⟩,⟨Z948,Z4512,(R (R Z7228 u82 82) u92 92),Z948⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5145,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5990,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3733,(R (R Z6752 u82 82) u92 92),(R u15 Z302 15)⟩,⟨(R (R Z1127 u82 82) u118 118),Z4769,(R Z7429 u92 92),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2210,Z5308,Z2210,Z2210⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6119 u74 74),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u79 Z544 79),Z4000,(R Z6913 u82 82),(R u79 Z544 79)⟩,⟨Z1382,Z4903,(R Z7725 u118 118),Z1382⟩,⟨(R u102 Z2376 102),Z5442,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3184,(R (R Z6228 u82 82) u118 118),Z3184,Z3184⟩⟩,⟨⟨(R Z718 u74 74),Z4243,(R (R Z7066 u74 74) u118 118),(R Z718 u74 74)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5009,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z5715 u36 36) u100 100),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R Z6474 u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,Z6536,(R u1 Z15 1)⟩,⟨(R u79 Z753 79),(R Z4300 u22 22),(R Z7124 u74 74),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5052,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z5774 u36 36) u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3595,Z6675,(R Z191 u100 100)⟩,⟨Z978,(R (R Z4574 u36 36) u100 100),(R Z7256 u82 82),Z978⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2870,Z6027,Z2870,Z2870⟩⟩,⟨⟨Z364,Z3774,(R Z6823 u92 92),Z364⟩,⟨(R u24 Z1191 24),Z4801,(R Z7632 u118 118),(R u24 Z1191 24)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5349 u22 22),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3071,(R Z6155 u74 74),Z3071,Z3071⟩⟩,⟨⟨Z590,Z4076,(R Z6979 u92 92),Z590⟩,⟨Z1468,Z4933,(R Z7768 u118 118),Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5495,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3225 u118 118),Z6274,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨Z35,Z3454,(R Z6563 u118 118),Z35⟩,⟨(R u79 Z785 79),(R (R Z4332 u36 36) u100 100),(R Z7151 u74 74),(R u79 Z785 79)⟩,⟨Z1791,Z5072,Z1791,Z1791⟩,⟨Z2688,Z5827,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R Z6702 u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4680,(R Z7284 u82 82),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2121,(R (R Z5237 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u113 Z2940 113),Z6068,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3856,(R Z6861 u118 118),(R u1 Z423 1)⟩,⟨(R u90 Z1264 90),Z4846,(R Z7659 u92 92),(R u90 Z1264 90)⟩,⟨Z2304,(R Z5372 u22 22),Z2304,Z2304⟩,⟨Z3108,(R Z6184 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z646 79),(R Z4126 u22 22),Z7011,(R u79 Z646 79)⟩,⟨Z1499,Z4954,(R Z7846 u118 118),Z1499⟩,⟨(R u49 Z2509 49),Z5605,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z6328,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3498,Z6592,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4452,(R (R Z7186 u82 82) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5100,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),(R Z5959 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3701,Z6727,(R u102 Z283 102)⟩,⟨Z1065,(R (R Z4741 u36 36) u100 100),(R Z7342 u92 92),Z1065⟩,⟨(R u106 (R Z2185 u74 74) 106),Z5267,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6095 u118 118),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3885,(R Z6895 u74 74),(R (R Z485 u26 26) u42 42)⟩,⟨Z1341,(R (R Z4867 u36 36) u100 100),(R Z7684 u92 92),Z1341⟩,⟨Z2344,(R Z5411 u22 22),Z2344,Z2344⟩,⟨(R u127 Z3151 127),(R Z6212 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,(R Z4192 u22 22),(R (R Z7043 u74 74) u82 82),Z689⟩,⟨Z1540,Z4989,Z1540,Z1540⟩,⟨(R u113 Z2532 113),(R (R Z5668 u36 36) u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6440,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z141,Z3551,(R Z6624 u118 118),Z141⟩,⟨Z952,(R (R Z4516 u36 36) u100 100),(R (R Z7233 u82 82) u92 92),Z952⟩,⟨(R (R u102 Z1975 102) u118 118),(R (R Z5151 u36 36) u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2821 63),Z5999,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3742,(R Z6759 u82 82),(R u15 Z315 15)⟩,⟨(R u24 Z1132 24),Z4780,Z7447,(R u24 Z1132 24)⟩,⟨Z2218,(R Z5314 u22 22),Z2218,Z2218⟩,⟨(R u63 Z3025 63),(R (R Z6124 u74 74) u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4010 u36 36) u100 100),(R Z6920 u92 92),(R u79 Z555 79)⟩,⟨(R Z1392 u92 92),Z4908,Z7733,(R Z1392 u92 92)⟩,⟨(R u106 Z2381 106),Z5451,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3191,Z6234,Z3191,Z3191⟩⟩,⟨⟨(R Z722 u74 74),(R Z4255 u22 22),(R Z7081 u74 74),(R Z722 u74 74)⟩,⟨Z1606,(R (R Z5015 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z5731,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R Z6480 u92 92),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3403,Z6546,(R u65 Z21 65)⟩,⟨Z758,(R Z4304 u22 22),(R Z7129 u74 74),Z758⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5056,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2635 113),(R (R Z5778 u36 36) u100 100),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,Z6680,(R u1 Z195 1)⟩,⟨(R u24 Z982 24),(R (R Z4580 u36 36) u100 100),(R Z7264 u82 82),(R u24 Z982 24)⟩,⟨Z2095,(R Z5204 u22 22),Z2095,Z2095⟩,⟨(R u104 Z2902 104),(R Z6032 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3811,(R (R Z6827 u92 92) u118 118),(R Z375 u40 40)⟩,⟨(R u24 Z1201 24),Z4809,(R (R Z7641 u92 92) u118 118),(R u24 Z1201 24)⟩,⟨(R u106 Z2271 106),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3082,(R Z6160 u74 74),Z3082,Z3082⟩⟩,⟨⟨(R (R Z612 u74 74) u92 92),(R (R Z4084 u36 36) u100 100),Z6983,(R (R Z612 u74 74) u92 92)⟩,⟨Z1478,(R Z4937 u22 22),Z7804,Z1478⟩,⟨Z2466,Z5503,Z2466,Z2466⟩,⟨(R Z3229 u118 118),Z6280,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3462,Z6568,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),Z4356,(R (R Z7165 u74 74) u118 118),(R u79 Z789 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5078 u22 22) u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),Z5857,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z244,Z3661,Z6707,Z244⟩,⟨Z1023,Z4692,(R (R Z7288 u82 82) u118 118),Z1023⟩,⟨(R u106 Z2163 106),Z5246,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2952 113),Z6078,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3863,Z6874,(R u65 Z446 65)⟩,⟨(R u90 Z1271 90),Z4853,(R Z7664 u92 92),(R u90 Z1271 90)⟩,⟨Z2317,(R (R (R Z5378 u22 22) u36 36) u100 100),Z2317,Z2317⟩,⟨Z3118,(R Z6190 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u79 Z657 79),Z4144,Z7023,(R u79 Z657 79)⟩,⟨Z1510,Z4960,Z1510,Z1510⟩,⟨(R u49 Z2514 49),(R (R Z5612 u36 36) u100 100),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6338,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,Z6606,(R u1 Z103 1)⟩,⟨(R Z888 u26 26),Z4468,(R Z7197 u82 82),(R Z888 u26 26)⟩,⟨Z1917,(R (R Z5117 u36 36) u100 100),Z1917,Z1917⟩,⟨(R u113 Z2745 113),Z5968,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3716,(R (R Z6736 u74 74) u92 92),(R u102 Z288 102)⟩,⟨Z1072,Z4757,Z7373,Z1072⟩,⟨Z2189,(R (R Z5275 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6100,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3954,(R Z6900 u74 74),(R u15 Z518 15)⟩,⟨Z1350,Z4891,Z7689,Z1350⟩,⟨Z2351,(R Z5415 u22 22),Z2351,Z2351⟩,⟨(R u127 Z3162 127),(R Z6218 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4210,(R (R Z7048 u74 74) u82 82),Z693⟩,⟨(R u90 Z1545 90),Z4999,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2536 113),Z5702,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),(R Z6456 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3559,Z6656,(R Z165 u36 36)⟩,⟨Z965,Z4544,(R (R Z7237 u82 82) u92 92),Z965⟩,⟨(R Z2001 u40 40),(R (R Z5155 u36 36) u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),Z6008,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3756,(R Z6763 u82 82),(R u79 Z331 79)⟩,⟨Z1155,(R Z4784 u22 22),Z7467,Z1155⟩,⟨Z2231,(R Z5319 u22 22),Z2231,Z2231⟩,⟨(R u63 Z3037 63),(R Z6131 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z565,Z4032,Z6931,Z565⟩,⟨Z1401,Z4915,Z7743,Z1401⟩,⟨(R u106 Z2387 106),Z5458,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3199,(R Z6246 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z741 15),(R Z4264 u22 22),(R (R Z7110 u74 74) u92 92),(R u15 Z741 15)⟩,⟨Z1648,(R (R Z5019 u36 36) u100 100),Z1648,Z1648⟩,⟨(R u113 Z2570 113),Z5746,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3327,(R (R Z6486 u92 92) u118 118),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3418,Z6552,(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4308 u22 22),(R Z7136 u74 74),(R u15 Z762 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5061,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2665,(R (R Z5782 u36 36) u100 100),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z6688,(R u1 Z206 1)⟩,⟨Z986,Z4628,(R Z7269 u82 82),Z986⟩,⟨(R Z2105 u42 42),Z5209,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2917 49),Z6040,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3817,Z6842,(R u104 Z392 104)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z4827,(R Z7647 u92 92),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u106 Z2280 106),(R Z5362 u22 22),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3088,(R (R Z6164 u74 74) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R Z616 u92 92),Z4104,(R Z6990 u118 118),(R Z616 u92 92)⟩,⟨Z1482,(R (R (R Z4942 u22 22) u36 36) u100 100),Z7812,Z1482⟩,⟨(R Z2476 u40 40),Z5587,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6288 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3467,Z6579,(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4361,(R (R Z7172 u74 74) u118 118),(R u79 Z794 79)⟩,⟨Z1885,(R Z5086 u22 22),Z1885,Z1885⟩,⟨(R u49 Z2701 49),Z5870,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3668,(R Z6713 u74 74),(R (R Z270 u22 22) u38 38)⟩,⟨Z1051,Z4712,(R Z7332 u92 92),Z1051⟩,⟨(R u106 Z2168 106),Z5254,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2958 113),Z6082,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3873,(R Z6881 u118 118),(R u65 Z452 65)⟩,⟨Z1287,Z4857,(R Z7674 u92 92),Z1287⟩,⟨Z2327,(R Z5393 u22 22),Z2327,Z2327⟩,⟨(R Z3122 u92 92),(R Z6198 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z669,Z4172,(R Z7029 u118 118),Z669⟩,⟨(R u90 Z1531 90),Z4965,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u49 Z2524 49),(R (R Z5616 u36 36) u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z6410,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z6614,(R u65 Z117 65)⟩,⟨Z939,Z4492,(R Z7217 u82 82),Z939⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z5138 u36 36) u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2775 u22 22),Z5980,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z292 102),Z3725,(R Z6742 u74 74),(R u102 Z292 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4765,Z7389,(R (R Z1123 u82 82) u88 88)⟩,⟨Z2199,Z5302,Z2199,Z2199⟩,⟨(R u90 Z3006 90),(R Z6106 u74 74),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z531 15),Z3982,(R Z6907 u82 82),(R u15 Z531 15)⟩,⟨Z1364,Z4899,Z7709,Z1364⟩,⟨(R (R Z2369 u38 38) u42 42),Z5432,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),(R Z6223 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z707,Z4224,(R (R Z7056 u74 74) u92 92),Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5004,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,(R (R Z5711 u36 36) u100 100),Z2541,Z2541⟩,⟨(R u127 Z3299 127),(R Z6463 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z173,Z3575,Z6662,Z173⟩,⟨Z970,Z4549,(R (R Z7246 u82 82) u118 118),Z970⟩,⟨Z2029,Z5179,Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6015,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3761,(R Z6777 u118 118),(R u79 Z341 79)⟩,⟨(R Z1177 u88 88),(R (R (R Z4789 u22 22) u36 36) u100 100),(R Z7573 u92 92),(R Z1177 u88 88)⟩,⟨Z2240,(R Z5326 u22 22),Z2240,Z2240⟩,⟨(R u127 Z3050 127),(R Z6136 u74 74),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z580,Z4048,Z6970,Z580⟩,⟨Z1411,Z4919,(R Z7757 u118 118),Z1411⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5463,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3209,Z6255,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4273 u22 22) u36 36) u100 100),(R (R Z7115 u74 74) u92 92),(R u79 Z745 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5043,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2595 49),Z5750,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,Z6494,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37851 ok37851)
