import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s24788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131948911812632) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 9150566931048665137180) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410819158163) (lf 801722104512135188) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 118760544206918) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 1135002774548742190) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 8855256906177794457646) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191345281055680184474) (lf 11945787428) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 14093889000144529899582)) (node (node (lf 14161240211) (lf 8043537100045640073232) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 828737101985251336) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040911047) (lf 108863060230186) (lf 16040911047) (lf 16040911047)) (lf 3506477)) (node (node (lf 85837127663781805736230924) (lf 837764092583575576) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 9395535884) (lf 1613893) (lf 1613893)) (node (lf 13577380161132323242088) (lf 1098976173398753330) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3482023))) (node (node (node (lf 1597587) (lf 878301993364799516) (lf 1597587) (lf 1597587)) (node (lf 12349415590) (lf 7822203205952626606120) (lf 12349415590) (lf 12349415590)) (node (lf 121510599237843) (lf 107762072190996) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 134155183489116) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10537246859) (lf 1135009371618508858) (lf 10537246859) (lf 10537246859)) (node (lf 26941189333009) (lf 9150666024534118629430) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510733455517) (lf 129749620326436) (lf 121510733455517) (lf 121510733455517)) (lf 1056881)) (node (node (lf 954848892909928580) (lf 8043564121643404345360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825541145) (lf 801715503818473480) (lf 3825541145) (lf 3825541145)) (node (lf 16040960235) (lf 491568) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 221199) (lf 837769590141796376) (lf 221199) (lf 221199)) (node (lf 4765294601) (lf 8707691942095406694412) (lf 4765294601) (lf 4765294601)) (node (lf 8255332435) (lf 134152767569976) (lf 8255332435) (lf 8255332435)) (lf 3441021))) (node (node (node (lf 1105927) (lf 837761900606865448) (lf 1105927) (lf 1105927)) (node (lf 8633859947400709554314) (lf 8855419032465845207080) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8117540287063797563540) (lf 9002956945263654748180) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2072701)) (node (node (lf 11745239183) (lf 1135039060579942512) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322978) (lf 122608834625572) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 876647) (lf 16375513124) (lf 876647) (lf 876647)) (lf 3408145)) (node (node (lf 10330320810210796666888) (lf 8855391997673941401616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 101164197019656) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980484331) (lf 852016) (lf 16980484331) (lf 16980484331)) (lf 3490127)) (node (node (lf 270361) (lf 1117024657037197336) (lf 270361) (lf 270361)) (node (lf 13624713357) (lf 1098955282677825548) (lf 13624713357) (lf 13624713357)) (node (lf 8389566549) (lf 14093533244) (lf 8389566549) (lf 8389566549)) (lf 878294295977984016))) (node (node (node (lf 22541666230281) (lf 1080958476085461027) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538393350157) (lf 8855274919476792344620) (lf 33538393350157) (lf 33538393350157)) (node (lf 136354006221012) (lf 1062942977795899428) (lf 136354006221012) (lf 136354006221012)) (lf 141304224719085)) (node (node (lf 88520417976457) (lf 6346382602065745772560) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236857) (lf 630578717038575624) (lf 7852236857) (lf 7852236857)) (node (lf 1990819) (lf 91266444918822) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 14698111123) (lf 1080949679992307736) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 115457848393736) (lf 516155) (lf 516155)) (node (lf 7449731119) (lf 1098976173398392882) (lf 7449731119) (lf 7449731119)) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 7895981168451274506268) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1504262753983447054) (lf 81367887380500) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8121147495) (lf 972886384317087812) (lf 8121147495) (lf 8121147495)) (lf 92369915805720)))) (node (node (node (node (lf 1138821) (lf 136350381572120) (lf 1138821) (lf 1138821)) (node (lf 31339370061861) (lf 6420241649148895789096) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929188018558074372242) (lf 7231952420594004721684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872496543863466164280) (lf 13556842570) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11476885643) (lf 981884785264377910) (lf 11476885643) (lf 11476885643)) (node (lf 91277957943849737030778894) (lf 8855274920576303972398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 1098976173398310948) (lf 1810525) (lf 1810525)) (lf 2105567)) (node (node (lf 1946329107) (lf 6420241635954756255760) (lf 1946329107) (lf 1946329107)) (node (lf 828762948696850582) (lf 9127100424) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 15503777959) (lf 882803388063301680) (lf 15503777959) (lf 15503777959)) (lf 3178801)) (node (node (lf 121506840682645) (lf 981879282806915096) (lf 121506840682645) (lf 121506840682645)) (node (lf 5839118407) (lf 747674510937079820) (lf 5839118407) (lf 5839118407)) (node (lf 13577380161132323209264) (lf 7305793459875714990136) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 1080953531236483100) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 7822239234749645635624) (lf 1400875) (lf 1400875)) (node (lf 134705007206611) (lf 108861583835156) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615723) (lf 1098999269853921372) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537279629) (lf 1135020368882270286) (lf 10537279629) (lf 10537279629)) (node (lf 62125695672361) (lf 9150666037728258162766) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803997) (lf 107759119400996) (lf 14832803997) (lf 14832803997)) (lf 17249018097)) (node (node (lf 1677910023) (lf 7822239221555506102288) (lf 1677910023) (lf 1677910023)) (node (lf 12416639145) (lf 9127198728) (lf 12416639145) (lf 12416639145)) (node (lf 16040943787) (lf 129749620326448) (lf 16040943787) (lf 16040943787)) (lf 3350935)) (node (node (lf 1319063) (lf 1135007169977434136) (lf 1319063) (lf 1319063)) (node (lf 180326886834184) (lf 990868890009960460) (lf 180326886834184) (lf 180326886834184)) (node (lf 16443662547) (lf 1098979471933636664) (lf 16443662547) (lf 16443662547)) (lf 3408255))) (node (node (node (lf 9597689991) (lf 1116985077504344104) (lf 9597689991) (lf 9597689991)) (node (lf 26941055131685) (lf 9298275998224501112872) (lf 26941055131685) (lf 26941055131685)) (node (lf 1540295949585891350) (lf 990873288862040084) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 70926889492541)) (node (node (lf 11745222791) (lf 756683904919994384) (lf 11745222791) (lf 11745222791)) (node (lf 4094107699) (lf 1004410480183771174) (lf 4094107699) (lf 4094107699)) (node (lf 1925349) (lf 129756868476964) (lf 1925349) (lf 1925349)) (lf 3522833)) (node (node (lf 10330428900450345582600) (lf 9150566924451595370512) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 137451504222362) (lf 882780298319200264) (lf 137451504222362) (lf 137451504222362)) (node (lf 132507057823917) (lf 14496366640) (lf 132507057823917) (lf 132507057823917)) (lf 3424597)) (node (node (lf 1319057) (lf 6420223628153316507676) (lf 1319057) (lf 1319057)) (node (lf 15906611397) (lf 828743699055018004) (lf 15906611397) (lf 15906611397)) (node (lf 139104933028069) (lf 15838576700) (lf 139104933028069) (lf 139104933028069)) (lf 819744752043212816))) (node (node (node (lf 92918464454791) (lf 1116987276527599660) (lf 92918464454791) (lf 92918464454791)) (node (lf 59927477723173) (lf 8043735273822407524396) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 4026925092) (lf 1794139) (lf 1794139)) (lf 1153060609606975724)) (node (node (lf 87970662170760) (lf 7600761199080276983824) (lf 87970662170760) (lf 87970662170760)) (node (lf 4093943829) (lf 630578721601978376) (lf 4093943829) (lf 4093943829)) (node (lf 7852597349) (lf 1062940778773151782) (lf 7852597349) (lf 7852597349)) (lf 3522847)) (node (node (lf 8043618171440365453450) (lf 783718697226534936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2097336) (lf 129751499767816) (lf 2097336) (lf 2097336)) (node (lf 16175194287) (lf 9002893911361545863218) (lf 16175194287) (lf 16175194287)) (lf 3228003)) (node (node (lf 127005338443943) (lf 9297933718055750565916) (lf 127005338443943) (lf 127005338443943)) (node (lf 1071978770998050958) (lf 945837291111579668) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896951) (lf 13154189380) (lf 7986896951) (lf 7986896951)) (lf 95668450738200)))) (node (node (node (node (lf 1138823) (lf 756694358065217564) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 7822194198753371848744) (lf 57728185999397) (lf 57728185999397)) (node (lf 51132995624981) (lf 828743702276407316) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775325369) (lf 14093713490) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 15944059559941) (lf 1116999922186387510) (lf 15944059559941) (lf 15944059559941)) (node (lf 131403384938639) (lf 8855392014166615818286) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133398294557) (lf 118759604289572) (lf 51133398294557) (lf 51133398294557)) (lf 1958111)) (node (node (lf 5704458261) (lf 7822194185559232315408) (lf 5704458261) (lf 5704458261)) (node (lf 1107986125593821334) (lf 747672308961034248) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66528037642281) (lf 101159096746032) (lf 66528037642281) (lf 66528037642281)) (lf 3326257)) (node (node (lf 990879889489084564) (lf 819750793317302296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 93467883945996) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175186156) (lf 8707746009480191049784) (lf 16175186156) (lf 16175186156)) (lf 3506553))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 102816082665643) (lf 9297978760649094119464) (lf 102816082665643) (lf 102816082665643)) (node (lf 134705007239381) (lf 111060607123476) (lf 134705007239381) (lf 134705007239381)) (lf 114248065300118170422165562)) (node (node (lf 6346382602072256233604) (lf 981902379597906006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126824) (lf 9150666042126304673878) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1827031) (lf 108858631045156) (lf 1827031) (lf 1827031)) (lf 3227907)) (node (node (lf 5838921751) (lf 9297978747454954586128) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475176) (lf 801715504489578504) (lf 136351858475176) (lf 136351858475176)) (node (lf 68727060930661) (lf 945863679390810160) (lf 68727060930661) (lf 68727060930661)) (lf 3342661)) (node (node (lf 1269903) (lf 981901273039798296) (lf 1269903) (lf 1269903)) (node (lf 15772278987) (lf 108861046964236) (lf 15772278987) (lf 15772278987)) (node (lf 16309182643) (lf 107759119401020) (lf 16309182643) (lf 16309182643)) (lf 136352529055779))) (node (node (node (lf 11208351879) (lf 878297596391964716) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 7895990184446622285868) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311441649815) (lf 91263491948580) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672658419804)) (node (node (lf 26939175854093) (lf 837748699420622864) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094058533) (lf 122608834625596) (lf 4094058533) (lf 4094058533)) (node (lf 1925351) (lf 1098999263142838308) (lf 1925351) (lf 1925351)) (lf 3473689)) (node (node (lf 3959660571) (lf 9298275985030361579536) (lf 3959660571) (lf 3959660571)) (node (lf 8389107771) (lf 74773770502152) (lf 8389107771) (lf 8389107771)) (node (lf 16980484325) (lf 828760191998033970) (lf 16980484325) (lf 16980484325)) (lf 3490135)) (node (node (lf 352291) (lf 7822176177757792567324) (lf 352291) (lf 352291)) (node (lf 129757137682628) (lf 9932406804) (lf 129757137682628) (lf 129757137682628)) (node (lf 9298276040563618513108) (lf 14496366652) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 963877532305375248))) (node (node (node (lf 756683911430455428) (lf 878301994572759086) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90673421238057828838834188) (lf 8855401020266358947884) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 67626072629275) (lf 14495907876) (lf 67626072629275) (lf 67626072629275)) (lf 1153060609204256988)) (node (node (lf 5570453523) (lf 9150287701274697891856) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966112276) (lf 6789068426640514777096) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 7315693605) (lf 11408900138) (lf 7315693605) (lf 7315693605)) (lf 3309861)) (node (node (lf 33537050976269) (lf 954855485616750616) (lf 33537050976269) (lf 33537050976269)) (node (lf 1597507) (lf 1098953083654569992) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 134152364916786) (lf 16040911023) (lf 16040911023)) (lf 3178861)) (node (node (lf 6715398561535624495238) (lf 9150368772665060474908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 50033618231379) (lf 1062930883168043028) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 1062968272469459012) (lf 16712130791) (lf 16712130791)) (lf 107214597963800)))) (node (node (node (node (lf 1204363) (lf 878296495806578716) (lf 1204363) (lf 1204363)) (node (lf 57727649128457) (lf 9150359772062875484200) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045589) (lf 118757188403220) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956054201) (lf 1769576) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 9887652997285959254020) (lf 963877535123947578) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130853629116558) (lf 9150666020136072118318) (lf 130853629116558) (lf 130853629116558)) (node (lf 8389369885) (lf 107756703416356) (lf 8389369885) (lf 8389369885)) (lf 8658067569)) (node (node (lf 85771907383428) (lf 9150359758868735950864) (lf 85771907383428) (lf 85771907383428)) (node (lf 8120639543) (lf 765686707470549000) (lf 8120639543) (lf 8120639543)) (node (lf 7315742795) (lf 101162049536048) (lf 7315742795) (lf 7315742795)) (lf 3408183)) (node (node (lf 270363) (lf 981880382318559256) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 9395634188) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990771) (lf 9002920936257845018680) (lf 1990771) (lf 1990771)) (lf 3244411))) (node (node (node (lf 13221568645) (lf 774711499381112872) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 9150512894450206359592) (lf 129205167038635) (lf 129205167038635)) (node (lf 134704738771093) (lf 120956211920916) (lf 134704738771093) (lf 134704738771093)) (lf 16980598971)) (node (node (lf 5301739535) (lf 1117012567442522202) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 1004393985495842824) (lf 102816619585683) (lf 102816619585683)) (node (lf 193522637176864) (lf 1769508) (lf 193522637176864) (lf 193522637176864)) (lf 3244301)) (node (node (lf 14429642887) (lf 9150422809263519252496) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550665770) (lf 801715507442368520) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 13429788191944845590572) (lf 13288128560) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3244363)) (node (node (lf 2214830105) (lf 1080981565829988376) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 129751768203276) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867109) (lf 118760543928380) (lf 68727597867109) (lf 68727597867109)) (lf 107212047581200))) (node (node (node (lf 13356032135) (lf 963864889196724268) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 7896026213243641315372) (lf 59926403964941) (lf 59926403964941)) (node (lf 9076798001593970114710) (lf 93461709930532) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792886373586534460)) (node (node (lf 10035244966473436872716) (lf 1080943082922508304) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 7852154917) (lf 122610043633734) (lf 7852154917) (lf 7852154917)) (node (lf 1990891) (lf 11140464678) (lf 1990891) (lf 1990891)) (lf 3391773)) (node (node (lf 10537361547) (lf 819740897712504856) (lf 10537361547) (lf 10537361547)) (node (lf 4094009373) (lf 9002893888271801679880) (lf 4094009373) (lf 4094009373)) (node (lf 1957999) (lf 11945869362) (lf 1957999) (lf 1957999)) (lf 3375457)) (node (node (lf 3020234789) (lf 6715389547731715719196) (lf 3020234789) (lf 3020234789)) (node (lf 1062970471896088716) (lf 1098959680723779604) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1135041812513980628) (lf 1098999263142838332) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 1134996725959720976))) (node (node (node (lf 2885787659) (lf 981880387217866798) (lf 2885787659) (lf 2885787659)) (node (lf 129753983303820) (lf 9150666019036560490540) (lf 129753983303820) (lf 129753983303820)) (node (lf 12765696388194831515674) (lf 828760191729549348) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1007735)) (node (node (lf 14161191059) (lf 6715371526736136437776) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 666607518621007880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15906676933) (lf 11408998442) (lf 15906676933) (lf 15906676933)) (lf 3244331)) (node (node (lf 85835946946058649289785356) (lf 1116985074618007576) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1614019) (lf 747674506507878412) (lf 1614019) (lf 1614019)) (node (lf 62129856946225) (lf 1098997068280528946) (lf 62129856946225) (lf 62129856946225)) (lf 3375473)) (node (node (lf 8486322024707295297670) (lf 9297978754052024352796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 7305712375291212873748) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880247) (lf 14497136710) (lf 16577880247) (lf 16577880247)) (lf 116561319460888))))) (node (node (node (node (node (lf 90117) (lf 131952334995480) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 9150666010240467468316) (lf 57727649128487) (lf 57727649128487)) (node (lf 133604958691475) (lf 8707664924895688933396) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528306077753) (lf 1062968272603676742) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 26941189316623) (lf 9150404811357684154414) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956933029675162) (lf 118759201587236) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2105595)) (node (node (lf 14161436819) (lf 8855193839290336739344) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 74770817515528) (lf 135802102669491) (lf 135802102669491)) (node (lf 16040911015) (lf 11409358890) (lf 16040911015) (lf 16040911015)) (lf 3359023)) (node (node (lf 86322065875085) (lf 927836086473162776) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 118756651335692) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 111225898279995991999184944) (lf 12348522552) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 837759151358033948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342758024) (lf 8855220874082240544808) (lf 11342758024) (lf 11342758024)) (node (lf 119311307530437) (lf 972885281584218132) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315055288) (lf 15838576744) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 86321394720901) (lf 1135014320964337722) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695688745) (lf 9298239977124063477814) (lf 62125695688745) (lf 62125695688745)) (node (lf 16980353243) (lf 134148203708452) (lf 16980353243) (lf 16980353243)) (lf 17249050873)) (node (node (lf 116558702747780) (lf 8855220860888101011472) (lf 116558702747780) (lf 116558702747780)) (node (lf 8120639529) (lf 828737101985349640) (lf 8120639529) (lf 8120639529)) (node (lf 16846266603) (lf 14496006192) (lf 16846266603) (lf 16846266603)) (lf 3391803)) (node (node (lf 188431) (lf 954863182198259736) (lf 188431) (lf 188431)) (node (lf 7047012361) (lf 9002839847275296391180) (lf 7047012361) (lf 7047012361)) (node (lf 7718199347) (lf 9002956965054864048184) (lf 7718199347) (lf 7718199347)) (lf 3539325))) (node (node (node (lf 2617319431) (lf 981877088682983464) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 9150566937645734903848) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9003002017000365523092) (lf 990910675210174484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727732084845)) (node (node (lf 13892722831) (lf 1135043456478969976) (lf 13892722831) (lf 13892722831)) (node (lf 1089971177395601554) (lf 516132) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 942187) (lf 1098993765584617508) (lf 942187) (lf 942187)) (lf 3440913)) (node (node (lf 10330428900450345598996) (lf 9150539902853831098384) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816283967642) (lf 972878683709046792) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906726061) (lf 15838576688) (lf 15906726061) (lf 15906726061)) (lf 3162451)) (node (node (lf 270353) (lf 1135039055815114776) (lf 270353) (lf 270353)) (node (lf 15906611403) (lf 765693303332306964) (lf 15906611403) (lf 15906611403)) (node (lf 139104933028083) (lf 1769532) (lf 139104933028083) (lf 139104933028083)) (lf 774708755769425936))) (node (node (node (lf 1677860873) (lf 1080958479508570156) (lf 1677860873) (lf 1677860873)) (node (lf 59927477755949) (lf 9150422824656682041388) (lf 59927477755949) (lf 59927477755949)) (node (lf 136354006221012) (lf 1098971775351734308) (lf 136354006221012) (lf 136354006221012)) (lf 141304224653533)) (node (node (lf 720655664502898824) (lf 6420169578360718196752) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3825508373) (lf 6272523563778688778248) (lf 3825508373) (lf 3825508373)) (node (lf 8929278100447367282850) (lf 1062940778772791334) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 12550627467) (lf 1116978477548142616) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 14496628744) (lf 516151) (lf 516151)) (node (lf 16175194347) (lf 7305793456577180106802) (lf 16175194347) (lf 16175194347)) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 8043555121041219354652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717255) (lf 882786895388868628) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147479) (lf 9002902928456405270596) (lf 8121147479) (lf 8121147479)) (lf 92363473354776)))) (node (node (node (node (lf 1204357) (lf 136352529055768) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 6715389554328785485864) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206032956583854226) (lf 101165002326036) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13872528070710259417144) (lf 134153975529546) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 13624500363) (lf 981891933365026870) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 9150422825756193669166) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241869909) (lf 101159096746020) (lf 6241869909) (lf 6241869909)) (lf 2056439)) (node (node (lf 1946361877) (lf 6715389541134645952528) (lf 1946361877) (lf 1946361877)) (node (lf 1107986675685277862) (lf 118756382900232) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108016365720617126) (lf 11945787440) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211569)) (node (node (lf 121506572181645) (lf 1080958476085461016) (lf 121506572181645) (lf 121506572181645)) (node (lf 6912860231) (lf 8707610877302113878028) (lf 6912860231) (lf 6912860231)) (node (lf 13577380161132188991536) (lf 107764488110136) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408249))) (node (node (node (lf 2483134469) (lf 1080971123422527516) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 7896026211044618059816) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510330785941) (lf 972886381095862292) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 129756868477032) (lf 8389615707) (lf 8389615707))) (node (node (lf 11611021453) (lf 963886881576763476) (lf 11611021453) (lf 11611021453)) (node (lf 62125695672337) (lf 8855401042256591503444) (lf 62125695672337) (lf 62125695672337)) (node (lf 16980353181) (lf 1062957271447273508) (lf 16980353181) (lf 16980353181)) (lf 2105593)) (node (node (lf 3691192343) (lf 8043600150440423374864) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 118756382998536) (lf 16711622839) (lf 16711622839)) (node (lf 15772246187) (lf 134148203708464) (lf 15772246187) (lf 15772246187)) (lf 3547567)) (node (node (lf 1319055) (lf 954865381221548056) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 1062926485121630220) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 891820483057057852) (lf 16443662515) (lf 16443662515)) (lf 3441023))) (node (node (node (lf 10134560903) (lf 1116985074618228776) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350187) (lf 6715398563727063498796) (lf 33538393350187) (lf 33538393350187)) (node (lf 1540295949585793046) (lf 8707854076080038838292) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 68727329366109)) (node (node (lf 13892706439) (lf 774698303697911824) (lf 13892706439) (lf 13892706439)) (node (lf 3825623077) (lf 122610043371558) (lf 3825623077) (lf 3825623077)) (node (lf 1990885) (lf 134154915053604) (lf 1990885) (lf 1990885)) (lf 3375385)) (node (node (lf 1269787) (lf 9298140877041540218896) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 891787497708158984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980517101) (lf 129756868476976) (lf 16980517101) (lf 16980517101)) (lf 3359063)) (node (node (lf 1335331) (lf 6715371533333206204444) (lf 1335331) (lf 1335331)) (node (lf 14832672909) (lf 81367887282196) (lf 14832672909) (lf 14832672909)) (node (lf 139104933028053) (lf 16375513148) (lf 139104933028053) (lf 139104933028053)) (lf 878301992559493136))) (node (node (node (lf 92918464454789) (lf 1116999921515298860) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926403915789) (lf 8855392013067104190508) (lf 59926403915789) (lf 59926403915789)) (node (lf 51133398278219) (lf 107756703318052) (lf 51133398278219) (lf 51133398278219)) (lf 1153060609606975708)) (node (node (lf 87970662154376) (lf 7822122127965194256400) (lf 87970662154376) (lf 87970662154376)) (node (lf 7852236837) (lf 666607514057605128) (lf 7852236837) (lf 7852236837)) (node (lf 7047258181) (lf 1098969576328986662) (lf 7047258181) (lf 7047258181)) (lf 3178789)) (node (node (lf 1286173) (lf 819747494782369816) (lf 1286173) (lf 1286173)) (node (lf 17181376672) (lf 134149546344456) (lf 17181376672) (lf 17181376672)) (node (lf 16040943823) (lf 891810589734125618) (lf 16040943823) (lf 16040943823)) (lf 3260771)) (node (node (lf 127005875314855) (lf 6715398554930970476572) (lf 127005875314855) (lf 127005875314855)) (node (lf 1071978770998018190) (lf 118757188304916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7986798647) (lf 129755526299716) (lf 7986798647) (lf 7986798647)) (lf 107214061027352)))) (node (node (node (node (lf 1204359) (lf 774704900767768604) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 7895981175048344272936) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158341) (lf 9002839851673342902292) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283609) (lf 129756465823826) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 24740957921293) (lf 1135007172595253302) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218677297294) (lf 9150539919346505515054) (lf 96218677297294) (lf 96218677297294)) (node (lf 68725718605853) (lf 101162049536036) (lf 68725718605853) (lf 68725718605853)) (lf 1153058960071049438)) (node (node (lf 5704491029) (lf 7895981161854204739600) (lf 5704491029) (lf 5704491029)) (node (lf 1515577) (lf 91268592222216) (lf 1515577) (lf 1515577)) (node (lf 7584161833) (lf 882806686598234160) (lf 7584161833) (lf 7584161833)) (lf 3391797)) (node (node (lf 990879889489084556) (lf 837765192095219736) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 8707628891700623392780) (lf 127008023109831) (lf 127008023109831)) (node (lf 140753663541484) (lf 9002893914660080746552) (lf 140753663541484) (lf 140753663541484)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 96218878664843) (lf 8855274917277769089064) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510599237781) (lf 9002920916466635718676) (lf 121510599237781) (lf 121510599237781)) (lf 16980599027)) (node (node (lf 1171471) (lf 1080981571400237142) (lf 1171471) (lf 1171471)) (node (lf 91882494582086001678942224) (lf 9298239996915272777818) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1827023) (lf 1098987168514752548) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 12282159251) (lf 7822257235954015617040) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 7231925392399170682888) (lf 1531963) (lf 1531963)) (node (lf 68727060930605) (lf 118760409694256) (lf 68727060930605) (lf 68727060930605)) (lf 3424585)) (node (node (lf 1237135) (lf 1080980466318344216) (lf 1237135) (lf 1237135)) (node (lf 13893197963) (lf 14496661516) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056519836713138) (lf 1062957271447273532) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 79167186206736))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 8855220876281263800364) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571270) (lf 11140382756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 114852675792889672658419772)) (node (node (lf 26939175854089) (lf 954842291477086224) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094058517) (lf 1004411581708681284) (lf 4094058517) (lf 4094058517)) (node (lf 1990887) (lf 129749620686884) (lf 1990887) (lf 1990887)) (lf 3490073)) (node (node (lf 6107144219) (lf 756690501989793816) (lf 6107144219) (lf 6107144219)) (node (lf 33539064438813) (lf 7305793433487435923464) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676909) (lf 828760194950823986) (lf 15906676909) (lf 15906676909)) (lf 3359067)) (node (node (lf 1368227) (lf 8855193845887406506012) (lf 1368227) (lf 1368227)) (node (lf 120959836651660) (lf 118757188206612) (lf 120959836651660) (lf 120959836651660)) (node (lf 1135043461982863588) (lf 129756868476988) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1080953530431176720))) (node (node (node (lf 92368171745412) (lf 837765199141748782) (lf 92368171745412) (lf 92368171745412)) (node (lf 130303739125901) (lf 8855419034664868462636) (lf 130303739125901) (lf 130303739125901)) (node (lf 12765561280206010400794) (lf 6979715108) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 1056891)) (node (node (lf 10134659219) (lf 9297861653864642740240) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950965997588) (lf 7231790284410349322248) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 7852564549) (lf 990885382684278826) (lf 7852564549) (lf 7852564549)) (lf 3162407)) (node (node (lf 51129237020685) (lf 963862685005709336) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 666609713080860684) (lf 565315) (lf 565315)) (node (lf 16040714415) (lf 9002956961756329164850) (lf 16040714415) (lf 16040714415)) (lf 3195245)) (node (node (lf 8486322024707362447522) (lf 9297942725255005323292) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 63228026216531) (lf 1098959680723877908) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 9003002007648207601732) (lf 16712130775) (lf 16712130775)) (lf 107214866432024)))) (node (node (node (node (lf 1335435) (lf 783715955829489692) (lf 1335435) (lf 1335435)) (node (lf 57728185999369) (lf 9297933724652820332584) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 1062930883168141332) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 15839461484) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 9887652997286160605188) (lf 1080966176089964602) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941189365801) (lf 9298239972726016966702) (lf 26941189365801) (lf 26941189365801)) (node (lf 68725718556701) (lf 491556) (lf 68725718556701) (lf 68725718556701)) (lf 1056893)) (node (node (lf 954848892909928580) (lf 9297933711458680799248) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 93467615510536) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315742763) (lf 1062950674377408560) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 270359) (lf 1080959575597105176) (lf 270359) (lf 270359)) (node (lf 1035945575395639430) (lf 118756651433996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852679251) (lf 14497022008) (lf 7852679251) (lf 7852679251)) (lf 3375485))) (node (node (node (lf 10000375941) (lf 878296496611885096) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 8855392010868080934952) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206597) (lf 9932963860) (lf 134705007206597) (lf 134705007206597)) (lf 16846315739)) (node (node (lf 5301985295) (lf 1117024659922944112) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 1004411577682149384) (lf 133603213631667) (lf 133603213631667)) (node (lf 193522637176864) (lf 14764703780) (lf 193522637176864) (lf 193522637176864)) (lf 3293453)) (node (node (lf 14429905047) (lf 9297996761853464100880) (lf 14429905047) (lf 14429905047)) (node (lf 94905178124558541550665754) (lf 9002812823478508863496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314358828) (lf 118760543928368) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3359055)) (node (node (lf 2214830097) (lf 1080983764853276696) (lf 2214830097) (lf 2214830097)) (node (lf 8634058124478159274122) (lf 134149814779916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 108858631045180) (lf 68727597867093) (lf 68727597867093)) (lf 734172510832263184))) (node (node (node (lf 1122313) (lf 963877534184423468) (lf 1122313) (lf 1122313)) (node (lf 33538393350181) (lf 8855256905078282829868) (lf 33538393350181) (lf 33538393350181)) (node (lf 136903762043093) (lf 93462515236900) (lf 136903762043093) (lf 136903762043093)) (lf 139105067245805)) (node (node (lf 10035244966473436872712) (lf 1116971880478343184) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 7852154901) (lf 1099000917913403462) (lf 7852154901) (lf 7852154901)) (node (lf 1925315) (lf 801731997163995174) (lf 1925315) (lf 1925315)) (lf 3440925)) (node (node (lf 12550643867) (lf 954848888546885656) (lf 12550643867) (lf 12550643867)) (node (lf 8389107757) (lf 108860778528776) (lf 8389107757) (lf 8389107757)) (node (lf 7584211051) (lf 118759201669170) (lf 7584211051) (lf 7584211051)) (lf 3408225)) (node (node (lf 88255274378863047984037892) (lf 6862963500321660567580) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129757137633420) (lf 747678906030800916) (lf 129757137633420) (lf 129757137633420)) (node (lf 1135043461982748884) (lf 134148204068924) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 1135014318145765392))) (node (node (node (lf 5033271307) (lf 1080959579020197934) (lf 5033271307) (lf 5033271307)) (node (lf 15839109260) (lf 9298239971626505338924) (lf 15839109260) (lf 15839109260)) (node (lf 121510733439179) (lf 97860561813540) (lf 121510733439179) (lf 121510733439179)) (lf 1007727)) (node (node (lf 12013723795) (lf 6862945479326081286160) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9002677715489687502856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443547845) (lf 1062942977796046890) (lf 16443547845) (lf 16443547845)) (lf 3309867)) (node (node (lf 85837127537679366701088780) (lf 1134999473395925016) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 76969035464716) (lf 1630403) (lf 1630403)) (node (lf 62129856913457) (lf 990889781536456754) (lf 62129856913457) (lf 62129856913457)) (lf 3408241)) (node (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 97866467393556) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577781975) (lf 13288407110) (lf 16577781975) (lf 16577781975)) (lf 117658683621400))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 131948912074776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 9298239962830412316700) (lf 31338833174537) (lf 31338833174537)) (node (lf 133605361377491) (lf 9002812830075578630164) (lf 133605361377491) (lf 133605361377491)) (node (lf 13872528070710259515496) (lf 1098987168515031110) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 11476770955) (lf 878304194132918326) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 9297978763947629002798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 990889780730806308) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105591)) (node (node (lf 7748434236364146507923) (lf 9150341744470226436112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 882780298319003656) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577781959) (lf 129753781469226) (lf 16577781959) (lf 16577781959)) (lf 3457327)) (node (node (lf 121506572230805) (lf 954857684640038936) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276495052932) (lf 76972793561100) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13577312605488510992432) (lf 1062950674377441336) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3539313))) (node (node (node (lf 872488965) (lf 878304192388087836) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 9150368779262130241576) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704738771155) (lf 882786897804951572) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153058410180837560) (lf 16375513192) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 9731940485) (lf 963883583041880142) (lf 9731940485) (lf 9731940485)) (node (lf 62125695688721) (lf 9298276005921082507318) (lf 62125695688721) (lf 62125695688721)) (node (lf 14832853149) (lf 891820483057057828) (lf 14832853149) (lf 14832853149)) (lf 17249050865)) (node (node (lf 1237015) (lf 9150368766067990708240) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 74770817613832) (lf 8120639513) (lf 8120639513)) (node (lf 15906726091) (lf 120952453562416) (lf 15906726091) (lf 15906726091)) (lf 3440955)) (node (node (lf 10551816850932691550222) (lf 1080963973643681816) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 7046995977) (lf 9395732492) (lf 7046995977) (lf 7046995977)) (node (lf 16577896691) (lf 118759604682808) (lf 16577896691) (lf 16577896691)) (lf 3359103))) (node (node (node (lf 4764803079) (lf 1080956280485314600) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 9150666016837537234984) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 9003002018649834291348) (lf 118757188763668) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727732019293)) (node (node (lf 11745222795) (lf 1135043458626453624) (lf 11745222795) (lf 11745222795)) (node (lf 1089973376418857106) (lf 1004403883113906214) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 106994141370981130044981282) (lf 120960775323684) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457297)) (node (node (lf 10330428896601853558792) (lf 9298113855443775946768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451504287914) (lf 828737105206640648) (lf 137451504287914) (lf 137451504287914)) (node (lf 139104396091621) (lf 16375513136) (lf 139104396091621) (lf 139104396091621)) (lf 3277139)) (node (node (lf 10805813393) (lf 1135043453861691416) (lf 10805813393) (lf 10805813393)) (node (lf 14832722061) (lf 81367081975828) (lf 14832722061) (lf 14832722061)) (node (lf 136905641320661) (lf 14764703804) (lf 136905641320661) (lf 136905641320661)) (lf 878296495001272336))) (node (node (node (lf 2751602697) (lf 1080958476085649452) (lf 2751602697) (lf 2751602697)) (node (lf 59926672416781) (lf 8855364991469339918380) (lf 59926672416781) (lf 59926672416781)) (node (lf 16644776150) (lf 97859890708516) (lf 16644776150) (lf 16644776150)) (lf 139104664527069)) (node (node (lf 720655664502898824) (lf 6715317483540607893520) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852204069) (lf 630578718649188360) (lf 7852204069) (lf 7852204069)) (node (lf 1876069) (lf 11140923430) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 14698111115) (lf 1134992876326060056) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 120955406614536) (lf 516143) (lf 516143)) (node (lf 16175194343) (lf 107764085456946) (lf 16175194343) (lf 16175194343)) (lf 3539297)) (node (node (lf 100617059377319) (lf 8855211860285916020764) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978770998051014) (lf 891794094777827348) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 14497120324) (lf 8121147447) (lf 8121147447)) (lf 94568939094040)))) (node (node (node (node (lf 1335429) (lf 138549404860440) (lf 1335429) (lf 1335429)) (node (lf 57727649128485) (lf 6862963506918730334248) (lf 57727649128485) (lf 57727649128485)) (node (lf 1744981) (lf 7748461254658811691028) (lf 1744981) (lf 1744981)) (node (lf 13872528070710125199416) (lf 14497235026) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1155085) (lf 1080963977066709046) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 7822347324439237607470) (lf 131403384971431) (lf 131403384971431)) (node (lf 8389369947) (lf 882806686598234148) (lf 8389369947) (lf 8389369947)) (lf 2056431)) (node (node (lf 46731190542357) (lf 6862963493724590800912) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986675685277846) (lf 74773770305544) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8121032805) (lf 97863514603568) (lf 8121032805) (lf 8121032805)) (lf 3244337)) (node (node (lf 720662262378037388) (lf 1116987273641295896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5302181895) (lf 765688905688498188) (lf 5302181895) (lf 5302181895)) (node (lf 140753663541484) (lf 7748515317645549535288) (lf 140753663541484) (lf 140753663541484)) (lf 3424633))) (node (node (node (lf 4630618117) (lf 1116982328255512604) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8855256902879259574312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 891794097059708948) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 134154915053672) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537246853) (lf 1117009268907638868) (lf 10537246853) (lf 10537246853)) (node (lf 62125695639569) (lf 9150666041026793046100) (lf 62125695639569) (lf 62125695639569)) (node (lf 1135028616763703452) (lf 1098986069003108388) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105585)) (node (node (lf 5838675991) (lf 8855256889685120040976) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 74773770403848) (lf 136901614297257) (lf 136901614297257)) (node (lf 1941613) (lf 891820483057057840) (lf 1941613) (lf 1941613)) (lf 3260741)) (node (node (lf 1826977) (lf 954876376337989656) (lf 1826977) (lf 1826977)) (node (lf 12175328519691862294538) (lf 1098955282677465100) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577880243) (lf 13153894460) (lf 16577880243) (lf 16577880243)) (lf 3473791))) (node (node (node (lf 11208302727) (lf 1134999476013858856) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131661) (lf 7600842279266732589100) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 1098959680724336660) (lf 119311441748167) (lf 119311441748167)) (lf 68727329366077)) (node (node (lf 13892968591) (lf 783705503086870544) (lf 13892968591) (lf 13892968591)) (node (lf 3825623061) (lf 1099000915765919782) (lf 3825623061) (lf 3825623061)) (node (lf 1876163) (lf 120953259130916) (lf 1876163) (lf 1876163)) (lf 3408153)) (node (node (lf 1946378259) (lf 9150666003643397701648) (lf 1946378259) (lf 1946378259)) (node (lf 4094124077) (lf 9127297032) (lf 4094124077) (lf 4094124077)) (node (lf 139104396091565) (lf 134154915053616) (lf 139104396091565) (lf 139104396091565)) (lf 3424599)) (node (node (lf 303139) (lf 6862945485923151052828) (lf 303139) (lf 303139)) (node (lf 15906414733) (lf 882786895388770324) (lf 15906414733) (lf 15906414733)) (node (lf 136905641205973) (lf 1098993765584617532) (lf 136905641205973) (lf 136905641205973)) (lf 837759150552727568))) (node (node (node (lf 756683911430455428) (lf 1135001675037114412) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723149) (lf 9150539918246993887276) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133398212635) (lf 108856349163556) (lf 51133398212635) (lf 51133398212635)) (lf 1153060609606910172)) (node (node (lf 1204243) (lf 8043483056850111528976) (lf 1204243) (lf 1204243)) (node (lf 7852236821) (lf 666607514862911496) (lf 7852236821) (lf 7852236821)) (node (lf 7047258149) (lf 9003074048749571244070) (lf 7047258149) (lf 7047258149)) (lf 3195173)) (node (node (lf 15944730714125) (lf 837761893560287256) (lf 15944730714125) (lf 15944730714125)) (node (lf 2097312) (lf 118756383457288) (lf 2097312) (lf 2097312)) (node (lf 16040943791) (lf 9002902918560800620594) (lf 16040943791) (lf 16040943791)) (lf 3342691)) (node (node (lf 100617059360903) (lf 7822203199355556839452) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092016033906830) (lf 990873288056373268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 134153572876356) (lf 7986667575) (lf 7986667575)) (lf 100059182293016)))) (node (node (node (node (lf 1335431) (lf 774708756574732316) (lf 1335431) (lf 1335431)) (node (lf 31339370061833) (lf 8043555127638289121320) (lf 31339370061833) (lf 31339370061833)) (node (lf 46734814781461) (lf 882786895388966932) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283577) (lf 134154512400466) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887652990688889487364) (lf 1135014320695902262) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130853629149350) (lf 9298113871936450363438) (lf 130853629149350) (lf 130853629149350)) (node (lf 8389369941) (lf 1062950674377408548) (lf 8389369941) (lf 8389369941)) (lf 2105473)) (node (node (lf 117108525670547) (lf 8043555114444149587984) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655849) (lf 8707610875103090622472) (lf 3825655849) (lf 3825655849)) (node (lf 8121032745) (lf 12348489776) (lf 8121032745) (lf 8121032745)) (lf 3424565)) (node (node (lf 990878240020267148) (lf 927837185984806936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1035945575865442498) (lf 828739301008605196) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 17181843694) (lf 108863999754296) (lf 17181843694) (lf 17181843694)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 774711497837576227) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 9150422822457658785832) (lf 129204361732267) (lf 129204361732267)) (node (lf 134704738771141) (lf 115458653700116) (lf 134704738771141) (lf 134704738771141)) (lf 16980599019)) (node (node (lf 1140973579) (lf 1135024766928781398) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 9298276025712291807322) (lf 1466419) (lf 1466419)) (node (lf 23623368796) (lf 13556596772) (lf 23623368796) (lf 23623368796)) (lf 3293443)) (node (node (lf 14429642899) (lf 8043618164838932889616) (lf 14429642899) (lf 14429642899)) (node (lf 33539064487979) (lf 7305712368694143107080) (lf 33539064487979) (lf 33539064487979)) (node (lf 13429734148749317144620) (lf 107759119401008) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3457353)) (node (node (lf 999887088542466190) (lf 1117009263874179096) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15772377291) (lf 120955675049996) (lf 15772377291) (lf 15772377291)) (node (lf 2007157) (lf 1098986069003108412) (lf 2007157) (lf 2007157)) (lf 89619861536784))) (node (node (node (lf 11208417415) (lf 837764099630121004) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 9150368781461153497132) (lf 59926403964965) (lf 59926403964965)) (node (lf 9076798002144061571222) (lf 118758396182564) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 114852675792889672658288700)) (node (node (lf 26939175837705) (lf 963849490866044944) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852236851) (lf 14966882372) (lf 7852236851) (lf 7852236851)) (node (lf 1892547) (lf 134148204068900) (lf 1892547) (lf 1892547)) (lf 3522841)) (node (node (lf 6107389979) (lf 774704900767711256) (lf 6107389979) (lf 6107389979)) (node (lf 68723570860077) (lf 107761266884616) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980484269) (lf 9002839868166017318962) (lf 16980484269) (lf 16980484269)) (lf 3391835)) (node (node (lf 1400995) (lf 9150341751067296202780) (lf 1400995) (lf 1400995)) (node (lf 129755929673868) (lf 81370840072212) (lf 129755929673868) (lf 129755929673868)) (node (lf 1135043461982863572) (lf 134154915053628) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 1116982327450206224))) (node (node (node (lf 92368641532038) (lf 963865988708352046) (lf 92368641532038) (lf 92368641532038)) (node (lf 11611226252) (lf 9150566939844758159404) (lf 11611226252) (lf 11611226252)) (node (lf 12765696388745191374874) (lf 129749620228132) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 1056887)) (node (node (lf 10403094675) (lf 6346436645261274316816) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 7305577260705321746440) (lf 1499191) (lf 1499191)) (node (lf 6778560549) (lf 1062942977795948586) (lf 6778560549) (lf 6778560549)) (lf 3227943)) (node (node (lf 51131384569877) (lf 981877083783626776) (lf 51131384569877) (lf 51131384569877)) (node (lf 614467) (lf 666609713886167052) (lf 614467) (lf 614467)) (node (lf 8855513644349823500462) (lf 118759202029618) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 8855256896282189807644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438002440724053245970) (lf 801722101559345172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 1062957271447568452) (lf 16712130743) (lf 16712130743)) (lf 113262784528408)))) (node (node (node (node (lf 1597579) (lf 878297595318222876) (lf 1597579) (lf 1597579)) (node (lf 101716168335497) (lf 6715398561528040243240) (lf 101716168335497) (lf 101716168335497)) (node (lf 12544308438262509879316) (lf 1098959680723976212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284664) (lf 16376332404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 86321394720907) (lf 1116994973108994106) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189365777) (lf 9298276001523035996206) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832853205) (lf 14496006180) (lf 14832853205) (lf 14832853205)) (lf 8658034801)) (node (node (lf 116558702747794) (lf 6715398548333900709904) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 765686710423339016) (lf 66524279136297) (lf 66524279136297)) (node (lf 8255266891) (lf 1098979471933243440) (lf 8255266891) (lf 8255266891)) (lf 3506487)) (node (node (lf 270351) (lf 1116988373152940056) (lf 270351) (lf 270351)) (node (lf 8486466157489704943750) (lf 990868890009862156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679219) (lf 12348883000) (lf 7852679219) (lf 7852679219)) (lf 3391869))) (node (node (node (lf 13221601413) (lf 783718705078321192) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 9150539916047970631720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330671253) (lf 129752305074196) (lf 121510330671253) (lf 121510330671253)) (lf 16846250203)) (node (node (lf 9731956875) (lf 1117024662070427760) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 14966489108) (lf 133603213598867) (lf 133603213598867)) (node (lf 23623368736) (lf 852004) (lf 23623368736) (lf 23623368736)) (lf 3326221)) (node (node (lf 31337759285257) (lf 8855364976076177129488) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 7231952413996934955016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139104396091627) (lf 1769520) (lf 139104396091627) (lf 139104396091627)) (lf 3440975)) (node (node (lf 270365) (lf 1117012562409111576) (lf 270365) (lf 270365)) (node (lf 14832722117) (lf 1062968268711362572) (lf 14832722117) (lf 14832722117)) (node (lf 8389599349) (lf 13556596796) (lf 8389599349) (lf 8389599349)) (lf 878287698908119056))) (node (node (node (lf 1677795335) (lf 981879287706239020) (lf 1677795335) (lf 1677795335)) (node (lf 26941055082509) (lf 9150404810258172526636) (lf 26941055082509) (lf 26941055082509)) (node (lf 136354006221012) (lf 11408850980) (lf 136354006221012) (lf 136354006221012)) (lf 139105067245789)) (node (node (lf 10035244966473436856328) (lf 1134986279256260624) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 4094107685) (lf 1827032) (lf 4094107685) (lf 4094107685)) (node (lf 1925283) (lf 8707664934791293583398) (lf 1925283) (lf 1925283)) (lf 3473693)) (node (node (lf 14698127515) (lf 963856087935844376) (lf 14698127515) (lf 14698127515)) (node (lf 8389107741) (lf 972886380290555912) (lf 8389107741) (lf 8389107741)) (node (lf 7584211023) (lf 990889780730888242) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 1368103) (lf 7600833263271384809500) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 765693303735009300) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 1099008059235991612) (lf 2023543) (lf 2023543)) (lf 107212852920344))) (node (node (node (lf 5033385995) (lf 1116988376039227438) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 9298276000423524368428) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 882803388063301668) (lf 138003542139083) (lf 138003542139083)) (lf 1007679)) (node (node (lf 14161207443) (lf 7822176171160722800656) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 74770012209160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047274535) (lf 1098971775351881770) (lf 7047274535) (lf 7047274535)) (lf 3326251)) (node (node (lf 85837127663781805736280084) (lf 783720896249823256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 828739301008506892) (lf 1663171) (lf 1663171)) (node (lf 62129722695729) (lf 8707854092572713254962) (lf 62129722695729) (lf 62129722695729)) (lf 3441009)) (node (node (lf 26940786663461) (lf 8855392004271011168284) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 7748434233061047418900) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577781943) (lf 129755660517446) (lf 16577781943) (lf 16577781943)) (lf 117660831105048))))) (node (node (node (node (node (lf 1106053) (lf 131954482479128) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 9298275991627431346204) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 828743699323617300) (lf 120410953375891) (lf 120410953375891)) (node (lf 13872528070710259515448) (lf 14497169482) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11476787339) (lf 954870335600754742) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 7822257252446690033710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 97863514603556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105583)) (node (node (lf 1220629) (lf 9297915697060171284496) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 891787497707962376) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781927) (lf 97860561813552) (lf 16577781927) (lf 16577781927)) (lf 3506479)) (node (node (lf 88521223348365) (lf 963864884028997656) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1098955282677268492) (lf 1630279) (lf 1630279)) (node (lf 13577380161132323242032) (lf 1098979471933276216) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3252619))) (node (node (node (lf 2483101701) (lf 963877533110681628) (lf 2483101701) (lf 2483101701)) (node (lf 12349415560) (lf 9297942731852075089960) (lf 12349415560) (lf 12349415560)) (node (lf 119311307530389) (lf 9002893894868871446548) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056315) (lf 134156257230956) (lf 2056315) (lf 2056315))) (node (node (lf 95118293082253) (lf 1117005970372755534) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055115281) (lf 9298276008120105762874) (lf 26941055115281) (lf 26941055115281)) (node (lf 16980353237) (lf 13153894436) (lf 16980353237) (lf 16980353237)) (lf 2105597)) (node (node (lf 1677910035) (lf 9297942718657935556624) (lf 1677910035) (lf 1677910035)) (node (lf 66524279021593) (lf 882780298319101960) (lf 66524279021593) (lf 66524279021593)) (node (lf 15906726059) (lf 6979813424) (lf 15906726059) (lf 15906726059)) (lf 3506491)) (node (node (lf 1319067) (lf 1116992771199516696) (lf 1319067) (lf 1319067)) (node (lf 180326886850568) (lf 118756651532300) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846332147) (lf 9003002001051137835064) (lf 16846332147) (lf 16846332147)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 1116985074618007587) (lf 4765048839) (lf 4765048839)) (node (lf 1417261) (lf 9298239969427482083368) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1098997066267262996) (lf 1761367) (lf 1761367)) (lf 68727732019261)) (node (node (lf 13892706443) (lf 702640708586242064) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 122606687060006) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1892581) (lf 14496366628) (lf 1892581) (lf 1892581)) (lf 3490065)) (node (node (lf 10330428900450345598984) (lf 9150548910053085855760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 137451504287898) (lf 9002839845076273135624) (lf 137451504287898) (lf 137451504287898)) (node (lf 16175177957) (lf 1098993765584617520) (lf 16175177957) (lf 16175177957)) (lf 3391829)) (node (node (lf 1319069) (lf 6346436651858344083484) (lf 1319069) (lf 1319069)) (node (lf 15906463885) (lf 801722100888141844) (lf 15906463885) (lf 15906463885)) (node (lf 139104664576213) (lf 852028) (lf 139104664576213) (lf 139104664576213)) (lf 783715955024183312))) (node (node (node (lf 2751668233) (lf 1080971124496269356) (lf 2751668233) (lf 2751668233)) (node (lf 33538124849165) (lf 9150512896649229615148) (lf 33538124849165) (lf 33538124849165)) (node (lf 16644776148) (lf 101158828245028) (lf 16644776148) (lf 16644776148)) (lf 9445872513900345131228)) (node (node (lf 87970662170764) (lf 6862891436130552741904) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852204053) (lf 76974940848136) (lf 7852204053) (lf 7852204053)) (node (lf 7315726437) (lf 118758396723238) (lf 7315726437) (lf 7315726437)) (lf 3440927)) (node (node (lf 14698373275) (lf 774711497837576216) (lf 14698373275) (lf 14698373275)) (node (lf 1507488) (lf 9127657480) (lf 1507488) (lf 1507488)) (node (lf 16175194319) (lf 882803390479368242) (lf 16175194319) (lf 16175194319)) (lf 3162467)) (node (node (lf 96218610196615) (lf 9150359765465805717532) (lf 96218610196615) (lf 96218610196615)) (node (lf 999912930287337614) (lf 9932505108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896983) (lf 120959433146436) (lf 7986896983) (lf 7986896983)) (lf 107213926793240)))) (node (node (node (node (lf 1597573) (lf 138551552344088) (lf 1597573) (lf 1597573)) (node (lf 31338833158153) (lf 7600833269868454576168) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327672045651) (lf 972878684514353172) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554745) (lf 120960372670546) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944059559947) (lf 1080971125167358006) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 7896161322331974303790) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241869853) (lf 12348489764) (lf 6241869853) (lf 6241869853)) (lf 2023663)) (node (node (lf 46730922074117) (lf 7600833256674315042832) (lf 46730922074117) (lf 46730922074117)) (node (lf 1107986675685179542) (lf 1098953083654012936) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8121098345) (lf 1098976173398310960) (lf 8121098345) (lf 8121098345)) (lf 3309873)) (node (node (lf 8117288054694580748428) (lf 1135001672419213336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6912925767) (lf 765688906493804556) (lf 6912925767) (lf 6912925767)) (node (lf 140753663541484) (lf 882806689014251576) (lf 140753663541484) (lf 140753663541484)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 1116999920441557020) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 9150404808059149271080) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704470319253) (lf 9002902902068126203924) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255135803) (lf 1099008059235991656) (lf 8255135803) (lf 8255135803))) (node (node (lf 11611119757) (lf 1135023667417153620) (lf 11611119757) (lf 11611119757)) (node (lf 11215841098488869093392) (lf 9298239993616737894484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1827035) (lf 13288128548) (lf 1827035) (lf 1827035)) (lf 3219847)) (node (node (lf 3691175955) (lf 9150404794865009737744) (lf 3691175955) (lf 3691175955)) (node (lf 16711622825) (lf 1098953083654111240) (lf 16711622825) (lf 16711622825)) (node (lf 68727060930667) (lf 13153894448) (lf 68727060930667) (lf 68727060930667)) (lf 3293509)) (node (node (lf 1269911) (lf 1080977167783411736) (lf 1269911) (lf 1269911)) (node (lf 14698537163) (lf 107761535320076) (lf 14698537163) (lf 14698537163)) (node (lf 16846315699) (lf 118760409694268) (lf 16846315699) (lf 16846315699)) (lf 92369916026920))) (node (node (node (lf 13355786375) (lf 783720904101576748) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416811) (lf 7822203208151649861676) (lf 59926672416811) (lf 59926672416811)) (node (lf 135804250415303) (lf 765703198936973348) (lf 135804250415303) (lf 135804250415303)) (lf 68726792364093)) (node (node (lf 1187857) (lf 819734300642705424) (lf 1187857) (lf 1187857)) (node (lf 7852204083) (lf 1004411580903374904) (lf 7852204083) (lf 7852204083)) (node (lf 1876131) (lf 1062970465587003428) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 1946378251) (lf 9298239956233342550032) (lf 1946378251) (lf 1946378251)) (node (lf 4094124061) (lf 990866690986704904) (lf 4094124061) (lf 4094124061)) (node (lf 16175177901) (lf 134148204068912) (lf 16175177901) (lf 16175177901)) (lf 3473751)) (node (node (lf 319523) (lf 7600815248872875294748) (lf 319523) (lf 319523)) (node (lf 15906611341) (lf 891794094777729044) (lf 15906611341) (lf 15906611341)) (node (lf 139104664461525) (lf 120960775323708) (lf 139104664461525) (lf 139104664461525)) (lf 878304191582781456))) (node (node (node (lf 79174032212100) (lf 819750800632234030) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238059478307651596) (lf 9298113870836938735660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 67626072694859) (lf 393252) (lf 67626072694859) (lf 67626072694859)) (lf 1139548161054703836)) (node (node (lf 5570207763) (lf 8855139796094808195088) (lf 5570207763) (lf 5570207763)) (node (lf 7852040213) (lf 6567707497755597504520) (lf 7852040213) (lf 7852040213)) (node (lf 7315693637) (lf 93462515286058) (lf 7315693637) (lf 7315693637)) (lf 3227941)) (node (node (lf 51129237069837) (lf 927833887449874456) (lf 51129237069837) (lf 51129237069837)) (node (lf 17181376672) (lf 1062924286098735112) (lf 17181376672) (lf 17181376672)) (node (lf 16040911055) (lf 11946229810) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 127005875364007) (lf 8855220867485170778140) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 81370840170516) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 118760409989188) (lf 16712130803) (lf 16712130803)) (lf 100060054863896)))) (node (node (node (node (lf 1597575) (lf 774704902311346204) (lf 1597575) (lf 1597575)) (node (lf 57728186064937) (lf 8855211866882985787432) (lf 57728186064937) (lf 57728186064937)) (node (lf 64327135158293) (lf 9932603412) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641107641) (lf 14765719644) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 9887652997286160605194) (lf 954870335869190202) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130853629149326) (lf 9150566940944269787182) (lf 130853629149326) (lf 130853629149326)) (node (lf 6241820701) (lf 1098979471933243428) (lf 6241820701) (lf 6241820701)) (lf 8658067577)) (node (node (lf 117108525670533) (lf 8855211853688846254096) (lf 117108525670533) (lf 117108525670533)) (node (lf 3825655833) (lf 9002758780282980319240) (lf 3825655833) (lf 3825655833)) (node (lf 108807751488355205487820840) (lf 118759604289584) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031)) (node (node (lf 990879889489035404) (lf 954858784151683096) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 963883583311200390) (lf 76969840869388) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 17181843692) (lf 891813888269008952) (lf 17181843692) (lf 17181843692)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 774711505823563816) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431499) (lf 8855364989270316662824) (lf 102815948431499) (lf 102815948431499)) (node (lf 119311307415701) (lf 14496727060) (lf 119311307415701) (lf 119311307415701)) (lf 16980599003)) (node (node (lf 3154255887) (lf 1080983768276009050) (lf 3154255887) (lf 3154255887)) (node (lf 3959873587) (lf 9298276037806919712880) (lf 3959873587) (lf 3959873587)) (node (lf 23623073824) (lf 14093533220) (lf 23623073824) (lf 23623073824)) (lf 3178765)) (node (node (lf 12282159239) (lf 8855274904083629555728) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 97865662087176) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 13429788193594314407980) (lf 1098986069003108400) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3162443)) (node (node (lf 1318945) (lf 1135023662652096536) (lf 1318945) (lf 1318945)) (node (lf 14698504331) (lf 9396092940) (lf 14698504331) (lf 14698504331)) (node (lf 66528306159701) (lf 13288128572) (lf 66528306159701) (lf 66528306159701)) (lf 79169333690384))) (node (node (node (lf 13355901063) (lf 878304193461829676) (lf 13355901063) (lf 13355901063)) (node (lf 59927477723179) (lf 9297942734051098345516) (lf 59927477723179) (lf 59927477723179)) (node (lf 9076798002144061472918) (lf 1062940778772611108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792889672121417788)) (node (node (lf 10035172900632860393480) (lf 981863889643962384) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3422855189) (lf 14966898758) (lf 3422855189) (lf 3422855189)) (node (lf 1892515) (lf 91263492030502) (lf 1892515) (lf 1892515)) (lf 3375389)) (node (node (lf 10537361555) (lf 783712100156669976) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860061) (lf 972885280778911752) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298240007368016167084) (lf 882803388063383602) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3318163)) (node (node (lf 1466531) (lf 6420241642551826022428) (lf 1466531) (lf 1466531)) (node (lf 129757137682572) (lf 1062930883167944724) (lf 129757137682572) (lf 129757137682572)) (node (lf 1117027414004498644) (lf 1062970465587003452) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 1116999919636250640))) (node (node (node (lf 92368641532036) (lf 963877534318641198) (lf 92368641532036) (lf 92368641532036)) (node (lf 15839109290) (lf 9298140892434703007788) (lf 15839109290) (lf 15839109290)) (node (lf 12765696388745191309338) (lf 134148203610148) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 1056879)) (node (node (lf 12013707411) (lf 6420223621556246741008) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 81372987424776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443613413) (lf 801734196187250730) (lf 16443613413) (lf 16443613413)) (lf 3162411)) (node (node (lf 51131384569869) (lf 1080956277062172696) (lf 51131384569869) (lf 51131384569869)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (node (lf 1974385) (lf 1062968271261499442) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 8486322021408760414342) (lf 9150404801462079504412) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020455122562727954) (lf 7231925398996240449556) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1098986069003403332) (lf 16577880279) (lf 16577880279)) (lf 116559171977240)))) (node (node (node (node (lf 1335443) (lf 819744752848519196) (lf 1335443) (lf 1335443)) (node (lf 101166412513416) (lf 6862972514117985091624) (lf 101166412513416) (lf 101166412513416)) (node (lf 12544308438262509764628) (lf 7305793440084505690132) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812229816) (lf 14764802140) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940491) (lf 1116999922454822970) (lf 9731940491) (lf 9731940491)) (node (lf 62125695688749) (lf 8855392018564662329398) (lf 62125695688749) (lf 62125695688749)) (node (lf 139103053766869) (lf 6979813412) (lf 139103053766869) (lf 139103053766869)) (lf 1056889)) (node (node (lf 116558232961156) (lf 7822203192758487072784) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 8707628889501600137224) (lf 66524279136281) (lf 66524279136281)) (node (lf 7181262891) (lf 107756703416368) (lf 7181262891) (lf 7181262891)) (lf 3522871)) (node (node (lf 221207) (lf 1135002771930857496) (lf 221207) (lf 221207)) (node (lf 7047012421) (lf 801717703512834060) (lf 7047012421) (lf 7047012421)) (node (lf 7986896979) (lf 129754720993336) (lf 7986896979) (lf 7986896979)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 819747502097350696) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810658) (lf 9150548923247225389096) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134704470204565) (lf 134150351650836) (lf 134704470204565) (lf 134704470204565)) (lf 16846119099)) (node (node (lf 9731956871) (lf 1135039058432458864) (lf 9731956871) (lf 9731956871)) (node (lf 837769598262853778) (lf 122606686879780) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 876645) (lf 15838576676) (lf 876645) (lf 876645)) (lf 3375377)) (node (node (lf 84626873552489231146975240) (lf 9150512881256066826256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 7305739390291907379208) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16175177963) (lf 14764703792) (lf 16175177963) (lf 16175177963)) (lf 3457359)) (node (node (lf 2214797329) (lf 1135026961187029016) (lf 2214797329) (lf 2214797329)) (node (lf 15906463941) (lf 1062926485121990668) (lf 15906463941) (lf 15906463941)) (node (lf 8121131093) (lf 1098989367538040892) (lf 8121131093) (lf 8121131093)) (lf 756694357259911184))) (node (node (node (lf 1677795333) (lf 981891932693938220) (lf 1677795333) (lf 1677795333)) (node (lf 59926672416805) (lf 9297978762848117375020) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564376788) (lf 93465468026916) (lf 14564376788) (lf 14564376788)) (lf 139105067180253)) (node (node (lf 79724190736521) (lf 6198808649475800924176) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094107669) (lf 1826920) (lf 4094107669) (lf 4094107669)) (node (lf 1990851) (lf 11140562982) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 12550627475) (lf 981870486713761816) (lf 12550627475) (lf 12550627475)) (node (lf 68723570745373) (lf 9002902895471056437256) (lf 68723570745373) (lf 68723570745373)) (node (lf 7584210991) (lf 1062947375842558002) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 30239724216359) (lf 7822194192156302082076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1504262753983479822) (lf 801722100888240148) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 8121147507) (lf 108864805060676) (lf 8121147507) (lf 8121147507)) (lf 92361661374488))) (node (node (node (lf 5033517067) (lf 1116999921649516590) (lf 5033517067) (lf 5033517067)) (node (lf 26941189349415) (lf 7822239238048180518958) (lf 26941189349415) (lf 26941189349415)) (node (lf 9224371956933029675210) (lf 891810587452260388) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 974959)) (node (node (lf 12013756563) (lf 7895963147455695224848) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 801715503818375176) (lf 101717107957927) (lf 101717107957927)) (node (lf 6912794663) (lf 107763548586026) (lf 6912794663) (lf 6912794663)) (lf 3440941)) (node (node (lf 85837127663781805736280076) (lf 819749693805658136) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 76969840771084) (lf 1728707) (lf 1728707)) (node (lf 70926084186161) (lf 9003001997752602951730) (lf 70926084186161) (lf 70926084186161)) (lf 3457393)) (node (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 133605361361107) (lf 972875385979420692) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577650871) (lf 134153707094086) (lf 16577650871) (lf 16577650871)) (lf 119859854393368))))))
set_option maxRecDepth 524288 in
private def p24788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7e3b186de8e531d8c3a046c78ec61b1a388c7290e211af639486bc800b1d5c00246bb8eae1aea3bfc7810efd1cfe3c0873e8e6b1e0439a47058f021c123a4c78f0e911c563c787148e9b1e3c3a647338f1e1cca3c3c79f0f391d563cf87548e8f1e7c3a347238f3e1c8a389c79f0e251da63d387688d6b1e9c35a47538f4e1d4a3a5c7a70e951cee3d3873a8e431e9c39047178f4e1c5a318c7870c611ce63c387388e1b1e1c38646b98f0e1ae2385c7970e151ba63ca86e88e871e543a146818f5a1a023b6c7a90d011dae3d586808ed31e9434046318f3218c2262c76b09891d9e3b484c48dd31d9c26246e78eda13120d2c6e903491b8e37381a48d6b1b8c0d240058d6a0012358c6b100091b660de84bb0eb61e7c36c815102fa1e7431686550eb21e9c39082db06750cfe1b0833e866f0d8419b433b86c20cea19ec36106790eb61ba83ac87ef0ddc1fb438586f20e12091c4af02453ae60e98eb89d8707547614eaf81523aba748c5091d213bae0e18e949d37072474d4e7786c239da73fc4af1cfd0fb625983ec847b075411e424183aa090211fc1d5047d11fe257847e87770df41dd43e789660f9a1f2c4b307c90fae25983ea83ef074c0fb41f383a607ca0fcc1d303f1090e0ea8242857f075c15f42c383ae0b0a0f8c1d303e10e6e1bd839a88b312c422c44578962115a22ac4b108a90b1e0eb82c68583075c16042c583ae0b12122c1d504890e661bd8398872b0dec1ca439786f60e5a205c37f0815114e2588452890f12bc2434483895e120a240c4af090112162578484873b0dec1ce4ea983aa3aa2774c1c71d31397e2588e5e9cd7075c7354ebd806e3af408c4ee781523a6a772c1431dc71d74367c78f0d9d3b860f881f70a060a5a372c6e503493b7e26985d28ea31d8c3a8471b8f1e1c6a76ec15b03193b6e29e854509c50e7602c850907392fb606480c500452e765f68d2502e22e7211bc163046d10261bf84089db3030472a4ed782a205f276ac19b08913b4e34f84971d8e3b460de876502fa1b8639586e09d9f0fc423a4ecd8c720d121c2c03907093b2e2b2856309c53b263ae878d8f1e1e32763c1bd092e12e2204c5b108113b16352854d0cd1351e69b8bf3082a351a204c103081111ce0a983f108e53b0e1be852b09c53b06026806c8dfb1ca437e4ebf9d6e3ae275ec01300d93aee25884609d7301340fb4eb78a0e140c3494eb58c720d1a73ac6a51ce93ace353836a9d630dfc2044e4f806e01ca381ce4f0e050a1e05b82869d5f07142558eaa9d5b18e41a44eab82b6064a754c52b0116090a753c6970b7a1952752c1c5014e039a751c1c706cd3a8614a8def8ae215b42714de19d4237bc1d18de09d430e941d08e009d3f1a2c34186229c7b00b439744418baa16a4220472f89de0e0a37cc7570e5d1b1621885d48bd3142471e41e3822605f2097c6a70cd900960e186a10abe0d9405b83330eb21d7c3d387810dc61c0c3d286c50efe3a7414380d901b6161c2c4822909fa010c03c80250a36139c11786fb0df21d5c3c386b50ed21bd400284c503c604bc2f481a50d02052c31383489d3b157c1b282a5016e0a123bdc79d0f3e1dea74dc0c101cd3a66353836c9d2f157c29985869d2b1a8425d4e9383920db203fc07f04590bee1b182fa9d230bfc71e4e8f8f4e1c0a746c4bb02f63a2e3ad8e898f3e1b62319c6350c66138a743c1c9018203a20fac1d303e938f60e98e3c9d0b1aac195836e81d707240754e8382a611da740c55f054616221f4c4b3019a0fa273fc63b07fe120a3b0c7630ec139f60e480e89cf71aac31985c30cd139e601d8e53004539de3178155067539d62b186929ce712bc31f86929ce3172c3354e6b8b62040c1614197818207240714195832a069c0cb4539898a39ac29c4e6f8ad2164a312c6390d25188631286850c4139b63ba86ee9cd71dc43ca87669cd315f429a4e678a3214d2732c0b10306061c0da47758f0e1dd2731c5ff02760c32730c011001201ba72fc5ff0276115272ec12d0bc6051c72dc60b0da71b4c3b187909cb310e408e4e578ace164a72ac569053114ee1b1812b0bca0bf430585378e2e1e9c3c441238c6e120a08ec1230016047203bc085016101d603b800700e912fe29d84bf0a6d165e72981188b23164434385969ca703d407981b487d315cc1f44671896615cc1f6466f8cde1a0c3384e3183ae38c2728c4b307d1393e3d387788e6f1e5439b4e4d879a32fa37bc7950ded1dbe058874580320462359c6b30e891abe357876e9c971cdc3ca87709c9310dc72346f38f2a1bca723c3790709048607c84270241391606e8e438ebe39063c086c49c7f04d409c8022826704dc09980229c7b01640fb4e3b895e0ebc1f44e39838e0db271bc7210f4e1e6a2edc06900d6008a2eac5db0996175271ac25f04ba09245c94b83999231c41328b829c6303dc2d582c2975b06a40d7819296bb06ac0d8819283b70e7c1d28b5c839b07340ed42699aaa38c41344b9f973e2dfc16c8bac9c6338c465182cb1ac108de3418237069135566aa82e105920b746444c5998b20b8416e8c769c671a0c0ad83469c630b3c1728c7a9b0f31a416c8d0684d309a46aacd5505aa0bac63c4d55992e0b446aa4c5998ce0bac68e42699916354416c8d8680ab014402a81b484af095c131826918b1) (q (ReplayFast.packedGroup 6 0x1d7c3c6877f0c1619fc2c04ed5897a325438fc71f0ec939e604281d51cf1352e0de8153091e3c2c25c4101863e040264ac31f0256179417e4b95992a2e5412f8b7c992b09ac1328c6697432e8412e8c94977b178c7fc87910ec21d4476a84bc97372e6c53b848f13d12e6e246849913c52e0e5c18bbd04d6097c5cd4bbd9a9609745de50078a661962802c13b08b1400e2468964a00318ac7764fff8382051a7fcc5e30c0d38061c48e0094b304ac0968a58820304ac7fc40fd820203f40da4ffd8a260e9a7fdc009002201ca7fcc69f1e7f070479f4ff782b606d27fac15b06913fce34185949ef7018c7bd4ff1815203aa7f7c573019a0faa7f6cc69172e094c6774fb382623eca7f5cfc504d13fa60428fe78a4e09027f2c54b0b213f8e2d585d696f70a9c0498b7a847b05940b3823d06913f8605c81bb1fbf1e947eece4301b11eb635081c30f593c960e18f248dbb00d405846db8dba05e2069c15106c206ec069817901a2035437186cf027d034e36d86d70d9e1ad4069813e9fb713dc2e94fb78ae63eda7ecc063028d3f5e08581b902f93f5631586569f533ea40be4fd3806e01ba7e8c3df1f9f1cfc3af4fcd815e3aaa7e5c1dd0441055e0ab8115031d3f2615b8e769ebf0a947af4fc784ba035a7e2c0f7057d3f0e09d84569f830ab41558a189f7f12e47decebf0ca93bb634d8eec9abb0adc6ae41ed8532079c0f683309f772fb414c448186fe0df42404fb9856e341a7dbc0cd05313ed60a381a301b53ece2f682fa876f0fa4754822e82cb0edc0b284849f6300dc0378faf80260462366c6cd02f13d167a2873c9f5b12140d88e509f571b840bf4fa98dbe1c9a7d3c1490d871b0c06b4fa58d9e1b8a3cec53305561a6c7758ee10ebe19ec3ce4fa3807602c236cc4990db13e8611982969f3f0d8439086b50676049415a830c9de7079414c81b3061d1cc6284805907351bee0958f9e845f0334779414d8d7a1cc2002c22f0086001437d4109821205327cfc3171e811ce639c86b0844b016c0ee82249f3b00dc73280229dfb00dc77e4f9b9d7e12e27ccc1b101d13dce0de810d1ee63b1a7cbc43f1c8d1e8e07b811e847b090411e852b0f453e563a6875c9f27056c114834896272d9c584820116253e46086817a8eab1d543ad4f8f817203623d6c55d01721eb27c6cd211732099c6374f8b8ace3d1a7a8c5c71d953cae795823106da069c0d58f509f131d2c7c3c75909790ae60f682b900453e163568e929f07055c0ac85da867b054419e4f8182ae05640114f7f82be06d219ec35706793df6055827a9ef704ac0a34f7983923a623d5c15d0325037628980650b0a1eac06e4ef18a2601947784f7782ae04540c84f75897a3dce77181489ecb157c05b87590ebe3a3c720877f1d3a3d9406c4f718d0a1a2c33645f78bee1a4a7b7c56107bd16b62d686929edb071c7b5c6ad06d93da62b082849ecf071c7554f6584b2161a7b1c0af04f13d86027806e9ebf157c3ac875f1d1e1dfc74e8587045214b413c4f5d816e157c3d64f5b8d3612ea7acc54f04f53cae11886830d0e0d240d88f2a9eaf1d7c3bf8e410eb23a3c15680b70abe3a04143820701b53d5611882769ea712240974025854a00927a8cf2b1e9f1a341a44f4d82a20cf6316833c9e97149c11f4f4989f6391a7a3c6ad0b291cd639a875e9e131a947844f458e9a112a7a1c06301b5162e05981a10b153c0e78185869e83070c0318f3f897a3b8c0a344018d061a1c24284831d5210045f68296815b02b408b818e9dc31a847708eea9e77024c79d4f3d85260a642b682428d871b3c3614f2380c63c8c06e4f3b855602dc11580d91d3a3a3c35f4f3981760f8279bc4991e653cd631f8486829b05340be4f33837a0aac0498eeb1e1a1d7c0d08e4101b13cc61c48f2f8bda04c42254f2d8a9e1642795c231052d1e8e0b384848dcb3a2437246e18dc21e8a5c8c26b172105560aa862f06793ca602681f49e4f1c9c3b084b89e4b036c791ce410ebe12f2790c62b08ed3c360de8f0c9e3f0ebc1f44eff8c5a1d5c2af822b0ef23a3c3908eff05093c7605480e69e370ebc78cc1670c7e121278bc0ab01cd162e19e8229052d16162c586770b093c5606180e69e2715cc1f54f1181820a5a787c5510b9e199a786ceeb1e173a2c0bf4f098a96395a77ac0c11de93c1e0a8817e9e0b15741c483e08d9b3a243664f039df212f2780c2a715f93bfe0d0833c9dfb39940384efb89763be63b087829def1eac06d4ef58ad20a5a779c573052d3bc606d87ab0b111b7606e8e410db91cb6359872c9ddf18ac23a4eed89723b8632b8ebf8f0e1d6a37ece4301b51b9e37e86e69d2f1da43ac4e8d816e036a73ac433023939c60e3836e9ccb012402581b49c8b391477547ad81b2161c3d5c6c90f091ea6008806c8f4f02e406d47a58d36126425c479f88262f8a3cec77f0b0d1e6608185b105891e5e01d8e648f2b074c770478f83a63afa3c0c1bd1d191d8e34f84b88eaf1a6474b453b863e14ea3a0c1c71dcd1cbe31a8e74850f0d94143472b86e61cba03fc51f00fd0fd63518e70850b0d94142422f83a208ba116c1d104590bf61b182fc83c3073c0f042f986c60be217bc36305ed0ce61b0833885130d94144438386e60e0a1bbc37707e9069639581a48e3f1cac38f46d58e561b52364c72b0d91) (ReplayFast.packedGroup 6 0x3b0458d8b69166e15f419ac33514c1433e71c90ce99f333e4131824b1a0933e66e4824f19f1433e4e38a17143628342be83571b913e862d78fa09eeb07047ba41ed819207b215cc1d705713d761528f5c9ecb0aac7b24f23837e3c8a06ec2ad01b941960189064a1031a5c84044c1841a1302800c48d2001401e34c9006a01b06f48064f7b837e3dea11ec63f04793bfe1aa8efe8db30d4436c50b3a1a2433a858d0b321611ff60de87fc9f13070c7c44acf891e2b3a831c02b20c52b162088ac4815b12a40564f0f894e3c3a79bc35f1e6d11ce24884728eaf0a7c3ab422d84b208b280fc6ad06dd40162ff90049c7b0d5c80f47a5837a1e921b9c3731c7901fe0e8807e9fd309cc7f450d5834e06c407350d384b6092467c50d185420a7441b50cf8f7e0a6c3e150cd8afa285a28dcd190412085c586422d80f2146c11650cb806e047a7e1c5ff1f853b8624c8ee0a187128486150c98bca0bea863c08501020a5a862c4bb1f9e0f82861c3f9217d43061e680eaa17f057424150bd807201ba85dc2e305ce2c3a85cc06706363ffa85bc057072d42d628083988437014c0da420f842a086c1074e2f9a7a2d8c06a8bb29bbf377c5ff82d117a5377e17482d3190536060e280bf03692d4e5a98d8121660e8c6f44d81a1622d525a9cd8121622d4a6c0d0b31bbd32be1cf8cae9adb37fc1cf8e2499db33b47178c4d89fa0782617cc2f05ae0bbc6b84c2f987e0b645fd4bf997f20b6416b8c2e97f32fe41778d6c980331346c082ef1801313616c82d7189942ce1d283a11bf542c65b3839f16b542be2d682c4896712cc06181b4a15b074c1bd85090c654016802813b084a115a3fec48f09711fee3fd87fd09c5429624b8c42a11f0adc1785069987232ec1778e209fbb15ac2714f89854a02dc7ee8eea9e2f14cc34c85869cef02e42ae83e09c8b02141214add8d0e1a343334ad782a20d3c34f81bd091e12e43ae87590eb61e343908e890c1a39dc16d817c95ab030c568c1c91e2d2b3e0a98ac8959b1d5425b4acb837a05f2564c1bd02fd2b1e34f8ff88edb1a7c0e08f890ed90e761ce8adc958b03bc8344abf809a01ba55ec78d0c0d2aee15680da87ef16ac2e9439d873a2b5421a908e80f711ac1fb807a957308c4756439d873e0e7425884b3157d0e76563839d159a2aec55c83a515962b2421b82ef15790e765678abd159639141ce8ac4959f0b8c5628acb0c2e4292564c4b109662b221cec2dd07392b1e8478aca873b12c4259839c9577425c56b439d95a20e745634ab9896212cc55d839d15712b1625884b3159e0e745624eb9843a3ae275dc0850481391630b84391d752ace0e18e44940b2acc50250ab8b7e2aba559c48f156542a607b811895b700ac276825d041a07320a6c14d0131010e27e8043040e078256cc4ed03992b062938242957f2afc1ce8ac095a702e47924ac995920e745694acb896212cc565839d15b12b3625884b3159a0e7456d50a7809e393a852c4b108c9428e27c8e46a143149c2ab4f038d423c0a81cc5ab01ee0b12395d039029a1caa84fcec90c15427677284b8a137070484cc1430d9e1d7425e5097896212cc844509588460e12849c08b0a560eea848c5ab0589423e258845ea11b1e343054383805a0e0a820c689035a0db2801c033208126fe801848f093226fa7b4c0bb1ed13be677c85888e4718bc3918fc8a11701340395089809e0e5a843c69b0cb1421676484b8a107074c1105081892a16ec3b1907f9d92181a801d00312bd41f635486228c4b1a943124047808e078257fcaff05b20b6c5754aff95de0bbc57f43f789860fda83dc63708fd41e626981f6a0ef086463b507588ce17cc22f507385fe07da838c6390cd141be17f82c28e5b17fc80246f58e1a1bd21c1c72d070541b630b85d4a0d713642e8506988d60fda833c6f303c114d628d8534a08341040e65065882a0e0a820d0410de1418e13581cc80f701ec23583aca0c301347e9505f84f609d42938244a0bb1c6c371505b825a3fe482cc6d30285415e26981f2a0ab13642e95053800e004c08f505185820afc269801303f1413e0428244a09b01e404a504b8a1201640fc5049802207e281fc07b207d411e2269045809e0e6a821c07b0131410637c8382a07f1bc435d8098a07b16a42e84e6989ce39a281dc5ab058140e603c80988d731ae43774f97807e3e5a260c6ed0d5e1bbc3ba84ed04be15f429a84c10a2d03c62d180f106ed40de01b842f206b03e408f503389f610d41c24f9789f63e5a818c4fb070907c602681f08b5f07540e982948b5b16bc2d6502f8c5a195a816cc0b1b420bbc6474fa180462fb47d0502b835639427b7c0bb1edd40a6246862b0d3606f43d2835d1f793f460e180b91fa212f23a7c0a9038a064a39fc0b90e9e1d2c39f875907c219dc80b502782ce18fc24150258d46172c30f4fbf8d363efa811c1c100c63dd2810c0bd017e008a80fc1510c5a0cea80ec5fd0621406e34d848d097540660dd87590ebe1ad4720816d01ad3e3e0e18f8ea02f070c25e5015839240261979008a0270a64808c6871c713d361af822b1e99403e1af835714c1403624c817e8edb04b42f184488e471c8c3b6420f841e31ca805cebf0cb14026355836e9a3340248058c9304163462805c2190426319a804cb23168a08345804f0b8eba))) (q (ReplayFast.packedGroup 6 0xbf25c5c70b0dda073235cc02b0d72413204bc02b012e1ae635c81cc96773aec6824aff82a63eac7ea4afb95fe2bec16b8b3a8ee707248734745822629aa09fc13f078b1a1c74942f1805e073209fc2910e8a0bc40fe813f04be38d412e83c5171504fe34383690ee60bc410581fd041240444f28917220e15cc53280b91316042c09f8a5b0656452453c413f83760d8c095813f0d961b4436787170d6a39043ae82fd01ae19d40b784ba8ee70bc410582090552404476086a121f205260858f74828b05240cd814485e30bc47458a1685e33a2c8088773220e15cc3438a0f06d223d4760831305e11e3e0898ed28db3067c0be42f1817206ec2da868d0d0e1564347836d034e06a4350896702160bc43c7866d0b92173c2448a1914223bac862905b0eba0e1c509874908b20fbc20e42f186ba1b643d28a0d0eba0d1c38a82b505e11dce343836906261a34343836d1c7219a40db8e8b11ea285c4b389c70ee61a84085835d030203547ba4e8b84b6097c12e8baa8e8b1a1c1b4874505211e5624c87a51d7e401a0c0c4990f4a3a2c0c047458626441c343836d1c7206a40d5879506561d1479e820b225a07644c58a7913ca042c8a4c69f1ee944b676082a921f23f04085869d1ee93cf63438e391e7a285c4e9897704b6097c0858c1a9e7b3b0479e825b04be0aac60d810b11913cf676090f90216446a3a2c6910f2e00ec3a247958d0e0db40d581a70996131c3468795000e002400581f705860d1c79e4ec1a25a0aa4760512d91be0aac4e35107a25a441c50b89170542294a3cac68706da38e40d5807701620a4c0088794a28f1a6c36c5145898e145c26484c70aea450e1cc80c90525145e85580590a2d450689b82ab1b3d44fe25483d8a27b119c232842108b144ee0af85daa2732a6414e894ca26f44dc1928319119d44de497831711b544d648282ab148944ce1928a449b3f367c19283191349367e5508317138132ce66082e717a131fe6cf857d1b392f3e6598bcf05b631fa898c04b08b140168028464a25b44b4155829f055223da897c4a30ccd42ae02c81f49993331c2be8cc89cb7179472d8f7aa0ff2bfc5874b5f8b7a41fc25e4b578b7a42aa0edcb6d03b62d5a5accb5f16e20e7c5ac512da25a240c14d8922a25b0a741538a22a257236414e899aa253015c228839aa24f27d4891c1c10bca04ac34f9122a24b449c481829b224a248a893c29d054e288c892c57307322d4a891c4bd0eba4486367871b0f1a43240a182db0c0d447e2be8deaa23b38642be8e1aa23730f42be8c3aa2331a5c2de860698ab331c1018c54a22f2e0406a8b08a22b1a7c889c1c10979444603385151619443e87083252201443650882ad1221441e88382a3055a2422885c97d0546259a873c4c9098e439a884c2a500c625f237ac1e10dea0aba883c8f5054a2822877c06321dd440e8818cbea20b103408e51038afa32f2880c8cb054a25f287fca4b054a242a87ed0fd141d1cd639a84bc8b031a742c050fd8712284a87dc69f201d2f065e080d516e143e646582ad12cd43de18f8327141543d60859098a1e704440a150f1897a044477250ef80ce23d27e0cfc1123143b60a1819f02f143ae28a8a16a1d30c944c550e79d0e03a40618574a1cb07241b750e38a1e438274bc62f1d2d438648c8767854a2952318c6310ecd437e5dc80d516d1437652b82a51235436653785bd14d9433e00c80b0a11b129c3334291852232f2807d09f09793c3e08889de9d830ab44704cbb8862119a561c40d10cb185c233409b813612f2430c5e50c15026e3ae85e52119025e04d8003012d1e3e74987728efb3b2425e477394360ab448d45818bca1604305878d0ef91ba63af877f0b010a46343829106d10cd619a8a168d5f069c0d880e28c9f07140c64649825a3cfa323c04f0731145e2b990b4878b1324263878e866b143c50c42918522326c19a826384c632fa19ac3130d1a1a1c19a83c5197e15f428b86690cda3c3c2e484ab14d629e411189e50d3e016c7b9898a8a2f32fc2be8c9b0d0e29ec1ae8e3913c90f1610e80eb161232fc5c080d50afa245a19acc9b03f60c4c2728559011a403c19a8cbf0afa21944308a7b0c8e193432786491586314c65d84fd078a32d428c8e690ee21dcc37486af0a2e177c3b487890c0d33e66f683a516d50cd610e8cbf161215f453d864d198213ec1d28ca685230a4419a8b37966e098c1308bb8966f2e941328dc8866b436426484c7066a33e43c7c28d03ea0044120433589921a343438ec10432326c3c790cf166e19a427d83d5197e3204754857d066a31723c7c68d0d221a1c17f878f1611433e3468345068e0a340448240966f1a1c8678c9b06da38e459b82ad03922384486835712350a46046900f0522436486dccbf04c6326a86cd0d71d833b0450b50d78406314a807c68d0d0e19a43368f0f0b92122425584a3197e326c2be826313ca29cc5358a7902a61a7c089878085231324263829103ea15d4794805180a201641f38a6187822d4a148c4c70d1a1a44343828d052229841a283491fea0bfc83981a701061e3c00380e9016129861468cf90d0e433c10c8a61006a2c22530c687051a33e4867821914c2326c59b8ec18afa32fa59bc9e5201e29ea530cb37051a33e40548a6119352cde26584c705fe41cc00982c694c3) (q (ReplayFast.packedGroup 6 0xfe4396514b997a07f467250d7841a435a8a2d0590c0d44e618983290c0e179446751358216439a7a2c3250d3e3d127d3c1bf0126042c7d3512d8d3e12f2895c7170e420bdc13f8338a24b3b9425b5111892e06fc192869f1bf603547b94dfb82160c9434f8dfb2131442e09d8310a1ff042c1ae87a509321d743ad86cf1d1205040cf8acaa1f3082c5ea50e786ba0602871c5470001437e513829d120d41fe46582a112f9367e50c8919054229524ddc8e10542275a3cac91b0542295a03bc69f0b7a402a000c6871d2601dc3ca898b000213dc34688d922560a9c4bb8e431e0e27046cf89a50bca23640e185510d3e262c29689c306b616f48409001201626cc4dd8961095242fc86183ef177a26e2154d10b05520a7c4b44afb8de22dbc1d18afa8f2b1a1c74990df0556000427b907f1c8601dc3ca88daa1bf41fc03b800109ee390c4c6869d21bd438609884488f2b1a1c71c88c70f2a154446e479586b21e5286fc52d21be15444c750df8d0e16f48058e3912a9402e24c87a506ba402a83fc6871d2601dc833d0f905520aac46447958b7a1e52711ce2313a527f6085811113f93c3e0858f0ea0cb296c0808a78a09304ac367878d028e0864430500780c204027e7c48f14293eae34f912313ea3d161ac8f449f4b016c1114f45838212f43ad8e89021642647ba819f01aa05e2391c3630e453b4676884ba9e7b44e453c4f07865207941104eb18d0e1a3c745c32b0c39388e4f282a711dd30067e082a922692efe34f8a448d9b054436646f198022efc3788cd49a0330bc6608bd105b6320257dcafb20fd139632986790c0d025652282a7129901e60ec911080ef13941e2807700f2340412d824b04c2317404a8b809a03326c12e90d3174a02567d5809495cf0ca41b44077878a139400084f9098e441c03a857319ba285c481912516a62c7403180070192451428b825d202601dc57345818a1e1602272c3c509ca441c2b98075000213e42638b53163a33741c391450a2e0e64147800720263b0403b81b91a02097450788f50d4212f47e78e769a032b9c5db83a5175d321e08581428ee7013c1f346f185b60bbc64344e5800213e427b84c70de2016c1e28fab0ee6388c7218e1b0ae6191c68083131c260aac272892e9a03386c2b9868704420dbc14681c7188a299c680825d176d299e0e0891914ba299c4f386a1097a0d8c09580b90eba406436781409c871a1c347832f0c39388e343868f0652088430e81e51c37438414f82ab124937f687f829f055624723b9c0010a5a37f2378c001044e0cbc3b9852d06260ca41118dfd038213e42ac8e13053e0aac04a89250ae6079c37890b51a01384e48c8a5d00c613926fec5591bf9380e34d8495097132be7a283e0988b32bc65e4c2b838a12ca611cc2318560e7c6224dfd83821be2680ccaf049233fe680839f19fd35b66b68dec995f32bc6534c4d825a31326fdc19f0f01337666e8219041a2c226f8c1af0621378609590c899db06f41a98f0682c3121423f81611d61337665e820b16cd329634f8bf8989b0e242f1844a97f3070476a4bcf8d4212f25dfcc0117a92dbe5fc8bce8d9b06e4366814283b737840ed4b3b874a0e8c6524b1d9612329c1d28cbc8e1b0b5c17b46f98a1e1bc237bc5e5063e182a378c6a10dd212f2369cfa5028500061e280008aff03fc0da413f827e14ee52e84e582560abe3508f3e827f1a7428781c1097a3dd43ae878d027d0a4623383f908c908b6223846483c3059c0af840a827f0bbc30640958992131c1118227051a0904194904880831a7c0a386d30c0d0006148813f00023a2c02080798d0e0da44c5831306520cbc52d912314f1014609d830e808f1bbc38682b080833a2c0fd84e500a201040f0802b20c61bac37886f70de61aec2be8e610992011c2b982411a0601e411682a50129011e26484c70aea191c13e8dfb045a340c146804719c907862be8bb68083388c02881fb09962ee456d86eb0de21bcc37c850f03c213ec01c806f0082004c026822106520cbc1618919054a313467682d919b9078627284c71bd61bb4027839b1c3601bc22680371c26419488d405183f6139411180510afe15f40f086eb0dde1bdc3868bb71e7a09f414682af045a035458e405184460774113832f065201445b78bbf01aa232c48589190d3a14ea028c227065e139402890e2963f00e455f4b15a0ce1baa574d0cb0e23004c037470b9be20e7c70146ed9bd6388c1cf8dfc83c30734831802715d101460fd8bb91c86437c35c4001827e0a44264800104be092459d8fab1c8500067d58051011a07ec272898b122e06fc031800114a602dc113898b00c606fc189832914b604ac36181468003245c046855904fa15cc1588a650e121c4438580b90dee1bcc3bb86ed01ae073435f80010e760f841ef838b00fe07847338b1f051a2c527d5c6871cc238e436e4a61856e2432028c0510afa15fc12f8a611e7b089c1118b6706520cbc0ee910921fe438429d88ca94c301442be825f09ca15cc13e81fb04462d9c14681e7004e340c85a81cd0dd61bdc03f8a611c11014626484c71e7a15d4263822704460ca402881f89e7b15cc11181e7216a2da471183a31bf9390e682828d044513fe0e184bd1c86035a023c4ff008d3aee189832b14b6262c09590b91e7e1b2c33a8e358e2e) (ReplayFast.packedGroup 6 0xc4c700869f00fa3b8c7f28a6b1daa296a771ca5f14de3b560958ee4949f459c5274ea78086367c88389bb062638047f287949c7b41fc4b34e018d2e06f43794b5b82a20d3c0f14a718382044424a909c94cb3b8c25c4911838a030c78e407d8d0e3a4c03e490f807604623b6c5210aad0ace09582b28e7f3b24304470f8d1a1a1c384c4a70cd51bce1ae86f28db306e425c875d0eb61b3c74486d902851bce24c85bd0c3f3a9c25c442f9c7a0d5c0a88fa88713143c30443118652439203ec57700861a3c883870920120cbc0d483111bfa0c3403e85ab1c850c460218577220e440438490090d42071c87a838880fb010c3438577220e440403e86f3025a1c2480481b7065e1a8425e87590e761d7436781c7071206a4000868d0d221a3c186830f03ae3adc188856b021605048848909121e02ec782407d80861a1c2bb910722021c2403e832f2012071c1c481a90d1e116c30f8455204a10bc21490dd0932042c62147098086386c88087090b6637f2384c0431c3615dc88383290a1e443c6ce46f394a20a9448945b3863e448a2b7c56f1fb901f602186870aee441c0ce807c8713275c15288e086231f1427182a510a104fe2338e5e80fb010c88080431c3601f434e81c1027e37f4095831f056717944c4413f80861a1c2bb8ae7220d01f652782a51221010e000827d16b607ec09f807d019e0acc38486f3202a15a44c5856914f21a7c43188671bde07040218a711e0e296c18f85b30eba44b2021c1c10ad229e434f85730ada15c413e868f00850266244866a808745dc52d8ed502020c7c2f28043201d01f62b4813f00022d6c03e898b0ad2245c0df886310ce37bc2b98a650ae2156404c831114e204b405c83890e7e0f84225873b0cea3e1a188c68f14b102662b48917037e218c4338def14f21a7c896875d013229c47838a5b063e16ca04cc5730ad2299448b80b90ab206fc53c912d0eb21cec1f0838710c63f04832407d8ad204fc4c58099027e15a42b98a650ae201f45388389072a37e204cc13f0ad2262c22f807d80022d6c09f83110ad2245c535868f1c02296c09f85690ae629945ad81fb04fa156403e809914f51aee24b810d096e043e7718140813304ac0e18111062e449424b917080fb018c0958363038602e434d8fd1097a1d743ac875f05621b3c35a8e410e1e050403e80d70d7604340878098862315a4535886310ce37bc233898b0ad2245c53c81c30d3e12f43ae878d0d1e0c4453890e90ed90c4648b831120cb018c832517b87fe42fa2d9c78d0b6616d47fc4989822216fc8a2431183ca04ec72f85b10621101634685590342052c0a983df13120eac202848694b3116c52c51798d4243d609581c1062e43d28bbc1e514ce04ec3238311071a1cb2700c1e5065a0142533c1e5044529661fd845388aa114c09c83988deb0dfc1bd8452871b075c1bf85b109c504fe5ad813f055f1a1c0cec32f06d104fe3438b5b0ae215cc09f839508ca06744c1898d130e143c700419d88ca3c1c52c819d21ca0dbc0e38e191bf2143c1d18a66833b1a841898f41055e384c02d8e86827f15c400086a116b63c1c34381fb0ada15cc13e85590d1e087c189813f130626344bf850f0bca218480787910f1206740cd81c30e521c5c1f082fd071a0e2c37a421f86de420c0d4821f08b2115c1bf846707f6138a09fcf07062604fc7498e139232448c485413f8626033c0318e13027e143c65e4bf98d1a15644c1897f1196261c1b181310bca070c05c84bd1fa21d743ac83ab0e9a1da435a844908e2052c1f784871311087e323839903ce087a112cbf9044a04028b9c7e50fce138a8b7c86910d6138a886c5ab0c3943f601a80728b6717b4098868d0d1e1d3438d85b2a1e30aec1a350eb85da332a824c1c1225a41243ae509985b6320a772c1c1021a3b94763476d825a1db47fc8417213132c665883a119512d6e3438e9316b53f06396837f07f637ba673c3fb08cd2d6e2b48fc121de01d42b8857316ce2d8c6738eb10a36116c1ca8b5b19ba43f2758c50f21d5339e2b48fc121de01d45b18b67221a119c6738513042e45cc5a04ce78ad200048778b6722de15b450b857d16d2155c2e190f11d6204ac5054cc78416331a62acce718a945d6787898502262552673c20d19cd16ce2248fb307de0ad42d94ce783fa339a306cee90239182630686750c1145ce0e083130656296c088812b224a452c24b8a7b22e33ba44f2516f8ad215b42b8800122de1f14156886310ce37ba3e2c7c50f86138a8b7c837107637ba878c6a103821a1c347861d062643c27e0d0671315146e7e08a78842b146c10a8d18a21b44345354abd8eba16fc55e516d8bca218415b900f0f12066c8b5c717219145a68b482a7053624928b4ca25053a24124ddc9bb138d3a9e3ae875b0f1a1e1c30386791d4d459e48882a114211e563ca8a1a810f021c12051659c3237941cf8df8a2c7042c4f39161a24627628afc11113a1457609590b8a2b72a748918a84a2b307048abc12b2249455605d8caf826232ba55ec5e515791b86315815302fb1954370817c9f373e6c81744e58b7a1392657c3890bda32ba8a6c465229a119a8a9c241010e038a8a8c12b22971a6c79f4d959b3a36541cf8d8aa1c7108c22c50d7a1ae452a000d0e30b22000204dc1bd0135453e28a83a8a29b)))) (q (q (ReplayFast.packedGroup 6 0x704021829d00021a34343855901760da41898581065201f447987d90fb624ec49884e3069a179409587231312252c526894480fb1a7c0e0829d06ca0d6c03e85bd0b32187c34f81c10912123438c85e5127a1dac31689330f9a1f3c31889348e331f243e58929125618c68bd84e28b33239c472862d0bca16622c0c1c1053a0a6c86f835b00fa16f446f87bf11fa1f0447d84e30c5a29347df848d120102ee34f81c1053a0a6c1b286870ab238e43dd88f311be1ef447484e3064a01f405d82bb11d623942f2812b127a1d743b586e3097218ac0a584891cfe23b228ec6871d26010c14e86871c7223ba186c2a7078a0c3204ac1670129143624e9026861b010c14e84710a1a0c94021829d0002114c28e42bb8d0e1a3c19482bb06de06a4186451d8d3e0704343835902161bcc36c89450fb21f6c244848f1d96252c4288e7e8a1b1a7c0e0894f064a1bca153c2a71dd211c403c800103821a7c28689ef103a206c2b1856509c60c9428e89eb0bca04ac4c48ea713d9147615380790a1a010c3438f791dd21472286c07908e20a9c7bc850d064a010c34f835902163b5436c450d80863d1449142a78d0e3a4c1928079054e16043438e390a19166649e876a8b030a9c700915a854f0a9c3438e3900861a1c28ecae70a390a9e0dc80430d0e2b9c34f86f3144e0a9c493451d91c60a9c4e444538d3e114a286d12313d511c603c83c508e108fe294823e88e3386c2bb91070d0e16cc5738dfc88a7070424b89bb021a3b1c77282610eb6067c744817a871704b42f1832513110ace2f1812d20b2182a10fc12b043e0acc47388eb219216fc08887190e26423a159c21f056e239a10fc1b9025617940858989028624cc36582b722d5025624e8e7e80f31a1c74980790ad2010c04a89c10556236a04ac5730ad201e4000856d0ae2010c34385590d1e1a7c04a88071006236440289af100237bc15381c3017216644bb84bd1fa23c1c3ae87590eca269438d878d0e760d8c2f28caf07c21da44dc83870716147410f82b30626049443090c90c0e069428682b70b7a11c431840958d3e15cc03c80010ada15c402186870ab21a3c15590671e0e143c4678e190bca119410f83130b02403c29981bd0e9501e603c84530d0e3a4c2b98569155200042b6857100861a1c2ac868f012a2534783806301722a846578ab1043e0c4c71c8fa714050ace159845888a71a1c749807908a63c1c02182ab0d0e1e544974453808615a43438e9301a510162d485c708ce114a03cc3c50ad2010c3438a5900f23c1c8a09123125a38e47d540798ad207042b9912d0ebe390452c8043080a01d402180791206018c05c8fc7161129660e080430ab21be4296825f220529465ca8ba0949f1a343438669079e19aa4ddcee5033e26ea526c4a122f526ee0868ed28e1f24b418f810b1e7216d42de870f129d24f609585e522411e5635090f51c7223c23a5c8dd1dd2231a202ca37054e24f2157d12d0bc6427a0cec489088504de7608e2281a7300404a407d83821a6c24a84b90eb61e1c3ae871506b604442e0908704be0bca021c0d3055e010c7c2807c808701f420280431c7a15942b380d30ab21a3c09b8fa9025606745278a5914a23f042f690b906361b2c38b874b05fa3cc40ef8a4c833b010c7d4812b03821a1c877819d0d760c4c73889ba833b0704877914b0d761e5477489ba826f010c03e84050aca034c343868f0656443409b407d81a6067480a819d00fa262c0218a5301a61a1c50b90e50656296c0ef80671d75067606980430d0e06748834fdd802a0e627e0ca0922aa283a29bc53710c13ea65258a0b0542242a782c68d0d0e1224782483b82a61ad236bc6d70ea63a0a3e2c0b7149915d626984d90ae9101600085630aca1f14021883b080929464898a130542294279cc12b0bca4512202c5650ac6010c00087c5080a3b2a78ec3a50c1104de186830b026e07d2771c1630481034e1e280d29d4f171c5fcc68d0d0e2fe2538c69b14e1384e34d810b09321b626cfc1b301d11b4e09686d282af02a425480eb01ce43540ab818f006e4082673c1b301cd2fe62a5908c87f7119c22a42b399ce115a069c0430d0e0acc6cf891906d21a1c18983291c72263452e812b00fa29e40e185630086458c4f380d314c61a1c1b681a707f5034e1a780d287f7279c4c6916314ba04ac3468347069239ac120808b090e29d4247912485670acc1fd42258d3e08921fdc68706d10ace80882b31c260fea428c1a706d920ee42882a110751016868884e87f71a7c03e804300021a34343898b119625f43f287e712aa38f42b381c3016e3b2c194898317f20fec20287590f4a12ec4c784891e3910161b285590d1e1cec79c8405070e1ad409284589c270c4c0218e1313760ca48b04e1383820c4c34f86f31d4e3b8c1948e131f0f042c8114ee38626010c8838ee306613c762e38f058a96199a771c5650ac6042c0e080010d1a3dac0d38ed50db212e41a7875d0eb61b3c74481450286067c0bd80d5121a43c43e24ed58d1a12242a5812e9d4f0c4c02187950652448c52f42b38d0e38e434382b306d12af606a90fe82fb126c0be42b39d4e0ca418982b31232263453689e714ba070c085849722ad0ace753832906261a7c55e895513be27640e082b2957b1a7c1898ed5130a25fc55e8ec69dab) (q (ReplayFast.packedGroup 6 0xc4c3468559225a1d647478995054a02dc8938289021607747d28f7482f301e404d827b054e0c4c343836d036e1b0c2968555078a0a9c18985590df205e2361c079078a239c43086c301aa15544798a0321fe2ada497c2e9187d10be085842e8c07366c70e86031c31026e03c8f2d01351bce6038d5105ae322a04dc3c5013625120bcc69f11de1bcc4a7409b80f226241898329135e24bc1e28687038638e434f809b097a1d743c6817912c2269437985e51386181c2da8a4e82f3070c34f84bd0eba1e343438e390d1a1564152857d12ae264403b83630bca267c30385b50b7e0db4474866b132e069c139849f1d5a26640bc8992935f1a1c03c8e39125e1a340e1869f2246265415289f522221bcc54f893f1545265689181c30d3e27ac88886f314fe24fc8ad498980f20f1449789890d0e38e446381bd0652233c2f2836306261a7c34685590de612f446e875d0f1a0db489c81a70b6a16fc474866b11a609cc24f8ead11ae05e4468498983820ca418986871c721a7c046868d224623943798dfb1262252e244893a854f089c110804d054d25263c38650928f1554336457f8afe008a497c3c500f224bc79688e6925f01e4057892e928b089c1108943806a2afa497c0791e5a24bc04686870d860c4c1b446c38d0e0da419486c29277155409746c38382018c4798a990d862a82497c079015e02341e280790d0e250c1b4868d06260ca4497812b11e2042c0e0893b0a9a3d4c89249438d0e0da41e2832910c124fe2aa84a7025d24ee46d88f1226a2542157c69f055d24d62de8608926703dc057890e8817040c205492b864a13fa494c05308b1190e3b486430c09240601a806e8d873dec05b86c291fb070c87d48f3854a27c48bc8a8291db06e408590ec89ff1a7c0318f41034613fa474c68d0d0e19a2430c8e7129a23c48bc892e81371a7c04d81c3097a1d743c68861134a0a944c8409b8d3e231c04d88ce91cf27044ce82a511b51c2613b836d010a069c384483b86de06a4187481d85c62c2a09ecb63027a366a402c46503b520060c9843303191f6e2a48590885f0adc21747cf862643923e5c55513851a4624c8f9a8aff1a4407d857e8f83312466682d71af51cd60b1913a874f1cd41d347bd8a1e1bc2020c1c100811ee66b882d119811e5664d8d5905b2372a3c7c12b05ed1d2e6e487238afa371a38ccb670afa2da2389c5ab05851c3e06183e68e131a341a386308dc70ff422a46318a52091230fcb631c320e8c6fc459996c637941d28e18827b04f461b451d838a029c07144718a020e52229c5bf0b7a26da202c1a91b3d0ffe13c834704890bce07b82f2861b02ac07542f3a042137c16142a78d1a1a4434382a68107020c04081b480a7014c1cc42bb856e3eca153ceb703f10a0e0de90e684e3069c7cc4079878a01e211fc0f9023106068698c9b049631720b7c3251c0101f60d48ce680f3010c000807d00f20a7414f88db0f6a1ee446c8ecb02de3ba446383590a96060446881510f1e3a9c469416f80f201f4021829d053e236446e8f6d118e01f40218079053a236c34b829f11b200043da87b91d960a6c464816f11a20aec89b8e0082df12647a682710e4e099436f8cec80f301e403e899d00021fa43f58043119a0aac4cd8ecb02de3ba44ab83590a9606044c981510f1e3a9c4cb41818d1a1a1c3348f6b0b56069c75a416f933e05bc7b6895682df070c2b3899501721fa43f58ecb0d1a15641af80930f4a06043ac875b0e763a241ef8acf201a0eac4cc814b090e0ffc0898996812b20ec365407d80f201f4021823f053a11c479e80951eda23c204ac16f00f201f4021823f053a254434d80010faa11c479e87d71d9645a41af8499012a250c0868ec70db21d643908f4d12720aec89b427186be3d3471b902e812b010c1af8001053a07043ea87d71d961e943ac87211e9a24e404a8949226a0994800423f80f211c40b7807d1e7a249403c8a9d008608fc7b689f0847f06fc049913482df11c403c868700fa3cf40e0816f06d2010c8b48ee913e2042c000887d10fe3b2c1898329150604ac10f8ea7152505be000807d00860a743ea807908e23cf43eb8ecb22d21a1c1b48ee911e2042c189832902de24ba10fc497224905be0958567127e07042b285590d1e45548928947092e10145fc89428133042c0dc86970b7a3ce203ec07d1ef201e4153807d04e20264192869f0aca158c7748043053a0004346868706d20db419881a7050608fc0b788e50f761ef447382b71d9608ac1a68cf70b561c2410f416f864a1a7c14e868d0d0e114c08583590db205bc24487c90f9624a47a8866a85070c9434f81c106923ad41208011003207e416185ab0cd6122411184b900b61d74367893d028a042c47240998aca158c021829d053600043468687064a1a7c77483690652237c3df87c108a6042c1ac84e311fa1b642e3809884e301f402182a7053a11c403c8f7905e505e674b87fc82df070434f893d0eba12e424486ff025617941b2810b02f2050c2da86cb15ba1c5c2968c951bc209fc14182d90dc605bc13842f38d3e3ba447781b9220e010c343832508a62504573870e82f3042c0dc8607228a1e443c5819f0dbe1c4c0bc825d05e501f618682a708e201e428e85630ace15947c2807c8b03448c44a40bb8b7a1a7c30f407d8d3e) (ReplayFast.packedGroup 6 0xda469586ad054a26ca7b2c18d12b60d3c2de862d1df53d8616d8c769dcf1d845e7479d8f3a3de44db479d831a256c1ae879d1bb71aac749479d936a1e740e4818d12b60d9c18981bd01751e760c6849912b51b9e355836c8d1316f4695418d831a26d4322c6ab1c7108de1ad879c81bb070c06e418d831a26143008ee9136e071c2ea85bd06b63db44d98d2b05560a7c4698ee7132d06360e38ee9136e1fdc3fc864511a63a4c053868906ce1b9c19489a31eb226ac0ad8e33046e063407b8f9d01d51b9e0e38f6b1366191446986e7132e3ba44b882a3136625c42888601136e17542de8d4e8dcf071c1b38e930d0e029c7b589b30c023ba44db80c10dce3cac14c85d50b7a26ac10e835112e214446ed4645838e3dac4d986011dd226dc3228f2b13563d844b882ad0baa16f41a88d2a9ec33c1c4d18f5986a21b0a322ce390d06071c1b38f6b1366180477489b7132e0d942af82a51eb20ca42ea85bd134634ac2f283510c8a26ac7c98e9c9eb3071c7b589b3132e25c42888f509da71aac7694f53865617d43114f51854a157c3508ef91bc13cee3508f651bc130260dd8f3a980330046044d6987a635ec1ed46f58dea11540da80f92041309e4578d6905ae309a7a6c4f509da363a606c4eb18193d167c0818c9e7b3b2c2c74e358032002408c4ce18ac245525cbc19b1c692dd66708b7502ea2e5a6b9c44308bd2ff646782b711a1105620a8c0508262ff220ac41b082a35ca58acb1503993cd64bb810b13a51b0e18c82b70bca18b4361878922313bfe356858e8d871c5c39086c29df712640de8fbe8b9b06a41b74095812a050a2e2c5cd0b8a138a772c5710d253b8e76585949db707241b34ed5875e3eb2769c32b1ce13b060b3863f068d3aee27b858c9d5b133c27085d09cb70c7c72d4ea987ca0f9c34781b308b13a9e0d884869963059c79a4c7d894611fa5e6c63b0c7a138a5c5c0c31d49164e35285928ef300e47b0470581c212ca041c08301c22402225c6a706d10eb628c83ac83a32f3c7ca844a80ff074403f46818bea1a4a322c6a10e0e3a3c38287610ef21a0477586450b0d2c3602c8b0c967717cc30e405580aa07e2457c8af05de0b645fb4b07960e2cec6584b0d8a120e62583cb0d160a0e7c58348af979a0b6c63e48ad915a22bc2df88c4915b17042de88ac95b70a5414b80c903ed011e12e8adb041a011a158cb8b056138de34b862d067a38dc32a4e978b4e16943494e7f83760d7c049817e9c7b045408b8bec8e4b1c9c3b087250e3612dc25a819b0cea0bea711c69b092a17043168fbd096917be2f885ef09c5386e3548edb0bde170c30e4e058bc6182a6fec5f308b6186a6fdc6ab21c937e60df8fd89beb1a34353854d0b1d378635090169b3f1a7480b875d0ebe1e343bf86051b2719fc2c44d7b8a4a0eea6a8c5050d2511c639882990ae611c26a6c5af00462fb4026829895431a745504cd999b230ea699c4f720d6155a5f4cbe91a65351e26b8fdc9a73134c0294d29898e13442ab4aff83760d7c0498afe9a0b148c2ab4cf5894e19ba554c69d155133b6046827899af077c66b4adf8d1a1a0c2c947299ed23dbc3948706873b0e7456f4ce78d521652672d01f03563952670c17302ee2f8266ccc21073e30a2666c5130b09330e14f8efe989313d46244caf863e378264fc4f120c501462ff8050992b1424855440189021002645c04f22612b7656e8bce8a2f140c28b4bb988b21192087c1c1021d2e46005801300e52ac612a8ab084a709545c88bb904a632fa5c9d0d7172531d6006801500e531c602790b497f33aa41e943e38a020f8c3234b1197f22f623cfcb110f3e351a5c9cc6f1a82080466c4b9184aa3412373c0c101c5147e28181f280ff147c373807e8dd31a8477d858684b31a8437484ba84ab096412a8b9084b309645c0426784ce2e4a136ca0b12ce040450c421f837a043410f425984b209b462d4c5d838244920a3c067028d2b8e1d283a11c09270628a8513138109461288ae298a7075413b4c0d89e63352604cc091826104c6064c4989de13ac6694c0789da13c427a8df49803300420d84151b4530066c984171b192fe620a8cc297d3353420d8bea97572cb41088afc9623351c20b841b1a612c0e5d58b51160608045884bab9756327c1038c50975707fc1098ce097432ca46a08b67874a34ba589cb2b18e2084c6a44ae795ce2c4a5afcd8b16820e946ce4ae795ce081c1098c5295cf32f40ff8ce48b632d346e383a51b5915fe0eb857e881716c4205426b98de09ac5cc425784ae2b9a584cd2f1a720e7c6a0425784ae33d41288c7495cf33bc694825518d12b763508ef8958f119c55fd0e308c92af618f8f3895632eac67d825319412aa65e7850f1df12a86287858894b334ec6a4839f1a6529360a9848f1595017e02f81468f3f1e7c5f449bb821a42924d7c1b91f211ae612986b8932b3b347718eb4931310cc233494588ce0ff423248f389ee0fda473c5bd1c39218634f8b5e8f971a7c3be8ac68d8743240cf833a82f3075413a409b80f205e404d8f58854f070455e913482f31a1c71c868715ce05e2144c3251c2505e60bc8079013609ec15383130d0e0db40db86c30d0e0db40db8079013609d4114827b0a5a0a24430896100ee1f2a430c52d054a255c03b8555133d0a2634f8079054e))) (q (q (ReplayFast.packedGroup 6 0x7f40278073006e3fec87e8ddb192a425c02d838721123e1486b905f03920db41b382750d2a0c4c19886df02760d0432781b50166080c0e08f75097a3cd43ac873b074e364c2bd83e11471080e4bb89791bea254a0fecddb00f2013c87e82651bb607f403c804f21fa016c1c38eff166e285c50c89670382364a0fecddb00f2013c7fd90fd192a016c1c381fd040626d477f8e6f05520a8c35081c1189e2952737c38714f2262c34f81c1189d26d66ed8079009e43f4132c1c91cde099426389b49cdf072426889b59e2a191a132cf791e8e155a101c25d049a099410189b49caf030c725c1c901cd37d60de8d938d42143c1d34d0fa28e292220dcde51c3a106c61b4c5f837a123c7684c4f8a2a0e9a5c4c499037a3bb25bcc6a30c3a188c2e5845e934714142f9904484073f9c627820318bd07f65bc81fd13452de65c4820d16f122be1618d008ccf22bc33345238a42148c3494ce982560c7c7ff4ce592d20a94464495b92b60db25ffcc4717a60b645ff4cd785ca0b746ea4cd38aa6150c2714cad895a35a228dc28b1efe2b02069c0d30a350dbe342836e995737bc2718527052d32a64fe811312c1315e2fa902498931a8c3114c278a42149c7884c1d89924152081c1031cbd048e2518122981304d44d84c078d1e1a1c3114bf5980e312465584e719512fce2e185c909c52e1688f8de896f71aac7a94aff862e2a0a564ca25054a2412559c5ff066126de3539070936b26d4101820d18ad26d666981fd19d126c62f98454935b0a6472a89ab80021db2305c4d90c15268e1018b8492b706ac14c49478d4a16523fcc56901351fde13d808504ed1f6e342868f0b291eb629382730aad1e763cc8e628ef7030414c47558c5611d60a984748e8f149c1398e448e4f2f3c3ae87331ff91c060e1912c8b071dec2c146ff8dfe23d403388ca8dff019403189668dbf17fc88546c79a1e0b5c5f94667984e32b2137c50f04dd182e11a8ea08bef0b6417582ef17e916e62dc82d705d235822dccc1d05a23012298c1e50531147e72583ac8a1b04ac82e8cae88eb06f42478e950eaa11d2220c4410ba512c60578192873b0e7474b43b5896217da19ec33d02a21c9c36f80e7011a403219cc3f90a190bf61148338823f394c08f42799b26182a137c6a122d906961b1812b034908f62dc85310ca106b625c841f0e8e1d6a0c6c4bb0eaa11da06cc79d11a606b44b880d900ca08f206cc0d9130a06b44b881d90f3a234c0c6895b04de01b400880b116f509be3ce88d3031a256c06c8985035a25c401a8b7a847b03644c281ad12e207643ce88d3035a25c406c8f01130905860ec8afc81b303644da816113661e7446986ab0a9e114c19589a3035a25c40c6895b0fee1fe411e8e6f0b1e26dc4cb851f06ba0a8466b423d8d5637d42a68e7b1d8a172479e41ad82c226cc7968161136603644da8ce7130a1e7446987f90fee03644da8161136606b44cb829d031a256c04985671c8626b47f089b70b92170c76541ada01206b419786ab0ad239bc67285470a7e07a42f784e31d2e18720b0c161130a06344ad879d11a606ec350823d04de3a540468f5f132e3cac4d5818d12b6451c4db834f02c2261406c89b50d560da413c832b056e268a137c79d11a605844c2818d12b606ec11e8e951f121d6c4cb8e891e5626ac0a8834f159108f606c89b50d5606344ad84990fb626da0b0c79d11a606344ad8247012608f43ce88d3031a256c0b08f37136d058606c89b50d5606344ad87f70ff209bc244848f136212bc31b82fd0cce17242e18def0d2617cc2f783b502c10bf60c6895b04de123c4d88637095e1e7446982ab012603644da86ab0fee1fe429685410aa21eb42f789ad0ae61a4a137c79d11a606344ad80dd86b23cca06cc79d11a606344ad8337130a024c4a389b3055603644b880dd00ca2aca06ec947136603644b885110f3a234c19b8985031a256c79b89b70d4e0aac0498489091e26c406e86370a5a199c2da8d9e847b265c6048f8913561224247823d1361036606c852d0f3a234c4a389b3066e26140c6895b1e6e26dc35383591e66122424789b10c6e19b206cc79d11a6251c4d98337130a06344ad869d0556024c0dd87ad1eba26b44cb80cd0ae63c1c14c822f1346077411485e506b20c6413786ff0e021c6c36382fd034603624a3c6ad0f3a234c0c6895b066e261404986010376251c4d680b915fe036403c859495ff06344ad879d11a606ec720875f2259251e356879d11a606344ad8337130a024c0dd869f225a1d7c7208207132e3c7c72b89b10a5a152c2478aff136d081e14e80b701b1081610282070c151f6e244848f136218dc4a34337866e25c4300879d11a601d423380650a2a2db2229c6ad06d10cde300879d11a606344ad833713563cac4cb845306ba26dc353863906da069c75a85550cd204bc7f1848904f602347c487db1365114e19b89ab1e56265c3ce88d308a626cc1528d208e4b18e40974453866e26ac79586010d5a153c2338d230136163a19bc4530652268c189818d12b60d3c7b282b7136e09e44d9854d15be04bc24482b7094626c43928fc884f306344ad879d11a6155413c8489091e04bc31b89b084f305447758f0d0eb20234390827904520cda229c44b136e18043ce88d3031a256c2ea845306ba3d944d58f2b132e) (ReplayFast.packedGroup 6 0x3b1434f848104a6445425a87ff091e0cf43ee42538d3e12041bc837b06fa0dfc3ae87590d9e2d4c02d84cd0ffe1fc412988070fea0d8c287855d1c2238242378768899b12041be837f19d2222c4478e111c1211ac2538e1e845b08b416288b309b6135426684df0ff6070400e837906fa129c1e8852d0aaa216c2b088a50aba3c0c14f88248ac30dec1be8df50e1e21dc01087d0858b0b1400e449f81360f921e2c017001e119403783c48903127c73d43718d4e4392116c22d0ccd0b161bc837d0a96129c1e8401d803a2314333880f08ca0c941bd837f0e5a1602010c1c31e7500761628659003a202c12991190f121a5c1b2837b06fa38043ee84810ffe18ac3b485590ac2209a00ec01d0cb20b1426f84cd0ba60de41bf87e706e21a5c2de81c1004212042548443020e221c24684b91be61d74367878d1e3a0512010c69700420de4007837f023222542219119091242121b8c82f038e3dac45188bd090222e43d882470cce0dc40e0848d0972195c1a8889f02b6105440080a70fad195e24088b9091a12e43ad87870c560de41be86570a5a02bc89f47e78cb2198e1ae8e128cb30df41bf83130cb2202c751882f0d3607041ae8499021612e43ad8e89149a225c4104659862616f41928ea30fba0d7477d862d0c562262162c2c501321fac192887e858b0b1404c887e858b02643f5866708ca111c891887084a7137c26684db09aa0dec1bf85e30bca1fec39687f0803b137c26684db09aa0b1400e87e722de05bc40c401d858a215c42f8313115a0074709882e803b1a5c42f831306f2137c26685d306fe003c01082c50232110c24488570b7a007429686590f421e3488c867910650076162801d001e133442b84db0132090412980b10042046426f85d30cc63e1441548ad858a202c70087dc905714cc415485f88a6137c26685d3001e0084162811909b6215c41585570a66198a395c37906fa44fa162c72b058a133442b84df0ba6217c2de8481117202a425487d7013221fc14e848d1a49217e00e84db0132090467e8ca3049234aa395c48110ae137c26685d309b613541be837f22de217c2de8dcd1b7e11ac2548dd8858b133442b801d09b602641208667038e05ac26f85d3081a00841bc84d51002056c16288ad156245bc5cf85bd1b6a33f46ee802d0e5522b626684db1eda155a42bc01d09b60264120835d06b60d4440c88571fea1a0c71c4531818214c2455c5131d0122a61568ef08903128424048a38d321a5c45e489986fa0dfc780489786ae3b5a447c50f111d21c61bd837f10e21cb443b489586f60dfc2f185e515c1221e1bd837f20b63ce4458872d1115219e4a4875a90673bec7df81c10fb91b8624781bd0d361b82413c3e50fe909662ae8258904b026443b4821913e32c445c47f38bea0c2a3dec15b06851b4e6dc839f1ba1199e1bd837922c9168e27a90028a3b0bac1748c468957005c0078072882b3d5c01243dd8d560da21e2c37b06f2076a1c8c68b0cd10cf663e801d06f212ac0548d68866f0dec1be8da08513070c374419d815609d204ccea51d8a1474010800f06f60dfc0e483c51e5604641b683670d560c4c04c882f0fba20cc3de85bd03821cb43e58826813307241b686871e2208a435586951e5602641ae834f1145026679580991146227c14487f2813306f426f84cd0ba60724060837906fe054419e88c5101e0264085819d1da1026645684df099a174c795837b06fe0cdc45188970fe61a5c08983250372416c04c872d11310cde26f80211e560b1419b839115ca203a1c8c1510372042c60282b7110e2254316869702f90cde0a8836109be008479582c51bea09f41bd837d06fe1cb45b78337064a06e40858c33072222a445a83dd0da50e4608581b9064a0544316869702fa416c455433786f2199c1bd8b6f048e137c26684db06e213541be837f101e1fd419b87fb0936044c20a8b11072238dc6208c330b4613d403f48059d123f5a3dec82510663d6441043c5839220148048f070f7a201478380c1078a0a6410e8afa8f7b003c010811909be13342e982c30392407c759882b0f7a224441790f5101520ae4608867117a201c415835f0511201600b80c1078a0a6426a81f704060dec1bf872d06f2003c84588049d4b3de47624b5b9d122d6a28ecec501823a9428e8f07038a030400b801d09b6135480990111e22090c644907306cd147626f8021003a136c26a82c30a3a322412190111e2114760608e930a3a3a8c3438eb905312aee0df806115750c1618281f69e2b071c80446e582560d8c3728fd69e031ffc65887f28177070405d4ec5802e0de4007837b00de2d4a759c69f0d4222f2572cf590fe122160e38eb2813322143f9889f0132228a570c8210e5a209a128cae504a22b8273dc37d06fe41ea737c55d1e052bee26f8021099a003c1bd82c30232089c19785d315f5143615b850c90a31a9c4288eb482fb044c2e0817c98fb0df41bf863718f937d62b9837b06fa03341f64da18ace0f92240c15d090119c60668670991338cc71c4c1b85d6320a5ecc32b06d126d66d08cc105ba372a331cc1b19420bbc6ee465f8cbe0bac2dc465f8cbe2f6416a8bc68cbf0b4c1768c8887c33edc85a8298874f198c32f869286830f0c728426589ee32aa101c1c91d0907f603a804f21fa3a6c03a81fd15aa)) (q (ReplayFast.packedGroup 6 0x72427081d703aa12c480a836d0d06174c1a285bb02f20a7c1158586853f133c26e80151f0a06742ab88bf029621b2115c22b01520932115c8691eb221520a5c1d903aa052a0bcc1d903aa2234429814b853e095a00ac1d903ae133c26e81d5002a12c4257814b06c622340bc87bd110613342ab88530a660d541158cfa899b075c0ea81790f7a076413e801b099905e6257814b002a12c41b1888d0d321f240ec81d5103e06ec2c1817904ee02342968f5c8b07207c267801b09ba075400685570162214c1af8ab086c712c47b68363103e160c429414b829613840eb84cf04d20f742e9414b802a0cbc26784e10ba6076413e81d7003e006c0ea800d0296197c08c87bd0b761336057905e82970054257832f099e13842e9814b03b2133415281d703aa161c3de868903ae3ee444e458783ae007c00681190b0e16f42fb882d1012042c5e544cd83ae007c0ea800d0cb21f5436185bd0f9a161c3de8118829713340a587d28b070d7c31f414b83b202dc0eb81d5099a200c45d81bf1eb2226c0b387bd068622dc414814b09260d7437244cd83ae007c0068f6d06c6046432f85870c7e16f443444af802a12c43ec8893095e22fc7b68363106221b41ac863e8963075c0e98329061112be406833b063a230a19dc32f07b900562dc801484a3160c7ea41cb838e1eaa00ac01506c6091c0ec81d50f7e211442682a50386157c0e58841067620440e384af1f12094437444af89121234421815d09610cee31681d506ae12640a88ee11e1a09462968cec83971ebc0ec81d7039607543de80250f4a204200ac1d9099e13740e981d5216600542ab8257106e21b43e188630d36070c7ab8eeb0f4a406c244881510ba071c257815d03223bf4573416186561fca038c4e1099e137426b9172802b0054038816100ca20da0b0c4cd002a01c403286670c7d01c619d87be802b133434d800d002a01c40ec90b303ae006c0ea86b50cee058405882510d7e0d0c0d38f6a8d7f208c04987cc8d6b07643e180b71e4905860eb81d50f7a003400a80710cee0584420467783b207541aa822b16311336006801500e207640eb81d510da133433b87bd114208ac58d467790da1f6400d81d5001a02c4418809304a1199e0eb81d5106e0d7c1aa88410f7a204232cc1d703aa0d441ae87cd0f7a1eea2dcc015001a01b42dc436383aa0d8a31fc247003600347b680b1049917362e6885506b2208a2e6c34d069e20522ddc5bb06a20d6c42a45bb90da0d3445045b983a62b9a217c71f057507660ec81d303aa16bc1498687069706ac1b6433b80ca019c3da424f8b76372a126c1d5049e0cec5bf824d18b50cee124825d171d093e0ea8fec83b3093c42781d911020c2e0ea855504ed0766217824f109e0764437863f0b720d2c43984e103ae133c320862d0616206c0e38f6b10f61a642e686530f421e6c38a8721056e423c7e48d610676041c43c85d9029612840c845cd83aa14b47b1442f83b221bc18b87e886171fa40dc81d910de0d2c4398499085d093e0ec886f0c7e0d2c43981d703aa0adc63d8cf70492341a0ecc63f0b720d2c43984e103ae133c0e981d50dbe21d4185831306560ca443e883d0bc6173444085d30c5a1a5c88c878b0f0e194c32c884f03b2318c1278c768cb318fc185832b10fa173444086970b720d2c439862d0626075c0e986df10ea178c88c878b0f0e194c2968c528b9b074c1858329107a18fc00a800d0b9a213c0ce806d160517363f481d703a61b7c43a830b065220f4189812d0c7e0d2c439801f03aa00340ec8ee9103604640858bc3178a0934366430b83ae074c184c30b06121a142e646578d3214cc32945b98b7218fe1a58873069e0d4431f8880833b07540ce45b9869621cc0eb8015001a16e444085bd10fa376c3e3865706560cbc43787e900da20f415b80611661195e2da81d704d116e62dc863f9dd2206a2dcc7e902d6007c006810b02322f2c0eb85f68697075c0ea87bd10360d2c08587e88b0f075c2dc8ca28697075c0ea87bd1d9a22041a5881b06ba059c37088788697206c1ae81d7003e00343f48119021617dc5e5416782ce0d2a2c0c32f00e91586226873089bf1a3c343861a89b700e403844d59b0e34aa266c84d00ca1f62255cb75173912065d28dc502e6305a1a5c1d703aa18fc1a5413b827617fc89e8fc286f30de45a483a31b610de61d0839f16a1003e007837888db070c7ae43d98d42426a1e2c32f08950dfe0e2880086f70cbc110437986f20dec5a9437d9b12363c1d18b3c803b2cfc1cf8b44802f0e841d28d96801f007400b800f0956405403743638a9e09da116c5ed04590cf6346866a812b043404a433783822af218ec69d0a1e396a155cb5b0eb508b61f890e081330aac2c3401d803a119c333401d86f208b400e84a706fa0cf4759854b07b2023418e87d7066e229c33b809910fe02dc1b2880b037e120445c837b06fe0f1439680631122035c09586bf1c821ad439d875f07be11b425b4337867a0cdc759433d845a0c743eb90170ebe3904116809910fe202c18e87d7037e007419e886b0042081c04988bd011a20bc2a5872a867b0074253822d090222e41bc837d127e155431c83d9113e0234057882f069e352a18ecf7900390b160858a4c84a7145418e88fc845b0b141bd837f045a1cb400e837d1d52) (ReplayFast.packedGroup 6 0x209e0428747001a0384241829b0a3603ec75a48258302096c86988111046179c1e682470b62021400681e7014a008c85084f7018203841a9851b01f630ba2f3c3cd0bce16c2411c1811d362042410ceb5014a1544011881f857a0a023eec7dd1b95204612d8181048e09741e688110b62206e006881b0b8726b414c855100f20d142e18a4e90370324480481184ba250c1e6825b0b61203e330879a8a0703dc0c842638eda140c2dc8a4e8303203c0c082631021206610e8f28830320647f481809033203c130cc9b04c22e02408cc9b101f097c12d825d03023fa46e4425d84b609745d2480d85fe412a405c4390ba9202639a81f8900f013c48048058d8a0f4a363c0f70045095636382548ee701243b948039006044408988c69007234c08588ea900325fc4be898319c2261a135cb3704d6350a3ffc29d08b111fe286847e8fa3012c3e8806e8ff70b8c63747f585c60b9c66046c785de1b1a3f9ca51172a346a3f8c09f05351fae64f87e99cda095a3f3c2e5187d1f9607b815702311f761778c168fb30bbc6ea47d78b5a0b0a3eac50d0909166e2cd8ac48fa72ffc17782d71af11f46055807c8f9b2c246388ba081cb0d5407247c98382019c393463d8d3e070c0328c4e87730ee431e8ea707d91f1e402875a8f873b0c29383d482c708ec0b18f4f052d082e3d5820b041a2dc23dfc18303691ef631c866a8f773254825832d1cc51ed62fa8e8a8f63144419386088f5f02e42ae88a88f5731dc6a78213165d18c6146863080af410402b45bba08216ea28dd0410a35148e8208522874f41041d3411fa082047a37ad0410de91ea68208ee48107410404147a1a08242ba3cdd0411d2d015682080548d0341043404797a0823602312d0410c4916b682085ac8f1741047fb4353a0820d4a07ed04101f90d0e82083428ed741047324737a0821e5a397d0410e5d1cd68208eb68b2f41042cb4693a082394a10ad0410d2506d682081b4841f0c4c10782151755055e0e281568e57043455e471fa082060c2cb45e7806a422a1f9c3f30bce112238ace6d1ccd1c3e0a98c5e8e07262c372c5b314b51b86844850a8d9b001c7d7407b8e6e1d0c03d46c3806e046235fc50f0a26275235dca6f091a29a235ac495091629da348c12d2135126e2e0849b0ca91a2634d8f408cef17b487046678a7e151c140465f80121ea232cc0931fbd18fe31b912e8297054c0a5463383ae182e6858d4505b231ba137c31904dd17de3b08de08bdf3a2473f45db8d3612f210dc31714e1015e02b821a8a57022c29582408197032c01145d38152193a0f0c5a903c23ad22e6cc9507d22c320c6c153037a06322e2c1bf00c63bdc55045bb8a023542201c69f0382019c6274105880616ac082400f801e32aa132c00f04c916e60078bf28b0f003c6694583801e3eea2bfc00f0c1515be00785c48a1b003c5e644e5801e3d12271c00f1dc513760078d4c899f003c71e44cd801e3e02258c00f1c3512be00785ee8927003c2bf4483801e1cd2236c00f1f050dee007856e82af003c0ab4363801e3e821aac00f20410d4e0078e78868b003c6f742b9801e0ae21a1c00f1f390c2e0078eca85e7003c750429f801e18ca099c00f02650a760078e3e8537003c2ed4023801e008a140c00f09c509fe2548fcc84cf0d447e442578c9612fa12acf6118c901c603883d484a7120c6b441df837a077a0b3c69f02cd09462f28252849b1aac5ec424b89ea3032124c00f04fa07645f6422b8d2e13920efc69b0d2106de0dc86ba833b0c6449e4179837a43fa0b3c31f209105860eb82f2823706e489a40b18d36402a04cc69f177901c61ed84a5077500560618e50801b0054774800c80371a84236400d801a00542aa8c53001b00340eb81d5002a3b342e68d20801b003400d824b049201c200dc1d9001a0a040eb81d5002a3b3442a881502a206f400d8f790f85006e0eb81d5002a3b3442a81d906ca074c06790b309620dec42981670fc900360eb81d5002a3b340ec83650036003404c86a71ef20db41b481610f8602c40db87e510aa205405b8151023642cc258832f10a6059e28688688237205400a801f03aa00346778b8d02ee05c46798bdd094e046a0b0c30b0029026604c824703ae075400a8ecd03b2006c006816101621f3435f829d1719026600a8f79013105867bc80148133091c0ea801503b2006c00680b104aa05843dd80991052059c2a581d504ce31820b3c01503aa152c55840998abe1a8474e8703013105861a9824c8297124c7eb407183b2074c0ea8c6918b609fc628401583b2075c00f81d303aa003400a819d045605840a5883710da077c0b387bd102a01c41ae810b02322f6a0b3c015033a052c0ec8161045620dc0ef81d703a621542dd82b719b505860ec82570abe08ac26784dd002a3e140ce855703ae074c0ea816102ce1ef414f8889103e20fc449885309260d7c15186990a66338c650820104a1058626784dd002a3e140ce855702f2076412b855f045600540ce836503ae074c36f814b106e21b43f2885510b21a64316816110d2178c3b5878d0a220c9c702416183ae074c0b0414b84ae133c26e80151f0a06742ab814a84af08ac26784dd002a3e140ce855703b2075442288630536095a14fc1d703a607541a283430d1637c2115c4cf09ba00547c2819d0aae))))) (q (q (q (ReplayFast.packedGroup 6 0xcc435586170586340235ec203229914d639480751d36033c69780731a82350c2778b99005a31bc135827b128a14ac35e8cf10eee14d428986b8928b2e64135827b209a14ac678472980ea395c0e48e9b21aa033c6978073075631bc1e184f5161234fc6378b99214e32545f3818f172605cc35c89cf0e5227224a1c2ef17cd22d601c88b4927b33944bb486f8aaa09ea2ecc5ab0bb115d6353886e85871f5c15f82c30aea010a475c6390d4e0852462c40713612306085814480e701d40e48073118207f403e836d0d0a1aac41548c399760f4a460c07518ea3fec5c890d503920d0c45fcbe718de0ba4690421785c63362104c217041232f245ec1c51db91e5e5c8879700e922ee16a82eb190122ce0a281c114c91fee3fd8be68f2f393c3cb86c280e701d445981c90072435403948b9823a26ea45bc0f90d8522d60e480738ed601ca43fc87f191d22ce69e81fd22c915d6795857490771aac2fa883a916331bc456cbe705de3512454c32101b122562fa85228cd71a8c33547c39b8a2ed40b88c38846b08d444a44c989a213243e148a782b60222020c5e502560102452c3551c95228e62a911d142d11ee1ea847b07b5228627c8384913f132c2ab46bf8d7e280c28a89d2912f226444b489d854a287244dc89b05460ab4493489b929e0a8454d41df93a6291c0ef8a329133226415182ad1249226654c82a11299225e5648a4486f70dec1f54345868a0a6244ac1ef0501224e7c2807491232fbc63982d71a1920ee195883a8f7b010c7a3472b83721caa0c6c48f0319126e1ae849a8dbb0704879400f801a003a272c00d09c916be14586dc83c310a40f045838b5e160a2bfc4c90afd15ae0008f168773000473442f3801a0bca0b1c56b0771031606281628ccf1a9c3de4545801a199a29ec5450a7a0034140409583720252447c69d1e1505f61ae817c8107004404142b180020ac2446c321226508f634e823c80ff0dd403f488b86a2388a021c00100850e3673181ef071908e617482eb1825057e0af82388f8713643e148899a6e31ac1778be28feb1fd481643bb87aa0eec24e83da910f05447eb488385d60b546424881998e2db243fc20d1b3921f623289450e5908e600682390691216e006835482d33fec5c8807308ca1dac645829102d1207e6ef885a868f120c044430b8b9e0c2a11cc239103e0d1a082c5d5020a3f6a43dd04b04450a7614e84548113022412244b18d4a16542c88565001a12c22fcc5f904290956083825486af286c33189c683bf0d5c0ef48799eb2260243bcb070ade0ba412e40a3813a028c01148758fba326a439c219041a2c2a213c46508ce109c39642f98bca1c6c3c682f905aa181a438c69f0b7e1cfc763486f8c6e0852436c68d0cd921ae23285ff158d218e6488da504262d0a0f9c73503e5217685b885c90bf1b7c64a872c90bb325480e839485730d1c11d82b890b730646ad82d71939083e1078d1890b30fe46b44857801a16e433445d1898e134c2e8459d8b3a330242ac97b064a2922429cd27164a0e9468f484f98d2349c1098b24909b00047c6403180622f12419c0e110651fd665987e78fea1f9a422c5251ca1210e03188de9083018c482483fa22a1d743c68934907b071c80f482990520c9457f482990522672419c0df0d260a6a418c31912b120be4df8e16905b281424c848d13fd040e0818e628e171c2c715482b88ce2afc89e83d290130134404482986322642413c29d036920962a59106904713dc60e8556904315442a0856c90371e6c7ed481191f20c5c46443b3876639423cec79d1cbd097e197825e8f6b1aac3da47d3944e198c4e446dd8356021c26880548d5f34a44d58ada8c3b015c1cb461580c6240a307c6a30d0117f601f8e4883ef1cd40fb45f9876a17ec14045e797fe1f4c84c8cca88f711ec84943d1a1260f422b8c5bb073115be2b78c2515f20e84616456f8ade0e941cf8af48adf2bcc1d18c1e8adb17f42fc828089bf09f40ec85710ada15bc26f410f821e444a2e1c60f0c2a085228dcbb1175e0e7c5db450392a2198c478449393fa32a406c43798c22186410a43059b5a371c1cf8db6857b33fc6814263879a0f1c00a826284c325145dc425f895e187212ec37904ba36aa0f4ce5104c50606357864e80f31a0c1a3406d8a0e0c12000c00100da436a000c2610302091c0008079103609841e6806d163900061308181048e124c000804d12023bd407082bc8003124c026826100da060412380011202326c863803509ba01340068247018203846138f110a3603ec87e81e9043a097c6aa449384c20f340c083c707d2098e5868b5280f303042e14001801a000403c852104c50af62b490c7006a13743a3851b02be03ec7f9834684cb013c58683e084c301b4130425f89ee0994407855684b71a34006803501c201a42418493068d01b612d806d04be372212ecdbb074a2d2a036c1810bce15a42ca868321a609743a3806d1caa06c41a381ab048e021476c83cd04b60f3c2d8800d006a1b74281858280db179c0c085690b2a1a0c869825d04b6091c2a383cd0b6202143a38527001a00d4026802302be0d1c15e80fb0502146c0f480e100d9179e0c082471022030441185e70b8700342e145e79046434c042874703022044293825b001a091c2f381e903ce209441382711041) (q (ReplayFast.packedGroup 6 0x16c40f48b0d07863c7c43586e70196405c0e1875d0f1a0be43be85b50c12143c3078aa28efb1eb40838fc5204626fc3be4057830e015a472c8dd06ba231a45dc4a9032922d645d8274886310c473a868090d721ac45a48bb9c72071c254868716ba0a64044417582ea05dc5bb48b99a4235141758c6e89bb137417482d117f5082e1058cd520ee2c3a02ac32900aa088a45ac8f112a2451c49c48a3938a281c87a8aa4913b25942d989f890d721ac2d988e502de24c2307ce0110c217944fa42938c1e2322124c2490525140e28188da8dcf1b9c503835113f5224e0ce875c90c70ab44314885949212644ea487b865221ea441c89d145921ae46788db11a23d6446e48679a7e2ed406a8b6490c727bc15089d290ab24b44a685b311b1181e34f8606908308641068b04903b1e2c122408983263aac0444363822e0d8a40dc2d3012e3192179c22f161a0bcc69c829290230e94594420199ba31bc6a08213165107fe10082eb16e207fc675420185d6084c1008b168fd30b4c5e847ad8f5a110a065c69f0d361a8455b40c7818e032a3cbccf91c490cf6343833c8f2b19641758b068d531aa422a41898f2e1e520c2c189030a06d23f0cde91c22104c71247c58d0a1aa23dcc511111d1eb67358d008f2f22ec3dc477d910633441688d7e8e7b1cf43be82d518351df66bc82d119951cf66ea8d5b05b23272354c68b0d1e17e2340c875063633041768bd08be317c418b832514b919665ac8ae31bc60e8c6fb450d8a1a121a302c1c30cb10df634f877d0d3e181200ec00b219d005e1be8017003915c622f857108b119de34d88671eb5195e3d387c501b5183e483866311bd17c64bf8319131917260d584cf031d015e08a818300ae008a10bc1c3037a231a098c2170261163e2e385cf050116365a382ef15e10d8e08a83628adb13c43f481cc8a7b144c53c4207961a081a1cacc590f2e1eb4695435b8ada0c3a103c051072a42dc282830e83e33c6420541d1893a3b520b1c2eb1b0504c60988979063225aa098c32503e1040e081835b0206366c5bd83148207058c08181310c41058e43588928263224c10781d10912081c3558b7b0c4625ac2f98973026225dc7c288c90386058c25b41318fc204c46fd88c8840f3a7c6038317040e3e14354868111f2018c5b14207862e00045bd8a2d1bf623e435088111e4619940468b8283a30744103835b80e62d0c4318944840f1cf40e881039126083c081853d06b6081c4bc453d8d5a15a42c7844b1035081e7c288c90e021d7c72081c30d5a25a410380931ce2254a1adcf85000221045954103800216d429e858d0b6a0c9444681f10bfe01447e181031cc6070428b9091179e1d6c3af87870efe0d6c47588548a7b000429e858d92f225dc2b5c50f1a9114f6192888d147e0704350812d179e1d6c3af87870efe0d6c42a86a7110a2754085810f21ca21020e8cd9b041e37ec006873d180e3a7c451881d119204c44bb86a920fa1e6c34085f10be625ac4b981d112f614f42c641d19192070c34d84bd02c71d743a68f2f070e187a098c1c31d3e301c2da8de10eba1d6c3af874d0f0e1dfc1ad897b189217242e5860f0bba17cc257897112d625cc798867702620744116896f07de0e1c0b1897486b70d6c32b856a903b3a7c60388b910231aac5bd8623102217cc031881d116922e618b860f0b9628a444288b91395195e33d8656928b1bfc50c8f851d623692497c9790a1e25da45bc093159d2106192884080e701cc1908323131922d618b8063146228ac34d812d021d228e3558681062b228c190831512fd228e4b383171415227e06080868e7b21ac76d873d1127000468b486b99ae32741708cca8f5b0b94634479798b234423bbc6ab1ce11d568138e6b1d81085e1908323042d1cf637f8b428dcf0d3c1ae8aa68baf0b5c6ab459d89b2227a29acd6f05ae32f226ecd5906df0b5c60b43398d362b4a18dc2eb125d09b62ce8c8082d337b416c8d6480e301c403a816901c21b9a0b4c16900e201d4055807121fa012c027807501c20c6c563826d06dd0c6e03883cd00ea3e1401a908b1a7a0004451426d80e243f4025804f10d60cc20b4c0750bae1cf400080751f0a01c487e804f006a422c5c88ffb00b6010c26e853522ca11940b48d9500a20c6c136416980e243f4027873d22ca11943bb8ab300e243f403a8f85009e00d48b2846708ca0004070804b211644f40b4845906720fbc21286671726285c50d89c70eaa28523bbc071015201d239ec07121fa013c58447298c6e24fa376ceb50f591af62638ede8baf02ac038431ba1ee0c6c52e453580020aa44c5450b8aca142a161cc1119260b5c6a940ff8e2603ee07f80fb0369085e18a89a683e30c8418b8a2e812f0ba416b8d0680e301d486a88b500ea085c29a81fd000209ec0388d951bf60824039ca19064a259a038c07300ea3a6c10b827b17ea395c067853503fa00041d5889300b60c4c0388967141e285c5048f6f22061cf436786ed118215f404b8bb680e3085c03a8e9b0a6a392c05e8e5721ae07c4794820305fe131c26884d300e20eec08e85d71a01085e29a81fd00e60b0c189807521aa392c72b90e5017a1a0c1e182530d7a085c62246bd9d4622da161c53503fa01d46ca80731c9602f472b8d7b00fa435429a81fd112645945c887970d7a) (ReplayFast.packedGroup 6 0x325412e4507a02a01521a4c69f0d8d01560758349007602a40e48597023206c40d980c10392088c43d80550a0e1a52363c6a114f119fe33f90fa8d5330ec218ce2505de32f21a4c34901d501de03b8c988693340405581c906520db47438e7d044609c4341905108620d2234bc4f9003d03b65b58e25074637fa065c0cb01d91a56130861e85f32c1c17c86588c3b18745f1418590b60612346c6651a6519463a58d208c9f16ec1cd440388062752321d0c1003d16c617f905720dd0e0e2d8857d0f8108461088383138d18c63e284588c3b2fbc1d28aec8c1f172c67a45d78bae326229ec26d21410cd619a8eb10a79005e00b8b0705ca1962302cb1310e622022e8ce2d05b235d226ec4dd19021fa464d45b1999e312c16b8d7c8b5f126450d45a59466287c15288fa8b030c0c31243fd942a123450d429d80320ff414e457f85a22f7a2b7c9190a5300043b38a788a3b2e045dd82ef16ed025e5f0809718d108461ac834d13990826108820910fd08466a08c6f04223452286cb6b177603546a245058a9e007a281c5b9095e1ea20afc01902be0912280c6970ca113862e8903d0a19136e5a780d5175112ce106821915d507c60f88dc2890f000430240bb864a02ea240cfeb0fe911c605788ba868b00341a244558d4222aa226c0a71179110e09a88c4886306c42d74419801a15fa129c52904a510560eb86c688231a8420a44018d2e190a15cc00d0801097e15c834884b71aac12f40df81be096a207c1a70e3d0e361c68050880f1a8c42b4403891e290a176c2ed131d059678c863702ca2b0216ac2d5140e123450043e38fea42a413443b386d20d9c343902a873f085c3b143978002295c48d82a514f50e0e1a78a0c867b0cf433386a70f410d1e266819285db29f42d98a5e85ab12642478ab4851f00044eb82a513c9041608287c284db149c4ca8f4a842f070410b4253851e021a11cc2d518c9053611c8c9705da2f22016c02d0299058e0b189b505c20b9464d4163936a058c647424b81f60afa0e8c1d10a3a43ac5e941f1986e0ba465c41d198321f6464e41af83e21e62065c0cb0832103c61a41758792007a0b0c04d09b505265768bef07462f92082c175090103b60658e0f082e30e2065cc3f1c2a1044710401f8196007c03840798da636ba00fc55501da0cbc00f80ab0392032c0358fdb09c2087427b83f71d261a1c3bd810500f20064452401f81da15541978fdb0b521694065821d183a175425984f71f62007c48083cf19161194220401f81961554076832f1cc23f6c2d485a70b4a13dc1fb801f22ca1b142328459035e06a40d982531e2601e2082c00d04ea149c1a340ed803e0c1462282eb1ad9002e005871080f30db403c905e80ef30541778db4803f032c00f807707c6041407686170156230a076c0cb00ee007c638810517161404823839f07c61a34038821d03f6155412380ab07a6435424384ad08b610cc076410580ee032c00f83e3009e155448084710c2e2012076c397029101de00f855500ee03b4065861708ca1144038806b08ce10e405590d51fb6041427088a481db032c038832f003e032c03b8465089a111c038821d00d607ec1238467081a150c055832915a2395c25980bd1a8e0a6c07681d108860584125816982d2329a125c24b0b4609b465b8b8107060dda0e8c43108cd01de065858100ed05263cf840280ef05242da85430aa6032c027801f00de00dc038821d070e155402d852d0626119c2328cbb1fb61af41fb85a707320ca425981d1076a1a5403b4149803e032c027806f006e119422684670886119c254843080ef01dc0a4850311461bec0bc89f682930ecc0df81491b26183a0a4c14911390ece0e08d9310a901de4df87c100ee27144b19029137901de28789c300ee25821a0c5a31a69007e00f80cb06822b546384341803e14040658c710ae620642c083971a7908ce1198248803f0d0406585550aa6150c05590d500e201ac3e8801f03922b4472b830d017a191c6a3829b0a0a1b8a00fc0ab21aa01c403587d1003e07245688e57061a02f43238d470536141422a84070c9e32b200fc11d206a432c0e2801f061a1bd434286a8818f008c06383b28683032c038832f0196013c2aa847109ee3f6c35e85a50b5201bc1cc839b006e115422081b3068112ce05788b488e3032c027806f006e1a02201c8890b4631ba1cfc50120890e5e0fe8c711f6e026a186c4b30c39032e18680ca85f30bbc2b74293873e2cd2145c89b144e291c152890684bb1b7c42e41e98f2a09720efc22f03bd032623880c9019a0e5a065c0cb0c8a032c05782750196071c77481e90b32149c04486c513121a020f4c59901960a4c1398e390d0e07b423383631175032e2d88599051616c406582930aaa2d4c17c8c950b320cc423286df11e607a217cc0cb05260be2179c0d515ed0a4e1178b5303bf0bcc58684c72285032e189855503be032c197832b17422d4c64a8ae7127a1f4c1498883054a04ac3448a468197077c2aa840317422d4c64a8ae701960c4c149893d0fa6408c1528f348807077c17cc87b16a5077e0ef85b10b320a2e30b81e9963a0bac3cb41df84621554296831303d22d4c2d883870dce032c145863d202e077c287888e85172394201829283d308c411985550626088c19481dd051618c42cc846716a6))) (q (ReplayFast.packedGroup 6 0xed60fd8070873704140164399832a00b202cc4f700b214241cd844f0732074c30985230502169c2d583b50ae61eea1a1c43910c9028601d876f086e10cc0c38183001a028401d80571eee0d0c5a9442d8c3238e2207c3a516c10fce44188f887cf44142d143e5886e04721d4c901009a06ea1d3c0c101d1094e1f2825307cd0e462838226871f042c8af4373891214021a5d1650c8e166219cc43510c90c4601f84370f450c3627b8d050eda170c41142db84e6077a14bc21d00e10a463668049000e103c0c3876a851f000486642598bf2193a121c1c30df105e60388cdd000205e43568e39005a286c000896708a60c4c33141798002286c021859d02f2090c47a9107052e1abc0d58e8514323f6c2de80710a1a0f343cb424380e203ac000896700e2010c50b852d01520f1c1e683cf005a00542d781b9141e09646f383a516c905e60bc81c900e23a1c2938fe922a505e60008a1b000205e475183dd12ce00b40fbc16f143105e60008a1711ea070c296831302f21aac50c83350cfe1be20bcc0011c7200b44b386ff02f101b602180010d4e3ba40168f79048601b442886390b5a0bfc0fb801320dd090e7bc86a70086256c412406d8a96010c00088f5051e441c14b85271c8a090c008865f00da0e9c2ba8fcf10cd0a3e353834a840723a42c941eb8e7e44520ebc6850721073625f8bf083770884038402b805640fc0e641478c2e3f8a09dc1bb01261b6a09bc03715d104ce19880a1026502d60a98ece805b00b44aa40518b6a0df2016c05113ca01fc4f4869b22261d74367878d005a02d44e3915d13b2080c4f385bd0f6104562fa8ef2816b00b403f89e90d3601444f291130eba1e3480a89e70a1e0c9449a402d805a0704470805100fe27a434d91130ebe3904031842d051d00b6470806300fe27a434d805113ca444c3af877f1c821d7439989c7026e144c19c8abb0b0a3c8c1d48373016a00b207cc69b0d12068c792405180a2279c08a8ce680a33e14470807f13d201444f0832501e71a6c0e084bd061a1d72028c1150d5a3e1447080f3138e03e411289d91cc601442d681eb0a8a3bfa079c07f13d21a6c0e084bd0eb21d4c0308327200e452c4ec819f0c0201fc4f4863d070e1cb47e183ef0522278c5cd8eee80ff070408a81d7138e019c09d8f8511c2051c4f385970d3e0c9c31e851501e643ec88a8f3f1eea0e1c4f085dd0cf217842ef875d0eb21d7c0d1819f0e5a15d431287330f1a1c843a98e4101b60fbc4f189db229e1824150847905b613cc03f833e828f04ec35283110b96051c6fe89e0828f075c4e383110b961ed44ec838f0382051c36586cf0e2e1d7425b84890cce0aec4ed438f83ae0c844e3413b83ae271c03383110c82070408a8817102627943e48513179e1d743af86cf0e661d343bf915d0752276409d89e7065617d462b8dfb0aea116c09b89e313c2333456e812d071e13bc2ad83f30a7104ee0e081d7138e2f3c3ae86cf22ba27643c687c9070e180419380f30f720e244f0852d0b6a04ec33740f383ae271c193869f03820abc324851100c203ca0ebc45103ae279a228c311202a172c1d788e10f6a27944ec86a10df5075e08a894713ca03e430086a721ca075c470442d9e0e1bec4ec438b82560c5c36e43118716271c18888e10382018c21689e51bc21d743af86cf1c820a3c78389d9062e3dea147c9d7051e3a320ebc9e70b2e075c78389d6885b0e2c4e38f0f023a0ebc4f3846701f20c9460743af865e12c21c5c31113be04544a3833991c201840fd81c113ca04dc3508de10e4e3d5c3d785130eb21d7c1c389d713ba2b743a98e410ce219ec55d83ab075e06844f1848b08ed0c464ef8f8513ca1a84889875d0f1a1a9c1c589e708ce143c19c86f713c227641888fc3138e0e1c3e4438b9f0a27943509015138e3c3c03383211ee90ce67c289e50d4207041c5430d8d9e04b46fc425d80e2040a0ebc0b70abe0a942e24147825a051a08ac9550086097447081d700c627942b3811513ba0ce44f4425d84ba271c7c289e50d42010c2ac91130a263be212ec25d202a279a12ec68701f243920ebc6a1008615646f087590ebe1cec720877f0b12075c4eb857313ba2b4c1d18e7683af070405b8f42822b070402188151f0a159c2b1856511c2277405c811513ce16e472189c700c2036c720875f1e0a12da08acf8511c21a7c0318ad281f30ca44aa85b313b103ce4f28f8511c102f634f869b14f9027600686e3039201c41b686ab022a027405e80bf01820d5420a80f901e502760e480e3013a060c413411583920034371811506aa03a208ac1c906da1aac03880c3022a118c30240f580e2065a079c85f066103a603880e881cb1a845df40c380e2030c7438ddb08ca119c21b8b5308a2325437181c906621b7c0eb80f721520d543df80e4818701c47f886e302323a1c30686e7085a072434980f301ea03dc061861f039209741868c0906611bd603880ea8c1b1b8c30686e721463df2373c0710b31183630686e3020e0c4c7c286e712ce285c5088a1b0d32125434891591426282c81a8e5e8dcf000469e46e3806e00ec075442b885640d2369c45f0be61ffa363cd130b46319a34ac68710d9073601581cc88af204469743938726115a109cd0d1642084c632459792aa27644f3806302011146228846484bb) (q (ReplayFast.packedGroup 6 0x45c07541b983720c946434347810a3c420e7c51906ea13a427e81cf0b8214e2128c25111e509961c78264809301241f6400380060d1a025ce6100963f4c024873688bf246422cc2af1215113e3a1859a889b1c54178407b80f61adc821442b8fe61b1a202cc8b1201078620581e0875f286403987cb142507d639a81f480670cd46a0403184422024113402f805e00c4635402f806600bc5f14097812e206c2bf8bc48097012c7e943919b8632e41758e1c870f000445842af8d3e232c0e0812b063e1794157875d0ec612241c3891b1dd200b40858143228a1b2c2da87170cce298465743878ec6122417a848d122a1d547ac890c855f1a7c0e0819c83e70bfc0f942559d460472128c6610cb6193c227821483b308342d141bf82b60642032c91f00ca265c0df81d9144201c403086ab1c7227b408e810b15f2083457541bf837e07644548a2083b30cec03241bf8112247c4cb806500c603e454a811f1bc22a441d7807516560224032891f132e018c07c8a95023e378454883af00ea444c33a81bf20ea076453f812b1ef61b2c36887171c820bec3d38a8d0ace189415b8a8683b30cac591411f80c606fc3ae875f0d9e39047da4101803e09ea06cc7f90b2902761898ea280cb2a4c4cb8089123e018c0df809d151a119c032869f097a0404510875d14fe1d346268a8f08ee3f0a04ecf8b15222a4c044891f0386265c23380631b260e1c04e831d151e3f0c53f409d8112247c28781c3064a0aba032ca930112247c31e838704a229fc28a806503861a7c4cb8467064e39747e18a8e81133de40ec809d1f0a047c5488ddb15261a7406c83250baa2a542de8c3f0a1e36a466a832905ae022453f41d9813a047c06c8ddb15260c94083811d1dd217541c8805b2291027608f8a210412076404e811c83b3047c5108b931bb6082419882ff15263e1454885110de23de42ea411f8392030408f81d9039240541d3411f823e00dc01d80e283b30764202842b1ef23a1c74d807100d6175406081c9015212c48ba80fb00020952215c4051ef2175461f90d90002119c5f5441196ae2ab2202c0c115a10f860e08018873b0d3c4434399800214cc3744395963e08821c9c77904450dfe0858c16868f147c25f4345899a174a053c0a71db601c4061818081eb02a407a432d931a143c4c54301886a3d22164c1b312510a7e0df8f4280332aa4287867e8013002400c4233869e23b200cc01904650a76194844a851b143c0f542819d7e194a13ac26b09560e62139d0f915f1094e7f7852b04a509c616e82c905be2f1a136cbd7178a15f45ea426581b2044c4a942638bca181a12fc50504f508163fc8efe82cf081412f82a302ce247212fc1671259081615082ad040909167bc81788483067c3ad8e89135d08165118a81222a1d743c6869f194a17941028100846b01c457641e585020a7c291866c816b124405a41d5865a01c20b2c5fb0725057e2a48696810b3e140424139a0ea15c209ac1c3082103f643d822680af00ec02b40eb801a0d1a074c1fb10c5039e0ea823481bf129405781ca814b12a40c940879f0a09ec13a8085810e029476d81c90a4e227c72580e9052e3fa43a3808501be1dea052c0870a4e227c73e408789de09cc0388553010e059429380a509d60e1403581d509623a4c56a8e9b0d0a1a0c343829d0dc2057a052c29702c5022629b8cae810f039c04480eb010e030405285550086098c14c40e782ca029404480e7072205e2044c0a5010e02240b280fd051a010c27583e50d0103f6043807101820a6414b81e5026a021c09c8165214213e40608e9b03aa1d1c04280fc8273029404380c10aaa010c09c41f1818204e614c829706e104d60b282310901029609c8551010e04e40b281f103aa03043a38085079a03f42028271079e0f1c05283e9026a1f343bd413583aa149c3a38639010e059458686ed0cd6097c2328e6b0c6103f603880e109060a6c41983cf036a04d407e8d7283e33a6c04341398112059409c81f107ca22c20f8c01f072904e604390a109f204e40608d3f079e0f0c07583e904ca2c2209cd0a109f2122409c874717f104e685084f91a52021c0ea80c117422c24038848304ca44a43828e56810f039c29380871fd2392a073cedb003e02241f281650d0102fe082884d005902263a08fe9017e022407540bf8a4e229c7f4837e8113039c293845f017e0222073c527001200dc7f3844d048902fe0e28011017e04e440e40899fd2071429380e709ca10ac04440e7a146117c83a8fe9038a149c488807d01ce11640438b0d09d5059612084f702ca428427984eb20663e5c0f8424189e60876038821d1db5059627b852703aa19840b282810b5609040ee839d051a3fa4437853c848313cc27b81d50a4e05942c78385050216ac2dc807100d213ac136880f01820f84021846714b105962aa84f709a6198432d8735068a3fa4279852703aa05942dd853d04823d2c29580191d5e06ec3898821060238d441581f089e713bc27b8f7921410d16060834489df09cc07541658cca172c0ea84f70d46149c32d85030b723fa4257853d048214ac2dd816508160064389872d16f20cb437a44eb803e06ea258c7f1114911e61dd846688ef0ca410344639c6a1052228c3cd003d10ce2198cbd09d6329a219c4ed09ea37a20bbc1770d7d) (ReplayFast.packedGroup 6 0x34b468480fd018203fa109cc731a92119c21a840d0681075602881d484133e140fd8ae70c0a014419a833118e60bfc109889105b20d0c3d541d59f0a259c50c83e1142d0616000808281472bf41d18c6c80db141c7c28f79061900a601490331b8500a60368875014600a40578fb080db21d4051804b005321d40c2843d086e00a403881fb00d9028e0c28875087a01c403480a3086e07ec014800d1c6a20cc03641cf872a01d2082c82d0a1e0b5205fc27b04e901b613586511ba62e9c6e78dd50fd63272014cdc3030a02fc20683cd077e0f2412384370846305c6e28ba51b7a04146e0802900d902fe1e483cd030a370c21b8195017d06160c29031070e073c0c2803921463e1460b800d00e219440348f7d14d6262c08683450059073e01c903103aa01bc02681cf030a305c85186510b22348400082090782065413d874500590826000866f182e0f5c10480af0925082653d8a79049e29aa0e7d0a3077a0f2c328859104d609ec53c8a6b1b92372c6de8dc719be16dc0e741d5830a40c410481d50072391c265800b115d08260c290310fe9061608e8185015e02a4025418580e208bc03e8039045e0824818818501ee0622117c03915d10826006846d0e9d051e60b86f305c60b3463d4049809e0122041cd3d0106051c6a28439117d051e0418c6f041210dc4a14083828e31bc4568d4101062ca45b381470622182a0a3c14717ce3e5c10441478106350422b84fb020e31bc3fd82d71a2a051c68542099742020e45f822f006e082404186330fca182a117c03701061e8c305408386860c040418d2e841300dc0379053087222e2041cc6f09ea0e04104822f048601c40dd9083009a2c247e98509161a44a406780831732435435c8c2b19e2021413583e68107020c419424387022e82117c7fb1a2907de8ba811d181507d609a8de0837f0b8416f8c3e83631dcc85e419980a200ca0b6c9fd023a305a06bc199033e068403180d702da05020c0c1f5172505e6458911b220615f41778e26825b1e8c0c44103874630ea069c6b50d75030e0288d3c80f706c42e4406d81de01ea02fc02902e601ea02ec1c7037d01460288417000201741268a0a80bb0004028841712ce1aac02182f5062a017c50985f3042a017471c863906ad017600082f5082e259c18a805d142a070403686a1141a030c774802d0422042c24786d88187285450d83fd1e4e099a02fc00100da014420b8967038204ac2f68ee70e3a0bd4355831505760bec50682b51c7221441ab405d8002014420b8967038201c4036805d142604b402f810306260cac50585ed1dce1c7415d82fb141a0ad4760405f80da1a840008051082e259c355805f0bea18445058e7121ea00b202fc00100a2105c4b3805d14260704355806d0086085473985750c4e283450d805f093200b40e38e711d0a0c4c5e7842f1415017e1a883610002014420b8967038201b435084b91dda1d642bc8769228e17b40168ed3141501760008051082e1aac02185f31ce615d45068a1b00ba116c4458a1080bb01b40008051082e259c0e08bcf0eba1c6c3678759008617cc2ba8a1b02f21aac7398a0d042a18ec31380710206110c189832b058e282c09582b722a20d44641805f1aee44ac17d878f00ba13c42f58b1480a3060403685770186441c021800100a228340698a1b0c7207da069c22f0002060403680c311ea37843ae878d0aee070c06986410b7a01cc1d78e010c1200b41478e390cee1a0c24a83fd21862842117c00103020144506806d0aee030c47a81c301a6441c02186790c4e07dc50d807310c107de3538851042a256c22583070661014603680c30002060447a85770386034c12281f70cf618b43178a1b142a1a9c121852d051e014431f41f7848a07dc1b0806d018600040c088f51bc21d6439085770386034c34e91070ed215e42bd855d06fa223c50782cf05fa08ba122c1f700da030c000818111ea37843ac87210eba1e342bb81c301a6441c02186790b1609140a8802d1dd2286c2de8281051e01cc30441f786660604000821106a207da122c181000201b42bb80c301a6179450586790bba23d46f0875b0f0e1d743c6875903861a7402182451dd2286c2de83510ca63e7c14783130c110916199875b1d1200b41089147143615d44b382c514290606061800100da0ab4465806d0aee030c069832300020ab4288869d00860704157890b0302246c77486a7005a042c15989130bfe08542ba8639122a2b5c4864181818601b42bb80d30a220c9c41f40c39db607241d38313000209145c98a1901863de40008a1b00e2380401680a90301091603682a903920db434182451ef20c4c00081dd071e28640618a1b194a282c17f8d01103e3804362906d084a00b41c190bf07f907de7748a1a80db000420b8a1712ce07dc505812b1f0a23d40368a1b09220c4c34444a5854e00b2036c001082e285c2298001082e285c021806c83ef000420b8a1703ee3db401641f78002105c50b804303ee286c248806d80da3bfa248c001082e114c50b41f7849a000420b81f712cd120e2c0885084730bac11c448183f601c4100447788ee1f9c2c64477960242ec5754273896609ca20bc1fb071f01c466e42818bb61a6c1404375a0c208820e2c22120c2089a08bce0d1c3a105c61b40a3838a3ddc00680a3032a)))) (q (q (ReplayFast.packedGroup 6 0x61c0c1800d007606d4322813280af061c0c1803b00ae06d4322800d0265015e093843f00e202a4006808100ae076a093c645015200ec3d18ee90baa1cf2054c0af024e02a40504127885a119a092cff91d921d8a07fc78b049503d601181e70b0503c62de8041131901fe1898055065201fa060c3290181037611c8d86815b0d740a540a788520782044c1bf0299019604480648127000409d408f9d5a138203dc07106ea00940388fd30d9a14147b6831301e2020a012c4371141006e03d8a19003600944428a4913aa023c5228f85120a121c3d281a10bde1d6a047c0251492006c4ea807b044a286203dc01b13aa01ec51a80251a1d01ee423884b0036009444282471e562894051890501fe2914229831312f2292434d808e804b3de44828093014e286431c807b148a212c4238f2b144a00944a58eea814f024c03d8a45003627540de8001014e12242018f1b147239bc2968724814f01ec522801b13aa3de406e89048127006c4ea81bd012628f424b8a3500f629147bc890505563baa049ca35014e3de450c801b13aa2414049805100f603947918978814f006c4ea807b01ca24fc31b834f148609bc387408f84de408a03dc07b0a9a006c053840308a60c4c32089d5037a212425b808f0eb63a24056897906620e742418a34815b23a42e3830a811f25e400d89d5147a04341238f85120a15dc0de884b108e12dc62e821f0eba049c094808f01221b3c35881450eea047406a81cc814f01ec2a68637094604ba03dcf85120a006c4ea8a19012601447848a391f1e1b04744807b14860d6445b407b8a961a9431b84a30cd9006e00d8f6d1489006e140801b144a03d448286a1014e01444bc807b011a3c8a03dc9790036289407a89050d42071c053884902b6122424a848d1ece28f4521807b02ba06d40c780ad024a041c15c8e710626426a0adc0a7046e286200dc0a7143214cc0288cc30eae28d43c1815b0ec2006c482874f12f212240e08e948037157c00d8289011a12247b340a781063db405388971dd229247958a351c721a1c75181ed111628f41b1847082871d743ad86cf1d12050c0cf817a843f125c10f8241096d0a067748a4884df25e408589d484a3042c421424f8d9a005c23142459ea22322121c61512ed08961af81bd093214cc1cc867b1711040e0818c2882c7302c1748d8482030b8c16e8c1681ff00947754017807e00dc5d08007807e090c112803b04f609141128ea301fe04040038017192a1cc428b8f2b1cc61e74102825102c5091601b844b020200fc184883b048a23cc5af8b1d05ca1e5a122c037007600fc75183db1cea166200bcea3006e00fc00b81da840b116c08e40179cb2005a080c225048a09bc080824f007e14141024101849e089401f803b020109d620c8fb7077509be122832f049f03fc122c245007e00dc1ee813116bd091601f8243844a1414112803b04f508ee1a181da845f0a4c59c422580a200dc11380431e8e0144194832f0dc60876189807e8413084c00082090181084e000856e8413000422c82a512fa07c62d98a4a80ff000403f41dd988638a41778cc483ab0f4c22584ac832f11946cd411f8082020a05ec11f202d010600080bd02de00b42de83250146065c02881d508b2018c7b6804083ab05bc01683291d45055e2de828c817b065c0008051017a29e434c815714ba3c1c29481c9814624620abc00122261d74367886905ea0e2c87a80e314da055c016419780a23c54000802d0cc60c4c1ee40ff806e089a05ecf850002246425280011f0a24640288641017a1bec52e8329107903ee18980a500a203c6000832f065201fe06080e30d3a143c0008459000223f42f2897f107e408c52f810b00fd038e48c8a5d131a0d2437d40c18e0629e2052c055032e029402181f0814b0294021877b03ba01442988f8501fe030402a800100a217c411280f0818303fc021877b00a23e14006800103aa3a1c14b829b065a0144021877b03ce3c440608531001a00040e480e301f617c416141d5800203fc4c6898f014a010c788823b10f1065e113805081c71a4c1a9829b01c503fe80a8050814b010c02885310002029480a8a5c814b010c02885310ef6079c78880c1039208740cb835300aa180400085f112fe302c08580a90059028e02a8eda810f1a1c384406d8b7a0e2202ac02f0156021c017c1851f0a00bc80a832b0d5612044b38a1714161a8487a8e39005900be0c28313005e016c038832900da01547bc82ed0b7a26348a88a5c80ff3ba403f40559ef23e14020832d00aa119c716406d805e01c4194805b030a0c4c2da8f790baa01560e48f8500aa262c4c6897f131e09bc7008981005a056c05480a480ab3e14020c0410a7629e2020c041051a296a017c1851f0a0c4c10481d5065201b402a82230b6a077401780a301fe26344bf86090bca1e245cb837c81ff07ac078ca5d0692444c09590f50eba00b438d82f7056a0adc6448a62814707747c2832d0382028c0788bcf0a1e1d7452e86cf0e3604ac386814281473e1419680a3199203c63728a788147119c21a8b1c805f0c4c0c2820903aa0154109802f01e2028a017c18504120c4c0ea8055042600bc59583a31a7603c674380fc805f0154194818508ca119c1a18425086a111c206802f15b21bac3a185a303922c9c69883a301e2) (q (ReplayFast.packedGroup 6 0x69c5f4808f0959021619780c280ff103403e868d17d101f603f805080eb01ac1e1844b08a60ecc694834a80d710341e183cf0aaa154c2828ea307ba0d9c0ea81a7011e106a034c22f07420e946b5405d80a2020a01ac1c700ba015c7554023806a25dc0118a3b00d228b4095821a80d300d40118a3b12ee044405189030d3601a41ae89d31da62234811406992ee00d40118a3b092a02ec0b68ed3003500d65238069034e3ba44e98023147625dc051890302da0d641a78a1714662ae475a8a2306ca02dc01a824d145a39ac0958317012a048c52040358046291c774811d12ee28ec4e9810d0036223401a8c0a80d3291c77489d3004628ec24b86a712ee04341b58313006a006c1959159145900d61898a471dd2274c0118a3b12ee028c34f82431ee5008e4bb8035148e01ac034802280d701a400d806b064a25da035c06b006a291c028869b0146240c05e897680d7274c0e3806b04fe28ca035c069003600d452385bd0146240c0e1862d06a23efc24680df148101a601a8a4700d201ac4e984a901be02bc0e38f67175a2d745208ed3146603fc2468a2d06a23572035c069006a291c051890302d612643d2875b0ebe3a24720806b228e28cc7958a2312ee3cd405b82c50236305c520808d1d7a127426d829e80d700d41ae8a4680d301a40d0806a80d301a4035c051006a291c0518903038601ac06d8e410ebe176a035c0a3048501a601a80a31206291c05980b70172288c51b857300d2123403540698146240c05c8a37016e288c2b980b300d201ae71d8a4080d300d4523869b0146240c0e184bb0eb21d4c05c8a37016e288c79083ab07d100d601a80690aaa183a034cee9006a172c25386671466274c0a880b5069a028c4818f350486024a01ac977094e006c07280a31206090c80b875d0d9e223449588c1204602344e981070329008e0b7801a80130024751802316a63ec466c80091b2a0b8c622400980462d4c03a832f001100c65a98023075200d466c8b53052e00c4584403596a6008c1488fd2801300245844031a2ca2d4c62281bb05de002430b8d6c80472d4c038803101c2402458480310156027c5a9807100d201ac000916500123654841802310fa17c2018cb5300e207ec0678031010a00d2018c09b006209ec129403187aa022c58484c907b601f45a9807100d24594849847b00620eec23e813900121a1c1bc409b96a601c40fd80cf006900c65a9807121060f5403591650992022c23d83bb0da600c201acc4508660af435c851a806345942328b5300e201f401a806b210600c413088a480631a14345868f0bfe0d1c0184035a2ca01f46ca83db227a1a143e74009a2ca2d4c14b809b1fde04a401a80a5003e106400480ab08f100d6094809b1fde2d4c8b2829701ea1a3c021801f1cc2002c233846504ea00d42028249084204ba07ad16516a63984005809b1fde0034038829701ea0a5401a84c908f2026c094801f01f504a604d8fef001a2d4c8b28071052e3e143fc87db0a1639540058e6101ea119c23281b3059200d489e885881372d4c038809b1e8e04a2097c3f907a104a65a99165188a0154097812902661a142338465060a09ec1758405084a35b2099cb5300e20ca402a800b01361f5c71c86c309b904be03f8070825301c400f807e824f3fbc24f4115a066089a06bc6ab167503462be8001015103060d186fc816b020c054c0b501523a8c01640b5815200b40288f15018102a6054891700aa02d4054c98b01a2123c539849914f618dc24480a900a20fd4060844a81a3014419d80d1019e06f40b5805114f20d241cf875d01ae0ca40ce8a5a81af112c1ae8a7a81a3014419d80d1033e033c0b58a790f8e0e7a068c0cf02d6034453c839f0eba1b3c0dc40d1837a0144021832f00c612dc3ae875b0ebe1d943678e891c82035c0a0817f01a240640d2836514b6045452940a980a20cec535805114f20d2405483291316296c2df8111066d02d676d8916815329e44c583251d4607da048c4af0c4501ce192801a808b071c0ae81cb00ae0642002c073094602a447a807308d200b40de8835107201442448a1b0d361e943ac875b0ebe3a3c39d8e890f0e39041ae914702121274508849b0b82044c0f1867b0c5202c414181a1029e024406d80051412011478f8a0e808b0f7c86283ad008a1ce2002c287000a0a12054cf791436047c4b34073815201cc7bc88f480e71224016812700e6285c775875f1c822844067805112ce1bfc14f81a3036d01ce01680a9024e2844089854b142a054c0de8051091204a40978967096e1d643ad875f0ea63a2472080b51596284c099801b0d3e051409d88e90ace15a403985b50cae21c41d281ac828b17fc0eb8a0b0b6a1caa09dc54b0d4a085432e8202826717cc108872f0c7218942b28406825f044c0de86730c5e11bc25d8a0d0eba26dc3a485b5083904a6089854b0d4a06f441b8129011a04bc25d818d0eba1d64313867b0e921d4c33484730b6a284c7e8841f141e0e042b38ebb07aa0ec42fc412f837a19cc5668e828253054c0de878102f619cc36b4127894e02a650a802d143606f424489671eb61d6c74480ac81030c4c05e405780aa015c19783291eda020c057821c80af003401d81870316049c7bb808106aa133c02b80a903120cf43228f6d0106225c473828a8103) (ReplayFast.packedGroup 6 0x3b605188ee81d7028c46340e18146248a06dc0a311ad0116250804481b3084c2de839681a71cc411040cf809e031e0518fd2818702dc01140c180922b7c0c0406980d2359c6b183a3166502f62cf85a10ed102ee2d18c928173113c3b8404789da011a05bc0490b2102ce858803f02062bda012c05b004902ae0a3827118160ba41698c78814b14d461d4025a066009204fc1790861026e22e8d9a812744543ad87870eba1e3419283510b7a08ac2be81ea8123143c289801a805f018c017403f804e00fc7cb8091086e04b2048cf970721023e88e8022811b020c2c882230afa008a045c29101562402023c4e7197d005e00b8414804f022c7968083004e2e1400f8d8b1b5a0b746534027811a37a40138baf04fa020c0238ca6804f002405188070116329c0468de90106002416d8b85011e07ec6f584e704fa2d5401382b0811f002404181fd1082008a046cca71b5a023416e8d8a811b36b4653808d05d23082046c08b011a09ec6d68057002e329c16890a91ac9023600f8d8b011a00240518ca7044e013c7e9808e811b37a40048083192a2e4c0118b85003e143c1ee801a8117020c04f80a50166026c049808d00a2022c6f5801f044e013402183711a5237940fc8091040e109a04fc093010601440458deb003e027c11340b38106024c028808b1bd6007c1138f85013f01ec6f2409b8126020c028808b1bd6007c113808d0012001c02681d3008614243988647018e03dc3dd80a51fa5024e0458deb003e362c61082e3194d023e1718c20811b020c028808b1bd6007c110408b8a5a020c6f4859101a10156197832905d9009600f808b004a026c047808b01360bbc012808d0126026c0128c3f09f2425400f805505c6368a02ac025187e0f2400f805505c6369a02ac025187e13e41c2840d003e015400087e71a39026e660802517a2007c1738c8e81270f3400f809316fa2dcc1738b8681270f3400f80930fce2e8a049c01f05de023e3f38c0a811b00941df801f196a02341778c30811b1f9c6cc408b803e11dc27c85fc802b0144197801480ff015c487406f803e09ea02fc24512d10156077805e80731224392402b80720154011802b1282105c4d98493023a018411a405586762ab402a8aaf08960ca44d985b3153d015619d8641007210442ea811d092630fa01cc1c71dd22abc01589410d363a8c32289b308ce0c4c556806301e613fc8119151155602340838a9f1cbe3b742ea87990bcd00be0e191130182043a015c9b300aa37ec55684670125007e00f802f065e1ab406c8082803f00bc197802b08ce00e40af801f086a17f4340402b805e0cbc0154039805e0cbc01c402f80fe017400f806f0672026c017807f00ba007c228816100de057c2fe8175077e17342aa8201010641a40ca808b011e03b204dc07100fe2b9c017806b010601440af8451003e15540ba85fd032a0ce4834808b0a1a023e88b851d05de0bca045c8df0932241a03fc54f00b901f60ca839a805f3e1401780710c8501d61ae837e80d7003c035832f00df01bc28280c280df003c035832f00e2080427c800f00aa0034035832f00ba150c25786ab079a01bc61b8f970c3501be3558e3900e238bc5b18251119101ae01580498a9e01d200ac01500a100ae015800f0a0a01f2015c02b038e003c1e683c91ece012471c81950d0e005c0c980eb02b207b482f402b801e012428283c908a200ac6e18e19176605dc70b402b8106003c024850507920efc228824700aa01ac0158b0d072500ae0fd80551c3232e47038bb31c2e187c276802b02e63ec461b406b801e14141df805507d2049c0d880fc8073061401c404980fa003a01cc0550332020c00ac3290439003e225809b001e3e2c03f82270136003c045808f0eda155c2928049002a01ac480806f00720f4a03fc25d06ce0da434381ab0352026c0078ad5001a150c2a9854f00fe0fac04f8b9305320d6c011801b016e0fcc672831f1b35027e64a85e90e620e3472f409b898e134426b807f013e02cc04d40b7804615ac00d40b389ae134c263836706d206a40d5868502ca065c1bd8509061e04c204fc08b1a521ab426b84c709a6138a04dc00f09ae1344263807f00e2026c35e860281270c946cd400f8126003c3734093801e0efc27c83c9001a09742a18ea30b0e01fc03880930c06026e107801a812716a47cb847f027a20ba007c185001e0efc1a5400f801e089c035808b0126025604187bd104501ae1e4806a8127022c0518227011e420c04987d5034e0d9a049c221009a01bc7e98039088a034c0ee408f801e022c11384c709f213dc2a3855100d6023c87286870696024672b83c70029023e69e834b000202a4301821314fa0fa478f83b70d320eac1e38a751ece18ac0c6802c801f003c27b8620801f40240d58dfb001a1aac045822700fe134426c85250a42150429f88950a46003c4d185f307da020c000839700822002045c5430aa6022c006807e81170da43418367034e3a8c2aa854f01160efc1e484851c32041470b408b9db6089c03585530aaa06ec0268fd308821fd2035c06b00e207ec04180011bca168c65c407f8d56024203ac7bd010501ae206806b00ea01fc08e80859c723db4355807d80fa34f203fc40d04aa01aa03ac50504a901ae20683c300d601d4042807f0a96151c7b587bd1eda))) (q (q (ReplayFast.packedGroup 6 0x6bc68040b79dd23964033811c81230244061402b816e00aa068c0b701a102d605b80b480a702dc02940d7816e063206ac0b701c5033e05b832c806702dc01940cd816e052a064c0b71335030605b89b8817702dc4d240b3816e2582054c0b71531028e05b80e0814302dc4f7408d816e2a02044c0b713850216042811d010a0d0c21f815f0b3102161a1808500ae013202ec26b04f6023404488b1016e041c016835d016a0474033813900ba263a044c01507c6001c044408d9d4609ec04180b700a203ec78a83290319005605b801480cf003c67a401385fe004a01dc00f094e1a5467a85c70b9e09dc01c844b1d3224fc3928331035618d482780e70531009e00381190142003c005802701462c72013c083048e041c059808d004e0d0c113806718fe00440ef823120720b2c6b74027811a020c712802700ce0b9463f4027807e0e040418cdd0076015c09080270b45023601f8381020e02cc0418cdd074a2da438c808d00ce15841a1802700d5028e05783e4812b168c20681368127037426a82d11ae1023e11d887681170e946e340878116012a03ec05700f738d40a7406b80020762011c06b1682344c6c78c8d041a003c6c8857d016e008c11080011e9a00246cd80cf0ac2034c605844705e21bbc3ba86eb0e86302c6c680ef1b2215f46468001077212fc26084c30c8218041bb840d0baa3002035c1931681019e113820f01850186287869d00c21e143c9827880c31b2436a829f034637e201cc3c500710176350802e80b31a7c0924053938224ba026c00f04f5012601081f4806b0654427403180c603e2013c0270f2e1f84209840e804b02ec6c7400f806a007c012800f01060144110873101ae0164035400f804a00c401a8049001e34a402980cd012a020c02480010152063c28780a31c4900c60358031006a009400f805d04422c34007807b003e013427b87f4809b01242ab876d108900c600f822700b900960c28025079a00c2012c03500120e041e4803f00f9003e00f805d044e00d4041801f00ba08842a08551009a0024012800e809b013402190ad0d4e060202ec05d006b01ac030801f006a112c479880b0155018600f8ea3003e09a412787f4806b00d401cc069010500d62a9854300d6058400f8221022a016400440178fee005a008c0110072007c2c8401180d2004401a82a3054201c40ca8b9302ca00e4189833105fe01840768e01069e05cc428813080c300e401a8b9300d20cc417f8071032a004415082a31dd232240bb8351026100d60bd803500d205940bd801100460a940728039003e0c4c09d806101e6042c348814100ce305c1a7817f136e16d4146406780d200e41988007011e42a442f406181aa05ea01cc01100720a841528453004500e603480390036114c0b640398072018405b8ea3027605bc0bd40618072004415184531d46032407640398072114c22581728073112c079401181262e4c01c80490126014456f86ad1ed6114c77f80c1034e07cc2b18011010e0ffa01cc06902ca024c03382ad1336059c038806701260ab44cd8061169a01a40b283270d3e050c0b98ee9089603a400f810b069e22cc01c8a88828701c40338093055a266c0308b4d00d205940b7835101d22a247518e391c660bfc5c9406780d2059404980e1020a0c9c0338ee902ae05da033c09300d2059408283270d3e049c08580671ee90356034816f02c9024e034801b016e04f40bd8325222a1d743ad86cf1d1200d44e48143054e23040bb80d510a208cc0bf403580d2006c88a875b0f0e1d743c6832500463ba475181770b7a024c88c860902fe19e42be83730069050e09e8069003602dc0bd91150eba1b3c19281c31392093c153810b118205dc6058c1701aa007c1a78143007205fa064c16f029501a63558369016e01a420b817b0656061c09583130192042c1ec8022819302dc0348417004619144e482a50275023e003823e80d30f7419586ab00e201a404781db0bd2256c1ee8069016e105c0118645003e137c132811d223501a632283dd0c2e023c0388069032e116c06482f8832f0f7405b808f00e2105c03480230c2e007c132826d0636305a034c617049e08140648b070cb20b64034408f87ba007c05b8645082e008c047861707ca027e04f911a811f02dc20b83dd003e023a009c2bf0582004c83c4195969a08646e3407f81ee01fa06cc2d117ed028e05180d88327028c0e741918146117a02fc0a300bd0056051801480f7028c03d418f8146084a0c6c0a30411062e051884281c7028c071404b8146012a0c4c0a3038904de0518136801b00340f241678146059a0c3c0a307e5028605180a08307028c1d44181801a09620bfc0a30b49002e051800a82f7028c49e417781460a2a00ec0a3003905d6051821682e7028c44d416d814622620b2c0a3112d0586006825a82bf028c7d8415d8146200a0adc0a317f90566051890082a3028c89b414f81463e8a0a6c0a311a5052e05188d8828f028c3db414581461eca0a0c0a311fd04f605188f68277028c46f41398146246a099c0a3119504c60518936825f028c47d412d81462342094c0a31241049e05188e28247028c484411b81462472088c0a3124d043e05188dc821b028c464410581462332081c0a3124903fe05188d481fb028c46740f58146236a079c0a3120d) (ReplayFast.packedGroup 6 0xf2002c0c30d420104774800d0072012400289cd1f0e04ba002c185001a003c774800504ee08a4020803900363a640d4844b066201240e080c31e561c944db809f10a200bc24484a30b6a0c0c023805908160fec0a04005801e00143928a0c801b0ccc77480c30d42003c02080390896006c0248331001a04741328c17069e084409d89d104ee1c0484d85bf04521d743ac819f0f1a1c843038679067e0b44136400d9d3206a42258ee90d4e003c2538cf50d2a02143cd800d00860044009901d0f4202fc01d801c802700440428013012d010e0f7895a8083030c01087e30fbe06144b38041007225ec02189530f4a451c4b68f2b026a00ba021c645008306144b380c30042006c02987010eba1e3402089531d463ba4189897b1b8e223c32683888083030c02f8f2b12da0d3c6e3403f9bc21d8401f402f808600bc19d8061008a010454e4045808600bc022829d10510116030808901521a844ce8f87008901860208061133e011402080610d3e070c021802f222a1d740328329033a2a12032c04100c23a8c4f9803182160c94018406180c2010c0178065064a3ba403a810b00620ca40c281f080eb06140164065811a018634f800f04ee3ba4114806112ae032c032872913321ff43ac872100ea027c4c94075869e0552030c043005e3ba414e88290d3e01147c380a1063a27aa022c041008600bc051810302221a747748127037a01143ae829d023606740104045814606f45e74041808a01040c281228083011408180210d3601ec020816f024d0106021802f00823a8c01083290236224c3b14045808600bc0e1806100ea071c4ce80991d460c4c1948a83025629c40328045152e406c3ac872104ce09fc545409980ea061452a408d830a25f203ac061008600bc03a8ea301920ca42d9808c80eb37843ae878d0a1e01842de809d0c11018603089f10142143c2de8957064a07aa030c0990932018477591470eb63a2404d8a8b133a02b403a8a97049e3b0204dc35d093205bc2de902901962664032849d1a49026604c806180c202a204cc35d09321a6c775875d0eb21d6c3c68787013602c432a85790afa19e433e84010131026e2de8099854e2672044cee913e101ee24c848d024e037c094404383f6010a030c16f0191010e00880828083070c0e080208063366c0138c0a805f25a409e80c3002200bc00d804900c100be09e80c30d42004401889c912d201c47918063005e05c45a640318072289c09e80110eee25a41898030807b024459640278106009c028818906520cbc06b8083004e01440c4832f0652021401e80b7008606140f680c705da01040788021019e2f02013c00f04f6009c041405780ae3a8a039c46716d901261908072807b01f4751807a8067014401940218112012401080db029a0264087862b019a1a6401e80eb02a605d40be40998072000407a40898042036c01e848f01d501260c281330092027c087818502660124206802101b618ac01e8175019a1a8479581050abe0d940758145028e1ff423a87590eb61d7c05e87691d121e1c3bf8455021a0cec07a86f90bc2178c11e852f098a1acc1bb835d02110126096803d01d601248a3810e8093003c01e80eb019a129c1a78dd70e463492010c021007a03ac024810f06ba02240a68499093a3712044c40d0092043c01e80eb02ba04741ae8c16809318dc251893a807b3ba408780cd0d42191475180f506260004036814d0f2201143b080db091a12d2010c185026500062df840d0c020004010803d0092029c1f784090166026c0448099018237843ae878d065202ba04cc5bf004200f405383ef0c021034000840901660262044c08901fd02ce1668ee90baa35c2044c5e30c0e1e443a884491dd2066c840810e8093008434f85bf0c02012407f80fd02a23fe43c887890ea21c5c1168fb301b60ad4760815a809316fc059808900921d7418c878d04c502ce774803c814f00f4300840d0042118400081071dd2029a057c6090a2225ca053c5d5022d00f60108001019616fc20680eb02ea02cc4ae8de10f961d84189832310620994783803f12ad008606585bf081a180401e802101d602cc6f0875d0f1a02bc09f895880433ba4010403d80423ba40108001019616fc20680eb016637843ae878d015e256405387991cc60c4c194803d0c11029e0078725136e128c05340218c0216fc20685d5081a0082044c1c31bc2380c044404981fa02ec3f687ef135212544458237134225fc02480b8800316fc206860100021754010c4671c39000606585bf01ba12242458ee901d602cc4af8de10c6e1d743c680af12b202cc075893b005a00040108d9f12ae1444783895281bb18042df80cb0d3e12d43ae8749083a1e340578ee907de103408e8959027e11844ae8c4307e2128c4af40cb8c021034089816b023a119c61b40b99e562642057c31904c5027e31c893e808f3a742fb8706801b129c67a8f710b9e003201fc2a50abe1c1c7e58286807b14441324033830a00ca013c0af004e0472015c04f02b1000e041848107820f2c1e68001005610d421b84230d52011c0bc803d20d212041e083cd007e30c45e88c3d186a192c2b6846b000500fe1e082ef1c9a32d465b80b904ad00f67058cc11c4e113461f402b807a391c1e6838109f600fc04f8381007e0f041e5802b0196)) (q (ReplayFast.packedGroup 5 0x36001897e8013000c4c2400780062632002c1c9000700140268003000d00160078009000a013c0ac827a80173c1c0174005800a2c72003ccb9000b001c0028012800f002c1138005800e00340138085000a1742006c007000a0292003c005001a008c0038057010a0474049801902d1003600f80050036005c008827a800f001400683a5000d008e00f800504be005c00dc0270045005e00280970036034400b4023810a1cf200dc2d106dd005e0028d5f05d2300a008c0050006207a003c00500162d3417482d115dd001600e80050016089c003801700fe004200bc00b044e007c0c2806f00ba194405a4011800a000c0e84007801e13ec197832900520fdc81d843b0e490016005801b000e021400281fb172600d474882e904e60522002c0050036001c042801f0022002c533903b1eaa005401d40078016001c01a82eb0415001e002801b003e00440058a670446079c0118027002e3f1403e80c500ba10540038d228023009400d801101ee02142d880370055004601280110077002c42982e90c3900de00581ff000900ae0058b03000900a67f180390bb1009600d800b0446203404781e88047002c18d807701162d3200ec4810009004e00580128037002c1138013841e0012005c00b010e004a005c00b003a006c00680292066377a00dc00b003a02ac0c283b50036207a009c025004602140058185076a3e5c04a8012804b002c0558097003e09ec00a4023801609a4049801f04f601746e380d11c4e0b646af400b8076002c04281830076002c04280370f4610fc2068185076a008c6e382dd0049008e0058027001e09ec01d90371c62397c01b87a3087e0214011805101a2034c38540238076002c01b87a3087e1034013800f010a0ed421582dd1a45002e005803b206600a41748c368017008c005803d0056308a01ec2e9005601e2005c03b004600f430b800b02b21c4c027900510c900f60808c0b05d2360a011c00f007609ec011803d002a348c1748bea807b003c13d86171976005405f402384f60404605816305d2008c688403b803a003c01d8029010e017201dc01d006e1e8c01d8933009500ee206800f030a0ed413d805d0b4636cc68f802381a2371a00ec31b0fb9006e56185a280331034035401380b6008c16e82cb1aad003600682e90bad003606c8c16800b003403880050082020c02880111e56004c031818b01e6451c0974013801e1c64061400d800a01040e0800d01e6004c32280c30036027400c401381861a6488980691d46006c0488313051a371c326888e801b01c4020800d00a201a4048806316da01cc0138470801b1914038804100c6) (ReplayFast.packedGroup 3 0x1c0018185000200840038005004a0ca40188ea3002d001e01c81850002008400d800e8003007400f818506760044005831306523784011875d0f1a00540038001001a00240098262802b007c00580150d420202009c5b500cd002e00f81850676004401f800b0896004a008c01906520cbc0e185db0eba1e340c28011003d00660c2801f004e002c0e185db0eba1e341ee8011802201b400c4027807e007e0c2801e8007000c019401580060052012c0030321008e0018054803f000c05a401b8006047a00cc00301a9005e001802c8027000c1764011800617c2007c0030271))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24788 : (runProg 6 (evenMask 217) (s24788,get4 s24788 0) p24788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h44 h48 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4109 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z974,Z5185,Z974,Z974⟩,⟨Z2116,(R Z7104 u116 116),Z2116,Z2116⟩,⟨Z3071,(R (R Z7788 u44 44) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z221 65),Z4366,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1132,Z5440,Z1132,Z1132⟩,⟨Z2343,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2343,Z2343⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R u65 Z450 65),Z4779,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z6752 u82 82),Z1370,Z1370⟩,⟨(R u113 Z2632 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3533⟩,⟨⟨Z697,(R Z4940 u76 76),Z697,Z697⟩,⟨Z1712,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1712,Z1712⟩,⟨(R Z2880 u40 40),(R Z7631 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z5215,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2163,(R (R Z7130 u40 40) u104 104),Z2163,Z2163⟩,⟨(R Z3121 u116 116),(R (R Z7829 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u102 Z282 102),Z4510,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1188,Z5650,Z1188,Z1188⟩,⟨Z2381,(R (R Z7246 u82 82) u94 94),Z2381,Z2381⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R Z510 u90 90),Z4808,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u26 Z1408 26),(R Z6793 u88 88),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u113 Z2727 113),(R (R (R (R Z7515 u40 40) u88 88) u94 94) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩,⟨⟨(R u15 Z732 15),(R Z4979 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u36 Z1822 36),Z6980,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2929 49),(R (R Z7672 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3876⟩⟩,⟨⟨⟨Z88,Z4206,Z88,Z88⟩,⟨Z1072,Z5304,Z1072,Z1072⟩,⟨Z2184,Z7162,Z2184,Z2184⟩,Z3177⟩,⟨⟨(R u79 Z334 79),Z4728,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1283 u90 90),(R Z6200 u82 82),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2514 49),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3393⟩,⟨⟨(R Z587 u44 44),Z4886,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1490,(R (R Z6822 u40 40) u104 104),Z1490,Z1490⟩,⟨(R u102 Z2787 102),(R (R (R (R Z7549 u40 40) u88 88) u104 104) u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3686⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5054 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u102 Z1957 102),(R Z7035 u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2984 26),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3984⟩⟩,⟨⟨⟨Z158,Z4301,Z158,Z158⟩,⟨Z1090,Z5360,Z1090,Z1090⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z7200 u82 82),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3214⟩,⟨⟨Z390,Z4752,Z390,Z390⟩,⟨(R u26 Z1301 26),(R Z6714 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u113 Z2538 113),(R (R Z7350 u94 94) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),(R Z4918 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6863 u40 40) u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2826 63),(R Z7587 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩,⟨⟨Z940,Z5082,Z940,Z940⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z7084 u88 88) u94 94),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u63 Z3023 63),(R Z7736 u44 44),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4114 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z981,Z5193,Z981,Z981⟩,⟨Z2133,Z7108,Z2133,Z2133⟩,⟨(R Z3095 u44 44),(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z237 65),Z4450,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,Z5451,Z1155,Z1155⟩,⟨Z2348,(R Z7226 u82 82),Z2348,Z2348⟩,(R u127 Z3251 127)⟩,⟨⟨(R u26 Z465 26),Z4784,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1388 u95 95),(R (R (R Z6757 u40 40) u82 82) u104 104),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2636 113),(R Z7491 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3545⟩,⟨⟨Z710,(R Z4947 u76 76),Z710,Z710⟩,⟨(R u36 Z1770 36),(R Z6929 u116 116),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2884 u40 40),Z7643,(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4178,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5240,Z1023,Z1023⟩,⟨Z2168,(R (R Z7138 u40 40) u104 104),Z2168,Z2168⟩,⟨(R u63 Z3126 63),(R Z7845 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u102 Z288 102),Z4648,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1195,Z5835,Z1195,Z1195⟩,⟨(R u102 Z2392 102),(R (R Z7254 u82 82) u116 116),(R u102 Z2392 102),(R u102 Z2392 102)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z517 15),Z4831,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u96 Z1425 96),(R (R (R Z6799 u40 40) u88 88) u104 104),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2739 113),(R (R Z7520 u88 88) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3613⟩,⟨⟨(R u79 Z743 79),(R Z4990 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6988 u94 94),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u113 Z2946 113),(R Z7686 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4246,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1077,Z5312,Z1077,Z1077⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7167 u116 116),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3192⟩,⟨⟨(R u79 Z343 79),(R Z4734 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1289 26),Z6256,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u113 Z2526 113),(R (R Z7285 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3399⟩,⟨⟨(R Z591 u44 44),Z4896,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6829 u94 94),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2792,(R (R (R Z7558 u44 44) u88 88) u116 116),Z2792,Z2792⟩,Z3710⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5058,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u102 Z1967 102),(R Z7041 u82 82),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3002,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3002,Z3002⟩,Z3998⟩⟩,⟨⟨⟨Z173,Z4306,Z173,Z173⟩,⟨Z1094,Z5398,Z1094,Z1094⟩,⟨Z2295,(R (R (R Z7204 u82 82) u88 88) u94 94),Z2295,Z2295⟩,(R Z3225 u94 94)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4760,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1305 26),(R Z6728 u116 116),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u49 Z2543 49),(R Z7395 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3467⟩,⟨⟨Z669,(R Z4922 u76 76),Z669,Z669⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R (R Z6867 u40 40) u104 104),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2841 127),Z7596,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3769⟩,⟨⟨Z950,Z5087,Z950,Z950⟩,⟨(R Z2027 u104 104),(R Z7089 u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3031 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,Z5201,Z985,Z985⟩,⟨Z2143,(R Z7115 u116 116),Z2143,Z2143⟩,⟨Z3107,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z258,Z4464,Z258,Z258⟩,⟨Z1174,Z5491,Z1174,Z1174⟩,⟨Z2355,(R (R Z7233 u44 44) u82 82),Z2355,Z2355⟩,(R u127 Z3260 127)⟩,⟨⟨(R u26 Z475 26),Z4792,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R Z1393 u95 95),(R Z6768 u94 94),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2665,(R (R Z7501 u88 88) u94 94),Z2665,Z2665⟩,Z3551⟩,⟨⟨(R Z720 u94 94),(R Z4953 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1782,(R (R Z6939 u40 40) u104 104),Z1782,Z1782⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z7650,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4186,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1051,Z5246,Z1051,Z1051⟩,⟨Z2174,(R (R Z7145 u40 40) u104 104),Z2174,Z2174⟩,Z3149⟩,⟨⟨Z294,Z4676,Z294,Z294⟩,⟨(R Z1204 u32 32),Z5860,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7262 u82 82) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3321⟩,⟨⟨(R u15 Z531 15),Z4837,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z6807 u94 94),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2764,(R Z7525 u88 88),Z2764,Z2764⟩,Z3641⟩,⟨⟨(R u79 Z748 79),(R Z5037 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1900 102),(R (R Z7002 u40 40) u104 104),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2958 113),(R (R Z7694 u94 94) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3966⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4256,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,Z5321,Z1081,Z1081⟩,⟨Z2224,(R (R Z7177 u82 82) u94 94),Z2224,Z2224⟩,Z3198⟩,⟨⟨Z356,(R Z4739 u76 76),Z356,Z356⟩,⟨(R u26 Z1293 26),(R Z6500 u94 94),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u113 Z2530 113),(R Z7289 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3436⟩,⟨⟨(R u15 Z621 15),Z4903,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1507 26),(R (R Z6836 u94 94) u116 116),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u102 Z2796 102),(R Z7567 u94 94),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5066,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R (R Z7046 u40 40) u82 82) u104 104),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z3012,(R (R (R Z7724 u44 44) u94 94) u116 116),Z3012,Z3012⟩,Z4028⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4320,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1101,Z5405,Z1101,Z1101⟩,⟨Z2315,(R (R (R Z7210 u44 44) u82 82) u88 88),Z2315,Z2315⟩,(R Z3229 u94 94)⟩,⟨⟨(R u1 Z426 1),Z4766,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1311 26),Z6736,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u49 Z2548 49),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3495⟩,⟨⟨Z688,(R Z4930 u76 76),Z688,Z688⟩,⟨Z1659,(R Z6882 u116 116),Z1659,Z1659⟩,⟨(R u127 Z2850 127),(R (R Z7617 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3810⟩,⟨⟨Z964,Z5100,Z964,Z964⟩,⟨Z2084,(R Z7093 u88 88),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z7761 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4128,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨Z2155,(R (R Z7123 u44 44) u94 94),Z2155,Z2155⟩,⟨Z3116,(R (R (R (R Z7824 u40 40) u44 44) u104 104) u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z272 u38 38),Z4492,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1180 u88 88) u95 95),Z5506,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u48 Z2364 48),(R (R Z7238 u82 82) u94 94),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4797,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 Z1398 26),(R Z6782 u94 94),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2706 49),(R (R Z7509 u88 88) u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3574⟩,⟨⟨(R u15 Z726 15),(R Z4961 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R (R (R Z6952 u40 40) u88 88) u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2912,Z7666,Z2912,Z2912⟩,Z3869⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4191,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,Z5290,Z1058,Z1058⟩,⟨Z2178,(R (R Z7154 u40 40) u104 104),Z2178,Z2178⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z309 15),Z4704,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,Z5968,Z1273,Z1273⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,Z3375⟩,⟨⟨(R u79 Z556 79),Z4847,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1469,(R Z6815 u116 116),Z1469,Z1469⟩,⟨(R Z2778 u38 38),(R (R (R Z7532 u40 40) u88 88) u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3665⟩,⟨⟨(R u15 Z759 15),(R Z5044 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z7020 u40 40) u104 104),Z1911,Z1911⟩,⟨Z2976,(R (R Z7700 u44 44) u94 94),Z2976,Z2976⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4290,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1086,Z5346,Z1086,Z1086⟩,⟨Z2241,(R (R Z7188 u82 82) u88 88),Z2241,Z2241⟩,Z3203⟩,⟨⟨(R Z377 u40 40),(R Z4748 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u26 Z1297 26),(R Z6584 u44 44),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u113 Z2534 113),(R (R (R Z7313 u40 40) u88 88) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3452⟩,⟨⟨(R u79 Z646 79),(R Z4908 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1517 26),Z6847,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2806,(R (R (R Z7581 u40 40) u94 94) u104 104),Z2806,Z2806⟩,Z3758⟩,⟨⟨(R u26 Z875 26),Z5075,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1975 102),(R Z7052 u82 82),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z3016 u90 90),(R Z7729 u94 94),(R Z3016 u90 90),(R Z3016 u90 90)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4350,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5415,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2321 u47 47),(R Z7215 u82 82),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z441 65),Z4771,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1363,(R Z6745 u116 116),Z1363,Z1363⟩,⟨(R u113 Z2573 113),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3521⟩,⟨⟨Z692,(R Z4935 u76 76),Z692,Z692⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6901 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2863,(R Z7626 u44 44),Z2863,Z2863⟩,Z3826⟩,⟨⟨Z969,Z5126,Z969,Z969⟩,⟨Z2110,Z7098,Z2110,Z2110⟩,⟨(R u127 Z3057 127),(R (R (R Z7777 u40 40) u44 44) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4110 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z977,Z5190,Z977,Z977⟩,⟨Z2119,Z7105,Z2119,Z2119⟩,⟨Z3086,(R Z7789 u44 44),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z225 65),Z4422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1135,Z5441,Z1135,Z1135⟩,⟨Z2344,(R (R Z7222 u44 44) u82 82),Z2344,Z2344⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z452 65),Z4781,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z6753 u82 82) u94 94),Z1371,Z1371⟩,⟨(R u113 Z2633 113),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3536⟩,⟨⟨Z702,(R Z4944 u76 76),Z702,Z702⟩,⟨(R Z1737 u38 38),(R (R Z6912 u44 44) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2881,(R (R (R Z7636 u40 40) u94 94) u104 104),Z2881,Z2881⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4142,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z5219,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2164,(R Z7132 u44 44),Z2164,Z2164⟩,⟨(R Z3122 u116 116),(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z284,Z4512,Z284,Z284⟩,⟨Z1189,Z5651,Z1189,Z1189⟩,⟨(R u102 Z2382 102),(R (R Z7247 u82 82) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4810,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),(R Z6794 u88 88),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2731 113),(R (R (R Z7517 u44 44) u88 88) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩,⟨⟨(R u15 Z735 15),(R Z4984 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1828 36),Z6981,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2932 49),Z7677,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4234,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1074,Z5305,Z1074,Z1074⟩,⟨Z2187,(R Z7163 u44 44),Z2187,Z2187⟩,Z3182⟩,⟨⟨(R u79 Z335 79),Z4730,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1285 u90 90),(R (R (R Z6205 u40 40) u82 82) u104 104),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2518 49),(R Z7282 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3394⟩,⟨⟨(R Z588 u44 44),Z4887,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z6824 u44 44),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u102 Z2789 102),(R (R (R Z7550 u40 40) u88 88) u104 104),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3697⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5055 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1958 102),(R Z7038 u82 82),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2992,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u104 104),Z2992,Z2992⟩,Z3986⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4302,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1091,Z5361,Z1091,Z1091⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7201 u82 82),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3217⟩,⟨⟨(R Z400 u88 88),Z4753,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1302 26),Z6716,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u113 Z2540 113),(R Z7351 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),(R Z4919 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z6864 u40 40) u44 44) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2834 127),Z7588,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩,⟨⟨Z941,Z5083,Z941,Z941⟩,⟨Z2015,(R Z7085 u88 88),Z2015,Z2015⟩,⟨(R u63 Z3024 63),Z7740,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4055 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4116 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5195,Z982,Z982⟩,⟨Z2134,(R (R Z7111 u40 40) u104 104),Z2134,Z2134⟩,⟨(R Z3096 u44 44),(R (R Z7802 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4452,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5452,Z1167,Z1167⟩,⟨(R u48 Z2349 48),(R (R Z7227 u82 82) u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u26 Z471 26),Z4786,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1389 u95 95),(R (R Z6759 u44 44) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2645 u116 116),(R (R (R Z7494 u40 40) u88 88) u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3546⟩,⟨⟨Z715,(R Z4949 u76 76),Z715,Z715⟩,⟨(R u36 Z1771 36),Z6930,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2885 u40 40),(R (R Z7645 u40 40) u104 104),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4180,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5241,Z1025,Z1025⟩,⟨Z2169,(R Z7140 u44 44),Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R (R Z7846 u44 44) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u102 Z289 102),Z4652,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1198,Z5840,Z1198,Z1198⟩,⟨(R u102 Z2394 102),(R Z7255 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u15 Z518 15),Z4833,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),(R (R Z6801 u44 44) u88 88),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2745 113),(R (R Z7521 u88 88) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩,⟨⟨(R u79 Z744 79),(R Z4995 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,(R Z6990 u94 94),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z7688 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4247,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1078,Z5314,Z1078,Z1078⟩,⟨(R (R Z2214 u44 44) u47 47),Z7168,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3194⟩,⟨⟨(R u79 Z344 79),(R Z4735 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1290 26),(R Z6276 u44 44),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u113 Z2527 113),(R (R Z7286 u44 44) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3432⟩,⟨⟨Z618,Z4897,Z618,Z618⟩,⟨(R Z1499 u95 95),(R Z6830 u94 94),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u102 Z2793 102),(R (R Z7559 u44 44) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3716⟩,⟨⟨Z811,Z5060,Z811,Z811⟩,⟨(R u102 Z1968 102),(R (R Z7042 u82 82) u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3003,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3003,Z3003⟩,Z4000⟩⟩,⟨⟨⟨Z179,Z4308,Z179,Z179⟩,⟨Z1095,Z5400,Z1095,Z1095⟩,⟨Z2300,(R (R Z7205 u82 82) u88 88),Z2300,Z2300⟩,(R Z3226 u94 94)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4761,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1306 26),(R Z6731 u82 82),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u49 Z2544 49),(R Z7396 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3488⟩,⟨⟨Z671,(R Z4924 u76 76),Z671,Z671⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z6868 u40 40) u104 104),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u127 Z2846 127),(R Z7602 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3771⟩,⟨⟨Z952,Z5089,Z952,Z952⟩,⟨(R Z2028 u104 104),(R (R Z7090 u44 44) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3036 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4125,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,Z5202,Z986,Z986⟩,⟨Z2144,Z7117,Z2144,Z2144⟩,⟨Z3109,(R (R Z7821 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨Z261,Z4466,Z261,Z261⟩,⟨(R (R Z1176 u88 88) u95 95),Z5492,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2358,(R (R Z7235 u82 82) u116 116),Z2358,Z2358⟩,(R u127 (R Z3263 u95 95) 127)⟩,⟨⟨(R u26 Z478 26),Z4793,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1394,(R (R Z6772 u40 40) u104 104),Z1394,Z1394⟩,⟨(R u36 Z2666 36),(R Z7502 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3564⟩,⟨⟨(R Z721 u94 94),(R Z4954 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1808,Z6944,Z1808,Z1808⟩,⟨(R (R Z2909 u88 88) u104 104),Z7651,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1052,Z5255,Z1052,Z1052⟩,⟨Z2175,Z7151,Z2175,Z2175⟩,(R u127 Z3151 127)⟩,⟨⟨Z300,Z4684,Z300,Z300⟩,⟨Z1205,Z5867,Z1205,Z1205⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7264 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),Z4842,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1447,Z6808,Z1447,Z1447⟩,⟨Z2768,(R (R Z7526 u44 44) u88 88),Z2768,Z2768⟩,Z3654⟩,⟨⟨(R u79 Z751 79),(R Z5039 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1901 102),(R (R (R Z7017 u40 40) u44 44) u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2961,(R Z7695 u94 94),Z2961,Z2961⟩,(R Z3973 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4262,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨Z2236,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2236,Z2236⟩,Z3199⟩,⟨⟨Z359,(R Z4744 u76 76),Z359,Z359⟩,⟨(R u26 Z1294 26),Z6536,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u113 Z2531 113),(R (R Z7290 u82 82) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3437⟩,⟨⟨(R u15 Z622 15),(R Z4904 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1508,Z6839,Z1508,Z1508⟩,⟨(R u102 Z2798 102),(R Z7575 u116 116),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5070,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7048 u44 44) u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z3013 u90 90),(R (R Z7725 u44 44) u94 94),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4038⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4322,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1112,Z5409,Z1112,Z1112⟩,⟨(R Z2317 u47 47),(R (R (R Z7212 u82 82) u88 88) u116 116),(R Z2317 u47 47),(R Z2317 u47 47)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u65 Z434 65),Z4767,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1314 26),Z6738,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u49 Z2549 49),(R Z7407 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3498⟩,⟨⟨Z689,(R Z4931 u76 76),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6884 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2852 127),Z7622,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3811⟩,⟨⟨Z965,Z5101,Z965,Z965⟩,⟨Z2095,(R Z7094 u88 88),Z2095,Z2095⟩,⟨(R u127 Z3050 127),Z7765,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4130,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z990,Z5207,Z990,Z990⟩,⟨Z2156,(R Z7126 u94 94),Z2156,Z2156⟩,⟨(R Z3118 u116 116),(R (R (R Z7825 u40 40) u44 44) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z4502,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1183,Z5507,Z1183,Z1183⟩,⟨Z2367,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z2367,Z2367⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R Z507 u76 76),Z4798,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,(R (R Z6786 u40 40) u104 104),Z1402,Z1402⟩,⟨(R u49 Z2707 49),(R Z7510 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨(R u15 Z727 15),(R Z4963 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1815 u100 100),(R (R Z6954 u44 44) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2920 49),(R (R (R Z7668 u40 40) u44 44) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4192,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,Z5295,Z1063,Z1063⟩,⟨Z2179,(R (R (R Z7155 u40 40) u104 104) u116 116),Z2179,Z2179⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z320 15),Z4722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,Z5996,Z1274,Z1274⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3378⟩,⟨⟨(R u79 Z557 79),Z4848,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1470,Z6817,Z1470,Z1470⟩,⟨(R Z2779 u38 38),(R (R Z7534 u44 44) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3680⟩,⟨⟨(R u15 Z760 15),(R Z5048 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1923,(R (R Z7021 u40 40) u104 104),Z1923,Z1923⟩,⟨Z2977,(R (R Z7702 u94 94) u116 116),Z2977,Z2977⟩,Z3978⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨Z1087,Z5349,Z1087,Z1087⟩,⟨Z2271,(R (R Z7191 u82 82) u94 94),Z2271,Z2271⟩,Z3208⟩,⟨⟨(R Z378 u40 40),(R Z4749 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u26 Z1298 26),Z6600,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u113 Z2535 113),(R Z7321 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3454⟩,⟨⟨(R u79 Z647 79),(R Z4914 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1518 26),(R (R Z6849 u40 40) u104 104),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u63 Z2808 63),(R (R Z7583 u44 44) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3759⟩,⟨⟨Z887,Z5076,Z887,Z887⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z7057 u94 94),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z3017 u90 90),(R (R Z7731 u94 94) u116 116),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4358,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5416,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2326,(R (R Z7216 u82 82) u94 94),Z2326,Z2326⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z6747,Z1364,Z1364⟩,⟨(R u113 Z2575 113),(R Z7442 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3524⟩,⟨⟨Z693,(R Z4936 u76 76),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6903 u82 82) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2866,(R Z7627 u116 116),Z2866,Z2866⟩,Z3827⟩,⟨⟨Z970,Z5136,Z970,Z970⟩,⟨Z2112,(R (R Z7100 u40 40) u104 104),Z2112,Z2112⟩,⟨(R u127 Z3061 127),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4098 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4111 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z978,Z5191,Z978,Z978⟩,⟨Z2121,Z7106,Z2121,Z2121⟩,⟨(R Z3092 u44 44),(R Z7795 u116 116),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1153,Z5442,Z1153,Z1153⟩,⟨Z2345,(R Z7223 u82 82),Z2345,Z2345⟩,(R u127 Z3249 127)⟩,⟨⟨Z455,Z4782,Z455,Z455⟩,⟨Z1376,(R Z6754 u82 82),Z1376,Z1376⟩,⟨(R u113 Z2634 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3540⟩,⟨⟨Z704,(R Z4945 u76 76),Z704,Z704⟩,⟨(R Z1762 u100 100),(R (R Z6914 u82 82) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2882 u40 40),(R Z7641 u94 94),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4144,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5220,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2165,(R Z7134 u116 116),Z2165,Z2165⟩,⟨(R Z3123 u116 116),(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u102 Z286 102),Z4628,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1192,Z5652,Z1192,Z1192⟩,⟨(R u102 Z2383 102),(R Z7248 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3292 127)⟩,⟨⟨Z512,Z4811,Z512,Z512⟩,⟨(R u26 Z1410 26),(R (R Z6795 u88 88) u94 94),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u113 Z2732 113),(R (R Z7518 u88 88) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4988 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u36 Z1834 36),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2940 113),(R (R Z7679 u44 44) u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4242,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,Z5310,Z1075,Z1075⟩,⟨Z2188,(R (R Z7164 u44 44) u116 116),Z2188,Z2188⟩,Z3185⟩,⟨⟨(R u79 Z340 79),Z4732,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1286 u90 90),Z6248,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2524 49),(R (R Z7283 u44 44) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨(R Z589 u44 44),Z4888,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6826 u116 116),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2790,(R (R (R Z7551 u40 40) u88 88) u104 104),Z2790,Z2790⟩,Z3703⟩,⟨⟨(R u79 Z786 79),(R Z5056 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1959 102),(R (R Z7039 u82 82) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2994,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2994,Z2994⟩,Z3988⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4303,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1092,Z5394,Z1092,Z1092⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z7202 u82 82) u88 88),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3220⟩,⟨⟨(R Z401 u104 104),Z4755,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u26 Z1303 26),(R Z6720 u94 94),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2541,(R (R (R Z7380 u40 40) u104 104) u116 116),Z2541,Z2541⟩,Z3462⟩,⟨⟨(R u79 Z659 79),(R Z4920 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6865 u40 40) u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2837 127),(R (R Z7590 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩,⟨⟨Z948,Z5085,Z948,Z948⟩,⟨(R Z2024 u104 104),(R Z7086 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3025 63),(R (R (R Z7749 u40 40) u44 44) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z5196,Z983,Z983⟩,⟨Z2136,Z7112,Z2136,Z2136⟩,⟨(R Z3097 u44 44),(R (R (R Z7818 u40 40) u44 44) u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z247,Z4458,Z247,Z247⟩,⟨Z1168,Z5481,Z1168,Z1168⟩,⟨(R u48 Z2351 48),(R Z7228 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3254 127)⟩,⟨⟨Z472,Z4787,Z472,Z472⟩,⟨(R Z1390 u95 95),(R (R Z6761 u82 82) u116 116),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u36 Z2661 36),(R (R Z7498 u88 88) u116 116),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3547⟩,⟨⟨(R Z718 u94 94),(R Z4950 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u36 Z1772 36),(R Z6932 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7646,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4182,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5244,Z1046,Z1046⟩,⟨Z2171,(R Z7142 u116 116),Z2171,Z2171⟩,⟨(R u63 Z3128 63),(R (R Z7847 u44 44) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u102 Z291 102),Z4668,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1201,Z5850,Z1201,Z1201⟩,⟨(R Z2397 u112 112),(R Z7256 u82 82),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u127 (R u96 Z3299 96) 127)⟩,⟨⟨(R u15 Z519 15),Z4835,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,(R (R Z6803 u88 88) u116 116),Z1429,Z1429⟩,⟨Z2753,(R Z7522 u88 88),Z2753,Z2753⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R Z5029 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1896 u38 38),(R Z6991 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2953 113),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4250,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1079,Z5319,Z1079,Z1079⟩,⟨Z2217,(R Z7171 u116 116),Z2217,Z2217⟩,Z3195⟩,⟨⟨(R u79 Z346 79),(R Z4736 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1291 26),Z6292,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u113 Z2528 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3433⟩,⟨⟨(R u15 Z619 15),Z4901,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1505 26),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2794,(R (R Z7560 u44 44) u88 88),Z2794,Z2794⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5061,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1969 102),(R Z7043 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z3005,(R Z7722 u94 94),Z3005,Z3005⟩,Z4002⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4310,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1096,Z5401,Z1096,Z1096⟩,⟨Z2304,(R (R Z7206 u82 82) u88 88),Z2304,Z2304⟩,(R Z3227 u94 94)⟩,⟨⟨Z406,Z4763,Z406,Z406⟩,⟨(R u26 Z1307 26),(R Z6734 u88 88),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u49 Z2545 49),Z7397,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3489⟩,⟨⟨Z676,(R Z4925 u76 76),Z676,Z676⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R (R Z6875 u44 44) u116 116),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2847 127),Z7604,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3774⟩,⟨⟨Z960,Z5095,Z960,Z960⟩,⟨Z2029,(R Z7091 u88 88),Z2029,Z2029⟩,⟨(R u63 Z3037 63),(R (R Z7753 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4069 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4126,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z987,Z5203,Z987,Z987⟩,⟨Z2145,(R Z7118 u94 94),Z2145,Z2145⟩,⟨Z3110,(R (R Z7822 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R Z270 u38 38),Z4468,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5493,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u48 Z2360 48),(R Z7236 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3264⟩,⟨⟨Z492,Z4794,Z492,Z492⟩,⟨(R u26 Z1396 26),Z6777,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u36 Z2667 36),(R (R (R Z7505 u40 40) u88 88) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3566⟩,⟨⟨(R Z722 u94 94),(R Z4958 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1812 u100 100),(R Z6947 u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z7653 u40 40) u104 104),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4189,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,Z5256,Z1053,Z1053⟩,⟨Z2176,(R (R Z7152 u40 40) u104 104),Z2176,Z2176⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z302 15),Z4692,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z5868,Z1235,Z1235⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,Z3325⟩,⟨⟨(R u79 Z551 79),Z4844,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1452,Z6809,Z1452,Z1452⟩,⟨(R Z2776 u38 38),(R (R Z7528 u88 88) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3656⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5040 u76 76),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u102 Z1905 102),(R (R Z7018 u40 40) u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2965,(R Z7696 u94 94),Z2965,Z2965⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4266,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z5325,Z1083,Z1083⟩,⟨Z2238,(R (R Z7183 u44 44) u82 82),Z2238,Z2238⟩,Z3200⟩,⟨⟨Z365,(R Z4745 u76 76),Z365,Z365⟩,⟨(R u26 Z1295 26),(R (R Z6544 u40 40) u104 104),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u113 Z2532 113),(R (R Z7291 u82 82) u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3439⟩,⟨⟨(R u15 Z634 15),(R Z4905 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1509,(R (R Z6841 u40 40) u104 104),Z1509,Z1509⟩,⟨(R u102 Z2799 102),Z7577,(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5071,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7050 u82 82) u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z3014 u90 90),(R (R Z7726 u44 44) u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z4042⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4346,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5410,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2318 u47 47),(R (R Z7213 u82 82) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u65 Z437 65),Z4768,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1341,Z6739,Z1341,Z1341⟩,⟨(R u49 Z2551 49),(R Z7409 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3501⟩,⟨⟨Z690,(R Z4932 u76 76),Z690,Z690⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6887 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2855,(R (R Z7624 u44 44) u116 116),Z2855,Z2855⟩,Z3813⟩,⟨⟨Z966,Z5124,Z966,Z966⟩,⟨Z2107,(R Z7096 u94 94),Z2107,Z2107⟩,⟨(R u127 Z3051 127),(R Z7766 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4132,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,Z5209,Z1004,Z1004⟩,⟨(R Z2159 u44 44),(R Z7127 u94 94),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u116 116),(R (R (R Z7826 u40 40) u44 44) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z275,Z4506,Z275,Z275⟩,⟨Z1185,Z5508,Z1185,Z1185⟩,⟨(R u102 Z2379 102),(R (R (R Z7243 u44 44) u82 82) u94 94),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4800,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,(R Z6790 u116 116),Z1403,Z1403⟩,⟨(R u49 Z2717 49),(R Z7511 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3578⟩,⟨⟨(R u15 Z728 15),(R Z4964 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1817,(R Z6955 u88 88),Z1817,Z1817⟩,⟨(R u49 Z2921 49),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4194,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,Z5296,Z1070,Z1070⟩,⟨Z2180,(R (R Z7156 u40 40) u104 104),Z2180,Z2180⟩,(R u127 Z3164 127)⟩,⟨⟨(R u79 Z328 79),Z4724,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R (R Z6144 u40 40) u104 104),Z1280,Z1280⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,Z3380⟩,⟨⟨Z579,Z4880,Z579,Z579⟩,⟨Z1471,Z6819,Z1471,Z1471⟩,⟨Z2781,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),Z2781,Z2781⟩,Z3683⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5049 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u102 Z1955 102),(R Z7029 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u26 Z2978 26),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3980⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4294,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1088,Z5350,Z1088,Z1088⟩,⟨(R (R Z2289 u100 100) u112 112),(R (R (R Z7195 u40 40) u82 82) u104 104),(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3209⟩,⟨⟨(R Z379 u40 40),(R Z4750 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u26 Z1299 26),(R (R (R Z6636 u40 40) u44 44) u104 104),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u113 Z2536 113),Z7330,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3455⟩,⟨⟨(R u79 Z648 79),(R Z4915 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1519 26),(R Z6851 u44 44),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 Z2814 63),(R Z7584 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨Z917,Z5080,Z917,Z917⟩,⟨Z1990,(R Z7068 u88 88),Z1990,Z1990⟩,⟨Z3018,(R Z7732 u94 94),Z3018,Z3018⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4362,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,Z5417,Z1129,Z1129⟩,⟨Z2329,(R Z7217 u82 82),Z2329,Z2329⟩,(R u63 Z3240 63)⟩,⟨⟨(R u65 Z447 65),Z4777,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R Z6750 u82 82) u88 88),Z1366,Z1366⟩,⟨(R u49 Z2598 49),(R Z7443 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3525⟩,⟨⟨Z694,(R Z4937 u76 76),Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6905 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2872,Z7628,Z2872,Z2872⟩,Z3828⟩,⟨⟨Z971,Z5175,Z971,Z971⟩,⟨Z2113,Z7101,Z2113,Z2113⟩,⟨(R u127 Z3062 127),(R (R Z7780 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4112 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z980,Z5192,Z980,Z980⟩,⟨Z2122,(R Z7107 u94 94),Z2122,Z2122⟩,⟨(R Z3094 u44 44),(R (R (R Z7798 u40 40) u44 44) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z232 65),Z4444,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z5447,Z1154,Z1154⟩,⟨Z2347,(R (R Z7224 u82 82) u116 116),Z2347,Z2347⟩,(R u127 Z3250 127)⟩,⟨⟨Z459,Z4783,Z459,Z459⟩,⟨Z1382,(R Z6755 u82 82),Z1382,Z1382⟩,⟨(R u113 Z2635 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3542⟩,⟨⟨Z708,(R Z4946 u76 76),Z708,Z708⟩,⟨Z1765,(R Z6916 u82 82),Z1765,Z1765⟩,⟨(R Z2883 u40 40),(R Z7642 u94 94),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4168,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z5221,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2166,Z7136,Z2166,Z2166⟩,⟨Z3124,(R (R Z7832 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z287,Z4644,Z287,Z287⟩,⟨Z1194,Z5707,Z1194,Z1194⟩,⟨(R u102 Z2391 102),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u15 Z513 15),Z4812,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1414,(R Z6796 u88 88),Z1414,Z1414⟩,⟨(R u113 Z2733 113),(R (R (R Z7519 u88 88) u94 94) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3595⟩,⟨⟨(R u79 Z742 79),(R Z4989 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z6987 u44 44) u94 94),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2943 113),Z7684,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4245,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1076,Z5311,Z1076,Z1076⟩,⟨Z2189,(R Z7166 u44 44),Z2189,Z2189⟩,Z3186⟩,⟨⟨(R u79 Z341 79),(R Z4733 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z6252 u94 94),Z1287,Z1287⟩,⟨(R u113 Z2525 113),(R (R (R Z7284 u44 44) u82 82) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3397⟩,⟨⟨(R Z590 u44 44),Z4892,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1496 u94 94) u95 95),Z6828,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u102 Z2791 102),(R Z7556 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3708⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z5057,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R u102 Z1960 102),(R Z7040 u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2997,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z2997,Z2997⟩,Z3990⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4304,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1093,Z5395,Z1093,Z1093⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R Z7203 u82 82) u88 88),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,Z3224⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4756,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1304 26),(R (R Z6724 u40 40) u104 104),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2542 49),(R (R Z7389 u44 44) u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3463⟩,⟨⟨(R u79 Z660 79),(R Z4921 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u127 Z2840 127),(R Z7594 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩,⟨⟨Z949,Z5086,Z949,Z949⟩,⟨(R Z2025 u104 104),(R (R (R Z7088 u40 40) u88 88) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3030 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4060 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z5200,Z984,Z984⟩,⟨Z2142,(R Z7113 u44 44),Z2142,Z2142⟩,⟨Z3101,(R (R Z7819 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z249,Z4460,Z249,Z249⟩,⟨Z1171,Z5488,Z1171,Z1171⟩,⟨(R u48 Z2352 48),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3257 127)⟩,⟨⟨Z474,Z4791,Z474,Z474⟩,⟨(R Z1392 u95 95),(R Z6763 u82 82),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u36 Z2664 36),(R Z7500 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3550⟩,⟨⟨Z719,(R Z4951 u76 76),Z719,Z719⟩,⟨(R u36 Z1773 36),(R Z6935 u94 94),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7649 u116 116),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4184,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1048,Z5245,Z1048,Z1048⟩,⟨Z2172,Z7144,Z2172,Z2172⟩,⟨(R u63 Z3140 63),(R Z7852 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4672,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1203 u32 32),Z5851,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z524 15),Z4836,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u96 Z1438 96),(R Z6805 u88 88),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2755,(R (R (R Z7524 u40 40) u88 88) u104 104),Z2755,Z2755⟩,Z3639⟩,⟨⟨(R u79 Z747 79),(R Z5033 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1899 102),(R (R Z6994 u40 40) u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2956 113),(R (R Z7692 u44 44) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4254,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1080,Z5320,Z1080,Z1080⟩,⟨Z2223,(R Z7173 u82 82),Z2223,Z2223⟩,Z3197⟩,⟨⟨Z353,(R Z4738 u76 76),Z353,Z353⟩,⟨(R u26 Z1292 26),Z6460,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u113 Z2529 113),(R Z7288 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u15 Z620 15),Z4902,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u26 Z1506 26),(R Z6835 u94 94),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u102 Z2795 102),(R (R Z7565 u88 88) u116 116),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5065,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1970 102),(R Z7044 u82 82),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3008,(R (R Z7723 u44 44) u94 94),Z3008,Z3008⟩,Z4004⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4318,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1100,Z5402,Z1100,Z1100⟩,⟨Z2312,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z2312,Z2312⟩,(R Z3228 u94 94)⟩,⟨⟨(R u1 Z415 1),Z4765,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1308 26),Z6735,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2547 49),(R (R Z7400 u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3491⟩,⟨⟨Z680,(R Z4929 u76 76),Z680,Z680⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z6881 u116 116),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u127 Z2849 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨Z961,Z5099,Z961,Z961⟩,⟨Z2083,(R (R Z7092 u88 88) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z7760 u44 44) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4071 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4127,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,Z5205,Z988,Z988⟩,⟨Z2146,(R (R (R Z7121 u40 40) u94 94) u104 104),Z2146,Z2146⟩,⟨Z3113,(R (R (R Z7823 u40 40) u44 44) u104 104),Z3113,Z3113⟩⟩,⟨⟨(R Z271 u38 38),Z4488,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5501,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u48 Z2361 48),(R Z7237 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u63 Z3265 63)⟩,⟨⟨Z503,Z4796,Z503,Z503⟩,⟨(R u26 Z1397 26),Z6778,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2669,(R (R Z7507 u44 44) u88 88),Z2669,Z2669⟩,Z3572⟩,⟨⟨(R Z723 u94 94),(R Z4959 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1813 u100 100),(R (R Z6948 u88 88) u94 94),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z7657 u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4190,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1057,Z5289,Z1057,Z1057⟩,⟨Z2177,(R (R (R Z7153 u40 40) u44 44) u104 104),Z2177,Z2177⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z308 15),Z4698,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1236 26),Z5872,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,Z3372⟩,⟨⟨(R u79 Z555 79),Z4846,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1468,(R (R Z6811 u40 40) u104 104),Z1468,Z1468⟩,⟨(R Z2777 u38 38),(R Z7530 u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3661⟩,⟨⟨Z758,(R Z5041 u76 76),Z758,Z758⟩,⟨(R u102 Z1906 102),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2968,(R (R (R Z7698 u40 40) u94 94) u104 104),Z2968,Z2968⟩,(R Z3975 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4268,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1085,Z5326,Z1085,Z1085⟩,⟨Z2240,(R Z7186 u82 82),Z2240,Z2240⟩,Z3201⟩,⟨⟨(R Z375 u40 40),(R Z4746 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u26 Z1296 26),(R (R Z6576 u40 40) u104 104),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2533 113),(R (R Z7309 u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3451⟩,⟨⟨(R u79 Z645 79),(R Z4906 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1510,(R Z6843 u44 44),Z1510,Z1510⟩,⟨Z2801,(R Z7578 u94 94),Z2801,Z2801⟩,Z3756⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5073,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z7051 u82 82),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z3015 u90 90),(R Z7728 u94 94),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z4044⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4348,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5411,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2319 u47 47),(R (R Z7214 u82 82) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z440 65),Z4769,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R (R Z6741 u40 40) u104 104),Z1362,Z1362⟩,⟨(R u113 Z2572 113),(R Z7412 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3517⟩,⟨⟨Z691,(R Z4934 u76 76),Z691,Z691⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6894 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2859,(R Z7625 u44 44),Z2859,Z2859⟩,Z3817⟩,⟨⟨Z967,Z5125,Z967,Z967⟩,⟨Z2108,Z7097,Z2108,Z2108⟩,⟨(R u127 Z3056 127),(R Z7767 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4094 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4138,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5210,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2162 u44 44),Z7128,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3120,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3120,Z3120⟩⟩,⟨⟨(R u102 Z277 102),Z4508,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1186,Z5635,Z1186,Z1186⟩,⟨Z2380,(R (R (R Z7245 u82 82) u94 94) u116 116),Z2380,Z2380⟩,(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4806,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,Z6791,Z1404,Z1404⟩,⟨(R u49 Z2719 49),(R (R Z7512 u88 88) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩,⟨⟨(R u15 Z731 15),(R Z4965 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1821 36),(R Z6960 u94 94),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2926 49),(R (R Z7671 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4202,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1071,Z5301,Z1071,Z1071⟩,⟨Z2182,(R (R Z7157 u40 40) u104 104),Z2182,Z2182⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z331 79),Z4726,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1282 u90 90),(R Z6172 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2510 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3392⟩,⟨⟨Z586,Z4881,Z586,Z586⟩,⟨Z1473,Z6820,Z1473,Z1473⟩,⟨(R u102 Z2782 102),(R (R (R Z7548 u40 40) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3684⟩,⟨⟨(R u15 Z763 15),(R Z5050 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u102 Z1956 102),(R Z7034 u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u26 Z2981 26),(R Z7711 u94 94),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3982⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4296,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1089,Z5351,Z1089,Z1089⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R Z7199 u82 82) u116 116),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3211⟩,⟨⟨Z380,Z4751,Z380,Z380⟩,⟨(R u26 Z1300 26),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u113 Z2537 113),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),(R Z4916 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1520,Z6855,Z1520,Z1520⟩,⟨(R u63 Z2815 63),(R Z7586 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨Z922,Z5081,Z922,Z922⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z7082 u88 88),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u63 Z3019 63),(R (R Z7734 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4053 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4364,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1130,Z5436,Z1130,Z1130⟩,⟨Z2342,(R Z7218 u82 82),Z2342,Z2342⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z449 65),Z4778,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z6751 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2610 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3530⟩,⟨⟨Z695,(R Z4939 u76 76),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6906 u82 82) u94 94),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2874,Z7629,Z2874,Z2874⟩,Z3829⟩,⟨⟨Z973,Z5184,Z973,Z973⟩,⟨Z2115,(R Z7102 u44 44),Z2115,Z2115⟩,⟨(R u127 Z3063 127),(R (R Z7781 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4104 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24788 ok24788)
