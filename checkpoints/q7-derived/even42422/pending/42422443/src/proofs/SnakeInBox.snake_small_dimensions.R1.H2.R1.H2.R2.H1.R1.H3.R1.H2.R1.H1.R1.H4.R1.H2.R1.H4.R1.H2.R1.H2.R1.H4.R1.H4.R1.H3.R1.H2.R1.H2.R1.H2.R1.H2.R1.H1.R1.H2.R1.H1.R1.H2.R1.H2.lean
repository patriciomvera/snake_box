import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s31517 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 8117540263416377835562) (lf 57349)) (node (lf 85837127537679366701088780) (lf 1135026965952036954) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12175328519691862294538) (lf 8265006136212335362102) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 108858899685446) (lf 16846250187) (lf 16846250187))) (node (node (lf 92918464454791) (lf 3359067) (lf 115455969345592) (lf 92918464454791)) (node (lf 96218610196615) (lf 113259361976336) (lf 96218610196615) (lf 96218610196615)) (node (lf 16443482323) (lf 136355548954736) (lf 16443482323) (lf 16443482323)) (node (lf 1675407238955417700) (lf 7231790284410349322248) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1187857) (lf 878301992559493136) (lf 945866977925791818) (lf 1187857)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980598971) (lf 7969876222341210996748) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838659603) (lf 11677491246) (lf 5838659603) (lf 5838659603)) (node (lf 1548475) (lf 1080959579355742254) (lf 1548475) (lf 1548475)) (node (lf 1892515) (lf 1044957720505810986) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 9002920916466635718676) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597575) (lf 3506491) (lf 945853783786258482) (lf 1597575)) (node (lf 1319055) (lf 6420169578360718196752) (lf 1319055) (lf 1319055)) (node (lf 120959836651660) (lf 9150449853951027707962) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194347) (lf 122609640030288) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 3539297) (lf 909830484191166524) (lf 2885902347)) (node (lf 32438747488267) (lf 8855446040869469945872) (lf 32438747488267) (lf 32438747488267)) (node (lf 990910679371776148) (lf 8855446081551400173658) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121147479) (lf 9002857859474782650376) (lf 8121147479) (lf 8121147479))) (node (node (lf 79724123619464) (lf 1116999919636250640) (lf 1044950569250865232) (lf 79724123619464)) (node (lf 1499191) (lf 9298275989428408090648) (lf 1499191) (lf 1499191)) (node (lf 139103322218715) (lf 1099000914021089292) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 1098955282677858316) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 48930482233365) (lf 981891933365026870) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581247) (lf 16107503728) (lf 1581247) (lf 1581247)) (node (lf 958565) (lf 111055640977464) (lf 958565) (lf 958565)) (node (lf 3178765) (lf 9003056024455457079316) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 972880879511109688) (lf 9463472261)) (node (lf 4362346525) (lf 1116985076229275664) (lf 4362346525) (lf 4362346525)) (node (lf 62128917192783) (lf 8265069192104676802624) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194641) (lf 115455969452114) (lf 7584194641) (lf 7584194641))) (node (node (lf 1206980094371930122) (lf 3342701) (lf 9002902928456405270596) (lf 1206980094371930122)) (node (lf 12617859212) (lf 11275534360) (lf 12617859212) (lf 12617859212)) (node (lf 8191327264458147414166) (lf 1004384089891045384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9150697582724241866934) (lf 1098953083654373384) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013756563) (lf 1080953530968047640) (lf 9003002015344788996178) (lf 12013756563)) (node (lf 35737953558553) (lf 100066027552796) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 972882532805312532) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 882786895388934164) (lf 2105535) (lf 2105535))) (node (node (lf 7969714099905612644488) (lf 1116998271643877440) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 680003) (lf 8855274920576303972398) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044957721713770556) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 7969903258232626429990) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3211601) (lf 108858899480632) (lf 10134560903)) (node (lf 15100813457) (lf 9150404794865009737744) (lf 15100813457) (lf 15100813457)) (node (lf 12470512453668770955282) (lf 123159127523406) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 1099000919389798492) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 3187075) (lf 1098986069003436100) (lf 1140973575)) (node (lf 4362461201) (lf 8043600154838469885976) (lf 4362461201) (lf 4362461201)) (node (lf 136903762043033) (lf 1004418174752014344) (lf 136903762043033) (lf 136903762043033)) (node (lf 141303956283625) (lf 747674509326467084) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220755) (lf 1135014318951071772) (lf 1220755) (lf 1220755)) (node (lf 102816351084699) (lf 138548935098396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1153045214564909216) (lf 91264834330662) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 8658034801) (lf 882786896194338836) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 12027664488512300269574) (lf 9150512897748741242926) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 1004423676336767044) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 9002812842170206535722) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3309875) (lf 97861904039986) (lf 90119)) (node (lf 121508719763613) (lf 1135039060579942512) (lf 121508719763613) (lf 121508719763613)) (node (lf 15772377291) (lf 117659958689846) (lf 15772377291) (lf 15772377291)) (node (lf 13429788193594314408036) (lf 1004418179181199434) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92919001325701) (lf 3539291) (lf 118754504278072) (lf 92919001325701)) (node (lf 100617059360903) (lf 131951059927056) (lf 100617059360903) (lf 100617059360903)) (node (lf 16443400341) (lf 8265105228598277226574) (lf 16443400341) (lf 16443400341)) (node (lf 16980549875) (lf 666607518889443336) (lf 16980549875) (lf 16980549875))) (node (node (lf 44531361898505) (lf 878307490117713936) (lf 111057922818122) (lf 44531361898505)) (node (lf 133603213598867) (lf 138548666662936) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 909832137485139980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 945832893065330700) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893319) (lf 981891932828155950) (lf 10268893319) (lf 10268893319)) (node (lf 16980091067) (lf 12483625018) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 1004410480989077554) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 1044916484390387732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 97863783284786) (lf 7158066364012550996100)) (node (lf 1269903) (lf 8043483056850111528976) (lf 1269903) (lf 1269903)) (node (lf 61028331806791) (lf 136351925076026) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 122610311200848) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476770955) (lf 3309923) (lf 1044938474622943292) (lf 11476770955)) (node (lf 11745452171) (lf 9298239956233342550032) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269854576788) (lf 9298276025712291807322) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 7986798647) (lf 7969876220142187741192) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 783709902542848024) (lf 1044953867785797712) (lf 1204243)) (node (lf 65424767508519) (lf 1080956280015552540) (lf 65424767508519) (lf 65424767508519)) (node (lf 16980353243) (lf 105013293023252) (lf 16980353243) (lf 16980353243)) (node (lf 1139548161054572732) (lf 7969741118750436147220) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 48930482233353) (lf 1135014320695902262) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581121) (lf 1008926174573494362) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 122609640030264) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 909818389160460326) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 891820483057057848) (lf 13221601413)) (node (lf 6509830169) (lf 7084333429808762830864) (lf 6509830169) (lf 6509830169)) (node (lf 1513271053890756686) (lf 8265105220901695832128) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175186152) (lf 1099000918718709842) (lf 16175186152) (lf 16175186152))) (node (node (lf 9731940491) (lf 3178869) (lf 972885277557784644) (lf 9731940491)) (node (lf 3154468903) (lf 6715398552731947221016) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 1004400582565707784) (lf 1777753) (lf 1777753)) (node (lf 66528440393785) (lf 972852293551194120) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496403) (lf 107213659275292) (lf 1044953868054364248) (lf 15944596496403)) (node (lf 1405158271937331224) (lf 7600923335263932383260) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 81371108990996) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 945837291111645204) (lf 2056383) (lf 2056383))) (node (node (lf 972865490711117960) (lf 13826023502) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1728707) (lf 7896071250339426730030) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 972868784883367974) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 972888576092618808) (lf 13355835527)) (node (lf 1400995) (lf 8264979093723850162192) (lf 1400995) (lf 1400995)) (node (lf 16309248211) (lf 119861129461846) (lf 16309248211) (lf 16309248211)) (node (lf 16577880275) (lf 134148204101727) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 3416479) (lf 972886377069412422) (lf 5301723143)) (node (lf 167130062766096) (lf 7084387477402337886232) (lf 167130062766096) (lf 167130062766096)) (node (lf 136904298930329) (lf 990866691188293640) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153058410315284712) (lf 801717703244398604) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268876933) (lf 105564391891008) (lf 10268876933) (lf 10268876933)) (node (lf 9224227824150619963546) (lf 8265105201110486532124) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 1004423674323501094) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 7453376399873705295892) (lf 8657969217) (lf 8657969217))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 9150548926545760272430) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 122608700719172) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3227943) (lf 882798990822244394) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 846774591849726002) (lf 1106053)) (node (lf 8117414157133615939732) (lf 6715299469142098378768) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8634058124478159274122) (lf 138550679928886) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441399517284) (lf 1044946177043005514) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 756688309476966532) (lf 3293533) (lf 1098999263142838328) (lf 756688309476966532)) (node (lf 8486322024707295297670) (lf 9150512881256066826256) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443449541) (lf 8265123242996786741326) (lf 16443449541) (lf 16443449541)) (node (lf 16712114405) (lf 801715504221143048) (lf 16712114405) (lf 16712114405))) (node (node (lf 44531361882121) (lf 927848735286345744) (lf 9002956974950468698186) (lf 44531361882121)) (node (lf 16443138197) (lf 9298122867041077215256) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 972882532268441612) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926889558125) (lf 76973062357004) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 14429642899) (lf 14429642899)) (node (lf 12953559197) (lf 12886278208) (lf 12953559197) (lf 12953559197)) (node (lf 7315726437) (lf 972882534818578482) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 8117513229723985657876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 73733) (lf 3522881) (lf 9002983983354093436978) (lf 73733)) (node (lf 1564823) (lf 9297861653864642740240) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929432590) (lf 113262583201856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 7248535632) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3228009) (lf 8560262131081817030716) (lf 11476885643)) (node (lf 15771984011) (lf 7084252369413516525592) (lf 15771984011) (lf 15771984011)) (node (lf 103367511432038939215151174) (lf 9298276037806919712880) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 7748542312855034740744) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 864774695835664408) (lf 120953527566416) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 7600842270470639566876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 1004410478975811604) (lf 16980386013) (lf 16980386013)) (node (lf 1007711) (lf 765693305882492948) (lf 1007711) (lf 1007711))) (node (node (lf 84628054252200188107210772) (lf 1008913531397734458) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106115624304800) (lf 7084369475098456277038) (lf 106115624304800) (lf 106115624304800)) (node (lf 7986815079) (lf 127558314950712) (lf 7986815079) (lf 7986815079)) (node (lf 3227925) (lf 91266713321510) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 990899676335603768) (lf 1006706695)) (node (lf 10805813401) (lf 8855220860888101011472) (lf 10805813401) (lf 10805813401)) (node (lf 1513271053890756624) (lf 8855446067257749012544) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 118760074477656) (lf 1990771) (lf 1990771))) (node (node (lf 10537279629) (lf 3342709) (lf 1098986069003206724) (lf 10537279629)) (node (lf 91277957943849737030778894) (lf 7600842268271616311320) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769369) (lf 1004410478170505224) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528305946681) (lf 7231790286609372577804) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1243006692703223812) (lf 10940022812) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 9150449837458353291292) (lf 33539064487979) (lf 33539064487979)) (node (lf 70925010313249) (lf 1099000914557960212) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958111) (lf 81371108671508) (lf 1958111) (lf 1958111))) (node (node (lf 3959644179) (lf 15033720928) (lf 3959644179) (lf 3959644179)) (node (lf 1459221259480481796) (lf 113261375242286) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 107758515519556) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440927) (lf 1098969576328790054) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 115454224498744) (lf 7305658333200028598407)) (node (lf 19596607492) (lf 105562780467216) (lf 19596607492) (lf 19596607492)) (node (lf 120410953375891) (lf 138552827412566) (lf 120410953375891) (lf 120410953375891)) (node (lf 16309182643) (lf 7231754255613330292744) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 3408255) (lf 8117513257211776352326) (lf 11745239183)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 51133398278171) (lf 74774039224328) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058410180968664) (lf 891789696731381772) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1286293) (lf 123158389915744) (lf 1286293) (lf 1286293)) (node (lf 68723839311931) (lf 9150593952646429409308) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892581) (lf 882810541734133802) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 8117459186528457113620) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237069845) (lf 981902379597906006) (lf 51129237069845) (lf 51129237069845)) (node (lf 1035941177349128326) (lf 9298167915131978907694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 909835989198389318) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 9002902914162754109482) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 891810588123512882) (lf 1597573)) (node (lf 778273) (lf 8264825971336519286800) (lf 778273) (lf 778273)) (node (lf 14832672909) (lf 105565599039546) (lf 14832672909) (lf 14832672909)) (node (lf 7584210991) (lf 122609103372362) (lf 7584210991) (lf 7584210991))) (node (node (lf 1006739467) (lf 3440993) (lf 7969876248729490063420) (lf 1006739467)) (node (lf 127554691580040) (lf 9150548910053085855760) (lf 127554691580040) (lf 127554691580040)) (node (lf 14832672917) (lf 9298140915524447191126) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 882780298319167496) (lf 16980549861) (lf 16980549861))) (node (node (lf 79724190736521) (lf 1008913528579162128) (lf 9003002010946742485066) (lf 79724190736521)) (node (lf 134153036513428) (lf 8855446045267516456984) (lf 134153036513428) (lf 134153036513428)) (node (lf 1567320846287716380) (lf 105012756578316) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68726792364093) (lf 972854492574449676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 864791188510081078) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532543) (lf 1135012670488936512) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 972858890620960788) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 882808885621522488) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 927833891879370768) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 999912930287337614) (lf 131954281152576) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7584211053) (lf 972892981051457618) (lf 7584211053) (lf 7584211053))) (node (node (lf 1155085) (lf 3195245) (lf 891820483728162884) (lf 1155085)) (node (lf 12684976269) (lf 9150287705672744402968) (lf 12684976269) (lf 12684976269)) (node (lf 135804250415303) (lf 127558314950719) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 9002920909869565952008) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 927848735823216664) (lf 134148204101712) (lf 10403094675)) (node (lf 1107989974220161190) (lf 9150368772665060474908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 105013293219860) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 88520954912905) (lf 12885450816) (lf 88520954912905) (lf 88520954912905)) (node (lf 1597507) (lf 9297978763947629002798) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 882810542942093372) (lf 6912794663) (lf 6912794663)) (node (lf 3293463) (lf 7969876236634862157862) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2617434119) (lf 3457359) (lf 108857020432440) (lf 2617434119)) (node (lf 10805780625) (lf 100065222246416) (lf 10805780625) (lf 10805780625)) (node (lf 63228026183699) (lf 9298239982621621616704) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 1099000919121363032) (lf 7986896979) (lf 7986896979))) (node (node (lf 1155205) (lf 3424633) (lf 972885278900027460) (lf 1155205)) (node (lf 1071961176664260774) (lf 9150368770466037219352) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885015) (lf 105012487913480) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 8117234002149041668108) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268876947) (lf 981891931620196380) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 119857237147676) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1153045214564942040) (lf 1004410480183771174) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 8658067577) (lf 846758099175309332) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361547) (lf 16107724912) (lf 10537361547) (lf 10537361547)) (node (lf 1613957) (lf 131953073193006) (lf 1613957) (lf 1613957)) (node (lf 132506789404841) (lf 972885277557686335) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178789) (lf 9002983976757023670310) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188959098322862084) (lf 3539287) (lf 7248412728) (lf 1188959098322862084)) (node (lf 1324114369164197927) (lf 8265006115321614434320) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14564352197) (lf 138553095848026) (lf 14564352197) (lf 14564352197)) (node (lf 13724936103172250681444) (lf 8117197971152999383048) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 972886378411655238) (lf 11745222791)) (node (lf 1378164161762451474) (lf 8855301930079440338968) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 121510733439179) (lf 1004384090159480844) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 990868890009927692) (lf 8389615675) (lf 8389615675))) (node (node (lf 1677910023) (lf 878304193596047406) (lf 1677910023) (lf 1677910023)) (node (lf 1423205656265465884) (lf 864786797241565230) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1876131) (lf 972882534281707562) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 7748542319452104507412) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 1117010368419266646) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 7084387493895012302902) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255266891) (lf 1004421477447696454) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 972870983906623530) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 972870985248866346) (lf 90117)) (node (lf 85837127663781805736280084) (lf 1080987066810892384) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14698537163) (lf 8855301946572114755638) (lf 14698537163) (lf 14698537163)) (node (lf 16846250155) (lf 1099000917913403462) (lf 16846250155) (lf 16846250155))) (node (node (lf 92919001325703) (lf 3391835) (lf 1098993765584617528) (lf 92919001325703)) (node (lf 127005338443943) (lf 117657408552976) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832787605) (lf 138554572243056) (lf 14832787605) (lf 14832787605)) (node (lf 1675407239156768868) (lf 666607517010395144) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1140973581) (lf 837759150552727568) (lf 972888576092667978) (lf 1140973581)) (node (lf 12550824083) (lf 123155503644696) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315739) (lf 9002902897670079692812) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838921751) (lf 13087653934) (lf 5838921751) (lf 5838921751)) (node (lf 12685107357) (lf 864791195288076342) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 1099000916034355242) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 945837291111841812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3522875) (lf 972875381953134642) (lf 1204363)) (node (lf 1564833) (lf 6862891436130552741904) (lf 1564833) (lf 1564833)) (node (lf 14765555852) (lf 9298023806540972556346) (lf 14765555852) (lf 14765555852)) (node (lf 16175194343) (lf 118760074313808) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3162467) (lf 8117477222917199183932) (lf 5033517067)) (node (lf 1342130966160039946) (lf 9150593946049359642640) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1098999269854691476) (lf 9150593986731289870426) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147447) (lf 7305793433487435923464) (lf 8121147447) (lf 8121147447))) (node (node (lf 87970662170764) (lf 1134996725959720976) (lf 115455969345616) (lf 87970662170764)) (node (lf 31339772796967) (lf 837761900137103388) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709890977949) (lf 1004393986301149204) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975676) (lf 747678905762365460) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 31337759285257) (lf 1008913531129298998) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 16644374648) (lf 1564859) (lf 1564859)) (node (lf 827461) (lf 122609103093816) (lf 827461) (lf 827461)) (node (lf 3244301) (lf 1098959680724369428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 990895278289027128) (lf 10000343173)) (node (lf 6509830173) (lf 1134999474738790416) (lf 6509830173) (lf 6509830173)) (node (lf 53331750412305) (lf 9150512907644345892928) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584161873) (lf 122609640243282) (lf 7584161873) (lf 7584161873))) (node (node (lf 1206980094170578948) (lf 3285391) (lf 909834882237677636) (lf 1206980094170578948)) (node (lf 12617859212) (lf 1080956279747117080) (lf 12617859212) (lf 12617859212)) (node (lf 9076798002144061571222) (lf 1004393985495842824) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 945830695786921992) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 1080971123154092056) (lf 1098993765584830546) (lf 14161436819)) (node (lf 66524816023607) (lf 7084387479601361141788) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1004421474092253204) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 891794094777892884) (lf 2056439) (lf 2056439))) (node (node (lf 972865490711134356) (lf 1116998268757762112) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1098981670956818492) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 909818391442309158) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3244369) (lf 1098987168514752568) (lf 11208302727)) (node (lf 15101075617) (lf 9297978747454954586128) (lf 15101075617) (lf 15101075617)) (node (lf 14698602707) (lf 131955220676686) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 127556167499880) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 3219847) (lf 7969903275824812474438) (lf 3154255887)) (node (lf 7583834159) (lf 8264961083723387158552) (lf 7583834159) (lf 7583834159)) (node (lf 16711950553) (lf 972882532000006152) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 9002758782482003574796) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86321931657349) (lf 95668787241006) (lf 86321931657349) (lf 86321931657349)) (node (lf 138001260109995) (lf 7896134290838605381660) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 105014501179430) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 7969876226739257507860) (lf 8658034785) (lf 8658034785))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 12027736546106338197510) (lf 9298086850338686091310) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803241) (lf 1044957722250641476) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 93463857528874) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3326259) (lf 972875381952938034) (lf 155655)) (node (lf 103914386137229) (lf 5756068777307456864272) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698504331) (lf 123157516910646) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 972888583004946506) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 92919001391241) (lf 3178845) (lf 1098997064119550008) (lf 92919001391241)) (node (lf 8486322024707362447522) (lf 136349106503696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832836805) (lf 8855401038958056620110) (lf 14832836805) (lf 14832836805)) (node (lf 2007283) (lf 9002677715489687502856) (lf 2007283) (lf 2007283))) (node (node (lf 5435957263) (lf 10939924496) (lf 1098989367538090058) (lf 5435957263)) (node (lf 8929061901273685835922) (lf 7896134288639582126104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1810525) (lf 76972189941772) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 972854491232206860) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282175639) (lf 1008913530592428078) (lf 12282175639) (lf 12282175639)) (node (lf 1581245) (lf 981886984623177786) (lf 1581245) (lf 1581245)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 81371108868116) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3408193) (lf 1098976173398556722) (lf 1089541)) (node (lf 1564827) (lf 8264843985735028801552) (lf 1564827) (lf 1564827)) (node (lf 44535523106831) (lf 138550948364346) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943791) (lf 127556167467088) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3342691) (lf 103361341423676) (lf 13624254603)) (node (lf 15772016811) (lf 9298275985030361579536) (lf 15772016811) (lf 15772016811)) (node (lf 1761367) (lf 9150666047623862812768) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 882780301003620360) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 878297595049787416) (lf 118754504278096) (lf 1543675923)) (node (lf 30239992635415) (lf 6862972507520915324956) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853149) (lf 122605479067668) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609204125884) (lf 8117315071340380995604) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 48932092846089) (lf 13087752250) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575929) (lf 1080987067146436704) (lf 4362575929) (lf 4362575929)) (node (lf 134155989721284) (lf 118760074313784) (lf 134155989721284) (lf 134155989721284)) (node (lf 3457297) (lf 91264834273318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 107757508788280) (lf 13221666949)) (node (lf 4362346513) (lf 95667175669776) (lf 4362346513) (lf 4362346513)) (node (lf 1513262256791076880) (lf 8855401031261475225664) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 17181843694) (lf 990910678095855704) (lf 17181843694) (lf 17181843694))) (node (node (lf 10537246859) (lf 3228021) (lf 990899676335702084) (lf 10537246859)) (node (lf 3154468879) (lf 6862972505321892069400) (lf 3154468879) (lf 3154468879)) (node (lf 66526963769431) (lf 105012487716872) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122665) (lf 9003001974662858768392) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 15944596496389) (lf 878297595318222876) (lf 1098997064119713880) (lf 15944596496389)) (node (lf 1405189058732695606) (lf 8043645193033766928412) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 122605479493652) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 972858889278521364) (lf 2023663) (lf 2023663))) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 1004413780731969604) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 990883183661285414) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 990902974870536248) (lf 11208417415)) (node (lf 1466531) (lf 8855274904083629555728) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 123159664394326) (lf 14698569875) (lf 14698569875)) (node (lf 16577880243) (lf 134155384815724) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 3539325) (lf 108858899562566) (lf 5301985295)) (node (lf 167133284139054) (lf 102264782405656) (lf 167133284139054) (lf 167133284139054)) (node (lf 1117015867454570648) (lf 1004423672310235144) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1153058410315284696) (lf 801717704855011340) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10268876933) (lf 1376419) (lf 10268876933) (lf 10268876933)) (node (lf 9224227823600260169882) (lf 9298122869240100470812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 105014501408806) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 891794095449096212) (lf 8657838145) (lf 8657838145))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 1286173) (lf 1286173)) (node (lf 118211393151111) (lf 8265123225404600696878) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425576) (lf 1098986074036666436) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260711) (lf 7969876238833885413418) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 882803388868755506) (lf 1138821)) (node (lf 8117414155484147122316) (lf 7084234350616960499728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14832722117) (lf 8043744286519220420662) (lf 14832722117) (lf 14832722117)) (node (lf 1639378441600868452) (lf 1044957722653294666) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 756688309946753158) (lf 3318163) (lf 127550597431352) (lf 756688309946753158)) (node (lf 128104447402121) (lf 9298086833846011674640) (lf 128104447402121) (lf 128104447402121)) (node (lf 14564237461) (lf 8265123247394833252438) (lf 14564237461) (lf 14564237461)) (node (lf 16712114405) (lf 801715505831755784) (lf 16712114405) (lf 16712114405))) (node (node (lf 5435957261) (lf 963877532305375248) (lf 8117540281008563880010) (lf 5435957261)) (node (lf 16443220117) (lf 8265123213309972791320) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057693) (lf 1004421473555382284) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 1098955282677628940) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 1116988373153112110) (lf 12282159239) (lf 12282159239)) (node (lf 1548445) (lf 963875884648546368) (lf 1548445) (lf 1548445)) (node (lf 7852597349) (lf 1044957721042681906) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 945837292856688660) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 9003001997752602951730) (lf 4630585349)) (node (lf 1826967) (lf 783718703803252752) (lf 1826967) (lf 1826967)) (node (lf 131405532717255) (lf 117660629778496) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 14966161488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3309929) (lf 9002983988851651575868) (lf 13624369291)) (node (lf 102816082649227) (lf 85772107743256) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 122605479125012) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 7969903241739952013320) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 878307490654584856) (lf 1098999263142838352) (lf 3422773267)) (node (lf 93696104730989123407757334) (lf 8043564128240474112028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101304989) (lf 891817739512496148) (lf 15101304989) (lf 15101304989)) (node (lf 974959) (lf 7969759133148945661972) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 1116999922454822970) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 140750441922748) (lf 100067235512366) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047274567) (lf 14966161464) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 1098969576328593446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3260747) (lf 107759387836472) (lf 2617319431)) (node (lf 10805813393) (lf 9150368766067990708240) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 9150593972437638709312) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 122610042896472) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537279629) (lf 3252619) (lf 7969939303522319876164) (lf 10537279629)) (node (lf 96218744414351) (lf 7895990173451506008088) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956297302) (lf 891817738707189768) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66527500640313) (lf 666609716033650700) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1243008891726479364) (lf 13087506460) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 9298023790048298139676) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471084095537184) (lf 860280998456541222) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 1098959680723943444) (lf 1958079) (lf 1958079))) (node (node (lf 3959644171) (lf 15033983072) (lf 3959644171) (lf 3959644171)) (node (lf 1459221259480481796) (lf 117659421818926) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621357445551800420) (lf 122608700489796) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3473695) (lf 945847188461338662) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3359063) (lf 118753162035256) (lf 1122313)) (node (lf 19596607492) (lf 7600923328666862616592) (lf 19596607492) (lf 19596607492)) (node (lf 133605092909203) (lf 123159932829786) (lf 133605092909203) (lf 133605092909203)) (node (lf 9224480056519836713138) (lf 630578719991365640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 3441023) (lf 945864780647383110) (lf 13892722831)) (node (lf 32439284424723) (lf 7896071238244798824472) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626206978123) (lf 122604674187272) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 76971183112204) (lf 2056315) (lf 2056315))) (node (node (lf 1220741) (lf 131952670957680) (lf 1220741) (lf 1220741)) (node (lf 68723570860061) (lf 9150666010240467468316) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 1004410480452206634) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 891794097328144404) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129505521685) (lf 1008923977362178134) (lf 51129505521685) (lf 51129505521685)) (node (lf 1035945575395639430) (lf 9150666020136072118318) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 1004413780866187334) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 909820588586516522) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 9002902918560800620594) (lf 1138823)) (node (lf 86441664369572614215221262) (lf 8855121781696298680336) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14765605060) (lf 7600923351756606799930) (lf 14765605060) (lf 14765605060)) (node (lf 7449960495) (lf 1098989367538212938) (lf 7449960495) (lf 7449960495))) (node (node (lf 2885787659) (lf 3473761) (lf 8117450201319434911804) (lf 2885787659)) (node (lf 127554691580040) (lf 8265123208911926280208) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482261) (lf 8855446079352376918102) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 74772159856648) (lf 2072821) (lf 2072821))) (node (node (lf 88520417976457) (lf 1080953530431176720) (lf 1098989367538319434) (lf 88520417976457)) (node (lf 16376021140) (lf 9150593950447406153752) (lf 16376021140) (lf 16376021140)) (node (lf 1567320846489067548) (lf 76973062479884) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 114852675792889672658419772) (lf 9002983962463372509196) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 878307492667850806) (lf 1253401) (lf 1253401)) (node (lf 516155) (lf 13825802318) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 107764957872184) (lf 7315693637) (lf 7315693637)) (node (lf 3260681) (lf 9002983966861419020308) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3260741) (lf 909830483788398648) (lf 172037)) (node (lf 1318945) (lf 963862688898400272) (lf 1318945) (lf 1318945)) (node (lf 1071978770998050958) (lf 136352327729216) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211049) (lf 1004421478253002834) (lf 7584211049) (lf 7584211049))) (node (node (lf 9887580933094851559428) (lf 3244397) (lf 7748524331441874059332) (lf 9887580933094851559428)) (node (lf 12617859212) (lf 9297861658262689251352) (lf 12617859212) (lf 12617859212)) (node (lf 119311441649815) (lf 1004379691844468744) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 972852292208951304) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 963859940656201752) (lf 972892975481421906) (lf 12013707411)) (node (lf 1107989974220161174) (lf 9297942725255005323292) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1826911) (lf 81370236452884) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 801722102901522452) (lf 2105591) (lf 2105591))) (node (node (lf 119307280490633) (lf 13087801408) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 7084387489496965791790) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1004410481660166204) (lf 16040927463) (lf 16040927463)) (node (lf 3375385) (lf 891803991053746214) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764917767) (lf 3490127) (lf 945864778902454328) (lf 4764917767)) (node (lf 12953329817) (lf 7896026197850478526480) (lf 12953329817) (lf 12953329817)) (node (lf 12470512453668972421186) (lf 9298276011418640646208) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332403) (lf 1044957723861254236) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286285) (lf 3449251) (lf 990899677409542212) (lf 1286285)) (node (lf 1071961176664260750) (lf 9297942723055982067736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14564384921) (lf 122604673957896) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 666609717912698892) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10268876947) (lf 1008913529384468508) (lf 10268876947) (lf 10268876947)) (node (lf 94905178124558541550665754) (lf 123155772080156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714764448) (lf 1004411579695415334) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8658067569) (lf 7969840197942238478356) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550643867) (lf 16644333688) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 136351119769646) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 1004421477313478724) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 990883184735125542) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188963496369373188) (lf 3227993) (lf 134148203872312) (lf 1188963496369373188)) (node (lf 1324114368627269638) (lf 8855301925681393827856) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 16443449555) (lf 131956428636256) (lf 16443449555) (lf 16443449555)) (node (lf 13724936103172250681444) (lf 630578721870413832) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 878287698908119056) (lf 990900776921169990) (lf 13892706439)) (node (lf 1378164162030886930) (lf 9150449835259330035736) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 138003542139083) (lf 1004393985764278284) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 76973062160396) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 864786790463569966) (lf 3691192343) (lf 3691192343)) (node (lf 12953559227) (lf 11678318638) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 1004421475568648234) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 7969903248337021779988) (lf 17248952545) (lf 17248952545))) (node (node (lf 51131384569877) (lf 1135024766928781398) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175328519692063694914) (lf 102266795671606) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 1004423676470984774) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 990885382684540970) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 155653) (lf 3195187) (lf 9002983978956046925866) (lf 155653)) (node (lf 85837127663781805736280076) (lf 1135030264486920288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772278987) (lf 9298023804341949300790) (lf 15772278987) (lf 15772278987)) (node (lf 15772246187) (lf 111057050402890) (lf 15772246187) (lf 15772246187))) (node (node (lf 84122371432581) (lf 3440987) (lf 990910671452045368) (lf 84122371432581)) (node (lf 100616656707719) (lf 119856431841296) (lf 100616656707719) (lf 100616656707719)) (node (lf 16443400389) (lf 138555109113976) (lf 16443400389) (lf 16443400389)) (node (lf 16712114419) (lf 7748299118475156291592) (lf 16712114419) (lf 16712114419))) (node (node (lf 44531361898509) (lf 878304191582781456) (lf 990902974870585418) (lf 44531361898509)) (node (lf 16308986035) (lf 131951596797976) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315707) (lf 909804095912099852) (lf 16846315707) (lf 16846315707))) (node (node (lf 84023517546404981246148614) (lf 927848737299611694) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 12215189558) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 122607492333618) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 972858889278717972) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597579) (lf 3277117) (lf 990889780731052082) (lf 1597579)) (node (lf 1826977) (lf 7084252365015470014480) (lf 1826977) (lf 1826977)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 122610042732624) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3228003) (lf 972880879511273532) (lf 9597722763)) (node (lf 1342130966965346314) (lf 9298167898639304491024) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 1098997070428668052) (lf 9298167939321234718810) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896983) (lf 882780299124572168) (lf 7986896983) (lf 7986896983))) (node (node (lf 87970662170760) (lf 1135014318145765392) (lf 1098993765584617552) (lf 87970662170760)) (node (lf 31339772796951) (lf 11275567132) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810651) (lf 1004396185324437524) (lf 1810651) (lf 1810651)) (node (lf 9445872513900345000124) (lf 747678907372978196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 48929945329673) (lf 1080971125167358006) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564855) (lf 16912810108) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 12818448440) (lf 16443580645) (lf 16443580645)) (node (lf 3260685) (lf 801731998506172454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3227975) (lf 1044938474622779448) (lf 13221568645)) (node (lf 2214797329) (lf 6715398548333900709904) (lf 2214797329) (lf 2214797329)) (node (lf 62127843434513) (lf 9298086860234290741312) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 1098993770618060882) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1206980094371930116) (lf 3482023) (lf 7969903274725300846660) (lf 1206980094371930116)) (node (lf 1540236) (lf 1116985076766146584) (lf 1540236) (lf 1540236)) (node (lf 9076798002144061472918) (lf 1004396184519131144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393833) (lf 9002956938666584981512) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7748434236364146507923) (lf 1116999920173121560) (lf 990910672525819992) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 102265050841116) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1004423673115541524) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 909808493555810324) (lf 2056431) (lf 2056431))) (node (node (lf 972861642219094152) (lf 1116999922857476160) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 9297996778346138517550) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 1004411581708681284) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002920926362240368678) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3293521) (lf 111056043720760) (lf 13355786375)) (node (lf 8265006124671490523280) (lf 7084387473004291375120) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 16309215443) (lf 136353267253326) (lf 16309215443) (lf 16309215443)) (node (lf 16443662547) (lf 127558314983528) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 3375485) (lf 9002920943954426413126) (lf 5301739535)) (node (lf 7583686673) (lf 8855256894083166552088) (lf 7583686673) (lf 7583686673)) (node (lf 15101272217) (lf 1004421473286946824) (lf 15101272217) (lf 15101272217)) (node (lf 141303956185305) (lf 7969759128750899150860) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537345173) (lf 107214062026798) (lf 10537345173) (lf 10537345173)) (node (lf 7010609527555859234970) (lf 8043708243428550230044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 1004418176765280294) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 882786898073387028) (lf 8658034753) (lf 8658034753))) (node (node (lf 14698111115) (lf 1008919577168183374) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504384708614) (lf 8265105211006091182126) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1117024664621465828) (lf 107764958199876) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162407) (lf 972870983906426922) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 990889780730855474) (lf 155659)) (node (lf 6936696433977169445004) (lf 756688309945827344) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120410416439435) (lf 131953610063926) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639371844329750628) (lf 1004421477716131914) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 684626317392527492) (lf 3244381) (lf 1044956066809086008) (lf 684626317392527492)) (node (lf 8486285992611741450374) (lf 138548129792016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443482329) (lf 9150548944137946316878) (lf 16443482329) (lf 16443482329)) (node (lf 16980582645) (lf 747672310303211528) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143082815497) (lf 13087408144) (lf 7969939306820854759498) (lf 18143082815497)) (node (lf 12685041813) (lf 8043744270026546003992) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 122604942393356) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 990868890010124300) (lf 2072701) (lf 2072701))) (node (node (lf 14429659287) (lf 1080959575597277230) (lf 14429659287) (lf 14429659287)) (node (lf 12953559197) (lf 1008908582387449914) (lf 12953559197) (lf 12953559197)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1098959680724140052) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3440961) (lf 945853785531105330) (lf 872488965)) (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 8043744288718243676218) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 127558314950736) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3178857) (lf 1098981670956695612) (lf 11476787339)) (node (lf 12550758539) (lf 6420169582758764707864) (lf 12550758539) (lf 12550758539)) (node (lf 48934106587207) (lf 9298240000213807661152) (lf 48934106587207) (lf 48934106587207)) (node (lf 113038991888536552793096246) (lf 9002893888271801679880) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1812111379) (lf 878301993096364056) (lf 1098997064119550032) (lf 1812111379)) (node (lf 65424633258023) (lf 7084333436405832597532) (lf 65424633258023) (lf 65424633258023)) (node (lf 1843421) (lf 1004406080929234964) (lf 1843421) (lf 1843421)) (node (lf 1056863) (lf 747678909252026388) (lf 1056863) (lf 1056863))) (node (node (lf 84626873552489231146975240) (lf 927848738104918074) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8657575993) (lf 1135030262674980960) (lf 8657575993) (lf 8657575993)) (node (lf 1892455) (lf 122610042732600) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 972868784883171366) (lf 3490065) (lf 3490065)))) (node (node (node (lf 882786900221427845) (lf 3162443) (lf 945863679390810168) (lf 882786900221427845)) (node (lf 6509830161) (lf 7895990169053459496976) (lf 6509830161) (lf 6509830161)) (node (lf 1513271052884099088) (lf 9150548936441364922432) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 140753663541480) (lf 1004423677678944344) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1155211) (lf 3277173) (lf 1044942872669454404) (lf 1155211)) (node (lf 3154436111) (lf 7084333434206809341976) (lf 3154436111) (lf 3154436111)) (node (lf 53332287348761) (lf 122604673761288) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 1098953083654602760) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10182728842672787832836) (lf 878301993364799516) (lf 1098999263142969436) (lf 10182728842672787832836)) (node (lf 1405189058262908952) (lf 8265006121918684200988) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 1098983322371915796) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 990873288056438804) (lf 2023647) (lf 2023647))) (node (node (lf 3959660571) (lf 14631067738) (lf 3959660571) (lf 3959660571)) (node (lf 178127595151426) (lf 9150449847353957941294) (lf 178127595151426) (lf 178127595151426)) (node (lf 9076870068535266164902) (lf 107757508788287) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 1044926379995037734) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 111057922768952) (lf 13355901063)) (node (lf 2392068) (lf 9150422809263519252496) (lf 2392068) (lf 2392068)) (node (lf 16309182611) (lf 131955757547606) (lf 16309182611) (lf 16309182611)) (node (lf 16846315731) (lf 5460866824533992112136) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 3359103) (lf 1098987168514834502) (lf 9731956875)) (node (lf 167133283991568) (lf 8043618169236979400728) (lf 167133283991568) (lf 167133283991568)) (node (lf 1794139) (lf 1044957718224109576) (lf 1794139) (lf 1794139)) (node (lf 1121531563521933528) (lf 9002812825677532119052) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1253525) (lf 1597608) (lf 1253525) (lf 1253525)) (node (lf 1548349) (lf 8855419025868775440412) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 1099000915765919782) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 7748524305053594992660) (lf 17249050873) (lf 17249050873))) (node (node (lf 15944730714125) (lf 1117005970372755534) (lf 15944730714125) (lf 15944730714125)) (node (lf 1035945575865442498) (lf 8855446057362144362542) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465768) (lf 1098986069003329604) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3309863) (lf 8117450191423830261802) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 7969876243231931924530) (lf 1204357)) (node (lf 8117414157133615890572) (lf 83572547584016) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13624713357) (lf 8265105215404137693238) (lf 13624713357) (lf 13624713357)) (node (lf 1957999) (lf 111063493083210) (lf 1957999) (lf 1957999))) (node (node (lf 756688309946753156) (lf 3375457) (lf 134148204101688) (lf 756688309946753156)) (node (lf 11342758024) (lf 8265105194513416765456) (lf 11342758024) (lf 11342758024)) (node (lf 16443449493) (lf 8855419057754612645974) (lf 16443449493) (lf 16443449493)) (node (lf 2040053) (lf 9002812823478508863496) (lf 2040053) (lf 2040053))) (node (node (lf 5435957257) (lf 981891930814890000) (lf 972888577434910794) (lf 5435957257)) (node (lf 12617924756) (lf 9150566928849641881624) (lf 12617924756) (lf 12617924756)) (node (lf 1567320846489067610) (lf 1004423672578670604) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 68727329366077) (lf 945832894810177548) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 1116999921649516590) (lf 14429642887) (lf 14429642887)) (node (lf 2072765) (lf 1080969474960392256) (lf 2072765) (lf 2072765)) (node (lf 7047258181) (lf 1098983324385181746) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9002956945263654748180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 1564815) (lf 864783497096069136) (lf 1564815) (lf 1564815)) (node (lf 113813078204559) (lf 119859653066816) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 134148203995216) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3342697) (lf 990895279363031100) (lf 13624500363)) (node (lf 129205167022219) (lf 8043483061248158040088) (lf 129205167022219) (lf 129205167022219)) (node (lf 103367511432038939215052822) (lf 122606687084582) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130743) (lf 8117477194329896861704) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 10939990040) (lf 127550597431376) (lf 5570453523)) (node (lf 93696104730988573316399126) (lf 8264925057125391384604) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072797) (lf 1004411578487455764) (lf 2072797) (lf 2072797)) (node (lf 974943) (lf 8117333085738890510356) (lf 974943) (lf 974943))) (node (node (lf 84122774184073) (lf 1135014320964337722) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231151776) (lf 8264961095818015064110) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 134148203995192) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 846767994779959334) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 1098986069003108408) (lf 4764803079)) (node (lf 12953329821) (lf 9297942718657935556624) (lf 12953329821) (lf 12953329821)) (node (lf 63228026216531) (lf 9298167925027583557696) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 1098997069152944216) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187981) (lf 3309943) (lf 945863681135755332) (lf 1187981)) (node (lf 131403384971431) (lf 8264925054926368129048) (lf 131403384971431) (lf 131403384971431)) (node (lf 1549291054346977304) (lf 1004411577682149384) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 113643749955258445950943320) (lf 7748299120674179547148) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1243008891927830532) (lf 927848736091652124) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 67623924949035) (lf 113260167282716) (lf 67623924949035) (lf 67623924949035)) (node (lf 106390194929471084095471648) (lf 1004400584578973734) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 7231970434992514236436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107389979) (lf 16107462768) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 119858445107246) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1621361843598311524) (lf 945863686705791044) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490079) (lf 8117540261217354580006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 120952453726264) (lf 9739988966106397196292)) (node (lf 19596607492) (lf 7896071233846752313360) (lf 19596607492) (lf 19596607492)) (node (lf 8929206034056095482002) (lf 131956025983066) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 7748263089678137262088) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 3506559) (lf 9002956972751445442630) (lf 11745222795)) (node (lf 1378133375436873746) (lf 8043645190834743672856) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 945832893065134092) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 131952670539843) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 9298239962830412316700) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 891817740988891178) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 9002902902068126203924) (lf 17249018097) (lf 17249018097))) (node (node (lf 51129505521677) (lf 1080981569252753494) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 122608834707526) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 8117477213021594533930) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 909824986633027634) (lf 1204359)) (node (lf 1319067) (lf 9150269686876188377104) (lf 1319067) (lf 1319067)) (node (lf 13557596300) (lf 8265006138411358617658) (lf 13557596300) (lf 13557596300)) (node (lf 7449927727) (lf 1099000918181838922) (lf 7449927727) (lf 7449927727))) (node (node (lf 5033271307) (lf 3490145) (lf 9002893916859104002108) (lf 5033271307)) (node (lf 15570641032) (lf 9150566924451595370512) (lf 15570641032) (lf 15570641032)) (node (lf 16443285653) (lf 9298167937122211463254) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 972852292208754696) (lf 2007269) (lf 2007269))) (node (node (lf 720655664502898824) (lf 1080971122617221136) (lf 972892974139195472) (lf 720655664502898824)) (node (lf 134153036513428) (lf 9298167903037351002136) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101305051) (lf 122604942622732) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658288700) (lf 990868891083964428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346069) (lf 13087719478) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 14362673238) (lf 516151) (lf 516151)) (node (lf 893029) (lf 122608700391480) (lf 893029) (lf 893029)) (node (lf 3293449) (lf 990873289130475540) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 103359462211640) (lf 4630683653)) (node (lf 2214830105) (lf 1008898685172187152) (lf 2214830105) (lf 2214830105)) (node (lf 1071978770998018190) (lf 138551351017536) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 1004423677276291154) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887580933094851559428) (lf 3260781) (lf 7969885260326791331908) (lf 9887580933094851559428)) (node (lf 1540266) (lf 819747501359153176) (lf 1540266) (lf 1540266)) (node (lf 135804116164807) (lf 860268901815189512) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 990866690986868744) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 963877532842246168) (lf 9002984000946279481426) (lf 14161191059)) (node (lf 1107989974220062870) (lf 6863008536317934354460) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 794719) (lf 122605479264276) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 7969795161945964691476) (lf 2105583) (lf 2105583))) (node (node (lf 119307817394313) (lf 1008911880586788928) (lf 119307817394313) (lf 119307817394313)) (node (lf 581699) (lf 102266258800686) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 1004418178241675324) (lf 16577798375) (lf 16577798375)) (node (lf 3424537) (lf 9002902911963730853926) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 972886377069330488) (lf 4765048839)) (node (lf 15100813465) (lf 8264961079325340647440) (lf 15100813465) (lf 15100813465)) (node (lf 12470404365078690807826) (lf 117661569302606) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 122610311331932) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 3506553) (lf 9003002007648207601732) (lf 1171471)) (node (lf 1071961176664227982) (lf 6863008534118911098904) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136904298930391) (lf 945860934235734024) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775554793) (lf 9002677717688710758412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312403) (lf 1080971123422527516) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 131951865233436) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397716005191840) (lf 909832139229970470) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658067553) (lf 846758101054357524) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698127515) (lf 16644595832) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 138550143057966) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 990899682979577924) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227941) (lf 9003001991155533185062) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188963496839159812) (lf 3277145) (lf 972892974139195448) (lf 1188963496839159812)) (node (lf 1324114369164140550) (lf 9150449830861283524624) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14564352149) (lf 136354475212896) (lf 14564352149) (lf 14564352149)) (node (lf 1675407239156768882) (lf 9002641686692668473352) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 9003002008747719229510) (lf 13892968591)) (node (lf 12550856883) (lf 9298023787849274884120) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 860280996711710732) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 1098955282677432332) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 878307492130979886) (lf 5838675991) (lf 5838675991)) (node (lf 12953559227) (lf 963865989043896366) (lf 12953559227) (lf 12953559227)) (node (lf 1990887) (lf 1004423674591936554) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 8117477200926966628372) (lf 17248952513) (lf 17248952513))) (node (node (lf 51131384569869) (lf 1008926176385433690) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175256455500754599946) (lf 9297996782744185028662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 1044957722384859206) (lf 16040943819) (lf 16040943819)) (node (lf 3178801) (lf 93465736773674) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 846774590507515954) (lf 548869)) (node (lf 121508719730843) (lf 1117024662070427760) (lf 121508719730843) (lf 121508719730843)) (node (lf 13893197963) (lf 113261912113206) (lf 13893197963) (lf 13893197963)) (node (lf 1126030764498567338) (lf 122609103142986) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 92918464454789) (lf 3490139) (lf 1044953867785797688) (lf 92918464454789)) (node (lf 127005875314855) (lf 123154966773776) (lf 127005875314855) (lf 127005875314855)) (node (lf 14161584277) (lf 8043744299713359953998) (lf 14161584277) (lf 14161584277)) (node (lf 16712114419) (lf 7969660047360073564168) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973577) (lf 864780748316999696) (lf 1044946171204337738) (lf 1140973577)) (node (lf 16308920467) (lf 136349643374616) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 7969903243938975268876) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 963877534318641198) (lf 10268893331) (lf 10268893331)) (node (lf 12685107357) (lf 1116992774421282870) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 882810542271004722) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 990873288056635412) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1044932977064804402) (lf 1335443)) (node (lf 1269911) (lf 85771570872336) (lf 1269911) (lf 1269911)) (node (lf 44535523139655) (lf 131953878499386) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 120952655151184) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403029131) (lf 3260771) (lf 990895278289190972) (lf 10403029131)) (node (lf 12550791339) (lf 9150666003643397701648) (lf 12550791339) (lf 12550791339)) (node (lf 1098999269451923604) (lf 9298239996915272777818) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986798679) (lf 7748515291257270468616) (lf 7986798679) (lf 7986798679))) (node (node (lf 87970662154376) (lf 878287699444989976) (lf 990910671452045392) (lf 87970662154376)) (node (lf 31339772698647) (lf 1008898685977493532) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853149) (lf 1004400583371014164) (lf 14832853149) (lf 14832853149)) (node (lf 1153060609606779068) (lf 7748380189865518874644) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 48932092846101) (lf 1116999922186387510) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564847) (lf 1080981569588297814) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 14965932088) (lf 15638241477) (lf 15638241477)) (node (lf 3293453) (lf 9002812839971183280166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3260743) (lf 1098981670956531768) (lf 10000375941)) (node (lf 4362346521) (lf 6862972500923845558288) (lf 4362346521) (lf 4362346521)) (node (lf 62128917192721) (lf 8043744292016778559552) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 1098993765584724050) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731940491) (lf 3424627) (lf 945863679390908484) (lf 9731940491)) (node (lf 1433647) (lf 1134999475275661336) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 860285394489851912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393817) (lf 8117540244724680163336) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1220629) (lf 1135014318682636312) (lf 9003002018643323879512) (lf 1220629)) (node (lf 66524816023577) (lf 105563585773596) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1044957719029415956) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 81369229623316) (lf 2056415) (lf 2056415))) (node (node (lf 972865490711134344) (lf 13825761358) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1663171) (lf 105564793733166) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 909834889686761540) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 945847186716491814) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3342673) (lf 945866977925742648) (lf 11208351879)) (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 14430134419) (lf 138552290541646) (lf 14430134419) (lf 14430134419)) (node (lf 16443662515) (lf 1099005867393450088) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 3391869) (lf 945864778902536262) (lf 5301723147)) (node (lf 7583834129) (lf 9297978751853001097240) (lf 7583834129) (lf 7583834129)) (node (lf 16711884953) (lf 990896930509520904) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360920) (lf 9002776796880513089548) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10537345173) (lf 107214867333178) (lf 10537345173) (lf 10537345173)) (node (lf 9224227824150620029082) (lf 8043744272225569259548) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 1004421475300212774) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 9002893894868871446548) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698373275) (lf 1008919579315667022) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 8855401021365870575662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063144) (lf 107759388057668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3211559) (lf 846770193803214890) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9518817189505810874372) (lf 3424567) (lf 1098976173398360114) (lf 9518817189505810874372)) (node (lf 8117288054694580748428) (lf 6420151563962208682000) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 129206509461643) (lf 136351656640566) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441600868458) (lf 1004423676739420234) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 756683911430455428) (lf 3277149) (lf 120953527566392) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 8265069165716397735952) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832836757) (lf 9298122896727891165262) (lf 14832836757) (lf 14832836757)) (node (lf 16980582645) (lf 7969759126551875895304) (lf 16980582645) (lf 16980582645))) (node (node (lf 1140957193) (lf 927831143100301328) (lf 945866979670638666) (lf 1140957193)) (node (lf 16443220147) (lf 8855401009271242670104) (lf 16443220147) (lf 16443220147)) (node (lf 53332555816989) (lf 1004418175020449804) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 1044912086343876620) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 1080966176425508922) (lf 16980123837) (lf 16980123837)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 7969939277134040809492) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3506497) (lf 9002956961756329164850) (lf 1409359877)) (node (lf 1237135) (lf 9150287701274697891856) (lf 1237135) (lf 1237135)) (node (lf 100949364644900102929465358) (lf 9150666026733141884986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 12818677840) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 3211625) (lf 945859283089244220) (lf 13624270987)) (node (lf 15772115115) (lf 6715317487938654404632) (lf 15772115115) (lf 15772115115)) (node (lf 65426915254295) (lf 9298276029010826690656) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130803) (lf 891787498379329544) (lf 16712130803) (lf 16712130803))) (node (node (lf 3422724115) (lf 878304192119652376) (lf 1044956066809086032) (lf 3422724115)) (node (lf 65424633159703) (lf 95667980976156) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101304989) (lf 882810540257738772) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 9002758786880050085908) (lf 1007735) (lf 1007735))) (node (node (lf 84628054144109948558278664) (lf 981891933633462330) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 1135039058768003184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449944167) (lf 122610311200824) (lf 7449944167) (lf 7449944167)) (node (lf 3178773) (lf 990883183661088806) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3195211) (lf 972885277557686328) (lf 1105927)) (node (lf 6510092321) (lf 8264925050528321617936) (lf 6510092321) (lf 6510092321)) (node (lf 12396716473473078771728) (lf 9298122889031309770816) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17181843688) (lf 1044957723592818776) (lf 17181843688) (lf 17181843688))) (node (node (lf 9731940485) (lf 3309941) (lf 107759387934788) (lf 9731940485)) (node (lf 61026049777679) (lf 95667712540696) (lf 61026049777679) (lf 61026049777679)) (node (lf 66526426882073) (lf 882810539452432392) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077753) (lf 666609714423037964) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243008891927830546) (lf 878304192388087836) (lf 1099005860212736104) (lf 1243008891927830546)) (node (lf 1531963) (lf 8855301932278463594524) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 1098959680724262932) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 1044916484390191124) (lf 2023615) (lf 2023615))) (node (node (lf 6107144219) (lf 14631329882) (lf 6107144219) (lf 6107144219)) (node (lf 178125514752004) (lf 9298023799943902789678) (lf 178125514752004) (lf 178125514752004)) (node (lf 1908841) (lf 107764957970500) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 91266713518118) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 1098989367538040888) (lf 13356032135)) (node (lf 2392164) (lf 9297996761853464100880) (lf 2392164) (lf 2392164)) (node (lf 133605361377491) (lf 136353804124246) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 630578718380752904) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 3383707) (lf 7969939304621831503942) (lf 9731956871)) (node (lf 167133284139024) (lf 105563317338136) (lf 167133284139024) (lf 167133284139024)) (node (lf 51133398278219) (lf 105012488142856) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186392) (lf 846753699786588172) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10537312389) (lf 113262785265742) (lf 10537312389) (lf 10537312389)) (node (lf 35738222026781) (lf 9150566931048665137180) (lf 35738222026781) (lf 35738222026781)) (node (lf 13060808272824844976194) (lf 122606955462698) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249050865) (lf 7969885233938512265236) (lf 17249050865) (lf 17249050865))) (node (node (lf 33537051025429) (lf 1135020368882270286) (lf 33537051025429) (lf 33537051025429)) (node (lf 963883583311200390) (lf 9150593962542034059310) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1117024664621449384) (lf 1099000917779185732) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326247) (lf 9002893906963499352106) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 9002893911361545863218) (lf 1335429)) (node (lf 270351) (lf 7895891089861657165840) (lf 270351) (lf 270351)) (node (lf 14832722061) (lf 9150666024534118629430) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 111057922941002) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 3408225) (lf 882808886426894396) (lf 1138699)) (node (lf 15570641062) (lf 8855401004873196158992) (lf 15570641062) (lf 15570641062)) (node (lf 16443482309) (lf 9150566962934502342742) (lf 16443482309) (lf 16443482309)) (node (lf 16980549861) (lf 846751500763332616) (lf 16980549861) (lf 16980549861))) (node (node (lf 82209907356971112272592904) (lf 1008895936393117712) (lf 9002983996548232970314) (lf 82209907356971112272592904)) (node (lf 16376103090) (lf 9298140881439586730008) (lf 16376103090) (lf 16376103090)) (node (lf 1567305453124927516) (lf 1044957718492545036) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 68727329235005) (lf 9002956940865608237068) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 878304194132918326) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 1116998271979421760) (lf 16980091037) (lf 16980091037)) (node (lf 860261) (lf 1098976173398679602) (lf 860261) (lf 860261)) (node (lf 3178761) (lf 8117540251321749930004) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3195205) (lf 1098976173398786098) (lf 106501)) (node (lf 1826959) (lf 11275468816) (lf 1826959) (lf 1826959)) (node (lf 1071978770998051014) (lf 123158187999296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 134155384815696) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 9003056046445689634876) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 8264843990133075312664) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311441748167) (lf 122608834625599) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880279) (lf 909801898767892488) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 13087473688) (lf 1099005860212703312) (lf 10134659219)) (node (lf 855784546461073558) (lf 8855220867485170778140) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810589) (lf 1004413777510744084) (lf 1810589) (lf 1810589)) (node (lf 115457138689183988937637950) (lf 765693307761541140) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 119307280507017) (lf 12886237248) (lf 119307280507017) (lf 119307280507017)) (node (lf 140750441922720) (lf 8855256906177794457646) (lf 140750441922720) (lf 140750441922720)) (node (lf 7986798631) (lf 134155384815672) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 882796791798988838) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617368583) (lf 3342667) (lf 909835981346619448) (lf 2617368583)) (node (lf 15100813469) (lf 7084369458605781860368) (lf 15100813469) (lf 15100813469)) (node (lf 50033618214931) (lf 9150666030031676768320) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 1098997064119607384) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537246853) (lf 3375481) (lf 8560262135479863541828) (lf 10537246853)) (node (lf 855780147877691534) (lf 8855220865286147522584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 1004413776705437704) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955258445950812216) (lf 7969660049559096819724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86321931657363) (lf 963877533110681628) (lf 86321931657363) (lf 86321931657363)) (node (lf 94902964506261946789871642) (lf 117658213859356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106390194929471083827036192) (lf 122606687027238) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105473) (lf 7453331363877431509012) (lf 2105473) (lf 2105473))) (node (node (lf 10537361555) (lf 16107044931) (lf 10537361555) (lf 10537361555)) (node (lf 1876165) (lf 123156980039726) (lf 1876165) (lf 1876165)) (node (lf 136905372803303) (lf 1004418178778546244) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 972868786225610790) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 127550328799288) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8043645186436697161744) (lf 1368103) (lf 1368103)) (node (lf 14832836819) (lf 136354072559706) (lf 14832836819) (lf 14832836819)) (node (lf 68727597867123) (lf 7969624018563054534664) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 3539327) (lf 8117540278809540624454) (lf 13892706443)) (node (lf 1378164162030911539) (lf 8265006119719660945432) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 104576584825608357357895706) (lf 1099000913752653832) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 972854491232010252) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910035) (lf 878301994572759086) (lf 1677910035) (lf 1677910035)) (node (lf 1423205656265465914) (lf 9298275991627431346204) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1876163) (lf 1004418177033715754) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 909808493958610964) (lf 17249018081) (lf 17249018081))) (node (node (lf 33537050976269) (lf 1080981571400237142) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663051) (lf 9298276001523035996206) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1004418178912763974) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 945849385739747370) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 9002920932959310135346) (lf 1335431)) (node (lf 1319063) (lf 756690508969115664) (lf 1319063) (lf 1319063)) (node (lf 14765605004) (lf 8855301948771138011194) (lf 14765605004) (lf 14765605004)) (node (lf 7449731119) (lf 115455096930384) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3514795) (lf 891816085681651772) (lf 2885804043)) (node (lf 1400875) (lf 9298140877041540218896) (lf 1400875) (lf 1400875)) (node (lf 1098999269854691524) (lf 9150666042126304673878) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 846751502105542664) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 1116982327450206224) (lf 990907372917112912) (lf 720655664502898824)) (node (lf 16376103060) (lf 9150666008041444212760) (lf 16376103060) (lf 16376103060)) (node (lf 15101305051) (lf 1098955282677751820) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672121417788) (lf 9003001976861882023948) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759301641) (lf 927848737836482614) (lf 31337759301641) (lf 31337759301641)) (node (lf 516143) (lf 15033761888) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 122608834625592) (lf 7852564549) (lf 7852564549)) (node (lf 3326217) (lf 9003001981259928535060) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3342661) (lf 945859281344233528) (lf 565253)) (node (lf 2214830097) (lf 1080956279210246160) (lf 2214830097) (lf 2214830097)) (node (lf 8781650092016033906830) (lf 7896134310629814681664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 1044957723190165586) (lf 7584194665) (lf 7584194665))) (node (node (lf 1206973497100812292) (lf 3309933) (lf 891820485607211076) (lf 1206973497100812292)) (node (lf 1392780) (lf 864783497632940056) (lf 1392780) (lf 1392780)) (node (lf 9076798002144061571270) (lf 666607518017028104) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 74774039101448) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1008913529116033048) (lf 990907373990936658) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 9002812830075578630164) (lf 2105567) (lf 2105567))) (node (node (lf 720660063086346376) (lf 1080971125838446656) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 614467) (lf 8264979110216524578862) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 972882535489667132) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 909818389563260966) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3178833) (lf 990900775847247928) (lf 9597689991)) (node (lf 12953329809) (lf 8855256889685120040976) (lf 12953329809) (lf 12953329809)) (node (lf 12470512451469747699730) (lf 119860592590926) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 111830139851395719213236274) (lf 1098999263142862940) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1140973579) (lf 3539321) (lf 1044942872938086468) (lf 1140973579)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709622509721) (lf 945830694914506760) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 747674507715854348) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10537312403) (lf 1116999920441557020) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 136349911810076) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214564941984) (lf 1004413778718703654) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067521) (lf 7305793440084505690132) (lf 8658067521) (lf 8658067521))) (node (node (lf 12550627475) (lf 16913031292) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 8265069182209072152622) (lf 47834057990151) (lf 47834057990151)) (node (lf 132506789388457) (lf 990899676537126980) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 1098969576329019430) (lf 3260709) (lf 3260709)))) (node (node (node (lf 84122371432583) (lf 3293529) (lf 990907372917112888) (lf 84122371432583)) (node (lf 100617059377319) (lf 9298023783451228373008) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832787653) (lf 138553498501216) (lf 14832787653) (lf 14832787653)) (node (lf 1675405039932162148) (lf 666607515399782408) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 1098987168515063878) (lf 7600842263877932630150)) (node (lf 12282388627) (lf 113259898847256) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 122604942196748) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 882782498147827724) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 11678277678) (lf 3691175955) (lf 3691175955)) (node (lf 139101174472891) (lf 1008901985317683246) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 1044940128319766570) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 909808495837659156) (lf 17248821441) (lf 17248821441))) (node (node (lf 85835946946058649289785356) (lf 1117012567442522202) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328513094792527882) (lf 105565330604086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 108864469827654) (lf 16040943787) (lf 16040943787)) (node (lf 3211569) (lf 1098971775352045610) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p31517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x492e12c8124a49319fc1ea883d119d491e3da88cea48b17242e086e887eb01bc2e583f4a48703e407a8028a4830e9435a818b067548fe29e876b0aa548f65c88ac124770d045c25239874e03c48c0523784820dbc91ac1cd040548ce07682388f9720cc3e5523184b206fa2abc53d0aad48be2e085eaa45b188c310858ca4570e940c583369707226446cc8db11b12af65c18abf06862af25c1c347068a2e0a2f3c5c10bcd2e1e39d87430e410f4e1dd803d02a247e41e94ac5970e2b12914c1d901960832913c76f0e4548961e386050b190d9e1d18366972f087411381be8feb209c3fa4b87972e0d045c35223844a08cc0df522180c60a3a90fc5c90b8a1d5290ec251037d2f361728bcca4371c041b3479d91261e7290cc33d0316064c0485217878a16fc1f8428b84ce1704145436987460da290ac3a30e020da2909c25301a2048a16ec3a705b948461d082550761483e2ca85d4a41b0b64905c62f0c561632904c4cf099a31f21dbc77f076d481e2ca83d2a40b133c901cbdb18760b845454e6f822604547375201831a130a1e8c03907a147fe10e8227038147f605182a4907b224c41e51fb826200ec8cb886da31a05423dac8930f6909ce2d0886d11861f7c13951f9907e1ede41387b6a2bb172c8ae51f78efe098c1da51f581e2048a8f9c75f075d47c629e8767088e15528f7c3bb07a3166c1e851ed806209d28f5c09b0f1945d62cc9174a3d31fc43ec51e7a3aa1db43aa51e5878a152c2a483f48ac31dfc2b0480381460a8a093c8e1100504860938221024115862a282630ac107262d0859d21c107160e2821f0391478e0a1847486630e74198407780660f4403b91e18f1220da8efc03307a11fde47787f6a3bb14f42aa820123b7225c3e2c8e90f8947660c681c6a3af134404a51d58dfe1bf42c6428d84ce0a328aec26722b9474e1d08779076d473e1d083b689ef073c27b443b8a9603f421d51cd8e0611a428251c9905e227644f889c842b1bec0ea835a8427084c10e8214a35315bc8d48610a38b04bc0a951b18b2e09ca8d7c5b900ba0f9245dc2710f3301e43c8c7db0f13238c3cc47878c4e192a378c58f0de2421c2d3904f007e09d437890870fc21e4441e85a7209e0eec01f91c48de31e1c74e8031239a41a42c790890be609c43ee878911761bc431f860a8de31e1c74e80310b1e1bc484482710fba1e243d191cd20d246c48458713210a472404e80bf022241ca378c7871d3a413c01891cd20d20efc8d746ed8de21cec37651cda362422c2c791cf077647328e8c76f0e41473e8d8908b0b1e46bc8e6d04f2112104c84290730e2618f4138860f238f22bc3ee51afa38a20f43c887e1235d47162c783d0a34b1c4c308478d805a044405f4787a1121e1c8d885cf0b5646943c651bf8ade46a645b88e1114546962f991a48f1b1e1c83480ab1dee02d47f285f50b1e469c8d487dc8f0f46c484587870af215dc8df904f008a00a43c686550cae41f40a1900a8f1b471c7a5803b2362422c2c782730fbe1e3446687dd0f1222ec8df904f238a42228e5c7130d01472620c8ef6a38f46c484587870af215dc8df904f008a00a409d900b0cae163c844826f0fba1f7c3c4878d117623348e2c6810e264214209907320d2470e31e91c18be618328dfc03f0b1e46f61ea883d0f221f8413843d587760f528ddc5f50c1946e638a860ea36f09440e147878b1e42243c3826ea36b0f443088839115f234c45d47878b1e1f6c3c388af00ca41742d991b38c7e174a8d8c58f0b52413c1dd803f23621f843c8883d07a146c62d4904f007e46be2c78270a35b1afc0cb833a909b21344708834a35720e48d4c7891176468a8d3c03704e9469684485a7210e163c2b88097077e41cc31e91a50c1a459c1ff51a5804a006c212842707e241728d1c63f0c19468601c919f8b4609c28cec1b9036a08e28cdc59f007a0f528ccc13102a5465e2d08274a32b1afc0cb84c2a327090c10d85530f9a23bc44a5191878219540988460a31f054c8c6c7df0f67230c3d9518b8dba1b843aa518983f203128c3c7bf113e23728c2c6250c95460e110821f05ba1d2c19e51818c4e0b7204ac39d02f61a8c19986d9101a23bc46b4093812a0044049464f8a8a1582309c6df0dca1d52307c6130aca183a324c6490e7a193a8bfc5f30c2145ae20a8eda8e5715a42e94139800a45f209bc139026e08e221dc63108750b6e1d382da8e531ca439c872a800f001c001916aa2fb195c17c517b831606fa3f7c54b08751e563ca87ee9093224c424484191c221323c2c78510811fc647087f0a2f3210c4275177800617d415151758e2a18428b9c18d0471205640a834ca2e31e34436516f800e00042d983e2a2db1e1c45748078f1a201a421c787108545ae2f983fea2d32144469886a8fcf1f9c47188048fe721543f95167909a238445b516591c61f9a16bc3a705ad21563c888548fcb23843f247ab913623143d551638322065401451618326063c014515f8312061c01443b587420ed28aec06f051d456e40c88ef11c9456604080870051455e3218641212526fe13380210afe0a424c7c7410e72076c1b3497d931e26fc48482e512f9263e8ab898f05c22472523c2e305ce291a8abc2e305ce23f28aac2e305ce294a1e7c3bb079d454e018803b006e39b28a8c24f075d) (ReplayFast.packedGroup 6 0x4bee4758204a5f31f2441047f990361fe297bc2a905b54bd61cd88190f260d6c0ba82f106754bce1148506a5df09fc16c82d70e964bba978c27f05ba4bbe117833ca5db172c03783f2a58f0df496352eb854e499607e9264a5d301cc13b85cf05354af612b92bca5cf481c2a952e584520492971c7c504094b860768122a5bf079c1b352ada55a0f52963d2c7054e0ed410e822125851e2e44e855482f305e40bb82f9100e1e2a95fc1cd257d4b760eb81d900514afe1b992bea5b71adc3aa466b8cd61d5212ac2550efa0ed296cc5d525af45b43ed52d5905e4b4e44e8556a5a3019404652cf8f061f6413a5215854e4a6c1149214a59b07341b78204a59708fc964861d86e61872964c5130eba1552963c2a70e721cf41b4822925354b162988726a5874a6c3a28368a583073495fc6f906b94af63bd855ea2e715248b952bb918e20aa95cc16302ae00a295bc8a710ea12d28ecc4df23b14a1e0ee9286a4a7155c92981b2a56b45b445c52b380e609dc14c52b18b464abe01f91bca55b1f8c41f52ab845e06fa067c087019e0482934c3af24d206ca954d16106794a9e38485088d53033c06380288c3b1be40e6839b0a261d74121853d112a225c40c87c5118e0d741ad8203040a1c7c38e8abd013617d432b812f0c1a22dc3f881270fae0a8c17c86a90c3a2292952c08b023b096408e52a383160cea950c77b253f14b493552718c2e49c294ec0f125370a9c16d529988221072475c7cb11d54a5e15b82bea52b0a7c15f521381e2484a949c18b06794a462e0828ca51f16fc21b528d83ba141a945c617085d4a26114811ea50f100c28352858b3a4a0e92c91c70c214a0620380b6a4ff100c21d527d81e649ee06a8122a4f303c416d46978d2e1c8293bd1db040949d60789266a4e747242aa527181ca10ba937c5a50bd549b606a8422a4d709842af52698f7e20ba933c62705b5499631882daa4c713942ae52618b82488292fc5a70b7e17aa92ed1711075495e4349256a4331bdc27a520d845e071a903c8c7112d0ede1d083b6a3e7034c10747f58fea1f528efc15b038547764528894a3af1e4c44a51cb8f1e1f4a8e2c25b239d46d610d88a8a34b189421e51938b3e492227bc6f709ed46263ae91838a26154a8a8c62705b12b1641188a0957b1c742cc871e91ef14f48c948f5877646d2479c3a5243123c61d3920c91df090c8ee4077877601da476c035231102561a2809491d316648e548e78b324692471c34523ad2386019920691b72af456248d5873247ca469c3bb23bd200e2fd8802919b1df432544f78a7e13da462c2232305227e01d9196912700f48e245558a7a15521f2c3bd07c90cce1ce833287ff0efc1ff4335873a0cd21acc39b06b10b461cf82d0910f0e648a843af87320eba419c03d079d0f361dd83cc88bf0f0422f43e1877a0f821f1c3bd07c50f9e1de83e688b70f0422d445d87821172217c543085d1f3641987cc906320cc41848239066208a409c83310251f0641987c08437227c10d47c9913e1f2242dc89f10b5209e44f88868f5b227c3d647bf913e1efa007c827001d1f8e41387e28f53209c3d4479f904e1e7a405c8271015061644981848f1f224c3c748919126224243fc89310fd219644988648f4f224c3d3486f912621ba42cc8c510b11fee46287fa8cbf236c32f487591b621d2463c8e911cd220e4748882903723a440d48a591de22923c9c8ef0f252206477888090e723bc439481991de2062406c8ef1019230e46188cc911f230c447487d918621f2412c8c31049205e4618816911b234c446486391a6218a428c8d310a1200646988008f47234c3d1486191c621823ffc8e30ffd1f5e47087d68f0723843c1486991c221a239bc8f70e6d22ae4788736915323d439b48a791e61cda452c8ed0e6d1ab646a86ac8cbf231c32f456f914e15ba451c8a50add1f5e451856e8fab22ac2b747d3915215ba10dc7d504351f463e9821a8f9b1f5c10d47b98fa2086a3c9c7cd043506163dc8184801f1e4c007478f8f1e003a3c5c78b001d1e0e3c1800e86af0e6c1ab435b87360d6a1aec39b06b913d629f84f48963150425844b38a8212ca25ac541096910c62a1843087fb0efc1fe4401877e10021fdc3bf07f511861e084608aa714f42a9523f849e48fa1dbc263076d48861339220a4031524900522584d2489290dc3a3243547c612691f0a3fb17ec8fe525b84be47d28f1c67123c5466e1dd919aa4b316748d34215873608528d7c3bd235d47362a391cca3030e9c8c042d9874e0b6216fc3a705bd10fe2a5843e8a03151c2804411878e104221cc54b087110de2a58436887b152c21e4339874a0ce219ec3a506790cfe1d2833e86d70e8c1b5436587460d92147c267051d0a46133829088eb0f2423a43f3878a0fca263c549098d13162a484c4898715242614337874a0cda19dc3a506750c2e135830a856f09a415b43f1878a0fc21f6c3c507d90fbe1e283ee897f152425f44c18a9213021d9c3a107650ec61d083b08abb15142ae45098a8e1422282c5470a09140e2a385028a0f151c283455b8a8a156a2acc5450ab1157e2a2855e87eb0f141fa51958a9246528d6c3a52359495e464867ea4ab06c4929c8990f7b236c3de47cf8f9e086a928d1f907a9493e09883d290ef227c43b480f91b6203a926c6270c8d)) (q (ReplayFast.packedGroup 6 0x4fe46974cdd8cea354c2e087530e821d3c2d38cdd09161bac673c64b0bc9337633a932719ba0c6c9df84a299bb0e946a983a705160a4c1188223264e06fc2e08291003a4f541d1874f099211e42638cdd0d8619fc328830b1b1933763a082230abe13aa66cd3271aa60e941d3828b052632f401d82710fb21f843ef88690f6a20f4461919b199e336423c848b19ba339c32a813123321a042888460a64f0e946a983a705160a4c9db85a1264e50549578ccea82b00c499393b70b42354c1d283a70b820a4402782710fc21e7441e807911a65052993d3b70b42354c1d283a70b820a44027849319b200c413887e10f3a01e403d8da5035604547114da5822a369266cc3a51aa60e9c145829319c6332c36887410e9e19d437593d50ea608d43a08223087a0494327932719b1504e38993d091eb1c4c47a53b79aa617049db84930b4e1d4c3a0874f0c96127437585e4a8171c649e853b7a562354c1d283a70b820a4400d828b0526333c6cd8deb00620c446c3826d0fc21f743d388af062636e41d5940b058a4edc1d183a101aa504c5329415822a373aa09c3a3074e0d441b98d71056e17c46f2859d0c214ede1d183a707422d0c59680d506a228946b882e5056e17c49db8de4a81707aca0580db1a01502e087940b018150465ff83451875503e2c182b6a81b1b8c2f24e4587460e949df830b0cce3912a05c09b013a47f66b893e91b8d478601983d523c201e23fac8490fa517ee2fd87f523f934ce03c807d00aa068c6995409901e1ee2a03d16d0ba150161d183a5280704ec1855401808606ec04653ff868a2ffa9fec8c30cfd4fee02a807aa7f300ec0d1937aa7ef125437753f5834601ea9f9c0a9056d4fc604d80bea7df45b42e94cd3a7aa0e941d385ad0b660a440318cd2a7db1f8441e88d2a7d720fc3f191b0a7d30e8c1d393e78c0a4f9605a82b6a7c700c48d84d8d8cae19546c884791b194f863ec826ea5a74b5c2e94811a5a620429efc4d119254f162c993c4a7bb0f9422f9171108d4b662cb92d923614f6e2668ca2952b133c2688a9495332a6450e84cd15454f662a180eb04352846508834314254ebe09793aea78b195c9e253d790de1f829eac3a5074e4f4e2e5806f052135ae01d81a3275d354e6b5859d1aa54f462ce8275279f471c8bf53cd8fb21f843ee88410f4e22bc1ff80bf088a18329e5c1ab00f54f2603283f2a78f028c2fd8400a78b1b3433f53c38fbe4f06461867aa77f0e8c1d28d63828619c41854d5384de1f744578d531ac5357605c92949aa717d46ae8d52a77b22bc3054d638c1a19046b153bb84da4ee63d180bea76f167430653b598ae0d1460153b382a2491c33f53b18b22468a6aec3a3074e17c42f982b7016a35723d1c7a30fb94ebe0a8918d23614eb631f826f0fba1f6c457916d0c1a15a42e853ab80764ea60a8918d04e14e9e25b93a58b7e0fca9d1c65d026a117a9d0c275273f19fc46187dea73b195c33f539b82da070a9b5c4cf26d54e661cd86f911494e569ca9397a72e31842228a86a72f111c2208a80a72b2a24631844318f54e462be83f127214e4e134826705b14e4623984c6a71f1df48e2466f8eea178c323466b8cde19aa9c6c6f90e3d4e2e18381450cca0c6a97bc02924864bda9c4c03b04d94e1e16d82dd05560a0c2c653858e7613129c1c2210fdd1b6e2a98b830db54e0639d874b0c8d075e12680e503ae155a9bfc25b07614df601885a126f701ec9bcc79104e11c260f387090a091a363b6868d0dd5481e3ae9206a6ef1ddc375537581da03bc0145373810a01fc0145371839a4dbe37c835aa60f098c98351d384be474a9b6c51304094dae0be86a109654da61b992c1269a4d9e407881ca6cb097c1d853638fc61f529b0c2f10cea0c722f7c1cd06e617bc960535f8a264b049aecac50aa5204e40988a0a6b7458401482ff06754d661818366a6af035492d535584be4d4e1c583b0a6a331f4997d32f19014d3e2208b5ca4ef090c0e7850f24ee154a929c34524a54d361a2817b0d460cca849d34d21261b448a7534d8d9a1b4c84a534b96064d269048c6aa68f065c2634abb8a1a2aea9a2c24903654d0e9a08c6f09a22c029a0c4cb099a2c1a99fc6a10dad494e0bd9252a67b0e34908533b84be473a99cc01300360242929c7630492134492953378e7a473a99ac77d239d4cce2ef8648a6632a2c640844518c92c86590850d16294cbe2208c64a65b18c407e843ca6572a2c9958c80a50303dc940531383064c4a995c44718f94ca640d882aa64f31f497cca8b088631922f7d2f9040917b62f685710bdd05ae07c828905b9056e0ad816b0051475e23184c28f8f14f4266817d23ae155a0d6c1cd073608fc3e381ff0206043c3dc87bd03591f1e3e387c30f7a1e4c08381aca64b014c13e53158c624c52991c2d7264308bc19f531f8dee1c7a44dd2f904052166021808c83af10bc42c889a82bf075c0af820ea63b065c262531b831a1312903c553240e1c7298cd24305b94c4698884630e86141298bc3c9078e140a98ac0fd05b94c4e3558330a623118c28184c30816458a987c40b03ca141a986d30d038e07140b5915ea61b020c044915f23be00a2982c40326094c2e3e6885ca613060c35591b4a60f1dfc2af53058e721cf4981c507260308a43f752ffa39e4bf639d873d25e1) (ReplayFast.packedGroup 6 0x399401a8131028e2b8c5768b131bc612440a687b1111a104c73380b90ea21cfc112822d0a96396c10787130a3638b4590c645156d2c4e01a8131078247e41e84aed95da3252571cc9503f2396c5718e67091a2bb2571c1f91cb600d40988ae295db2bb47274ae388262c4c6f1421184222b8c727848f091611dc2468d471bc638fc7338131163b00f4589d40523352b8e2648211192a15242a58b130786126424b847f0832104c6a38e6715c638fc68b8e651c262c841e08457095a00d404e85f30b3237f41f683ef0b5a013c8e54b138992325439f874d1bc62c4c7338ae30dce167c58e84cb128a0f3441d88c30cfe2c862a4854708aa195c71f91e31b252c765898e670e9a132439f86e70a8a2c6c58bc6d11b612c4e6f1942b042103a63c1804f07dd039e07380e90f052b8e2a285471626325439f874d1c9e1b9c5714aed895a2bb238dd2bb0e352bd62a485471a0d2bb66fe85490a8e152c1f683ef0af6006c2084ae78a92152c72784ad07da37f2571c4cb16292b86923868084231d1c39f82110e42396c2a28547156a0894116817101b6083a108ce5b0a8a151c108869b156b2ad45708b130a262c5a570c50f0a222c72108cdb11cb61d1c119873f044a08b43a68ae11b820ed4108831106760d9c393854715c62bd45768371162d2b86119874d0a8e0e5c187838d06762b8c5708af506861a5458a4ae38a8a151c5738af715c60d0c34a8b1a95cf143457e8ae706861a54590542f89d6393aa16c6e909d550ae24d84811a8e50a671f803d026220ce4199405a80a20fa64ac7510e7e38b43228c95285147e68fc814ca54b035495254298a8a15246354c958a92152c64a854918d932562208c5c990f15142a485470a96324c64a8441190d01f69bc807ca6931b0c2a2854909a24d229a7c2c904f54a2609e84749a0f0f248f14cfb9a0e0fd467d521b80ca0fba32dc65b0df20bea55dc267052d0e161c2921a956f4d3c5aa4ab5956a2aec55b4a99843a4a2254aca951531509e02e827aa79b496404e85f3279950968c79258a847239c45e88c30caa23a2437c86f101150863f19258a83f164468c92d7a5ae09c2a0ec2bf058a0e0415b541b813a02faa0cc09d0be60ffa380c7010e45505e2da9324a82b16cc2ea54058f6e0542436c86d24b14fd634c8722a7d31afc9a34e71806e00c473853b7826a0bec8bc827485eb1f643f8812705e937763ef826c8fd309ec17688010fd1375692e83d49b7309c413e8d7fa2ca1f6a17ac2f705ea15b400682a49a034ac46804d2f875e237c36b4d019be232f46c38d011a5e4edc097803b27aa37ac6bf8db904da04bc3ec87e1024e1ed417c81530cba07ec6ea84811bb935fe01d812f197a35fc13c53d58b42195c13882f922f3049c3ec4279a2f21f6413885670ac60be43f38278a2f31f9409391789aff0ae46bf53b78646366a02bc0571ae14c9e09a865d08c14ad69ec88a8a55b0c8c1a651fd8b460f325fec5f50c21237e41888de9017230c45e47d590161f5202bc2c91979003e04f8057001d2cf61d183a507422fe45fe83751679468e2778460a2f309e48b7c56b05f119ee464867a9cc7068c1e94e458fca09ea6f8cdf10b4616746f24e2f807e09c270ac05326f537c69578e151a0234bc7178d711be237942f88d331b9f19046e74e2f997a00ec9df8dd504e21f7c46187e10f6a1f6443487f102620a7c16488031b8e38bc32a91990d02118428884171bb938be6f58e2b861e0af270ad4050b060c349578d011be20af2708ccfd11a137fe01f92ad232d37c61d183a727e53696367867e9aff0b246b84d758bea239a6a9c09d09de1002699c26f19eb471c30648b5916a334e3f1826e997b334c65e85971aa64f5467a82711a661f7445793b10bea17cc6ba93e91be134ce65e85b319ea334c2cb82710fb634a68b691b29a3316cc684c63d0ba533d66a993d51bfe334c65e859704e21f6c8b68e2f0b66337632185d299a732f42cb826f006e00fc65e87dd115e33d46698cdd1a3133d665e85971bca468c2fa85f323f9334e3ed916d0fb21e1465e8d530062334c2cb84152366354c65e803119a600049ea8dff1c5e385421383e2997b32f4731859d19ea09bc3ee88af0c1a19047154cfd8fc609c267ac5f50be635fc9f48e1099bb4ec42fa85f319b933be213800722f245ba671c83d0799337667e93e91a1133662d985d2999f16442d9863d0ba64ad430647a18f4221041ff4ccb85ca0b9c5e34acd85ca0b9c5664cc797220b845bd4cbda64e354c1d283a70b820a44027828b0526333c66385a30b4209b43f08ccb0f3a34bc65e8d291a9a12449e58d409997354c99383a5074e0a2c6638ccb0b3a0a4c66785c10522013c3f08cef0f3a4fd2665c3a5074e0a2c1498ccb19ba1e449c44cc7874a354c1d3828b05264c9c6678cc704e1333e01d80311979331e66c93271aa60e941d385c10522007414582930fc21ed441e8d33199632f467a803b07aa333c663849119c634e60d38150998f04bc0988e45198d34ce6a993270fc21e7466e83a5074e00c42e08291009e4f549fc8d33022a34e26c6c13102a133761d283a700621704148804f1b19336666c803104e233643f0883d11a61e741d28d53074e00c42e08291009e33746c6cda500f133763ef88c319ba33649938d53074a0e9c2e08291009e))) (q (q (ReplayFast.packedGroup 6 0x152c2da85b31ad20fd46fd4823801e208c6a28d37013a2b844348597006e22143f087a7107a030c1ea81fd1a6234b4242830f1a7e21346934ae18fb222162cb91a6909b13bc9934823893a1ee605c84208cb715142a4819b08ab1a5427543dd8a8a152403bcc6b088231b2007c00f1bc601dc41f87e3007e003c8cf8de280ef003c8fe8de2801f003c03b87510e7e125c2428491093a396c71f8e4f1a8e0694676851b1bfa12b41ee84151c26191471684ef190d0f7600784851c7e12447278077093a351c0d28ced0a3637f425684971cb61524112822d1a2e083c0fc8b56829b01742dc83e281cf19545709198801f399c3a3873f0a8e003c6f180e7029a393c20c8e5b08f238fc20a8e131b1a39920a6c0e7001e378c73387470e7e15142a4814d0832196a0a6c74d0e7e132437380770a8a4822073c00f1bc6399c03b873f0a8a1d340a68e4f0dce4824733800f1bc6039c0a68e4f0e9a1cfc37383dd08aa384c3a385450a92104c32dce5b1c5a3994390854f0e26327222ac51b1bfa01dc22a8e5b08fe38fc256865b084e38b232dc5490a964d24646445580ee13bc71f84871a8e069c6d8414d9a2e08941168547091611e42498e5b1c7e351c10781f9029a384c2778b58829b11e471f848b029a396a1ddc5470a96109c2778b64829b2b8c6c08e650bea508a073c00f1bc6039c39f874d1c9e1b9c6768d1700ee066c11b85450a920894716811f02222a52073cced01ce396c68b8237044a08b42498d47041e07e4716811f0222289a073c0770916126472781a51a8d003e01f8e670b3e0f5441d88c3001e195433f8e67001e053407341f197061b620a6c5450a9201dc0cd86c30caa167c1ea883510d204c422f84cf285d039e733800f0caa167c1ea883b1186351c0a6868101ce396c2478b171c9d0536733800f0caa464a073c7131cc9003e0738e670b3e0f5441d88c3106a049c41f80771972152429d85471c7e0f248f18d930cae003c6a3847d0906393c33f8e5b1cce195c03b84cf09a215142a486810a2205c45b4400f8cae1edc2cf83bb112604bc340867f047a073c32d82fb05f2144427a837302f62214444880f10461f349a6800f2581039e733859f07aa20ec461883f0f6e20d409383bb00ee32e42a48547029a38fc1e491e31b26195c22a8e5b07ba11f46a38893025e19fc11e81f105f2039c289868081cf15142a4853b0a8e152c6498c9103064dac07388750f710f7603b873f0a8a15243a685471c9e1b9c1ee93db192d0f762a285490a8e0f7222ace670a92151c1e491e31b26195c41d88c30b3e01dc2a284771c9e19fc1eec4cf27bd0f4632b8680829b399c2cf83d5106a21a432a845b08c204c46a3814d1cb636c473380770e7e1d3437483d1099a123c72743d18a8a151c651848f0da2393a108c17d049213343ae92550aa5053673384530a160f2c24f859f07aa195441d88c300ee066c2a285490cfe03a636184ea80ef01dc7098e650be60f746f180e91cb6053471f84ef07a20844733865508c200340028401109a47ba108c14d1c7e03a472d80771c2613bc1ee8de31cca0f449938d9304220c446a343d18be621ac8b888511076100400191ee84230f746f19429029b39941ee8de30a92151c1e491e31b2605346a3803d025e50148f7414d82da0842074c0e91c7e120c1e88d4681d301dc7098ca5106a39941ee8de30b3617cc1df8c9501d2351c247849b1cce19543eb85ad15cd03a6074800d0006501465240e9842208cc11280e91a8e0f4471f814d091a393c22a81c0829b329441f87b707ba378c0748d47007a0f440a684a487a30f746f1803d194a20fc3db85490a8e0f248f183d11b2511565768c9481d301dc7098e650be60f746f18ca5106a2104200859b077e3254241848f1c7e393c22b8455095a03a46fe80330fae33b42d6806523c9329673283dd1bc62c4e2cd83cc8b0f014c3c143dd9b820f7471f85871cce399403b8e13192a1d1c39f85450e9a151c72786e71626126472d872109de1c4c65484cb194937061ee8e3f0b0e399c03b8e131cca1d1c39f85470916396c6c6c72109de1c4c63c4b1387ba38fc1088c950466089472781c115db12b428d8dfc8f4b17cc27783fa87bb39942c38e670b320f0c03b8e130be60efc1088c9504661524112854723c6121c6c98d470cae04bc23f84791cb60704474851b1192233c6fe88410fae1ed41ee800702a1161e2c384851c7d161e2c384911c9d161e1088c950466089426484ad1bfa146c24e81c08a3715242a5921a87a304bc0a840e98a96152464a84ad1bfa01dc70983bf01d1053623b8d8d1c7d01de2a485470a962b8c6c080771c7e05346a38487027a120c2448de308ea396c73385830b3e10440558d1700720f5441c88af1aea39920a6ce650a36345c01a8ae31b02026c2a48547078e01dc71f91e31b2604bc1e88de30826396c0fc80c30f4a1ecc0a643d18776146c68b80350a92151c1e380771c7e478c6c9812f280a0f4228dc5490a8e0f1c03b8e3f23c6364c0978e65082a378c2cd83d280ef146c68b8e65082a378c2cd8077249e351a03bcc950a96151c28d8d17082a02ac208857b15ce378c732859b0b0e1d4439f86451c5a0f1c10881bb19da15142a5815b009e4e5408080768a37084428d816d1a8d2b8e2a3854b0f6302d430284108a37) (ReplayFast.packedGroup 6 0xf248f186cb10ee2b9c244847b08b24ebc0d28b1690ef15242a383c923c61b2c43b88230f824f8c3ef88c3278a2c5c01886570b2e15142a4867f275e1b0c0cd84ea90ef208c3e085490a8e0f248f186cb27c61f7c46186570b2e173c22c847d0cfe1b3458b48758a92152c64347b9826204bc3dc87d30ce21b2a42ad18d08a9208e28d8df50c8610bc2cb92d304dd1ee62a48547025204c423a87d28f5304c469c46cb8a92152c3dc45f98262117c0a884610cfe1a040be86cb0dee4ada1fac5490a9632dc1fa8cb488ab00ec0a8442f8b6a16cc22a87d30cf2173c3d4845900b617e42b1856b255e324c20a842f093a2b9c43a88c911a221a43f18271000a1184277841915c111562e787a908b216d42d9867908aa2c5c36985630ad612242438ae7192600fc92447b99b160fd46aa47a98466089422a8147038616cc2da8b170cf2069c3a685cf0e7e1bbc3698b0688ab16d42d986790f522bd422a87c10f7200bc3e9813110a91f4e2a4854b1aca0fd46fb47b98f721ea42e7831108b11ee62e787d308b205b43dc47d38e7e1d342e786e908aa15142a48147244613aa22ac73f0a8a15243a685cf0fa650b43e985450a9211523e9c7a915ea16cc28d8df70fa631dc01d81310b6a19e42b1819b02a21ecc3da883b119e21d44118ae690eb158c2b58da48fa706ec3dc47a98f5231dc01d87d290ab068c2d985b50ac615ac731815119261ed424888cf1b4a2b9a3e9c56304e21f8441e87a90fa6158c39f85450a921d342e784eb0dd2208e24883d519251f4e63b85b30336488c28d93af1b151ea6119874d067616d42d985630b5a173c3dc819b03761f0401882710fc21e743d48d5b00f6013c14e828e8f8315242a58cd507ea330a3dcc4950b9e32523d4c5490a960fb233cc5490a96367c1fa8d568bf315242a58cfa8aa31f943cb44f39c4a1ee46fc445988b2352a258c59719b91166007859700b633e42a884f31aa2116469b8415082e34c46a2803f11e91166279800f0b2e016c67c8d3d0aa231dc6a88459077e228c457863d0c1212c43898d3108323512279c55109e517de2a3854b015610422a8c5f30bea34dc5718d2489e7003c2798d3f090a34c42cb91ab079913ce02d8cf9001e1d4439f8547096634c420c8d45082a34dc27786451a7a18f463a44b38b2e4aba258cce30fa511662a485470caa195c69f8d071a4d115e2a58e431c4238246fb863d084e318a216ce1909de390a0bfc17f16e90fe6389867887bf195433f417f994e143c656405b80b62b8c05ec0b9057d016e02d80bd001e165c01b88850fc220f424c83d51b9637a42f984830932126c0bf41f5884e05320c0cc1f05ca2eea0bfc3bf0fb21f8441e83d51bae37bc64986550fad04ce2568d9e823f0c8c6ac40bd9a6e02f400787510e7e152c69e84271a96191431e8c62817b34dc02d800f1a6a047c05e8d311a96152c2a483f51a46146c6608053005a11fc69f809d077e31dc2c885f3026622b46848d3c82671e0c22c87d6817b352c0078c77007216541ea8d29106d016e05c800f0a920894116853b0a96208c22b8d451a6e32cc1078d51077e02742c988551a6200e41ea8835107e20dc3f288410f3e1ea48b684a9099231dc02d84010bee17e40998d3507ea146c6918cc100a602f43c1920f00f609f40bf86c50d9e1b2c3e081b0826735446a28d310b2600e41ea88351082027405c8225045a083c264805b080217e42fb856d07fa0efc2a48547085a0604634859300720f5441a83df02661e0a0c0c453094d04ce0c0859300720f5441d888f118632cc2a4853b0a8e34fc1e491e31a4e04cc0fa86a10cfd07d6259887910ea1f3445381f50aa2145a02dcc770b2600e41ea883b118620d43c283bf1966152429d854709de13cc69f83c923c6349c32b939d0d8a1b2c3eb85f707f222a443b8b63096212cc02d83e296c715142a4854b1912143c5b14c778a92152c2da85b31a460fd469a48559aa2003c39f85450e9a21546a186e70d9a2d965b28b5f0a1e31f25b2c54718ed21562c984791a7e19545b28d350b6621525b2c5490a960fb42d6885590aa17cc6a5411f817208dc11285471a7a1ee469a851b023e33023dcc5470a96109c62f44579046115c3dc8cb916ca124c243873f0e9a1b9c65285471c7613bc63b4b6588ae208c3dc8cb9090e003c2498b650b261b3471d8655001e33b458b85b519d5047e08f8111150933b62d98ceb90aa17cc7294b658a8a151c72c8e4909de31cc2a48547099631a2576cb6515da396265cc00f1c3a33ac65c86cf1b4533ae39f874d0dd132e665284931c1932962a285490a8e31dc63e8c6f2682143c0b38b5e885f15242a585b50b66357c1fa8df2821b4c2c21740bd807207d408680bc8f831f0439b4c958e7e15142a4874d285921561df8d5310aa1f4a649c5490a9616d42d98c879ab20fd46e24b698caa495c4264b658d9e1b346d64b178a92152c6b383f51bf12bb63698db695cf15242a58d6d07ea380a459c5490a8e4a2222bce0f104602740078e6115ce1ee40078e610b261cfc3a68487092638f43738e4d0d9a2b841df85450a92151c2a58aed095a37ec1fa851b1ad233ac02985d5115a22cc3c1879d08ae4f6c03d4aed8a9231ba573cae10002001401c802d1bc233ac24384930a3638f47268dfb0caa12b49ee4ae18a92)) (q (ReplayFast.packedGroup 6 0x204225ac6a109692046124934d09a220429a3d37900e94d062d992d8a67f134461d532f8d460d1436c407d806201f298ec14104714c6e16382ed0ffe1f6c137530b88c613aa97bc03127c601543cc52d5832e0cf2911d22324ad4b4e2f98d32a59b137437752c980c60a5a722ce450fb14b0600e808ca57700c401b8e7aa4c714b493152b785aa0a52944c41721954a1e1db9394a4ef141c53b5269a77a1f728bbc5f50c1a22dc46087f10fc645dc13847ab8f56045a92bc5b9284d49563ff87db04e1493e120837511a94926441882aa48f098409152238fca4f82907c03724124fc2060c037018248263d18270a3f30e6c0e686f91c9d47a61f880f905ad47966558b1f193f133464f51e38b720174424827aa3b313ac23b84c6a39330e460683411609470e1af831aa37b455c83c863f20ed46ce035828ea357091c93451a5808a02328d1c061098d467e6408b0518f613446418c3918f62d742898dfca31f1c34340518d80de0a32738cc8109a231ea733c3af11be1b62732c06d09760fca731c79700f1398631f90ce9cb744a431f912a8b570c3c2d54e4f8d4605ec8da4e4d8ec6092426885569c7f216c46e4dfb849e37ea6cfc0131b3d38f626f931a9c5b133c8d74e138d3a0f5c2d54e0f8e7a1d2c34985e10dd10f963c283e49c1304548f048498fda21248d74e07848e13446fd4dfda47e47244434dfb8ed64b544434df38d9e452a37dc6fb23b9378e0b6831e9bc309fc9494dc18f4e506a062c6a30db103060628003018136c603292169b5f2e0c2ab41db83b60d9a6d2c0f105ad367e00d808c9b2701941f84d8d8b6a174a6c5c153001a030a6c1c12f22f936063a2873d27e934ce2ce8d329ad719749db4d69806e5092436c03710d917ee1df85fa9abf4e4c97b4d5ba4164e1a3e3c2490f8d355e01b941e87f316641fc4d558b2246ca6a9c59b27d9351e01d93ae83af110c0eb4d4584864db249ec243127934e601d82709a5b00e41ea4d298b22470a68cc4e72735345e1cf93d88d2f14d434b48e38ec6238a66ac29319a931be0c98c6e96c71afc5b14d0f807e39c2684c37326e1341e12192c89a0b09748ec4cfb8a564a1a443c76b110d33b607991a499d70874114812299c7101c07b843899bb1afc98e4cd58b4a1b8c9174cc38b7616f43aa4cb98f061f6413643318d460cc265bc0a9014a0b6a363c6c70e3932d66398a850886317a659c1dd0a0932b612b855a994f1d2c3a286732459329603683ee9943089c10f820e992b00740c89390992717f42084c878b860fc263bc069047131be142833c983f307c08a81131ced307e75d810f1e152dd62da827a96c74d1c0cb847b098924f62878552927724ec49e858c94170904125824714152d5e361934a89e7132c279486b911a21aa590c6290b192c5e28f840315cf4c142af821d0442141c3a287ee8863039422286170861098e131877f0ab92b8639e87450e4123d63bc91c491c3097c93d47c18d2a1bb233cc7510e7e192a322c243040517de12182048b2b090496644f38ec64cfa073c03b01cd115e70e8ae31b050f762a2854718e62d642898c7880b7089411685cf0bee16541ee84571a26016c0a38497041e173c02d8e4d03f2173c33c8e2488af1654242845709e6125c71e44f38b2a12742e7859508b204c424b85cf08b20f7422b8d1509e6069c6d744f3806a21b472e445787ea0f742ca8457095a142c2a48225045a13cc5ab849d041d13ce25685450a92151c634850f18d5115e1ee8595090a173c687805b08ae069c6d4445787ba173c2ca84851a1e016c0fc803502aa1ecc3ef888487bb165424283f5083213cc20a87510e7e15242a585cf0c8a0f747148e3d1c1e397431e8427095a322a1eec7c10ea21cfc2e7864507b615242a58457095a13bc62e83dd1c0d1f062a485470f8212b463447c18ea21cfc2e786450a8a151c7218e210c7a153c65044f38bee165420c8e4d082a38342428e3b09de0fd41ed841509e63832362c131234516562e787c108b212242fb85950d89235e434845e8d9712b49d1459587ea1d342e7873f0dde165446b8e53007e389436591ee91af1d4439f85450a92152c2e7864511ae1b4c6378c7d265e12b471048d78ea21cfc2e786450a9236a46d98da7095a18f46364879826204bc6c748778a92151c33284748f831f043624837834e069466646c58d8a17dc2a48547106e375c33284750252165c01d93a91bb6069c6ce48378d8a04c401d859707ea17dc6ed84ad0a921a54637934927511b162fb8ddb07ea173c22c84891bae12b46ed873f0a921d342e786ef1b3a1b4c63745f78d8a12442fb8de8904700ec8c782708bef1b142488dd30d8a12441fa85cf1046016c682941f19de372c2fb85f1199d208e1fa803b283d1f4e43988d68d8b173c36287c18b2a00f48de47b98ec649da365c83722da3462362c49508b119e63a8873f0a8a152c5908b5a8c77066c04645f9913e47a4401453b8792478c18d442f90921f821fac8230f8200c42cb82710d961f4c33c8ae70caa0f0441187c10062165c1fa842f0a76173c3ec87e10fbe1f6c43487b5107a230c8b688e10ba6175443a863b0d9a1b1458b84930bf2116233cc6cb0fa60f0441187c10062173c33c8459093a21d49f588e08cf3208c3e087b91ad619e2365c8230f8200c42a485470b9e) (ReplayFast.packedGroup 6 0x30224e2d485075a479461d8341181d269e4e28341134d479606a91e524670f1c1e1841ca3cb03546078c3b18fa05ec3b586492357524c043808b00e6177c1628c9506da4d0c8d5519fa2c65172738d45f1605384e28992e699631d4c3a8813f26390eb639e933b01aa0eb4655c3930589327e3a98751296a2dcc9194633857e17fc3194c2f84c203cc09143ad875a035415f82c5070252d40769246982f1da41d74b73816252d25a2d29505a10eb606a9493290a022c3a582bf058a17fc1c094b5004a03b41d68b45182e18cc091821f067a50dc1498e1316412d161d680d5058a0e541b694850116467a58fd2f510510eb6a42808b075a2c7c06a82bf058a0e049f38c9e963f51ec26894a0875b03541628381072a0db415f829f290a022c6558b1f16e652e45a291e518ae30bc6588e71075a4d7a8f2d48501aa0afc04582c507024f9c8f28c9f883e1074a55848b1cb518ce8f086330b8a0a5a5a2ccab163e327c5a291e5963e32aca3f933e993f39c4a5d4c9b89a22742626c3f3087131263b283ae968b32145af938718752c661b88b44961f47946248b0f1631312626884cf19352bce5798c4d18925274587c4cb161d31365798cab193e2c7a579cc4d189252742658af305c62b4a624c4d1099e3122626ccab163e133462654178fca505aa63c0f3087152eea5d8c569ccf1d9473354c585c6091c1208aaca987422431f9086a76b0b2492b4d558b66355245dc0311175305e60b8b1f15ca0d0c57c4c17982e4ed23ccc0310f3209b29a5cec926963aa2a60d0892696413aa5fc06b28e552f623384c29cb7396c321864122915296a528c3919020d1c58254bb99562dcc9c38cb0a973093c121824915615296a5094a5068a0d0461d54b798de4d6a801cfd70592400aa5ac5ff056d354e75d90c9225244ac6a993e2a967068c7c254b184c2193aa57ccdd268552b62d29444a957169ca2254a980264a5aa51c5c307d92c7ea518b1ea94f17fc15e54a597fe0b8c5d94b7396e62d42a51cafb05c62b62a50caef05c62b3aa4fc06f190d527658c8af705c62b52a4dd12b21924d2e2ce92aea6874d0c9a54c0982fa05ec6045499872a1a249135427a566509aa4bc4eb28bb1d2c263945d079248b2a4ac2bf058a0e1c15b546f8cce51baa49c269057d5246a3f8c3a989b2fa41718c4ca8f751ec61b4c4998922f92a47c9dd13a6132c4e5547ba8f631eaa46c7650ed23202a45cb5d29130b8c597548789962f4aa42c0d50241520e2658c32a9032f6c1718c80a8ff0b8c5ed4b7396720b8c5b951e18ea61d143a8873d198651142b98632982b1a8c60a459b8b364782a3ec7450e961624339846d005151ce3a987450ea21cf4a394cab9956314c1718beea8f70b8c5eb4c4999360b8c62454798ea61d44a3bc0a7014a08e2a3ac06907e151ce90f8290a5cb0874972438585fa0e14a38c227067551be97f84a4992b188c31281211b261d2c9168c9528ba4dd410f812296af13445ab546d8a4a1402a35c4d1068e4e1a929c21f24a5456e8ad938c8ff309dc17887f8a7bf188c312874b099e243448593df150551a69ef8bd296af188c312874b09922d5ca1c89d313a2519e232922c8ff30b443fc83568df714f437d893ca6bb1d2ca1b833b289648b41788925120a3424289935ca8c3079ca3054658a1e073c47b546380e606ca9ecc51327b23512a30c5252399517e2208afea8bb119426353b7868a0d1c6014cb38706076e18281da9707149c659433186624eda4cdc345170524ce499834513354c8e134826704d64c8aa2dc74b18de46b40cb8c8725fe131aa2cc073035d515e3a2874b060219cc23e831aa8ab16ec2f4526384ba498aa29c6230c4a1d2ca12818d09b64acc262922d003e0fc2a28c16d038950ee12684430aad4f7ea1d922ca5bf0c1496f419386760ce40c9828c82bf034c29b8121024633ac0af820f00864dd2929c22f02452e0e12493df170613443b19252a89f1194261544d85220a52404c4e30d2a4dda198c4d1049214f4351817b073a1d842898553113222543de880f273222940d88331269a1bd40a4802f05f6014c03c879d1011512e133826b067151263a2873d0a6a1c92a23cd0906e6073444d54458b761792a21c6950dd52c863168b20a84b136ca12543b89ae50eaa20c30506cd38f63439376996711a46594d059c7a364c6824071850201c2a1fc27f06020ce2a1ec58d031a0f241e284c6a8671cf43a59432a8771194a1cc4c3097e06541f852b387920f1425f4811a566204297fc26b079219c42c652e9a5fe09fc46252539022494c97480c4871f0e3c1d9543786020ceaa1ac041012150ce34386e8a8630c04951542f8e7a1d2c34386eaa8571674138542984d2099c6d25427a2c61312a12c4652401508e07f8238a80b090c51245fb8bf60b42475c8eb04054fd60be91aaa7e31be41ac53ed8a6e108a973d2e72719381e1a38e06a7c34f8427553eb88f2131a9f0c46327d14f7e26893dd8ec6155a1c6c2fd23590cfe0cb833e84ab0e3412a52b3a566494a9edc249048a28f29ecd1db0aa54f16185831aa77b019421c53b782f61d8492993450c861efc46e80c4a75f147c2ac53a9843a14129c8c74b0e7a1ba260bc3470682305a9c3c51306ea37f29bcc52d0ab14dc613f8296a6db05ec19852738ed649cc443536b8ec6)))) (q (q (q (ReplayFast.packedGroup 6 0x1d1450781db153a02545f34305860a0c523dfc6a30686399a04acc510e7a298404a84c926f102569ff824517fe30f4351817b0eb21b643df809494c30eb41708a61240a2b32530c2e1068e09145ee8bb314ea2cba48fc3ad142a2a8448f85df066216ec2e783ad0e962984a258aa712fb1cf43a59437043e25f43274a618c421d1450781db153a29845384a9d8e8a1cf41ca92c494c3091c9a593df151a296453a8a268f7f09dc46e82950f7e518a507c021137e291414a491f8c4a18842ef85bb075a1d143a58a7d143a24845298a91123e0e64123922d03b6150c0759499145e2aac1ba875f153a29843c98829075e283c5084a6182ea05eca1b8a60953b073c0e68a9c94bf0e546c04991828e0c7a4bec68b28ad24261c994a703b50cc62dd83ad0e960cc46378991148a24244be85df0c42295c275934318a2297c96f83c3141d297e3a28347063a26ec0ed4909875a1d2c1988c6f148a26442dd897d0bbe188452b8a5f142a0eb43a28347063a24240ed4a5f875a1d1450e892103b60c724bec3ad0e960cc44be8a0e948b01040464a0fa89603345074991866226442758a4514af16ec2ef86210c4a516a522c331132213ac8d682fd0e96065ca2583ad12fa478431493f3057a0e4c1329479141f0364a5b49918b760eb45ec86350bbe18947f28991193d0cc61d68ac90992291450d8a0f06624edc1a38e8e86632f341984a4589d616ec2ef8625148a0a546cf80411b260234010801f233d29163128267293e52fca4b43318b76173c1d68a1b152e0cc42f2469794ae291452f43318e8a1cf430a80db0d2e0cc2564c5bb075a2f6431a85df0c4a45544c88c9f18a246ac577834305c22b224c8c6250bbe16ec3a58c5726862d5c95994391322519a8aac3ad17b23f94508d15514224d2e1a3834514ad455653e8a1d068229827f2c6250bbe18d42dd83ad1516327c5ab8c56993f1d148448d330be617d48348fe50156324c9f382b9193d3a3e1a28a5717630b945d84ad784824e1c73386a314b9237e3b28c4911be2b5a4e0cc4b245926464e082e11321354e48b89192459312e4c182e1137528863b2876114f50cc65078a21189629ec5128a57066229fa5dbc2e1176d29161718a4498972aa417193871459076e1c981db05792aa652a82e31551076e13493f303b616325f3cacf17930b845774acd8c4a1d2c4c1897f28d117e616485f8954f24349164a9d94da4d7c54e4aa1979a29461d68aa6944329245288a21148a2954a628a758d460dd47334a4d954229d45264a97959a2a5a550caa105ca0b846254acd959a0b9c9a54aa197920b9c5f34a979d1e2a8253aca7505c62a5a62bc5bb075a2f642ef920318a6315c6a98c3705c22f5a6a9cd5305c2514ca414d53a8a6521a62bc6250e964d0c9598c572871332e57b82e115a9315e49a946698a7285454384cb28a62a0a628cc3b17e70b845ed4bed97de0b846294afb95f60b8456c4bd9954e2f366658bd8959b31441708bec954f2a2453882e31495286e50d8aa718ae0b845f94aa7a2aa2f3250dcd53154d283e50d8acd14260b8c507534b85ca2f2a57cc24f28092b5e36c80c514b71a8452d4a1b95f2286c1708ad6a677149423a84a4a63b285458282e5159d4b7e96f8a149d1f293c1718a789aa7455453e4be9899a2fa25f2c4d1099e2f9254ac19b15292b7675d94b320e50c7656e819b268613ac1d6831d053a0b142ef838b183e354a18ecadd03364d0c27583ad063a0ae41c5829d0c6a177c6a9933b022a3b2498e8e8ea67744ac7fc931d8bea34ca6a9c90b1aa50c7656e819b268613ac1d682bd015252d418e829c994f2f5c1708a86863b1cf41d982bd04d2177c18e92df1aa50c761e1922d0d160c14653848706394b7e9a581152935354e3a28a8b14e2289c543890d068e4e1c91694991519327e96f9224989b0c0433948e38c86238a56ec29d15ba1d4c3a287510e7a330c8f082c5057e0e049f394b5003602b46264add95ba066c9a184eb075a327c72d8d53151204549a54c9f993e0e2ca22819b268613ac1d686f1263a52441a38bc705ca29c264fcc9f05394c765448bd997b20b8461c4c9fa88a0af405494b50e7a52b40cd934309d60ecc0cd86f1062e0bf4a524adda9560a72557caa31556144c51743ad875a0346068815f04d227161c982ba82bf0344129853702be0f0c21143ad875a4a84a4283ad0e96271406a864924a60a4c19e49c5a90a022c080873d138a4c7499d80d524a60b1415f836d07020a7c64f93e7296a08ec20e841f012e142c24b849906360bc45838aaf15ba07341ab88210f92081410180352775517e3f0826c955f2ac41a18aae95bb2ba41a18adca8bb24cc1a1892ca63b2714a42808128e60eb43128c870c6a022c080931d01aa1924a499253058a173c2ef949728ba0db49a190891dee3eb482e80370b3a030402e85b904e21f643ee87e5100209f417786a30482399a9afc38125bd4c760458b06a5cf4d0c83949c58e7a4cec4e24c95806e3b5a4e2c9c5192a46ae1a2834717fd32564e29485075a022c06a9493192a0f0c2bb8b5701021894643808b24a6525ca604c95a90a0eb44e280d5292618d40808c9505de1ffc3ed91ab0c9147963ac8c54a35702043128c870116177c9298b57292e3bdc92c9088992b035432487652926021c2ef91ab192a) (ReplayFast.packedGroup 6 0x144c29e875d073e1be441088191036227447288ab0d8e154a012c0951956031449482c506da0e0415f829f0c66189418e85ff056e4f9c39e91c503360eb430a874b07321d7c02c8a670df200945158a4f151e4afc2a180eb103e206c3fd88ab05a21a8c13b929314b900960128cab0e8a0cbc28585130a1a4c3c514432f8e7a47146558af90df21d7c1cc86250c460afc2ff82c506da524c0cd86150e960cbc9998649083e1634a298c530b9e1494a1888df240e289c65a86c90df50cbe37c875f0a7a2be40c2c555112a225c4509399118e20c438e86c9110d01663af8399154628bc3fe8a53155e29b429e8af9257e073407586f91042207c40c881b113a1f2468b87fb11ca22ac2a9864502560b4438e85b7065e12bc02c8653030a1ab218ec73d018a47141d686150e9628c418e8aa514fe29545498a6f0486073429e839901d60d5c41488870686298c94987f925450d5e30a874b0fee20643c982d106ae09dc195929314c518ce04a82bf0bfe0b141c082b7004a2dcc9f3829f06da24a465594930e7a03148e283ad0e8a286c54b8a2115522be44be86f90c66266434b8bcd14ee29ec512835d0a1e300441086410f1518ce04a86328d2f1a5c4e18b208d2f1cf48e2874b2862509434b8ac9149a1a8c1a185cf0996399a4e1c3d708392666292850692fb291c53540c5818a025465540c5812a24a4062497b888630c2494c395058903160628095058a0e0452893332926188c31082bf296a0094494858c92633bcc0878e9a92530eb404a8a510c420afc15b801b1b3e0a544be9472902309a415d480d806e09b23feca9117c20b84621431d95422aaa062c73d03b603120f8c05d04f905de2218bd0818b05dc0628ccb02ee03145118a510c4a2fcc4e18bf5075a025462b86210c2a1d2c12281f1183a2d34620839b039a1be42a18e4f17da31bc18e829d295202320f8c24517e60e641a382e1166a2efc5ef8375039a1be42a188d5105e20a410d817b25ea2ed2062c09514a2270c0bb8c570c4a18d43b194b9018a2b6c0f882e115e22ac4574893108864b2a0f8caad12522b2c56885130c3a110c2aa40c5a972270c3b1809514a205dc62b86250c6a134453487fd018a0d140f88649063b1d2c6378a510c4202541d694a914ae023418e41f1967e266460140c594a218d4a5c897b09a2189430a80c50c9218942e78a5703e103161cf84d10ec614f40628b43167e2d2437c86a323ba50ea062c4d10ec6300c44c889511b2266440680c51836173c22188109333266430e8bf892f72cb44bd8c5117751ff629e86250c2a1d2c6228c2316a62f3c072844328760e6c0e687c7112a313c3fb879302f61ff496a8277168929a6268834705c229cc9c38b2b16620dc45344a7396762f145f1836f14d3110c7034a2398aa0b845f847fd980a0b845dc41779386294431283ad0c2a1d2c64f817714f228645278aa5145629a45478a0b068e288c5fb81cd0df2150c0758b1f11a905de64f89c314a2189404a83ad297228543b1863509a22a3457e8a9d144a29241778a7314ca300c289839f0ffa03ac0e686f9112a23dc0939207103220340bb917d1a112a7626883471bfa142c20f8a75a7ce0afa4e1ca510c6a0eb455194b914ea2bec5538aa10eba144c64f8993153a154a4c9c9c305c2264c30e8bc29387270c30e8c20993f025462b4c5ba5ea225262bc3810589314630e8c038eb213448c14a47948e2992600d2bf103223949c6850b0a2249da57eca23144a0dcc532480d901a20649a682c9257d22968ad92be8d2f229434b409594a202543244adb95b60b8457e4bf797ea29e45478aa514ba29a412385430d460dc49cc882918912fd63b291e497e703940718bde97db30041708bb495472fb45514beba84e4d0a5f3c50717d52f3653b81cf1449288e1b8837514452ede3218641229d2ec626f81c296a3091c11e8a2494a32d445284b5786620b845fa4b518e7a076c5e64a518e7a076c5284b4fa0ee1b3483d4b39a0e644b4367912895af0e041b44acd853e0b42554caa914fd2b2614e829700c651ca452c8a505ce2eda408c76310212a9e5a882e116711eae3d5855495432fdc1708c5a953b2fcc99f49c18e8a526452f922c83e330dc6188c330ec61a840f8943a914b2ec460140958e7a02540edc38b0765025604a83ad0e962a842ef862103b64a4ca18818b28964a8c48f8293245a4fcc15e8393072a0c340e281bf099208ec12e8c4b0e96512c9168d53124223ec3b1935c83b702540ed873d24c5076e550809503361d1455381db072a1a6c91341db9542177c54e81db187618943a28615187a1d646258c3717fe26dc618853d28760e74351922d112a22949cc86f718324d7c61a41db953a2a842ef874503b652641ca82bd04d227020edc0950e7a498c0ed47bf9c7e1b520edc5bb012a2a842ef8a9d17e60b840cd85cf17ba312c0ed8b2f0f7e2a9e2648c568f7f092c1ba87bf17652a761d68a711542177c04a83ad0e8a29d454e9499072a0af41348aa6953b177c0cd83ad0e7a498c2e78c53151a2a7406d8a26953b0dd456b834314b129d61d68a8a94c30e049e24a0f969e0b94596491f8e8a1d2c1c0890985fa51c41b3433198b20b945e741db8e8a242204ac3310e962a842ef891f012a512c4be89c0812b247c55086210bbe0cc42dd85cf075a)) (q (ReplayFast.packedGroup 6 0x145c1f0864103a10f862c7803f179a47f441a883f10821f8c3c28e4107c22f3c44f8d48979f15e42bb85430a7e010c09e8029012e0ff470b80ab2342346a1f0c5430a82013c03283e11c012f361ea925d0a7e150432a845a8cc7150c29e844b0cc60f32435c53f0a821954431886b08b5218e29f853d10c52f2e0558028978b029ca3b919d0236291243dc0a90051214e29f85410caa214c8f748638e261452429d25d08b5145e9588ded1b6a214c6a785430a8214f428b8e571cd2069c26a887b10c6219e320844887f7150c29f85f307f51e7e22580790f3e219a28bc53f0a7a2f1423c848b0a2e347a5e2ce690a8614fc20a84791c36391c2f983fb177345a45dc4bc38b3a34e228bce5f1c8e07e45dc886b0a2d2ee629f854102621172445c8411115214e73492b11bda2ee470d85430a7e17cc1fd885322e22f0c445853d0932121c72f8e470a2a213438c8d97061a370a5e1c5430a7e21041fd85f31cd12f0609e8028977f14f42a18c6097771dec2ac4bb9a56237b473485430a7a105468f8bb50c82044c2274bb5a842219a5a2c5430a7a47f4331844a854b218c3ee41d18a8614f45a240a18fe2028415281d10f05197632e82f8880317cc2004b95805a01e25c2c4e1163d0bd619182f504d92e0e127927297031a7c3a5833316f309dc16e4b5380de2d4a5b9d3830ab52d5e12e855a872f0e5c3944b538b960fc25a8c6bb09892d361e4846724852d2e2bd85730bd5226e2d093a08cdb073444d92be8cd319b43348754969322143ee880105d52d168fe866308912d0e90b85bf28ea01bc8c04b3fa4aa0baa41cc5c1051d198e43188388cc3198c3308754967705740b79242966f1dd43c34b3586ea1912599cdad1b5608e2598c6b10d5e1632596c18b04ba1ad492081c306224dda595c6a1099e1b62593c6b51bc112d60be84cf09692c7e35984c495f707645c08a3f05c22e5256dc0db0a662b6a57cccc30bc92bc656485ec9467170414a41d983b20b9c1718a3283b32de41728a3482c74bb416e86312945055e0b18157074e490c11c81d925712ba69c980292486018c16e4ae584ce0b7a038c08300e12b6e1c9816504252b5e0418ad18b12162c9c5802895970f1c1e1841a95930a542e085e4958b16fc2f24aaf8afa51d2556c08f00be019421e406987e601a43f74aab868236e2553c69b0a6a1ca2551c7450e72192a550c147246d2a762ec85df23a9016e02d800e952709742748a918eee193a326c7750c99269e09893aa82ab043c4d38074829f0554002814e951f16fc2f44a7f8be64ec253ec0b527ce4d64014428d85aa0a3253dc7670eba3162512cba9175a144459340e78b42039a156c2ad144929de1228b5094e71adca27438f8ee60e3a537c6b9286d29b635c943e94d70d149b64a698e062e0a532c7051965298e35b942494c31afc96a4a5f8b964632086c5430219295e98b931082f305ec0bc4a5580ca468a529c7630aa5294600a801d0121293e0328090949b16ec2d385e8949311044ea4a4780ca321a146c063051928be1138504911b14544468838944b078c56b4a2390c222e43074a2197222e8c1a18b84941f2e445d18347158127d67388b0493b701748e549c384d20af24d3c79104d925064a089f5099a280a2e2c597229d0a362e2828c93331e140fa49939186263632a868092fb2dec5c882e3174125165d18b9f09962e723c5c78b05a124d65d18b9f09a22b02499c053117523ae06a892891bf00f48c9483186822d0240fcc81068630323fed3eb09d51fe612383470d42399a364c343068e2b920c2c6c9030919160e7850f0c891a5e61b869718711e2e4ed8c9b12691cbe2cb920e8e3f1a8460a46fb898a4d0a364d45d068e24ca363cc0d0882301a356c247035d1a5e2208c308ca71a3c37446338e5e0d722fbc0d5083916de23384ea895f1be40e684ae8a0f1d140ef8cb106d512be475871e875b03549234359854e0e0415e4357872a1d1439e872314be1a2490543319a0e2b1495f432f81aa0b12168c4c917d506164d389448303298418f417787020c2a062c089053902dea12943c812b089c11780b722bd01665ab82e70661009606280950ea61d4439e82c5057e0e042ff82b716e602b4012825d0472062ca5f8295036e193a012c095057e17fc1628381056e2dcc9f3829f06da24a40628cab0e7a47141d686150e96009402c8177030218d431283570eb206141cd86f9065e2d345f98bcb18824afc2a1881f10361fec45582d10d4609dc9498bec865f1d64312873d238a1d1429e832f112a0d6428585130a1a141c5a54359849a25ec2aa432f8df21d6430a874b10324e6495f83590d460bc49518b3e830b1cf48e28c1883032a5c507851303024afc0e68821113a1f2468381130bed05de39e80c5238a0eb43a2861507320b8412582e70ebe0cbc312835702ee2cd45df8bdf257e1be42a18819103620a447288ab18921b2438e850b0a222f9a0bbc62504961d1430a8bbd095e05dc0c244af8a16144c286930f1665061637c853d0ebe06121abcaa3154e4be44c98d06865f0b9c1708a97131a2cdc5e0861d257e07342898d07063b208408987c90bed016639e80c5238a30f41708bdc804b025415f829f058a0e041b68929018a32ac39e91c5075a18543198625063a00945128a79149229f45328243257e) (ReplayFast.packedGroup 6 0xbd60618d91277e38e41158e4b058636fc0fd81310076054c3d987df27110b0e0618d91277e08ac187830d094508ae9588057083234442098e51195a382a061cbf1018608ac958805708320b0a115c2f5045600dc688422b97e236fc0618d7906a232f41188749046a1d04111822b0e4e2ccc06d8b3c85eb088c5f88dbf018635e41a88cbd046208d411582f481872fc46df92b100ae0e8c1d393e71c16030c01b8d111ca2167413787dd115e1064725871922fd030e1d383a327ce382c72885f317e236fc2ce940b04ea392c3f087dd0f4e22bc06191751ca9030e2ce92b100ae1064688809d1826030c6a04cad987e388a5f8ccbd044608ac118823517e22ccc19183131caa1684958805704de1f64093917d026a121c71c4bf1995a350401d8e51057e04bc5f84cad9a8200ec9588057197a0ae46bc8e51059250ac3ec87f11006105470542f585ea2cca061c09d0be6496494187e10f4e030c1b984891ad638e25f8c2b91a220e9c1d193e71c1632f41188235044608ac599832317e209e259ec3231679327e2a492da993715f42ba85ea992f036c655431d8a26341c0e6831d1a11323e3bd864a991b03c41d64c8b87020aea644c65502624eca62cc1e108d6140a5e0c043178131561ce817b0f99314e3bc83b298a31df41d947058886341a29cc70528810e5e29c8396987f167461f465d826a1972627c13522f21972623c59704dd311609a93d49887178c3244c418bb617842c647a38b0215e42f240bb806e09d43d180ba987f00dc9e64c2d8af615cc2f24ae584d22b92611c3a70ef6189c3aa4c218d6a0cea60ec2ff066d306e96e820c97cf48b432340bd89c61bb202bcde50b3a2f9c15e80bd1a0237c46c38d710bea015c65e8d9b064609bc3ec83130fe2049c6f582a3001a45f205ecbe70179304e01a81f7018530162ce8cf524b12fe692c80371b821f825f8c5f324b200dc69987e105ca37025f3cde5074e0e8c9f38dc70be6373c6994be38eea192a5e5c6e324dd2efe123824b14312dce11b8545044a152c091939496cf048c3259394962733bca0f409b8cf2026c2a2854b1c5203549ca4b0b8a92152c1f4409b883e345401b8ae31afa3974714859d24b2026c2a2854b0fc21f743d388af017e46ec08093969117109c2568c5c8eff1684708898c8e631954230472d83c20512291ce4504e1148652f80fd16a510d62898243240d0f8634886850b1907461f081d087d316fc1f642198ab608742428b1283a30fa42a1853f18be1dfc10c8435043a09742908b1308c60742290c51f0efd10d63bf851f0ab508661f485430efe148c5aa41d18efe14842b083e903a219d4398854304321cb42a08c3f191e2c2c1ba851d0ab2222c3bd8347086a322a291c523195914863b885210ab12c4e28287390ab12c360f28bf895cf01045e549cd84a207024c7d2fb0e391dfe5df83e995ce0fa42929304886b190438d8c4887d314fc29e8c730a7e150463484d703a21a74573853f139a1cec95984350e7a14b45b9855b080a08841f4858c8e6b14b4331c2610ab510d65738b130ee21ddc0e886630cea199c21a877f0992135c39d87350a7e086439685411932311c64b898f1a5e150429f8c4716ce2c32331c43517c6198a5b3c3432546304a4c7c53f0a820db41ba837116ce263c6164be395ce2c4c0e886650e762fc2589cb13086b07443328ae70e7a1ce42018437086a1fba5dacbe708792b9e5da852515cd2ed66028b1295cf14f45738c0517692b9e5f1840308c62b9a60ac40326052f8e5f18c058a5a301426b8558980b2c5c3314b0d8a7e1504623834716193006201841a97db16fc9e443e98c5a0fa421e41d187c207445f693af07c207445f68c010e7614748eb821f0ab530062a1854118ba2fb458b81d097f307840144bed8a8614f45f68c6097ef1c1c237858d08121402237c46f0d6e50e25f6c1d117da118c5f14bf38e7a1894375944497db074420181d10a4a2b9a21ac229086a14220e8cb130a8214fc6348bed07c207445f8c4c3043e2fc25f6c3e10e764de20e8cb1307c207445f9852d0ab2156c39d873d043e0f242a1853f0a8231a462f89cd08ca13143f783e917d92fd6359937697e70f841108bf18a5a156a5f6c4050b192f9e11784c697c7150429e8c6a979f10dc21c874525e52b9e28085030e8a4c020f3c1e7254d0f861f0853f0a7a31cc1f085430a7a31845e78ae717c61fbc21b8229096e14942814be3979e2b9c3a2846328d92b9e2a0853d18d60f8629684d70cc62f3c57384d707c11c1e38187070b192f8631287ee97bf168438b898c979f15042a18bcf080631745e7840309ae2efa5e7c66309ae2c4a5e6c0f308792ed629f8c72968b51142f285bf08792c4e29f853d18e5288e2de86b70b19234e3b7864a9117150c2a0853d191a322442fc7770ab1145e1fd888b10c5112e67e884a83a30f5c0e844498a7e14f4295853318e5074622481d10a8614f46f3844b0a2e217c433451790820fec20b8dc8889707446f38d030226150c29e8bb5089511260e885171bce377c38985430a7a190451184488cc714fc2a08c6887c3150c2a08c5c83a3145c0e888d3107e0f843f1866319e200fc4298cdf0906227c65f48d38b1e234c5898cf087c320ec44783e119e2218c67443e18b1e0f82331c11516890f8608a866283a3))) (q (q (ReplayFast.packedGroup 6 0x2724a63890c925f1d0c39c86ea83e316e40f848138e861c8a3e3c3a918951c161e283c70ee50aee06a82ba89bf189c64742c192b228044b0425584aa4d5c4dd425593760b0426f870504aa254a382c90d0e0a4cf44ae89491026255422283b712b6266c594895e8e0b4cf4697892689bf26ec16084df0a134cf44a644df93764ba41608949267a26ea160c9bb159624342858ba909be14249638813078a0f241db82c113de26d44d48a0501ca0e6c0e693e9071a110c4fd8a090ece1f1a160c8130582267c974896e85831c141db838b0582268c9748970858308fc2218d070662225c14f87c5058224b605c87268e0b4b1c4cb92e912cd142626f92c7121a08fc2858813078e0f241ce817b07160edc382892d135a26c42a180e50886341c44a87930396073c4d785090e72076a496c17b073a08fc2858813039a0dcc49689e70eba24bc47b810327b124be26884cd13da2e3c4f0492d839a05ec1ce823f0a8603943c9821b0f86208439392bf01720a7c15d4705871608fc4f789b5140a150c07281cd18aa22848f88c511411137e486881309be0394697893889bf204c26f92c7121a08fc28587051a5e251c496892f0df20dcc0e6838b076e0e341d9893f12861cec62d91f08e0b204c26f92c70e0a0734697892e89bf0f141e4853d0a82150c4f3893913c2137c512470590262f9c4508d2f1272251c1db8705127d2f9e1ce823f0f9a05d40c185890aee16142bf83c5079234bc49d84c70e76076a5d6c3c7079226ac0f389ce97570dec8fb4ba9871e26ea489c8a90d461a8448093e912252e3e26c8974971b0f0c1e48b8b82e21282500ca0114092cb61e183c90d2a127a594c77903b52c8e4a693e912ad22961b988a49403143c50049fd8c3a341a4acc9590a22144c4fe495992b614344ac4a25831a13024bac6b3256525ce14f8330904f0bf418b48138c620f141e380fd087d1ffe1e283c70c4a10fa3b9c625086d14860ee931689eb15c42be85d717cd13861248c03102629aa1c6c38b18a10c768ae931485eb470c18f40b7871a25cc32582f5071a18d41638065016e024c048810105da1ffc3ed802b04d902de1c6876f0ef60bd44ba852124ce0a7c270915d032e36fc4b9929b2726146c03283c51b56023c02084db23ae130c22982c506da02dc5c68bad17521be40ea835d1042209c27a8773144902de03283c505ea0e344b9939312ea1484270915d1b7e499c6d5808f0082172c162819709b60aac05b91d7053e4a6c5a9864906da0114021876f0b4a1fbc25483f70a1614dc18d82f1174a2c8c44a8a3717120c745924b23903222049f88b2309ee2e2a4bac2f5071a13840329315190e48e41f8822f0126171c4ba84db098525d61c682f509c248e40328c87044208bc049808f008612dc0e145aba652493a270d2ed262a486a1c6c2f50b5636c4932931524c216fc9e485ed235a0bfc43d82f1071a0b14655892906da0e2c674809309c22cb46e38975147e2e3c5d58b29175e187418e4ce98b560bd46d89265262a49842df93c90bda46b417f887b058a0db44948cab071a0a7c6748ba1173e2e245928ba5114a32fe32083308b570bd465f809301e2058c0328c8722ba065c5a9926501220114a1a85ab235932fe17a8065078a373c98a80fd24ca099c97685cb22ba32fc6df8dab2546023c02080450b570aac68a85ab0589373e17a806516a6321c0788d2f1b932e846e3cb9105ce28da6d5c3a704b202148b980b11b564a8a643d315190e0b7262bc2fd18410bd603282f5011e010462b82f500ca023c0208045057e2e9e9f3841c85eb0bd40328ba7286a370e1c582c49b834e1c5924dbf8b8e1afc9e442f585ea25f25d3c25924fa2e9a6dcc44117352e9e90d84db04b206349cd42f585ea1922523c4db24010bd6523851b00ca0f142f685bf1b622d2c4b993c90bd603cc68085790b4a192c3a082f5286a046c5739173026e050418d42f581e6048c12c82f501212a462e386b3279113fe27f84a6948f291c8e9897c948f1dd432589738c4a291a17acc5705e925a61308a9092c725cc4b182e312d128ee51d8b9305ce2e9a52bc52514ad36d6268817b068a4d126d6d477284536ae0a080289b3737f451e4c8b854e322a6c8c3930425361e7c281131dad360639c8672914b1d7428988a49afb050c8ca4d7984421cf416d4ac38a5a128255fca0d157e0b9c5614a7da7ce0e0453e4d718d6652f26b5c74b0e7a1bba207c0f7081d354e3ed856927dd353e6a786431cc1353e866864121bd35266f991488ee709440ab81c28e031dcc380487b84d201941e2804110f5350616485f516ea00241514cb18b0632c2697c38b26fd347e32b82fa9a2b0f1413385cb1a2a457268dd33b0951345e3138024833b0b1405482bc825706740958454881f103c3f74d1594de1632688c113006e02749dd4d0381e20b72680c0f317c133f60c686b309c2130a678c0c924a533a63bb84dd2961337e12693dc999713945ab4cbf831646ca659d251029d0cfe35f833e99630aac4784cad83564fea609c05327952fc62ee8b30973315f42ba85e4967b1ad4949474982f650245354727839a0dcc10243518c4a0fac21e42f58026010494b42c394860b9c5cc422b8b3a0b2432091768187030c6c893bf1c7208ac72582c31b7e0bd46a083111caa2f7c2d08cd311a1) (ReplayFast.packedGroup 6 0x1dd44b285778bc61a5437441d38a4e03741e283c703a623f42bb8587923e10fa0e9c1d3130615de07582e313d5149e4bb80e301d624040e9899e8853098c49289670851148635a833c8a131e4c3e181fe89e71d742a9437b93760dec6298050886b0b8c4c14429878e0f2448a81e712090f0e1cf85888773206468482f1063508463a584c680a3084402843b5921a110c22389c90e0a276218cc76312790a861cd839f12f108461e183c70a6a106a028c3c3079201440b6821109ca2b0a108c05113a625b44ef82a1063208440b6824f0eba098c4ee89cb076a154c44c889511b220641dc8dfd06862674167827f25de26ac915829f05e24fc21dcc36d12c20c7c33a84f286330ea40b6831912910ed628585130b0a254a18cc0210afe0964045917b28990b3e1c082fd06290a86028825b9376096c1d8838b137509ee04592308423136c4f642038a4e14820a9c5410a7e27c2028c05102a6274a0e9c3c5078e531a0c2c347249d05e6173890c82a714b45654051926e277c02884a102a6061412a89bb04c6144c3ae82430aa6225440c81eb0a7a0ee40e989ff13120e7c10181470296084462d89af06e6342495f81cd086a195c150817907161e4c9b280e3122908461bd821113421384178831884230dec17e83188407098c289875d0486154c44b87c511321ef41e283c9040626bc13d81b1042205ec2bb427b86f60d1441389a084070dcc91a41d384c6144c3ae82430aa6225c3e283c3078e0f2429284a7262e14040a381cb043a1ce41da8202830b098c289875d0486154c44b87c507860f1c1e49387068e27fc0f3852513662a84253415382a60db43ae82630486073c9ec80b92465054e4c882630a261d741218553112e1f1459a864504aa26ec1b68153132a4d9449082e5071a281a0a9c2630a261d74121855311321ef40a9899d02f60d140d841538eba144c0e782630486154c44b87c5166a095432286f713760db40a9820111321ef41e283c906424fa41c6818502fa043c0d7418593ee0b944b8415382a64d94628891c82a7098c3ae8553113a14f41e283c926ca23f41cf86191225014625083c3079201440e9892680a312841e183c900a2074c4af40518492277c3ae84a10a9a14f413183c3078a0f1c1e480510f761ef443988991c9a154c28584a702e224ec4ac81e7262e14045e7894f044e1d0c4aa9399098e10a425a895680a3277c25083c3078a0f2402893e902a6074c2a6826312ae05f49a2807309d605520a9c34704aa26ec99e815326aa23ea0a9c94b07163144172895c80a301441a2850903090146124875d04c60f0c1e48153094e142c2a9889911b201446da85371299054e131814702e206c40bd894c80a309243ae853d04c60ee41e183c9101e01440a982cf02f61a8c535932f269a06c436b812f0b2616d40298147005e466425387af0a161f9409387d70aa62dd413d88950c364e62167c3c3079225340e9c1710a6e129a0a9c6590cee1b5a028c80f04c6092402881b102f62672028c26304921d7429e83c30792051c01784a70a16154c44a88a100a204b40a987af024e074c4e781d5133a09ee3518a6b1a3e1b5a0e9c3b9078e0f240f38527129e25340e9858726990146440850b005e098c1e383c92432273c0f38527129e24ec4a693990db229ac62a934d059e16bc097805104f6054c3da87ec8943098c2508aca92e30f141e4897727d2261a49dc3c507921a843518b22876b0db41da45898c3e4ad22c2c0db1b2115de4f893e913411286246893e886b098c21a92070492249a131c3c3078a0f1c1e484c9135a098c9f492b3098225d44f6873b0e86087c2ae8501093e12842bb869b06260b044d192b120a115de1e484c9135a0f0c5c543118eee1572131c263079213244d6897084c726b42648b8d135a13245c78be713e6098c4dd85850afe15dc2c4893b07860f1c1e48957093e128459689f90d360c4c188834713f60dd481c903b200e410c4f0903e97cf26b42648b2d126e133c4ee4b8f99d2272a4d6cb8f139626b46748be6935b2e3c296948f099226b268ac3c5078e1104a6389c899eb1dac3af8a0499d3133449b4c5b8df21bdc4d74be78a5a274a49cc3c5078e1104223893897530b1415f837d056d24ae17382e504aa26ec49588f513292e3e26489ed12ea14b449b89d309a22772504c85b251526b61e183c90d2a26b2500c76d0d1e1c8a4f7c6b50dd527b61e283c91449278601f85a31baa21324dfc5a31c5d26d61a782fa86731ad419c49b18fca07c24d6c16d0949264e4c988bc86930e741cc834892c30db44b049a9806e027496749a3876a06124cbc59d0be64d8c13a4971878605b425049678eba51924b0c3ab26fe26ea4a4cc4b121924fe958896d0786413c1e190d907860f1c86283c5217a05542bb857f0be61674699826f0c6a18fc3ec90d70fca1794149893f1f72426492b838b05c626ea0aac577078615fc1e392b1218a25b40aa829d0bca18d496990d8928f00c41a549438be60d2e2ce8cf504e10556361896d25620f0c8278295127e42641e192b11d5200c413687df102e055412a834b064226fa0aac3c325623aa4018826d0fc21e743ec81270fe20f1485e80550792434c1e390c5128601d40aa82e11e02200c15c8fea9287068c1a08f630cba0c3480a493f86da0eac62989ba9273)) (q (ReplayFast.packedGroup 6 0x212642481f08033006453e44f5803213d248dc01926310d5e00c8356923300645f84917803232c248ac0191781244e00c8c4087c300641f0491180322b9a487c01917ed1c1e00c8706921b0064511490780322c32482c0191835240e00c8ae89203006496e48ff80322a7247ec019166123ee00c8b3a82af00640ab48f980324aa204ac019012923c600c89c091b30064a5b48a180322c82441c01926e5220600c8d5e90e700649ba48278032356a408c01926b51ffe00c92b882b700640ad47fb8032482a354c0190d511fde00c930c8fdb006491647d3803223c23e8c01923cd1f1e00c91d48f7700648b047ab8032457a3b5c01922c51c1600c915880530064014458d80321632373c0192316180c1f046d98e26183a36bcd7510160fe2356c03b0d4f195c44d46a58a5a332a342c9c71492274227bc24309ed12d62ba84b48cef0e2490a446f8afa11ba038c0f900e112863bb84a08cb313646b8435181f60d42329c59f1a59193e2cb8d388c8b093c5df461f8a8a308a30dc18f183917ee3b58a7a881f18a420745af83a234ea2c5c1d11ba116260e88e268b0f0744685457f83a238c22bcc1d11c0915de0e88e1e8aaf074471a455380320b1c14c92428a5f0e7472744af86e612ba293c24d0f5513de3ae8e1289e7162ca3e44b58afa51ba21fc23d180510a63578e3c86d703cc3f7435589a239341a9c34503622262196c299058e258a195c26b04ce0ce2192c18d17090a664bf8299064a50a425a832d088613dc48d4325853225fc1a9826b04ce09a4a14939322a20b5c3a586150e7a1d1448d80dd04520884991836b239e1d9c483824f120623fc29e835506560e544918325072623e2192c6f9049e0e7429e81cd1a0e144c44a8b8310321e4c192835a86570e74135826704d240447f3832b1f690d561b6842909e50d4e4bf8353136e4e4c134826705ae088499b435392fe0b9c27b89d4865b10fc133826922a227a214cc29912fe13dc501826704d250a49c982d7122e1cf411082e7239e26f2195c35306aa0cac19691b489ef099c1349150896b0a644bf843f09ee12d448b44f7853225fc21f8447088a2792279c90712060dbc47c44b58882243a250c52d09c6156221fc0fd0c622b9214cc97f28524e4c133826922a20b5c110873d0c9e007c2bc8267002e138c2729445011a0a644b544359886345a214c0db10210f2653593671a110f1e135831a878b09ac1e1c16d06350ed629684e309450e1600c8259070a01fc9b986a925c10e1600c8121249603bc354425784ae14bc1074383847a34242898821288e22740d384f286f70e4c18f41b18d4605ec3de880f11b206c453586d7028e4d82160c49d090e450a15dc5a31265098e2e082932441096e26c8b1e84ab2cac3e984b483ab31fc5ad851118e5065e2da85970ba905e63a5873d0dcd054e022808e81d7090c120823f14f101460cb86bf23b23372010c0190d0a1a446ad4019804200644e9815301d60b8c6468982804300840a9401980a2006459489ba80330064010c17901d50066028802104c615340ea80191bf60db419741d581d624e44e940eb81d625b20aac381057500660aa8019126e01444b691d3137607544ec82e3130603c495241d582aa014400c893712da022c2f1829c82ab25b400c80510d8624dc486825b075224ac62589d90eea178c926401992da0064075c9d91886014200cc15500a2474c4dd8341003226740e984348043474c4dd401982aa01448e989bb0682066c0108019012203ac14b81d504aa4dc44d282a18eea493212ac051004215fc14886b509421ba43ba89d883ab03ac0aa805123a626ec1a0819b00320084048899d26e210d2075c263127e066c00c80210122055402891d313760d0403980eb0bc60a4c37189d904aa1da4131824700a226ac4ce89d31a2a0ce4290855703aa0bc40ba8899112a1ef440c86ad028e0c7c1b6839506b61be44ef425582aa01448e989bb0682066c00c802101220a4c4ce8521045e0eb2101c76d0ca505564b680210032066c046815504aa0d044ce81d384fe0a520aac263004200640cd808d01d60f141e482a103a64fa44d5890d1306272c0ea824501c615040be8793112a05544e983b50aae1d74625838f13bd0556131815509c601420f3c5b90262276a0eac1d5039a273c101895283a7149c0a9c9bb16520142075c37b068226740e980510d6a03ac1bd839907920f1c0f383c518ae0e140ba822f02a60b0467a891f087e2444068826313c6279ca3289548583014435a880882a7074c02886b506f603ac4b68809069e2eb402882fd067209fc13b8c57044e05d435a838507320d3c1318153124a23f448c850d0c3e10a491f88fb112a0e0c3fb8acd06c9054e02886b5070a33d417e833904fe09dc62b817507920f1c0f383c527d2054c1238399069e154c4f9898b140a187c37b80d112b60b040e783750f261f3c3e883c311ca220c3fd86a50d4e2af42fd84f68aa7014435a838519ea091c13185770aa6142c565457780a20bf462b8175048e098c44c87bd070224fc16783170dc6051ca2c829c83a701440e987c706f503ae075837b0a4f0d044ce40eb86f60d04075805103a70bf419c827f12d903ae29380eb01ba0f141e380e301ca161c4c240eb80a2149c35a80dd03a61dd43ff858901d615dc4b7458980a2) (q (ReplayFast.packedGroup 6 0x1d3437484eb0945008601e80210066124c07480e7041e33ca073c0e7004200cc2488493007a03a41e7865504e615142a48225046606fc27586c307760fe446787a7085a0f4469b8ae3082a349467c91eb1a7910b60738655004215140198549044a08cc249803d037e13ac3618cd715c61b5c66243d18346368c57184151ade33fc8f58da6879f36dc4c18d5084e703a401e80210066124c2488975041e1c4c6db81a31aa1083e6a581a31b6503a6010803309221cfc3a3850b0e42039c1128233092600f40df84790a8a08b42a3854b156a083c069841504e603a4389842d196a38ca139c0330042124c1128233007a06fc58440e7844a08cc0108033092600f40df84790922142c3a3873f1a7e36a467081a301ce1c8458440e7804200cc23c84911c921c4c721403d804200cc23c849309222c2c0738e031a6a37dc01d803d0efd039e010803307b20f5c1e683cf07a200f4073827287a300ec3a68233067a00840198479092236a47248d651c861684389827112be1f643f087df0fba36f43f287b5118622bc0f886810d060f445fe8651068a363c6bb845506be04a418543cf804200cc1ec83d7079a12444aa43cd80c60a4c91784e70121039e1dd80210066124439f87470a161c840738e1d08ae10542fa92851a41039e44980e68777008401984910e7e1d1c28587210a8e13bc63c4273807a00840198493092239ac6a586550b42039c4c681f91192347443484150d8a386201ec03d004200cc249841501d219543898d4b1c32047e01d82730d8903a601984150042124458585450a8e152c7018e371c3a13bc2138cb51922034c28983ba807b1c34019850b045a0084249822512e100ce0108545006600f40dd854909d61b0c24a92b11bde11f46eb86550b4219fc46488cb024e22bc074830d1b7625646f440e99b3a08cc3a6833b1b12098c08f865c807b00840198495256237bc23e8dd70caa36742a2854719a200f40b880310b4203a4138870d0e2e1f7c55a8dbb11860c3433f8d89068a3112074c0310efd00f60b6803392ba142c4bc84a715ea201401983cd10660f3401e82330e9a2bd419d826308ea36646b6832301d20f3a23ac59f255d0f36119874d15ea0cec1318d2b1aa2349c691859f06460f34074c9b1106900ce40282330a1625e42538af5004215142a48225037e00cc23a8d511a4e195c074919288eb2bd423a88339b6e36142cf883e88eb2bd42a285490a8e20cc094812f08ea33246cc86510346167c8cd8cb3107607ac461918f156920ce4bf88330f5e20d40a8919b1307068c67b497f999236640d18b1c9067049c419865712fe360a419ccf7034620ca4bfc59f23362c7441d834527f92016119874d0a1625e42538af5067636746988def1b1204bc32b897f100a33440d181510f6a233c4748de8900b04bc6ce895d04c635642dc805d064645f4402916504f925e64bc803f12ff00ec698403392fe00f40198cc092ff34c40178cd092f34ac4698802108f6375c09886e30a8a1524275819b08aa1ecc3ef942b1bd121e622a830f10f122ce22a814f026222ca4aecb0b256237124abc3230cb919e64d887d8804319e401082370ea20b7439f8225239e15142a4895712ba2bcc11b8545044a152c712927b2729257611982252735255e39f874d2885049624e92b11bb50086092829300410496092873f0e9a510c917449f846e08cc112822d12ad04962d2849e804308cc11281c704ce1d4411b873f0a8a15243a6854b239e0494325895d272a369c71281ab26862f6455f80210dd5127e28585750b4e127a4bbc50b0e8e1cfc390497599ee1c4c6794971841e0f724b7c5c10bd1224e0f583dc907f0f3441d88c3107e1edc32b88930d0207ac38683dc92db37e4729941f1c49256638c917f17fa25624b5c4ad235d0f762a2854703aa0f74287850d16c1259e01b889a92cb10044b1c00d0e610f462d083d092b3372c5718d7292ab1cfc3a3850b0e4215142a489551a96121c2498e431ca612b44b2895892ab0ef439f87470a161c842a3859d12aa124c23c8d511a4634fc38985b90caa31e469f84ef1a6e2b8c4b18d2492ab1cfc3a3850b0e4215142a489551aa2396424389591c9212b44b2c9650a1a31aa4b2c5490a8e31a24aac3bd0a8e1c4c4ac8d671a8616e42438e3b0caa31e44aa8ae31af6258e2fa91a892b315142a4854712ca326464e850f0a9e25645b58963162125962a2854718fe31e42a784cd0a1e2c245b0896382ce34f24b0d3490cfd257e13787df0fba230c45786810ada45d24aec2370a8a08942a58125272a336a4adca3114521434515493f927e2d824acc4cd18e1255e6728d4303462cca4aace0d09de38ea4a9c01b011d22ce0fd8dbc893f12a4459849e87eb014c02a83f4929f2bd46c4494d8c4e0aa40b5881089ff13ec27f494ba6661fb432549498e961cf4316862907c21baa49fcb19168d23c63b788f10c9524f61708b7e92770a5c049493981ee03ec0ad490b8532242c17089c3071626da49bc6750635133e26793f4924b1444492493382f605f44244435886a323a0e0c7ab0381094e29581dd04a501b60368c7692032404107425384a647ca495c251172e0832493c0fb005124960e792192492493a491c06502a52486000800b02a11fd63fa83e2923f147426b855d043e475a48ec46b0051) (ReplayFast.packedGroup 6 0x76447ac491091611e47c68f8710ea3e0a0ecc751128a3e120d7cf6b064a139c47a8f85146e24cc25681af1f06059c23f81d91f0d25b62f688f515f525968c08a4d05b9076636185a103b220fc7c5493394762e4c8c082e116f906be24e84851f05059e89284871f1905260b38db1070a01843a88a3700fe25945cf8db121d20ef41c280631f92013c0398ac1174a2c94499823d1a0e144c44c91270f7a125c20c8413035e44b47859103029216844d44965870a01fc4b0cb9d173e13345604167870a007c0af809302ce01848db495d857e107c4acd3e70e121ec24aacf931f063b5461f8f7890673e1488e8f0b106644aa4a7cf8d1e2644e4419912490a316e442848df8c021042467cb3d0bd616f494948cb9f9e3ed438c8fca916728dc451c4431735224e52c8443180d21e64bd8a7090ef2a34633844318fd21d62cc871313261b62428c5f3077e166432a91bf238120fe38986d910161a0a0f3c3bd03cd0bde19182f6906f116411c81b7094515be2cc85f3077e13bc32a88a30ade21448b8896483cf19542cc809d006a17cc0f34833826221b2402c3a10efa115a3e8c40b0a051e6e12c925303850e160a980450ee216040488259070a17b43cd8d188f6f144c2868b58870b054c02287710b0202440b685bb0af609643cd81c3091611e4325873901aa0e14675841f00461414208479b99e21eaa3b8c0450122169c33585e909ce1dd43b8874b28851e4606a92528ee319ac2d38be30bd11b9e2d38755008a1b9a3aac62528a91d465a88b1f0cd51d362ad8559043e4e120c7c18f02891d1e11092aa82d30e940c5823882b305640b485528e7f096407882388dcf2f3455646d7974228dc5cf8bcd1b711b1630282690e761d2c2de88fd19cd1a06486942688df0fb423787b08567489420e41e38566078c961466b8b4e17aa298c7710a621572334c25d031a2ec216fc55305bd198603580670471196e60583451605184e2688763265e461c6da459f816208e22a5c141110515263a585c706d60fc2036c59d04dd003e007806c8a8f003c6d64545801e184a28dc00f178912ce0078af882af003c0ab449f801e19a223ac00f0cc11166007919c88af003c661442f801e19aa216c00f243d0ffe00787d0826f003c09b43f5801e1d5211cc00f04710f7600785a50c962be21e8c2511942070a1e7c8fd0dd50eee007806d07e109ce3208946846f003c2ff86e6844b003400280be841f15a41ff41f7868a07c2007d2b1001d026e99a8a2080b705b49a1403d80c60a4c948402186ea2e0a007c7510e7e192c010809b044a003c20c8b72801f089401e805b1c6e38cc7128599001e0f44710403d807a0892007c05b044a38dc32a802101361064686800f0a3637d425684991a7a04c401a820f08bd02ee0fb80ba844b1d4439f864b1ba6152c11285450bee4e52112c3bb1ba61d4411b873f0a8a08942a58b668467496401b93b8838f15f42ba85e881cf1a549a1405b8d2a15242a280e72686008404d849b091a08cc11281c2801f003c0e38cbb00b6003c01083cf0135071e007802101364ac420c8cd080b74ac4668403d8042122c04d400f838e00f402d802101364ac4247848b1a6237bc0d1800e838f008404d81c72562376c20c841307b9071e3a6873f007a1bac1198225038e09ca007d2b10042026c2d0937d00f6002c1fa80552756003c43a8b0b093234d201ec0210136125c01e43dd9ca638346898c3f1c4900f695883dd007a376a1eec0210136120402d8031085a125c9588dd707ba34c43cd87b30f5110b6010849b01350f766098cad10e90f3e2098cd719e630fc66d43bb8042105c04d422d8fb645b466c420f8262195443888690f6e23244b08150826730cc2668aee80b7089411983cf028e06fc6668021013608dc2a4822d07762ccc10788370902016c5808da9161604ca1ddc021013612341dd43d1804211fc04d43cf8042026c11b8233044a08b469583cf091e2cca03dc0311c29016e007805b00f64f8a1e7c233044a13240e380210136126c1ddcdb70042026c2a28549041e11dc24784eb1b5234ac24586c30caa237c6ce420f846e08cc39f85450a920894116874d0dd6083a139c5450a924d0a03dc79100f50496217896a81d31e144b540e78042026c24684971bb501ee018805300f500f6010848d013500ce50c8a1709962872010c0210066125401e80e9033615142a480e6804300cc01e80e9033615142a484eb006600840078aed02e200cc01e854516c900ce074819b024a00cc57a831a824b049432d80e8824b03a40108459024a069c24f800f0076146c4b641258042003c09284b31b390496074819b00421cfc2a285490e9a0494074819b004208dc119873f0a8a1524112822d0e9a1bbc107d343166503a6010820f08b203a42a285470d3605b40b88ab4841f0084074800f0b2e34e49d587e102521ed443b8879116503a6010800f0b2e142c074820f028e351c25392af129d083e01084590042003c10780e90e9a1cfc37485970a8a151c9578def0d9e05b40b88ab9162a143c58d420f81d2008400785971b3a37fc6db40e98042083c22c800f0c9e1f843da814f03d603a2107c0210e9a1cfc374800f09262bb40b68b06824b1244a1640e992ee0f72073d343024900f6010873f0e9a4fdc37440338042142c39f85450a92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x109c4d1400582920a4c6d880e7000a1244245847903fa239c33c83fd1ef2267c7c943fd9b62052414980050922122c23c81fd01ce239c33c83fc8acb26a42b287a087fb26c41fe8f9f1f3a3cac7be864110a10ff64d589b31f463dfc21384ef04de1f64420886912c60ff24d9c64110ea3e0421391c122ce1e924d8cf73133e3da233cc5a7082a19e47b68f751ee223d47b945ff90d21e9c05a82250bfd19e61de86790b5a16e42f28f2b1e5e3c9c79688938c6a21d233cc9ab11263e4476c80370cf1224e4498f951f263b544d7c641135b49644c3d1c70db1224e4d58987006e224a4d5c59d0b423e8a4c3cedd1db623d63208874912719e476e8edb0faf1c4c3bf467984e21f843d387d910d2044c05f8225012e17fc3eb86551f46190460245ff8ada17c423084ed082107f60028479091605241498db11ed63c9402e85b903fa3ddc20a88f483fb11e47c184911f1a122c7c3856f1f1500160a4829303fa17fc33c8f251f0a3e0c02e85b9095a224c7c38f831f16167447a84151eee13bc4aa87d904e2000c002840122d211724aac84110d21004006845c91eb3e2c2ce841f1da600dc29182c7059225647984893892e10644aa467983fa039c4858149052636c42d3804511ce19e424b852d08264e5447a85d91a2e192c4bb877d132a289449e898711260d0ca4146798292039c47385ff03fa0a4c6d8804513424e5433c8d170c963e5c7c88f2b0e761df425684bf23c62a0c1708c3293430edc6658559011a1cec3bd8c6f114519e60a4829301ce17fc47381fd008a169c4d08f991e5226542ad93951a2e192c4d5877d10f20d0c33c806c93572a1c6308d87084e10547bd49a18526153c4d049a98226269601b92091311268e445854f0e9a31823d0c113013a1e844c445ff83fa039c0a48db10b4e01142ff8f75092e36c47b58f6f1ee2153c47382931343261c2adc3b70ab61564110873d0ef60b745ec4987932a242c1498db1272a25dc2ec8d17119a24f441fcc370686302a2ffc14901ce36c47b588e71ede1b444ca41fd81ce05246d8848508fe07f47b78f6b1ee23dd447385a10da24cc431a883f1ee507f623f848502920a4c2ff8f851f363e5c79485a100ba16e44d08d871dae32544c382710a4603043ec87e1058e07f43f287a71eb607c44c483231ef63cf41af93e6934310547cc8f7b133f190496945ff88fe121422980e7029217fc20a899f02ce3e1c7c58f770b421c4c9e7826e933f239c4ca86d11f3e3e047d1899d8a9e109c3208c63086a31824cad33125f22652353cd17191d17fe23f848508a6039c0a486a711ce17fc0898edd1db21b442a79331132b10d463e45ff88fe121454586d11f3e153c5438435076e17fc5ec48e78bc61fa625093948d4f059c7c38ed30b421b4401b827112ce1f742b688af11ce3e2a073c149052636c408087e91ed63c9406a8ed3006e26547c280e708a6121423f81671f0e1684368920f018209c43538f3103fa1f6479d8f590fca0d7c0f883211ac5039e0808ed3132a3e14929808b0982039c24b895588263e34368895481cf3e1433180e70945265601b8491091611e47c68f871f0616843bf80c104e214443ec87e110d21e9c112873093271dac26047e981aa1fa424b84910cc612140a4808b02020a4c6d8925309820afc34a93431ede3b5c64a8f2904da1f643f087e50f4e495c4c480bf058e3dec04b86052839261e76b920f1e651fa60808149130e1fa42d080d5083e09bc3ec87dd115e21a44c989951db6483c79b49958c8246ec36c8f34932709a405a87b10e0a13b4094846b0e623e447c9898b8c821b624c4c03728351fa60a482931e5e36c47ba85b900ba261c0808fa30c8208ac79c87e904d20b1c4c480b50f624f9c382846b0e1126267d1864125a63e024c3c14901160a4c6d8847f083214b4245841324a6130447a93430d8625547ba8f9511163e024aac5a112aa09bc32a939e91eb3e6432088f4930b168432a897493070d144bfc34315dd25d642588470fc645c44ba497b8e9e1d0437549798d6650e24bbc08d26860184260497588be25c60028270879f0f841e745ff92160a4c02285ff09ca498c12e873d0fee008c48d45ff92160a4c022808d1b3e007402f890305ae1d2c2dd94ab0bfe138c1f0937692db242c14984a10d4a5114046801d123502be05980af08b124364868a54927b4a4c39d86b905a21632451ca1111460b9c40f48a39862111461c470d914628da0a4c70d0292024c3529395070a017c0318965146e25b4451c8a3127a30da4b6d38f012523d67b78f291f323dec7cd88511f1d1c361c2805f00c6259400d80d511c206bc4be468da39a10420d7c1af283a1dd4168c6210c9506be5a5941c82930e1402f8061003e006c6d88045035e01fc0a480d5075a3b4c16880370d86096c34a89611f1a3e1444d84790caa3e0a168c5a70bd617b42de863505a23e2c47a8f84829312642498663090e1274080868d225a449c88e87510e1a05223a8c5a10efe2634002803711923c2c43484150e6213bc881468d8932124c331838500fe36c4030875126861274080868d0eea1bac499c74b0c951a366d8838500c21d449a185a70bd216f43468148835f0e1402f806300c236c4049816d035d076683d90750e2641e20d7c965012625b40d785a70bd616ec31a8c8f1f16) (ReplayFast.packedGroup 6 0x18443899074829b079c0748125000a36c40a681fd20d6227c3ee88af131641b20fec1fd133e3ec20fec9990fb2227a0a6c14d20ad079e0748125000a36c423f84190916079c0fe90571de230fc83041fd83fa3ea4834874d20cd07f61de8427043217cc2cc81fd1dbe3bd402e85b90caa1fd210cd08121123ec42d08655095a01742dc897507cd07f6213941910ae1f8c5e141e79f564194779905920f2079c83840e9824a00142d380e9082a104c0fe8485054a0864225c2bf085709a43d88605244a1c241f091cd27ce179411491808433105410c82c18f620afa10cc045092212146d885bd097e16ec2ec85db0b0215ec2098415024a00142058219058200a4094842b272a340ca0e442ba0ea3bcc83c81f91ad10b060408083272a4b9a152c4850826105409283850036017c4b281490af610443848a7483fb41ec8488efd212a044c0d0c1f90b3a03020a4c385003e006c20984150b4e19ac2f487750c960b4464987ed079e47342738ceb0125049603185c105261dc2074c0051b6203a4092907b0922121482c906520ea41cc838803b09de12b4098845d10e21f8ca159078824b125c83d40e9800a03a424b8419212a3bf4837803b0b3a4f32074c1d1000a36c4074906f20ae3ea46d0906b0922121483490670a9e12b40fe813112d62124215884722e221f422e86cb09a6135427881a10e9103a60028db1029a109c0a48125092211e484a80e92105049621381fd024a121484541498292423a0a6d061029300ec3208942824b109c0fe907d211203a63d286411082167445b91c0800b36c40a48293000a04940a682a501d210641608f451e9a3d4c248846081d336c40a48293000a049415280e88583124c24e84872116418c841906f01ce4242074c41f093203a2152c14d082a104c0748493093a422c84a8efd101a4242074cf231e863b3c7a88f5324b2124424287d91e9603a47a4414d9e8e127483d4125800a05241498db1024a05348328f471f56416424c84870b7241d4838856f20f1053620a8ef31e8e3eac82c9079006e4964249848700ba16e42d085230fb241cc83882c910d212b432a8fe308b613b43d84125800a05241498db1029a0a94160906b082a0492160c49908263d12092c2c11e9a417c7d78ef9211e124c92c812521090a961528f45082a3b3c4d78f50854b124c24385150a9e156c2259067082a3bd415290808ab7415c20a8ef1135e418228ad069082a3bdc4d790888897112c20a906d0a2a3ea2225c5a10ab63bec7d88037089625aa2adc54f0c820a9436c8edf01d222da28ac96b0c82211445786d8829b0efc0028149052636c42d089a9029a0b0432a85150932417c7d7842700ba16e484785f30fe9145676784191e990b061608f4908fe3d32160c499090e41fa0a6c00502920a4c6d8850b029a059c230848720b60b0483e41fd8a9e07f2230c50b1e963d0c160c54f084e07f663086630ab5059e24984791e9105360a48005052636c40a684931e463d0c2dc856f1ea105360a48005052636c4277850b029a039c7d681fd211105362d0905d20c2153c32087132382145444888be800b05241498db1008a00142498499093a121c16081670cf216844cf87510bfe1954277814d21f21b4442888c911a221a43f1897108c1053627783f7052636c421380e71fae053462f8c65125e14022ffd13b21e61b442ff4751a1f645147ed913f0e9b12b44c2896a8cf30fdc20f8db10cf243f48a39141229a109c445864118c61d3451285e301aa25da33cc67921ea44f44ce91428cf313bc33c86410b3a470445b88c110821f8c200800304e119e687f80e72295059e1608005093a36c433c9139093a43b424e8499092601b43ec913302ce44b425684ef12a905360a6884b02da07de3ca81f715fd17fe213854f18ca128463042c1800a121c24c84931b620b043a885ff0b4209bc3ef88c310a21b4487b90ef11ea43e2428c67f0d061954878871321e51d4616086798b4200142438499092609bc3ef88c30cf21b4433f86830caa447c38991228cf344ac88e91270e261d422ffc2c1000a121c24c849302920a4c2ff86790b42443c7e191150caa12b44ba91ae8cf3168420a867904de1f643f2886910fe21447eb900324ad2146368854f10a121fe3d884ed0e124f9c16392571fae3f4c32a84ad08b521463f087df10fe230c2698683273a12b438b902d061a42ba33cd13f228a3c7432a86d112cd17fe2d0864100da34cc3ec87df0fba15b42f885f50fca230c457867f0db21b447ea91132002495c05a87b1058e1c2415b42c1800a121c24e8499092605241498db10bfe0b0488c91471fba450420a8f1f229a049492c45ffa1ea3ef487284151e0643b487f811324b208ac32087d90fc217fc7f842c1800a121c24e84930cf2444489e84151e2e059c160880d8a9e0a9233cc005093a124c0a482930cf2445c7ec84151e3644b48a5811324b208ac32087d90fc240142ffc5ff180919e60028487093a12640a482930cf244e42ce910b0f4310547898fd1006e01742dc8523058e0b244ac8ffe8cf30014243849d09320524149854f0cf23f7c88d896b082a212c79087e3101919e625682a50cf23f144b5884b0fc601b233cc4151dc6478c11582c712b23b9a152c64102264964152845087fb19041fc880b0db107f62dc856e81cf)) (q (ReplayFast.packedGroup 6 0x161443b890b094619d405c8415019a140430387f7196a0abc11d86f7035e2bf40e8850d01d6481a0e8c995186e0d0c52e41af835e20fc4ca41afa5f2110c62e8b5510f2132c1ba87b8832b028c027801f0d4a049409688cd0292242c0228385003a246c386414981aa48e44ae412d814600140a384a30c4e04b406a895c825b169c485868b0fd9007e0518005028e128c02780e91b62169c022812d003e017c0a4841501b6035404988e713424e542ec81771546345c04985d9119a1a2c2c0858d055e181a0bbc7070a01052605181250b4e107c15f842b0f6216ec38482dd27cd04b609584a30122023406a9493083e0afc16280b50f621c14187872c825701843c8808c820b130425f82310e761d0c3a586dd07b9028e6d8804508fe106424580a3144a13040ca83e68147028c2d38005024a03a4027849708fe1064296848b082605242f18635058a0db429285350a1636c40bb934301164e3c43b8cb501d7069c0e8803b27121f843ef87b50f4e205c3d4812b02a2053c1a4800d025a03ac90c88890f961f341028105017d05de9c481af0fb2267c69987e5221a438c7e08f07222e15b409881f110da0d144b34149858a36c49ca82a524a6094c0a481af07161a5c12b8176835f3c64688911482ef00ec320899f0b3a34cc88690e31f82445c644856900ba2aaa0a4c1a713e9028e20c9493091614b424b804f01d20494022838503fa006c2de88f9029217b49ca86eb0ef2028a0a4c0e9008a0e1400d81250832524c027848b03fa16f447c805f12ca16ec00e852d0bae233446d88830e19028e03f923c809f03a40928005028e36c42d380450292106420a80cd01aa116c2308177090a013c05182b90629028e01d93890fb21f843f287b50a2a028c8738fc7276a3fda051c3bf0f6a00ec09887a904da028c7fc404f8832105402285a7019a03542308177061e106420a80450b4e033406a846102ee199c2428675057a1a54027912b21d6448c0d3813100764eac2b381ae809f0bc406a890b019a105420c85a7008a09e4014830b009e017c03083a3055e0d8c1b082390b1a115c11d85ad0eae00ec2ce82750fb21f843ee87e510821ed4457851523820efc1fd85f3132e184437a88cb0a4609f41cf8619064e0ca445387370cbe0b3409887a90f9a208c0f790a484f3035448580cd0b4e00741818153148a1fdc1108827056e17c42bd85e50c6a34ca0bbc1470946264415c84b304f219c40a1817688c3242c3dd833d08c20b2639d893284f300ec2698fd11ffe40ac164812f064609e222dc149082a106409280051b62124422d84b30076167413a87d90fca134c7e890ed276a3ffa269c03b0b3a09d43ee88af09a63feca098ff289a716745fe8713220a17e47e544b39f9e44e488485f91ff9116e00281490922051c15c831e88ab078439691cd045e209a01ac0350f6a1e9c6c5426d8f6a1e3c22a804f0c7506be09887a9095a235c3d74149a92603a40928005028e169c02284b30292156c24b847f0a5a1494245826d08b60e14049801b09a606ba22dc45b0c6a0b141c583811956524c15f81471b6217642f185190b02066c419894f0da2259c8fd856d180a448a2c0cd9f011a09944bb801d00c2030c0f482388ab7052420f4519845208bc02f80ad15a203fc48b858c829312cc162838129260afc0928005028e169c02286c527ce460491c894d00be11a40a4808c89670b141c09493057e04942d384b30a32104c3d893e719d603c416e91cd0ff5146628c847f083d1466259826d820203a4002841f092e122c22d803b04da1f843da87a71312145222dcf0b034e116a28ad1010f52440a259c2c5071612cc0028147058a0e0402285a7024a1184234890b057e36c420993e70292024c046801d00be246c41394ab0ca21a2c3618515227243b42ce87a08a2b00ec44d4149857e02d4162838127ce04940028147008a066c26984910292116c0418035005204a40a884ed8f663772259c005028e049448584b309aa134c5ec44d58916107a269c5a7008a0afc15487ab03860874110896515ae209a259c0450b4e0494230890b000a051c6cf808d003a0b141c084b306360c2c2be85830bca507448d873d083e122c1e744b3808a169c049808d00be242c345882717b111a62428d630635118612980610316023222ec2210fed116e78991fb1e110f9e929808c854b022c352939484af260c5ff834715bd094e290833d0b7a179210cc8e1247907f62d3866b0bd2079e3ba82d1079d05261c28125003a006c0028147008a12442458479083e05242bd857d0b7a104447987092789053626c84c70e761d0c3a5874f0c9612ca074c1fd029a001407484150826169c022812504320b040a384ed081229a412981dd03ce242c12b858d0bb24e5210cc219054a227c3ec886929260afc05a87b1005213b4094846b0e6241fc0fc8ef4854b08644a882bf016a1ec401484ed120e11ac0f391cd0e12141491293e70e8a1764681896d272908661608081003e19d40a384ed0812079c473821908c6243210cc083003e08642c685e508d2345c251864b0ef613aa10cc081003a006c2ec85bb272a240c1db8bd883fb053420a8125070a052400d805f0af62594a0e41e7a0ea3bcc83c889f03f21c4c3f088910a3105360f380e9000a0534832889f0fba22bc83c85a10be6) (ReplayFast.packedGroup 6 0x1fec16e43a382d62202146c28d074513fe92384fe899f1d9426747f38032024a2bec8030fe64f1a0bfc54d02fd11be2be846e899f0d1c267451b814a146a43bc9c31209055e12881568f730a4c3dc4827a726246a1abc86f06ad1f4e2b98916896b160c25a47d190de209a39fc86f0fa51b9e121918883cb1b9c00241e383ca1f4207ac0f503c519661d3873e888b11149384071831201c20c8c1910cb121bea14890a885b09dc21645418a824c223a4c39d0e91146e00d851a90db1d2c5f9466d86e619b2408d44b1021215605482b927e600a4129c1df04a51e3e00c890b0f1d116605680b108b11ba643682c48567160c15944fd89fa1072366c41d08221a3629284228b6f004c4a94019a542006225dd32710de197204dc2bf06be0ada00cc0d50032026c67680b70241006606a801886bf0afc1af82c48033026c00c925302420b24324833d0dd200f493a887f055217dc208852524d911ce958904a8563512c47c409b81aa0064324868d0135006606a887710aa521443b86490bbe17644519493057e006427584731b260ac4929814c856313ac2db84650e0a0ac42c6447389d60afc1629493052648e42ef85d91a0233b491293e7016a12ec25c84b7154633ac1af87050ce61254366401990ee0afca4982932472021c0408473000a0afca498aa319d60062239c0870102177c2ec8d0119da489405a83f305921c1423988508df7132437d48a3988621da448cc0b16060d0461b488b87120ada444c2b1057d094e4e1825306d1220e0a0823890ef035443b948490ff0aac93a487790ee0b1200cc019083921f61c08a7490ef192443b86e9800a1ba43ba918490ef0afc3248263247221b21b2cb25174a0dd45c8430386060d922d5cc7f16b630dc2d588768e371d7c38d88d490ef2d6c95f8c2490db0e045d3485581165212129c2af04a60d9a406c80d27cd21463b584c290930dbc615478f8fda1e3a3dbc0b1056d1a3613f923881370484929803d0135166e2cd83f489eb1dd427a460184ee32f403192e50cc113de1b984f6831f11dc247818e82df1a342c6415d82ba05bc01444ff89d61afc3fe41d18c42188c0e8442d997a10b21dfc3bf132d127e1fa849f09fe18020eac1d50f6e2d842878c78908f2e945cf85131649211648385028333066411c483f85fa4a8a41bc045149d20ce018934680a3014427544fd882213f421146e98dd20012300c6010e1504de3d58029026e070a411c499083d1ba692f86e68c8f1dd427a93810c8e1ba431083e0901b14e491247f58f962c1c4bf8ade8f9750441a08347181d1d3608d874c8f7302dc66e82628f5f136497647a188ee108a28fc51f25311e5620e84230f23147c3d8478f8c0e16323b8c46d0ce504763a3811c8ea32b545f28bee8e9b046409b870482ff05fc289850d16d91cde3a5873d0dd51cc635f88d88e1b35f48d646f796a60a521ffcae107fd1bd60b080288d9b16dc0a246cb83de367a362d2450dd21ad414846bd81921daa33cc76f0c8d066600d81988cd7101c3f7465f868237ea31dc22102b245ea147c067051d0b3600d82cc8c2325145c88ba51b822e7a2ffc627058e0a641d3877511fa0fd22fcc4c9295d0b3600882cc8b37327c35d858c8b0b16343d58ad08b030924509455ba1263522294c4f90f6114863d885290845146635e86b90b1900ce54a80328a2b0f840bc44d38c020fd2259c3e1063511a61ec802888b71d843b18c7a8333008c0cc4133826630da225c8e326d50f9e110822f02b206fa1eec0ad01fd0e8e53084ea870b12140a24327864e0e1485b86d121610e1636786d321650d8e0d58b04869305944954329822a166a193d047208a1b34820420394021d0c1014309938608a411088fb04190b3600e8902854b045454042798e861ce4374426d800a049498a425f800a02dc37342538612163211bc8fd07fd08669eb889e840b097c09141fd84b2048a0f7c1b7037a08e20e8c3e12721073e2168290835f04ec0144195839e1bdc4c7414980be4ef2073cf4b1e923d347a180e71e8904b611b83e081d32964545834314e1028e42a938881370b2419e4035806a1f82027c9070a09007e11182350245001607481250b4e0114027801f000a0e1400d80a30126118427381bd013604b2051c5a71b62007c23c8005070a01840a6805f01d2049403f88e1075a13ac290923c800b007c23c80a3024a041400280d519d6107c15f87b10e1214149f387451a050416066841f01d702d415f4005809e242c00f84790922028c0928005028e169c02280eb037a04b404185d900520c6c0a08307129616343a0891701fe20da075c0450b4e0494074804f08c2239c00f84791b6204ac0a684eb076e10d4451401f824a00140a385a7008a007c24281050292367c23080ea8293007c051804501aa524c20f814901020afc3d880b51239052606a9493008a04140748125070a07f499c805f0b7a23e410c41058292022c0824149809e04b4551801f01d204942d3890b029207f446788050bae28820a4c90b009e04b42428125000a051c2d385d9127a03ae2348381063d007e027801f025a2a8c075412d8d4a4e54152810580fe0e12075c04f003e36c40518005028e128c08280e9024a169c09688d3119a192c39d86e125260524485868b032a17642c680eb0896107a075c1470d4a))) (q (q (ReplayFast.packedGroup 6 0xa3c16c47b794162ac2216cec1021e3c4a129c42d052106660118253056d02b615b87b7015a06622e6c3f50b9a1c1a22cc45902b50f7616983dc916b08841178159038517562cb88b50ba90e4638a895e86c3036c1c840b181620d8243fc86f10fd1c063bb88f086ff0dfc38047d390de1f4a0d7c26b035d26ce485801913a910ae2d2842a88ab21bc22a485584d221520d8c34503610656288819492bf16644af4541873a15023ffc7bb08720c1c07b450d8ffe2dc45bb850d16dd26c61d98d7907611ffe3ff85130a1e32a20d3c1a703563a0a4d7c27f14c11fee2a987fb05b50a260b582890e960ac24aec73b12b9268e59c8b4f0da21b4c89b4751886e10e439e875093431fbc21c862d07e5267633881431331054e0318152933303dc45087ee932f00ec01b8ed2932b0b0c5d74993927210f249fc281127d26461408880914f2d4c21d88a6931f04f44c94987951a30f41738c82930b0054960498381ee10f24bfc0c70e9925ae1ba948912d5129623284a492ef0aa44a7497584d21ec4335c02901ee19aa299c53300660b9458745c38b864f22488c0f7122210e24b8c29913aa0b8c4db4075806201d239fc3ef27a5016602c8aa887df499439f416382c603e407e83ee8e7f1cfc5a9857123d125b62b183e50f2d1d46110855e872314dc1c845338ea225b42998ad892db1d445f28be8929f154c16b493f85aa22023ffc94f195d14ce26584d115a5084e2998212846f033437a40d784d20a0c16a82368197032c06b80288383032c06b82510ffe0702453d2ed232a4f4a39fd26516a61cfc55782d6909324fc42488a7069e0dcc49f496b9872320c1ba8b5c8883320c63f844118cd259e51b8ba1088e2e7a493d2b11ec103de07b892692cb019c21e4963987a2f741718c829093212461e459b8e761d0c3a5859a92bb1d0c3a5874f0b35055e144818b02ae48724a9cb9f17122e941988b24926b3a5c0878eee91ff1d8c6d787238ec61b521a4c8ff0691079e0f3816d12690eee3e38722801f003c11c83bb01ee00a21a4c393069123fe0b288fe8a331464949493583ce1d1c8c08295126923fe06b80cb0f5648722cfc0ad0b3d23c635992cc83cf19244a981e70bc62cdc478472591fe47420f3c29503ce1dec64d852d0abe087c10e8725083602ac36d82c90c962a8c8c2833d0b76324c5e5850508fa11ac0c04953876e079e4a981e712ab0064323c90b0c8d246e61e8b0906823042358c6b11235254e0f380190bc62cdc3ae8b2903cf079c1c68295141d0d5606c8810865309241aa41e78c92254c1b6838d03ce006419489030846142c14a8d9b1469254e1628329852a079c19482c9071a006448580cd01b213ac3b5875d0032242c98a918116862d34263495188461b3423b8bb490f321e461b494f8a22328a0f3c4c9052a079a49ad38f11e300643ae41e78c92079c36dc77b26f1079ea2881e686533a747d68053065113d618b9403063d079e36d85dd0032242c27a81e68653413c844832920e51d766638a368db70e3450785cf126a3a74844838d0032242c4789073022a28f45208a0d146a290c9c3875d27b6287c1c990410e321c5436d494d81b20132341ccdd0d05252e0118880928b189c413493d8b3a261c138406980d20fa2499d26904e124c695890388cc30074330491d9d3606947a348f996a623e2459c8b3173d04b6134812c92371d0c357878e922f0884906490589a61072481ce6f1261179e2d385e691f7146419e48f994c20fb465285c7067923d65068a41068e28d2411c8230839198600d81e90cc1237e2d3896e8327064c145440b827e0c2a0b7c40b02dd1a0e8d984c48cfb1a0c2b3867c91af149460a46f582e61bd2441c511153517268ca915d097e13042e491b2906f169c54747f38e964c823ddc8a1086d13ee211841d09f6237a392c52d084514d629a84228df730f461b850d186914861ca8aa68413148420e42078412081c11c40918122024a35fc7070a09024606a8090827f04fc44143918722084a2fec2bf058a0e249f3451f8a520afa1bec37d27cd134e2fe84d28a2b17f43168514840b03cc1024197832e13fe2cb92d6893f00fc47a43a58eda1c9218ec31d2659024648186fb0fe6024405b83a503ca0114248939111ad0e9605b9339058a0afc1c0841d27ce181499686cc86c30d84a07830a865b0e54101428d8d6a2042048c6fb016e1fcc19680932672294404888db074a0b1415f892907020a321d2c04510e61eec27f428d81260a34617851f056715ec2b982b2851b0e9499c87f309d60144146878114c24fa45b186bf0842018c48a849e81231bec04987f314a20cb405b9253106e01140488873248e1ff43a588f8906f17b48de84c912fa30e42119213191a2d7463d93870a6a320a37dc6fb106e07943e086fb106e07943f9890501261bec022809101de024c92389348df723ec3f986fb28aa17b43498736921b0f8439b46fb91f602dc39e874b0fe635ac049925329621bec482ce5b174123ee47d8903a6aa024a47dc093016e2f343f9897d24f2107434687b08a3f108c92380ed0a3d235e99c8a5111ad23e6166897c91eb00dc01d8ed091e710f4471c74b0e8a19cc45046e98dd20afa294c41d0a52108a470c51f0845235e481897c9197165c06048bf956e2d6a453c3751831228e450843c90ff) (ReplayFast.packedGroup 6 0x105481b92591dd906a63e388131d2904260928fa70f8e3a54029902b0212405c2d18e08821316fc48581250f8e3a5418d902b1b2e169c2499031090e126481790330a9e21cc43f879f07d2239c19f890f0bca1b6c5818a87196a31f460581a9021213c43a4479fa06240ac819854f0f8e3a540928fa700a600c421281150f3d21fe92f84a1173d21ce18d8493206240ac24c90330a9e1f1c74a8ccb022a2a1a3e3c31b205604947d38d9501d6010c48592b1202e169c249800510da40dc1158fe10f46019422c808c8f47242c0218993130a260a139c5f304e5113608a88ba824b40dc2268125206a1f1c3d1901b2056044ca0f8eed19de1b723d1c7c7205621cc80f8125206a34a445b87a3118121ce226902b0226105477647c7824a40d42cb92af202d113609290350b2e40dc31f844d202e26fc3ed916d19b21f1c80d444d889a3a540318045011e049481a90370c7e113474a82671b2a40ac32487c72036355c1168a891dda25fc79f47c7889a3a540929035206e18fc03185970b960fcc8d6931b27a51e8e42087e3000f2d4c8d88425000d1136039844d024a0a72226c125206a4bdc80d93e30fba200452f82c703fa40da092c7a31dda00dca2f87a31dda049474a810f0f3a11343e3901a889b21943d18eed024a3a540878b53084a40ac81b864108991f1e02a8b94824b049495890168f471e8c3e3901b00aa40dc2ce88bb1027045481547c780de0c5c2e083f3235a0ae439f47a39d2a1e6e149879580c60104047478d895a015445d896d00f108b62cb822d1a711c862cb86ff80aa0f4237ec7a70f191b8607581bb01251b7620a901e8d8f035451b41e592460792360d259180a1f6c2b494068777270c3b685db0bc20eea35dc73b1025196600c922f0126079a322c59d126509e639082790dfe1bf448945cd852e024213cc2790e41154e2d093c304e1152e98a8b428a6b0a4c98a45298112154a1c3c387252d05560488120825716d42b740f380fe0242075c07f01220204075812b000a0554079841513420dac26c86950e6d055629a807f012203ac8e980870bc204ac00280f3010233ac929854b02aa14a22a5c00525021b8c26c849317da2b4418d826b114514d603f8091010e03ac2f0812b000a03cc040826901aa33ac929852909b2124c5f688a319c62b42294c52917da10f4a1788a28a53064453988a10cd513ee2d085a320a9084603f801913ea1a5c1a086c700fe00644fa8341181504ae03f809101d604ac06a82110bc2176c0408087057e107413480b50c0a4894294802909f623f418386728423007c2ed86dd0dc2084448283e089e7168413784758fbe230c33f939d0caa4082095c0d500fe024407585e10102021c00f812b0046009c23a853511420c1c279453581d604ac5e6819117d911d601386e30dba1b8429a836b08ea134c4894535804e2522095c07f0122021c040812b005203ac108d1d302ab26dc4d982e3053104ae203841c81d704ac0aa80c901d6107202bd2b100ad055600c80050b4e03cc5a2412b80321e8c03f8091010e30b429a80d519d604ac264934314ae0844a0e412b81aa0064616812b02aa0a9ca0e412b81aa0064616812b252e084600c8c2d00fe02441499315000a4a62095c07f0122021c09580d500321e8c0408029185a0a4c2a58471057e0adc0788d03190e08422a5c0d5003230b429a807f09d64a5c06a8019173201fc048829301e221fc8fa925b0de223143fa4541857213d229ac0d5185e491c00f800501da14d44b487770dbe2414470453581aa00646178c2d000a491c0768c2f11c1140e0028794811f024403f808e892f1474231891f0aba1d0c9d443d180624dea1e1d3d312ca0a421d2c015003a023a07fc05f01fd0e765678bc914290516114814486fb0e741cc8bfe84fb2d7451382e7168d09ee37c854084b31cec6c0407780ee317211ac4d5083903d607a802883fb18fc17641e398122c040c18ade839316d413e418f830e477a0c6c5a30391062e133806f005105a6a198e0f1141048e3a285cc823b1b8c2f640d393861f1c1d240b392ba131a045c3eb19b9021626d818d038501fe06a81fd045e01fc4e180ef01da056c13d80f126ca034a03fc123023a02140fe807f04b208bc07681c32926056a042c11d010a02cc12c818b02d2524c43980b30116108c17f818e831702cc08e81b70cb2022c0c585f706fa0afa0c5c4e709b6022c0fe823501da03cc00c85350bee1b343c0857b0b061b04269411d82da0472091c4e50e6902ce54c822704b205b40e1808b0846107424680b3078a152c1e140d3803225f2045c0d502da1e6c045825909260c6c09180f109aa0d7c53a40bba436364c35d8a46816308e409f80b08117127424b84910116034c1e8408b8922127439a8497090a1a54281869b0b52071400c808b0c8a4dfc0e2808504b2070c4e187ab03c6032404b818b011607540808a21208642347a68ef90b2e02ea281d3550d2a00642d48491093a071404586450e6a09640e18497090a0c3c34d89cb0f36089c20a850303a9272e12c81c303160714045819b144240348468d471e99191654781e48b0319142c049c18c8a27041228a7893931a8c52d4145845e051407b49c7855e0af24e0c6450b022bda4dec03b069526ee011846710a1257e13f93148b0309342c048f1a4ce)) (q (ReplayFast.packedGroup 6 0x29944e3851e83cb079464b8b2e83cb077439c873b03ca2ef41c082ad12122eca156c0e3086a329c0f28bbd07021d744e38bd903ba1dbc5ee920312160d0c9c384d1290e0e74531851e83cb2f640ee876f17ba038c21a8ca70a262604525873b049e480c3ae8d170c6a242c30e8a531a0e10fc264948708860e74a28920117a2020c04484670cd507763ae8bd903a3345c32541cb8a26070e6838331112e0a7c3e2892d057d05be039834881c7038c26481d117b21d7468b8a711216323c61b816f11a630f20b7c635192e2d1c0b780b9049a26e428986e7112e18743e28c190702271c28f8539039608040a3830482df26e449482c5187a0e042fb86e681c72f643ae81d11a2e29c448588d3266630f432587390ef630dc12686490bb205bc0718113192e2d1c0e182c5057e0e0414f85ef1831070e5388bd90eba074468b864b0ef630dc48588d326661ce432485d902de038c43c81150b9e1cec90180cd01b223645ff83c30c260e743d5829501060adc0e1821d04422b445f084050a3d05be61b8c3d0a16144c37d8b47251a07740f2840902dd038e5388bd90eba074468b864b0ef630dc12687390e76480c4698c3d0eb22f1c07189b90c6a242c2aa8c97168e187460c8381138e0ab4162851f0172036429c852711b2072c0398bff11de0ca40a391ff073917de30e8c1883a3242c5ec875d0cde178c0e844358eba10d45ec45c789ca1fda28fc649266617642c642c1803222ca12dc23d047e0904509421195920a720e7c07f01d6173203bc6bd24a5007e160821100fe024404080d524a6007c03b80eb0b9a2d4c03f825b07ae147c39d87430d6e073c2d1c0f10fa1147e3fe84c4858303542fb868d0581110626184c10b8e0fc219dc47d08ca0602108c8f901aa01dc66e93e908f2147a03bc01901aa01dc9aa821100fe27d434b834726a21ad4075809124a6168c62b833b058a0afc18793e7046a1bb20afcc170e0501de00c8077117e0064342815e80ef01fc00c89f526aa1a5c123807702fa03ac0398441105a1ef436e81b28883006434b924f11d61102381c88718f51b769a1863d89921f022d1d3710421158e128890082ab01fc0aa455d806200ec74143e3960628542238b0486c730dc2238c3885f7165c2d190cc85eb0b1444582be856f056c42c429b808a1a9404641f78c5a1fbc110843706d610ec0fb85bf0c924d4c57d41f78c5a07dc21b420f92760a6a0fbc5cb0b7e0a5a0f2c40319f6106c20f8703009231644cc412386360bd46b1402d8aba048c0f28e8b1f1a00b47d1864106c500b609185a703ee3e340168f75056e16fc2f481e5052a00b43d78f74805b048c0f28e8b00aa083c7c0802d084e3b7420c8fa31f3e11e47ca87a5109e210c1f185630899083e09181e51d16105476e81111f46015417d41f79f1a3d4c107812303ca3a2c2d382b70bca51142df85c11eea3cbc02a8fa303ee105476e811105f72e543c487db24b107de7ba8f8d1f0210dc0fa8427109607dc632420f856e048c0f28f8d041e1d1c03f85a709ca139c5a29394841f048c0f281c48247083c76e8fa305f63a2c0228fa1056e3e3431e84191f3e048c7cd854f0dba31ec3318b5725a11b767d08fa31f1a1b747c08b131ee9048e1078edd1f1a10647cf86dd1f023e847d1863d05f63a2c02282b71a9a0f5c23c8f9509de26cc63a88450a02019403187430e72048a36ec20f082a3b72107cfa31f423e3404ec63d0b2e49646a98c04805b02740168111041e398a1b1cf9b00e60adc7a981c506c50bee17d81151f190bee7d082fb1dba3e8c31f80d5056e2a2217dcfa11f4618fc08780b900e60adc0908a88856f1b74745872b1dba043c0168fa30c6a26ac92c87d90fc21f7409387a710020bb41638947241e089405f856d0be23ce404b82b7069e0d7c17d80788e571b7474589ab006209c43ee88af1f4618d439591c11f011cae95884151ecd1b760f2864885ef1cac60242cd859a023a115c75d128a37220f2c55d1f1a03ac00281e505264c547978f531f4626ac13787dd115e1f64093859d0c8208ac8e0860d1e723e042b685f1080e4f9c20a809b069e0bdc03c455da5623d9a296d1fb218d0a3e29684ea84631ccc47f420f90821e1402a8427041e0f8a111c22f06760a3a059c76b0165030e289888280b71dd4375405780ae016c061849312f5030e36e82310e82088c3a783a70742124c243849909861574061807f17b1030e9a180c28dbb1d4c3a0864a80b7125402d45d381d60a5202dc0c304621d04111874f0912126c261855d0d2a016a28cc2870a31166e52280630b99070603f890b038113fe0b1932c897713bc25d44f18ef227ba101c3bb0405132e976932d078512c62cd84be867f088411781c286732a2c54184cb150d0aee2df82558b4a50320d4c65502621ecc461898d02a219fc3ac81a304a904962f6922f03cd04262d091ec80f340dc0848079206a165c0928fa70b6a40ac31e85d3116222bc01b8eed007e405c03c9035205634a436e4109824a3e9c03c90350b6a40ac27f84b080f340ac092831b0212040400c807f0352405c2d38493206201e480d85bf0bca12848e98499201e0ce4819854f1121042603c8109203506a60928fa70f8e0aec74a4079824a3e9c3e38e9500a600c481592b1202e06a403c87970f121e143ed81f5203e) (q (ReplayFast.packedGroup 6 0x86a29ec0350f25145e01a87cc889300d445543fb806a22a21cbc69b072d09e63b6827880c3018442c43d58b7e25e41f442b78346269a01ad2b1006900e60f5814e806b162c01c83d5083216242a18415006a15fc2bc8bb90f4900e62d792b10071029e48582b6814b02940538632806b00d424285768407080c39d83fa87ab4ac41ea43fb8e7218621eac0390b0e162c2d783d507f616240fc85430a7e14f45aa8b5b162e2d621fdc4130af21acc2bf43d58892364201cc035093a162a01ac039006a161c1ea84190b150f5601c85570afe166401a8587007e0f5441a884107f6105c2bc40398aae15fc2c480390b16218c447883b23f900e601a85870b1215fc2ab84150a2e15e201ac5570afe1adc2c480390b5e07e401a889e80731c4c329858b0072121c2bb46b78afe1adc958858a8d6f104c3598578807300e42c586b30af221ac2098588807300e442946b38a861a66a0c942110ad194e29f853d111a194a26ec4dd17e9180e1638076850b180c2a240b180d60a14058444d80aa1132106d2b11d3107060b289cd031247fc12883930382083234bc1c70d5e016a344c06513051a1606a815488e300a4238804e8cdf1a6434487d08cc30014964435b839a0d6a323c1470cd114260cf81a30a11102e0fb93c90ee50e761ce840a8c670e7436540af873a02ba2cfc39d0b3d12c61ce84b087ff0e741ff40b1873a02c222cc39d08b1003e1ce800e8c3b0e74330412d873a04b209fc39d027d081e1ce820689a70e742694137873a04da0f7c39d03dd151e1ce85468a8b0e742a24457873a115a217c39d085d0fd61ce83f484730e7411c4619a3ae118c5174613a14e428c4cf90b48bef144c1218d0723b61c9a0d3c1a715b917be00980230a3d155600985548b8f0d1c6244333905a20a440788190c660cca27bc8970f8a225440c84f70e4d160637785e1079d0ac613f92ef05520ac22aac02312ed15461ce81c5011204da29cc25d0b8d14a619a861501ba2de2293c3950d1e0c7a28fc991104d146e6f0827f0e960a5416e861b0a510086289802089ef357495f4311808a0c42266c8b5230108ae048807f074a08aa24bd2ed0322062a230d2b11eaa0b147ac8f5d082a267c7ab44558fe21f946a044438e262ff2216c0eb024110268fa808687cb00c43c641bf810606fa1eed38d095e23940a383b8877718940348772874f0a044a743a18aa207c212dc25b14ee1eda1cfc083011200a21cec3a70742021a1c1c0db27d9064e2e0819286eb03ac046434392ba21420d4c1a908bd0ce608a842c86570b6457d43298e2a183c405867c8623019404743058b66505496c88ad00020f92181d3ab001620ca02bc0570e9902b634780ac83cb0cac0f242e1802a26ea165c6b918990ab602b851a80ef0ea403b42878ef64612135c04525a1080e26b849683bf077c18141e3938215342c041dd80ce0f720d9c0eb012505e6075846082bf11ac22a414d829a1302077c26b0ffd03b6020891081af0e9c06b40e390de1fea068c26b133901a62df8068810f038c197839300ee021c1ca8c3c810f01dc5a380e3003225c44be80d10a16144c288947b186a0eb4a42926b01de03b404387390e0a11ac02740d180ee2d1c0af817901a201dc0d984d9186506ce26480e300fe01dc577801918722f1c0be81b309c651ea0d9c1cd0eb60e7c27b88f70c820b2c198417981c6006403b80d518721d6c03f8aef168e08f45e3861912e225f461d817928f630bc92394851862037407680870a864a7c39d838111b230648fc8bfe82bf038c00c807701aa01fc5778b4702be30ec0bc873528f505e621f88950702206460c9295257d057e07182870f8103461c08c18818f138c188407781c6057c068807709921cd203bc15f01c600644be80c712c601fc0ee807729020d1c1238971055a235441687bd00fe03549238735290a4a7c07684d700e6021c39d88d903c606ca0afc0e30032031c4b1807f03ba01dca40834728f6034426893872915031e47580e2815b0e54101407780ee038c00c897112fa02b41ca831f058a015c063874d07760a72056c68f00ef1a5407180d1015a0b84071801928f6258c3af807f03ba091c4b8897d02f20b8c5978513060a057c6fe8b83105613242668641118e2f4c0678077263e1acc8eb8bd4860b038c00c80ad28f6258c0bc82e3165e035403f81dd06822ecc1628381060a2ef20bcc0e30032035405682e128f6258c03f81dd12e225f45ae817923920b141c08305184d05e628980191bfa2e0c26484cd18da033ca428191003e03ac04081790cd50c161c182f124a63082170c0e301a20ab6071801912d6258a056c0e3015a0a1e075948483cb1ad446c41dd959e0b8c58240ad8e021ddc071801912fa0a7404082970d8a038c00c897d010e0204130897100fe07742bd828701aa09dc65e82c5057e0e0405641dd87c20a4414680c71111038e5ec875d01c6178c32340e397b207743b7873b01c610d4653920303ca0b8454682ad192e289c182832928d60e72194c513049e1d9441f92a314ce0bc437c8d091042206444e882911ca294c92786d10e390c1607181e505c2325c5138bd903ba1dbc546873b086a329c90180e9270e132419c84d1073a48042298463124a2a12156cbd903ba1dbc07181e505c22a343ae890b06da0dd41b88a2714ce) (ReplayFast.packedGroup 6 0x5e688183bb00d20014871844d1d6505060b98294823f00e4a28938f007200644858293010e155422e9180814b010c340834300ca2452042c013003602bc046404f8a3e021a01cd2b1009e021408f8eab03523d9401c819b014a06341818115219d029601c819b023e013c0d481411ec900e608f804f03523d942f186a709d612ac01c847b21aa04c4052856708be21c43f19388814b013c08f803908f643540d48f65010a3aac15b90528073178c027811f0d4e06a47b280851d5600c405290db0032242c392818d094e09c498587e10f6a05e401c8ab48353013c04281a8823f013c042811f035305cc0f3411f83f6013c0d4818d014a021431a842303c21f7445782b90c1e047c86e91b9213507ee02781a9031a0294042863503f623043f181e083f746ec3078fef0e263fb20d4c04f010a177c2ec8019121618d424a859d03c21f74457860d0be206a20f0c2711a7200c474041a98d1616320bcc04f010a3aac0d19052828311ec051813121a9047e3898719213903f632a8131035102962f181d10efa021c29b85d9023e39942f181d10ef61df468b848d08ee123c02780850bbe00644858b4302c603f426d835104ca029208fc5e3009e123423b848f010a177c292811f256206340a090d121821134756414183a21dec3be80871a2e006431a8141077a05e4493855d1d4a433c8638055128e04c465c85f10be6025c20890c282f3021c0c68879129a147c094844d1d023a9c11b803b1a724eac32a83910fb2226c43484cf08bd050600c890b0c6a42fc85d8ea31ebe47ec4a3894d0bde066c2f880b3051d047e0e8877b1a2e0b245da843d0e8e13aa052c7ef0472105c202804d0b1a19ac0a08258809f122c052804902f20064485841517c203dc09483bb095611e4248804f092602140fd8f9d229a44fc32a811e814b02940bcc48b02f2013c04281e1092210540fdc63503f600c42ce894704e217cc2fa87dd22323fd445791b90572184a0fdcebd133e3ad20f0c48b0bc62a8c68b841f020a0afc3d88605283a11e428283d903c2147a0bcc48b009e11e489f84931f3a05e40cd91fb03f50866176860305dd05e60278493043208d423c8178846b122c7ce4219809e07ee248848b229905e602785e30d4e13ac24584ab227e1954098811f8432117a027c04f023e0ce419d847903f604540bc912283f70ce4389823508f2142c20a8aa30a020cec00c890b0cea1c942f185cf190a07ec06d81d483f7142c2649307257a1a9426b8c3d16c22c2463881fb0ff108d623c8635023e0cec0178339046a013a19dc4790672047c02784930c6a04547c188751f150ce6042804f023e124419d841506710cee248811f009e0cec08a91388677124408f804f0c6a04544a385f32215047e24980850c6a124419d841508f2047c205802d07863ae2205c63511263ac474283c38be626f20bcc03b02f1047e7448ecd1d6e3b0c32a811e8677013c042833b1cf6044c75f433b8c6a0214248833b009e26b40898ec08677124c7368e7d0b321b6446087e31a71053676087131d7d02c6061895a814b029420f404f8bc6074400c890b0a16124439284790bbe178c2ec833b07b2124423c850b0926107c02780a5880e02c2027c77b0e7a1ce439d80191216142c39285df0bc617641e180a5009e030c4ad8ca10ac60532052c01b003a0afc28f80a48787021437b433b8a160064485841503a205dc3bd82878186036c4ad40c381862a7c2878aa4846b05e4087889f0fbe230c78a871311d215b43224179913e1f843da87d910d21dfc8c88511233102c623c80850bbe176424880b124ca189455180191216122c20f84050b1a0b2c1e1829481632a8c16485df0bb2006448580b1262a4cb421d806f244a19cc18384688163177c2ec8aa3059208d4052d2250c0a05e2042c5df0bb20a4c0cc82c9154602c40de81b7010a0afc2cf80a508f2001426a8405262a48940bcc09b0ce502962ef81990162022404181bd036e021415f859f0032242c0148aa305920a4c2ec80a5262a0afc20e82b3244a026c3b840a5816206f40db8085057e167c15986cc810b021405882c908f2001420a8a470815021605882930332177c2ec8019121602940db81bd037605e420b808508160224041890b00520c6c0a085470fa616120bcc089010600a40de81bb094e11ac042853b094d02c616481990526177c2f180191b3e2614143804102f202c4275833b0afd0a1e2f180191b3e0afc164828709d610ac28187a1083a1cf415f82c903320a4c2ef85d9244a181412c809b0a962542281c47914aa4692215d1850c96001431086cc850f0a1c28144218286060211bd2b11d5502c62bb8c8e80cf0584023830d033a0af437a893f00ce02c20b9c237057e05cc0b08dc3127e021a11bc23705020e3404342378032242c11b414da57a053427541998af210841628041057a176423d848d19aa124400c890b0b4a2a8c20d860508564c54312885503321a22210c42119aa0ae48a885878716021a2bfca55148910862468491084215e415f85d90b4a1a2c912457989221694371865917964e3c311857900820b34043457989221234211406d989e01b22bbc5e31a2d115e2d284570bd1142600c890b0fd900d601a85088aaf00d48da452f806a14ba2a1c035273106b601a81ac8a7f00d43e7421b806a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c42087b5029e3b04002842501a21e94892414f8b3a068c9d5814f001a07cc0ca8400836744e4016803b215a106420a91332816442a0d4c7e5024e45bc99240a59e2600dc89b91b10fb645b489c863f0b3a0bda04cc4931216169c0028085080a21b40528bed0f45010e02082c4806700cc02181a928a1010e01987870e76039c313816b25464a4c0d980430132005402082c5061e003c64d825f0f72346a04cc627001e0b32021c043013106ce313816b0032242c0198917038a499c154815a806706cc06c8627036632dc019800f0f0e1df439d80e703d6530401987870c4e039c007873b0efa06cc65b81eb20e6024492f932d20ba07a420a906883d33a7408a800f0032109c51c41b38066003c04887870efa039c00c8c1f11ea3a74004cef7211200248394033801e1e1c3be877b0e76039c31380190366497c0f483d90066006c4a540338122242ca138033120607ae46d816b102107a63c3800f01ce06cc92f877b0e76189c00c890b196e01245f541b3801e02443c3877b0e76039c0f385c10366457403781e905520d54007809103ce07a407387870e761dec2e081b300de45743138423083a058c2e4870d090613e44a6897483d3039c00787870e761dec04881e70b820fbc0d9c683268506a600781b304c613320b3c1cd043620841ae40e78542175c00780e70d6a016c096926722a238ac11140e7854217742eb800f0c4e23c4096892f055617fa003cf4725623d040f48ecf000e10547a24007a5623d040738f49090a00b40f58f4d1ea21c4c00385a7078e059c0f68f4b0a9e06a421284271e8616fc1f485e5097a217c1ff8c7e83534ac47a080e71e92121401681eb1e9a3d440d488611172262a0d4d2b11e8207ac7a680e702ce3d2c2a788671ea1039e0f58f4d25623d0400381a9005a124427784530b4e07b407385bf0d2a1792073c1eb1e9a3d2c2a783f701ce1d445e78c7283db3d347a5854f000e003c5dd8b9e835307ac7a684ef08a60fdc9588f41000e169c33a86551ea217cc2cc871303520f1c0bb81ed0c6a003c30485eb117a1b0c9e041ed8bd2179413c8c78835307a476792b11e8216b40d441eba5623d040f484191d9d001e95880071e8107a69588f41000e07a473f8f5101724ac47a0825f000a003c212859d022609b43209259018215943f081eb1e8a219420984030bfa113c0bf8f4c83d300247a841e18b7e04420d4c419082a3d342b78f44813b01fc48585710af61462003cf4f1e8e190c04e8649000e10540bc8ece800f3d442c88f470c863d142f98d29199e22dc46088b91e8621043f1916d1b1a001c791417982262a2204ecf4f1ea23d1c06a809d1d9d044612a800f17950026088859d234e22ec3f080090df905ce2c18227045e1dac1ce82b506d10506249849d0dd5047e971853e8187003c32440bf8bc21b8c47940b1919e024204cc13b1101013e1428912808f177400c890b0d5e246435a86b1055e1502007c047001e05cc08f8019058a0afc1c08295130a010c4a293e71045011e1c68019023e178c68b800f008e05cc0278985104e021a027c141001d00e689591271d76447489680310fad003e02783d90bc607443be82c915461a9c08f85df0bb200e400c890b01324d0c17081e108fe119423181050b1a1e2c3b581fb082a036c3c78265055e07a40074099809e0f642f181d10ede1a9c68b811f0bbe176401c8019121606a404c80b1183e261413589828163030c2ce80390bb2177c2f18d170d4e07443b7804f03520b241ec8099017e104c20384050c6a02c47cb8d390fba200417682c7283902c62ef85d90032242c01c85e31a2e1a9c0e8876f009e06a404c82c907b202fc202858d080e104c55188d70161030e2ef85d90032242c01c85e31a2e1a9c0e8876f009e06a404c82c907b202fc202858d080e104c55188d722563c648a28113016302c46508a7309fe525204cc2c90032001460f915301863c647cc82bf02f2104c91287b1013245120bcc41f03da11fca1c83ec8187001460f83d90592006448586350b3a09c43f087dd0f4e22bc8e0860d0be2163411280c3083e05e423f81e0818718d42ce82710fba200417682c7115e46ec3f087a70032104c11a893d046e23b40608f33018651849f342379e363b942428958846b449c800844d08de43da112ceb31d0e39dc20988ed1d8d06a61ec82c9003218d420a80bf000a06a41f681ed0b3a05e48e085f31182251c3f18d391d0d07b6895911521f23b2421382a48353001420c83d905922a8c00c890b0c6a078430c84650b1a17c40f681a91a6644ac08a8ec883db45144a38ec68353006414340bf8032242c3f783bb05c203da04cc1f914d2289a027c5e303a21d5c353811f0bbe176401c804f0d1a1074211850b035208dc00c890b0c6a127c958859d21923c046ec8f63046a044c602920f0fb21f84060856d0be23fac09387a710ca07b42c687b1044a02fc25a84250132405422788f7275605ec17c41a9883a4d0c15f92250d161292027c5e303a21df416486a71a2e047c2ef85d90072006448581a926860b8406c804e835300644858635046e06a420b84a90d1616342f88d32846f4ac486c4235a4b23c020fdc6db26860b241ec81e108fe119420f9225057d078600c890b287221442039439098608bc5f041a9a562431486c899f2191) (ReplayFast.packedGroup 6 0x19ac251846703d5051616280451386124424e84850b5210540a4814503ee4f240fd874b0a921fbc0a8808c83f7291c42880c90afd07d62ce86c0812b054404a87ef134229cc45041ed8926124418f41eb83ee4f220f4c7350535069e0a4836b0fde24e442c4199803e4e520a2c7bb087219943338144829f42940a790a9213e00ec9a0411d83320472005c1270fca0c8c8be800b039106962d2804883230b945ed415192720cfa0a7d03d0da642a207ec5b30b6210c442d83fa8133169c02580eb04be001404c890b001e21b407e41418b7e012208ccadd034e2472057c0af02b504565458c8105ce30ea004c705023204fa003c0091d3a001c080807f01d603542e690871dee00dc44288cb0fc21f744328801115e4224a61814f0c1e0bbc5a9938720e610942274007800e5302060c063028225ba003d0890b3a242c0048e9d20e603043249087022a033420a906914fe17cc4608ccf0fc6417469c806504d6056c003414fa10e422482e941f20e5045677b80c1210e41cc3218113022a055451f4115a0e6002474e811524a61cd400f820520e6002474e86f10e6a007c04385a314e613fa08ad0730182421c32181791ded030683980091d3a03ac4858115209e097c0028045001e034420a841321123bdc842859d0c82044c01b893d0182422c0fc849d000d034607e81f701a218a4486413395264e5208ac3cb29810026a608009211241cc20a827320d103f60a780d080fb04cc13185c100fa03f42d3804920f6001c01d86c302521ab4051889b0caa41c40a184791d22069480540fd88e601f600e8839001e170414882630046005403e85a70092128424b932d290a4e5203ec191041a045410683db000e00ec2e784fb256234e403e90550fb21f7c0a88869274e03f48264191a5623a6482484fb08990546a608007034a08320a0c033252104ce34a85a50263170402440ef81ca059a034c51d0405019e2bd85730091016639c855e80a70f9c16e40498bd6003c2f2404780060b1201cc0eb15e100be11087d08007012420a8003005e003c068803901d60324a638497052900e6001802f082a003c068843b0092169c485814f0e961cf43a288a10322050433882cb01de07a49e98294805f105402485a70eaa05441b587ef00d2497c48581308007000c03380050b4e00bc39c864b15e100be00180050b4e00bc0078ac8805f000c2f685a70bd60064402922f008e0ae48a8875c8007019c02380050006105402c803900a604cc2a280d5057200bc46f832a82671d0c39c81ea80a70e2c023403980b2019c02380050006169c20a84190bb600e40298493026624bc3bc82b90c0e0f3a029c6c300920c6c029847925fe24bc30380a903ca048a099c4190072176c2d384a1008e001420a848702e205b40bb80cd01aa0e0437a82650c3a0a5201cc5db001e0164250800508320a6448583c7078a474c249848712f200e409982e31281016603384a100b20b040f64067800a000c2d3874b0e7a16ec0338a4d0bd6006425088b303d71b0c20c86eb028211e4029406788321cf43a580050006169c00794450d861bac0a0847900a6016606a88e680a71574029805911a21f8ca1540598b3219f433f87130caa447a029cebf20f23e2c89185a1056d011e00185a7008e1d2c39e8059001e014ca2240598b76270c00285a7082a106452685eb0c6a00643f686c3094219444598059065207aa029c141063d011e03384190e52001400185a7082a07d402c80d500a6237c2f485ed0b5a1b0c594804680a723340fd404780b2011c02941fb88321ca406d836483eb07b400c864b0ef622ca0f6c8370bda12840f6405980b242aa0f6c7e902021b5a033c5a701aa036c00789c3000a28cc2f284a1062e2ca418f8de304ca019a0f5c89b00623afa033c067052901661c88e9f0c264284018941280a742ac75f91311f9e168402980310e2e148c1638058829f053c21b41918e6e11e4471414f8fde01a4098c19101ed03462d394ab251e179202dcb290bd9011e1948715058500be023805a800704c40f58003005a053c20a85a703da003c06885e50b8216fc017859d28561f643f087850f6a07ec837906303ea3eca0fdc1a312424fe2068c0d5001e000c18d81e9029e169c20a841900921fa407780d1094613640f9d2ed052907b60f5814f022a1b1a098c131212905463aa84368263105488d8419229a000c01681eb005e07a40a785a70092068c18d81ed02a204c48a1847901a207148a5854f15fe2b045818427001e128456290fe83db00bc27641eb800607a476684151d7217cc016814f007619041a541e9882a01242d3825f000a05240d9831b001e07dc07793a501a233f42f24003890e10540b681b303d63b147668eb908323b2c277859d03d2000c2008cd310ad07a62ce93d104ea1c643ec81e91d4107ae20a84870926053c20c803103d607b42a781f3228604543cc83e500a643fc4538fde83e700c42ce82750fc22194320811508a107b689e914b222e16749e882750e321f6485981e990d207a20f5d14d04e644620a7c4150832442c89c9133029e121c0b6912503663b04018859d04ea4f443ec871910d242b40f4c84d061a01e20d9c049000a05241ba414fa272167420a910b0be6106489985a7009202e401681b300760db413a834b27a241ec18d87d90fc2)) (q (ReplayFast.packedGroup 6 0x5c0e24039a62a0b1c2e9890b1f6e412c14a8db12172495c3f587e5100e1f649c48f61002e00e448a901312ae431a033c24301010166629937f0a6500e609d81af0b3e253a009c47b0922047400782bb0dc6169408880671732511424685c1013a00e499684230836004c20887d10452088402c8504807302cc01c8435013902ce1db809d8b9e13243718039023a003c15d849102221694a2285bd0b82125404e80b301ee31ec6308a8705ca06245eb40f78cea03dc5409315010e0d8451381910e46237444e80fb06322a120c8c6a30d4229645b18a8281ef19d407b8c630312021c1b08b5d03221a8c3508c0d16c631b20c8c72311ba227407d831918e903de126867505ca111c47f86a30d4203dc0c492f1180d03de5e98b63176502ce6328c81151606240c8409d822211ec08e800f05761b8c01c848d00ce124426485a50cea173c212842308360fdc0558411013a02cc6408a8b01ee31f2059c425272a116c05981b3049a08c40eb40b388b6242c63d8a8701661efc22240b381661c7a0d9c1b511fe06cc1218383145906d648589c90167036405941b38ec61b5447f88dd042e282204ec09d27c106a64a190c2823b124408e86e30b4a049201cc0190dc6169401c41a39d4a068c7b041a78b8205ac024417f85660afa0b5c3950d7651240bf85750ae60b1415e819d27e613d40b581a7002e20420bfc38928920dfc0bf41a7872a0c7a0cbc4e9085222d43e8411f839a059c6ae811e831b4dc49778a6d0556244a0c4c283262905967698f890e5e3cc20a0c5a7028103060b28251018224ac0448876829b053475e417f8cee021a0bccbed03e505ce19181a91029055e31587370c5e0f820a7c759047a10fc2688352829301fc48581c102ca0e4c1288083067e48a42a84145927e0a520a1c6af0ce503de30b876703ad032689b8fd101ee3ffa016c0c9005a44e47908073058a0afc0a491a713521f8488d883d0c0a02d469690e104da5072064c02d1e42453c44287dd100203240809139176e0862064c02d1e4244e43248bb702f100b601681430b360324376801922722edc6404143829e10540d9402d805a055c12f814e805b020c0cd914b212a050c3cd914f028a03240b9802d00764e243f087df0fb61ed440b916d0f520d34a0a9143064243fc091873e82e701fc485805f055a056a0a1c07f1216050c02f81b9055a1fda0a1c02d007642548a593890fc21ed43d491430fbe205c7ef819b02861b0c59e92ad00f219c42104143805a00ec84a914b27121f843da87a922860a5c0078b9900fe0c7c18d8d2f07020ae40a1830b25de2f620abc0c90dda2e8a0a8c03127c601ec0cb87d9068a505a0a7d2b121c105262ce818d028a3b341368586828b16742e2412d85ae1fcc16c40ff99020d1c61c40fb8a4a300207bc5f52762115445b40f395b630da076c023131d0346094898503364eaa064d0930ab6001a008c011051103060c481be812700441d340138026024a05fc2470b8d009e01382e080d3135c03440bb8c4e23c2058c26702ad02be3ec80e101be1e0a054c4dd09fd025634386930fa1024e01180a905bd023e60c8aeb06822fea00bc011002e004c37a408d853e254a042c00f053901866418a8d05ca2f7201fc03f01d6003c04985b704be1dd48c2877505a22cdc27e80ff03dd00fe15f85dd001e030405880eb007e0e942eb812d0d2e060201fc0eb001e024c0da81b91a3100ae01f80371dfd007e00f802b1a1e12740158d0f003e1b0c2438499006200dc73e8e751ce639e432a83fd2575017e0da80608057007c01581bb08fa021448594010126019402f80630b9a02fc18682c4810b007c01584d9037603ac076801f00561254075808e805700ac00f808501d61bb424e849b08450216485808501f624e4046408592160214032808d01761164057869101290216485843d01921d2c39e87450c4a18a431680850b02115a05dc6ed010b242c39b87ef087a02140328a9117da2454900808c811f4e445e6401f8176023c26c84e309ce127c8a9849101a24e444cb864d0332007c076d2ed0b99007e00f843d01f64692068c49f0176023c23c84d909ce454c248802b01d61b9436f80050b4e0f341ba8bed1216367c98a805f09aa134c04d88f28177132424f9153005600ec01b863d01d6097c002890b001e09b44cb84a101a2101c8b584050826100c16282f517520e1c3208ed902fe2a5a047c03b1929007e5e6801e810313dc3734057895a0c12004c1ed001200143e08081093a0024002832700ae02ec5d1405781020114047816d10b20b144e1819d00ad02ee00486608103002402280ed0622019418f8081090a02ec04640ed8012001423082c5029e03b4040859b08c2020c07b40ed801203cc07688b281ef002400281e9029e19240cc408180120c7c2d48045090a006403f87350102066407b8145268642920a2c9c327d2110425f84b1043e1d0c0b9831481ef00245a981ce81db1a9439a8092819310e428a843c8013270c162814502a200241eb8045082a106445081490192128c236846501ee2682064c41502921d2c022848711c607ec09d85c301d900261628415029201144e1814508f205441eb88e3011e0024046863109ce0092004c11b019200220a8c14502a2124c18f4151858a05144e18045083210540a481a7086e) (ReplayFast.packedGroup 6 0x16fc01a803b007a01442f690cf0b4a43441f782a902c6009418e808b232a13c40b589950e26432c241894d051901460158035007600ca01ec5e901ce012201dc03500360fbc1548163007200ac0f084b7218e00ec18e83eb0642434400d8039016e3a9401885a104e21f64093803d209601447b081a323f5014600b81ae807b434432a9013026a0be201dc01b006a058c25b90c707de0a9c1548039005616fc5a98b4307e23edc0e3801d0022433c185904b20260c8c0364039a096006c0158179006a00f493282a9003600ac01c8ea5007602748f687d910d212ac028818b00aa04ec09e90132746431a02ac03b006a00f493282a9003601440c58129005600e47b081a30145014600d802b006a00e400b894c807b006c5a9803b803600ac01a8295007314d46d84035810e0edc015801b004a0e341c58b291a5e00d401c85ed063e0c5c275847d0972370c0ce8017027615fc0c5829480730e2c825933d006a0c7c86883b1043e0ecc39d8b29071a0edc1c780252192016436884c323ae120c28690ca806b0e2c1d8821f043a0ecc39d838d076e006c01585bf004a004c2d290c900b20af4261880d0902106a015c6491a9e00ac00d90cd006a3bfc17d816317420b1c82589af053a2d2486780390d9207d201cc01b07de0aa4012890b073e006c0328025014e03447b04035a19a412c00d802b1a9e0b1c01a8f610c9e1f7440082eb0756425c15c83ee806b4334623802b0fb21fc401d8035053a01d201ac01b004a0194053402ba19a006c01590cf0b2200d415e82c5053a0a5c137887b27a61f6417f8321024e404c18b83150cba12248634035806a21f420e4035a19e0ae47f485f51a9e34ca015d0cd003602dc52f8ea51f6e412c17d8150803700d400d864900e9006e012802b006a006c02d8afa803700ac00d803501224e3c043401ba09600d40158ea5003643240d58087271e2b0200dc1e7006a00ac948801b0592064c7528635219e004c86880390ae6026c01881090fba22bc067403983ce00d401582c903260a2c55183010a1215140924035818600ac0438035005642e46978b2907160ecc1d8873b043e014401e809d1f6e0cf413785b900ba1f643f2934f1fd200e426384c508fa11ec0914039876e009402c803880a342e486682fb01ee311a01cc4eb219100d6015803501721ba201ad0cf0b3a3a9401882710fc21e7414e90b900aa3bfc01a904b195a432400990d100721c4c865848f08ee3d840d1852c8073434486782b91fd217d42ce8ea5006209c43ee88af0fb21fc4305879905ca027a01ad0cf1d4a0a7484b82bd2096167401882710fba22bc3ef88250fc21e7401590b9195a0eac864801321a21c541bb834f27e617c48ba402ba1720094485802b00a200d40cd80710072433417d87211d4a412c0428f6100be500415689152192431c3698056810b43346a7822c8073014404e803500e2066c01590b900721bfc752403b858e0aa40558084807302741638025121601041498fb70aaa16e402e87ab0a4600e401d81b91ec100d6028802b265a0b1c85c8025006a166c04e829324463eda01ad04b077a3a94018805501661f843ce8cad219200d486740859fd2200c8614035a0960a7400990d11d4a02cc3ef882511861f6404e8085058e00d204fc2b91fd2200c86182b91fd2105c22190ca806b1fc47528031017237341e888bb27f2068c122819f020e027c1b682b904163fa42fa80a1100600d428b8b5516ba2174222409f9ec2433c05c8dcd212e0eac38a837906ee073423e853d218e1f0c5ef820080a303ec0488ea50062412c015932d058e42e401290cf0b3a47b43ec87e10fb61f943ce916d24ae32b46aa8fb721924334009835900a20ae416a81dd062e0c7c087813b002e071c1d1830a80a3009407d80911d4a412c01590cf217216748f687db22da355486680310fc21e7465690c90026434416387d90fca495c7db85c10fe2015405c83bd1b9a0af47f4836d072a0e2c1c985f50142096c151809f02222afc5638b3715460b2405d87130c3e01448654111806a2c9207dc02b01f6010408886270599044601580fb00820b1c85c802512162e846a781110dc20b340ab85ec82233d849c487d90fca495c3ca8fb681f703ec867410f858e18d49338b3f05720eac84b40fb833642e475280550b3a0f42067c6d9251206a2015c02b265a108c20e82bf04121e443d8829f054e14ac4a940759a9e2e82015c0cf209600ac77f90b900ea433417d91b101ef1f6c8b68d4f19b101d61638025013a09c43ec87e10fba1f943ce880124ae3edc149827f1d4a0154087807505d2066c1d48a10819f00ac85c86c3019e00ac5948eff004a03dc51b8dc9021e00fc75240f7858e027413887d90fca495c7db82931d4a01540878798819f42e49a090cc804b01fc9aa868501ee5214075811b219a00ac8258297004a42e404385b304fe095c96c4025a90a03ac342829715762d4c067802502d203dc10f80cf004a52140758685052e4f4c6108b5302360dac15f817f06be4f92067c0f7290a046c01580eb219a46c43ee880102020b1c0fe90ce804b52140758685052e4bb45a98abb01ee046c1628261043e033c9aa801927a600946df91ad06d61cc417e8a6f072a103c206870b0f020fd207bd35501aa1022059d1ed013b16748674081826e))) (q (q (ReplayFast.packedGroup 6 0x257c9b8801b24c60012013c75f0752372403b83991216009c0c691c8804f0bc45938c0d1ac633f463686ab03061124294821a80470e0403b82a70579003e60c82e7184d0036006800f12aa00343be81d0801b00c49438027001a00b45948022804f003497483b7004d00b65d592c7004d008e0068d2f076e309463e933d071e0e2c32d8b5b18fe0dcc81e400d965200c42a693951a5e00b498e8249267a0e3c0ed838b0046018439d87390762072c10e800d12120d9c01c82f1006e0b94606899b190100b62a69395258e00b450a8aeb049a4cf41c78035156500b62a69395049200ec96392e9267a0e3c1c5899b005a26c45af8973190900ee96392e917f64cf41c78b410396304201ac1cb161100c6697933d071e0edc594838b03b60ec43ab873b0e7208ec10e8031263a01840118027006a0034484836705e200dc01c82e519021384606403994b2053c545403797b613845d940358a26072c03384d1265500c698a895f25d609dc0188b091906321463f844b182100c6932829f262a09dc4af803118fa30945ad8b0326d2302a018d265053e257c01883e3265649fc26881d514a6226444a81b110322fec95f8b40806300b41988b5f1682266c559402d95d630a44cd8bfa804f31ec54382e517ad008e5138b5d05ca2cba006cc2714ce0b945de4001800a0a4c000800d0046139c0e240238002003c0068527000a0a4c04381d3272a078c00d81190992004c18f837b06da0e044c38023168e30dc0e58c188047008c1738c7b16ba309c4eb89fc8047296432f8a8680372bbc58282e714290056011801507ce2e5c0c38ad10fa1003600780050526021c0e985c100024e545cc8211003e06940c0858f003604a403e87cb07a6249a000c00f272a4ac40004005801e4e5414a80052562006a005c0d5024203ac958801b000204040068f11226a3e2c465859703f226940059130801b03ac958801b0202003420980271e1e2fe48834027a562006c00684130002265c8d887dd115e009c53f8f04804f4ac4000899723621f744578801020208cc04b81fd27620b1c2f8941c801b03ac95880010202107c013802d1e1a1cbc92c82331ff61f643ee800d012e18140938801115e07f49d882c70ada026c9f389b5204900b69588001003603ac013841f132e01fc08091b10fba2004016816504d2181405a809119d6494c31f81fd0e0a24f416380a501360e12016d2b10002006c0758027132e46c43ed916d0fba22bc3f087a70b22011403f810111da18fc306893d0ad217c47899493020a174424884850b521b0c39a8f0b06864d0a013c1011e1e44bc0d08f88804b18c494e400b88264422000c0010036001e249849d0016001c24e80468017127400580470dd9002e24e80251746007c14e816d02c2018c8d289c30d520b12000c01b0002002c24e8493225a12642439127223a1954012912b07f223443f1912d2256166413740258d860092005c00b0d86132424e80259346007e2d381308017007c0378487093a1324025800b0dda125c90b8407114d002e00f85cb00de05b42438499093a002c26482670096229c1f983f1160e10cc0128c85170e009c3354025829a06ac0ec401f82da121c24c849d0992012c00f86ed174600942b0866317760452012c4c904ce17e49a180ed097e130439d87430e9601ac28f8252803f05c42e085a702da121c24c849d04ce012c186801f0e1205dc35f8707120e000c012828114e900965d182bf0286489200fc49d0b82169c24384990992099c025801f001e009401681d504f20122016c85f0ac215643318a1b0e7a00ae0b0851e804b13cc899401f8992172401589608017002c2648313013244dc01685972759002e26486750132002c2d0830d04de409c3ef865727f9002e005856b0ba9002e2c9939f188d000600d801f0002132424e80078dda268c14b8ba28003006c000801f093a44e405282b901910006186801b0002121c00f8419082a001c00590771f9a409c8909107064612ea005c02500163e94810902902564072012cfab20e241e409590648017164c367800b1f8e2da47df400b8d9e164c005802511921c4c1ef9122800f3f2c83a912f204a168488f9131220a16d432b83c112ae17cc3ea40018036007c0038001006e3bcc7708eeb1e1e0c8c09c87e70391001e00384932045001e2d082710fb2007c0038657003e00c47d5907720f216d41df9065082641d431f893c8063168413887d9024e00c47e6895708f24482018c6570b4209c43f087a70fb21b3c00585531ac23b847e787130e221c3c0fa8fcb0c6e104c7df83bf0d3203f44c44007a2523f240058006803f124c189830d0006026400f8fc9000e3aec896902300620c8c9ea8135090e447200fc493013200d401c81410d86121c1ea801f0b4211d4138403980723a6c7468e931d5e39cc191803703e235fc8cb4039807200c42d082710fc21e7401d8fab195a3eea01dc5a104e21f7c40b88c30fc21e7401d81ab195a4ab480c403b8b424e7480440398da23eac74d90590062465c2d087d900f61e1471640358926026483d8ec11fa201e40188323006a1b0c0a090ed074232b201ac1ab02e604d424391248057217c5dd85e6804b195c005867a8037006c01c8035005616fc01d803d0b4a01442f6802516a651d439b82dc804b00e400d80b70056) (ReplayFast.packedGroup 6 0x21c6e4890b0061005e0068dc9052e003404393150fa6372448589130d5e20240004011801a3724043890b04fe1f4c0088b27006e083a008c00d010e372413f85550012242c00b854d003e03cc30d82950726004406588590425007e00f800d1b92146c043401f801a09f4004801f183207341cd8a71047e003c08a87611b92021c4af8c310c2e039413f8555003626bc0088c33052a05f43508a450aae1be44948c3c803f00340438dc904fe0a9c17e812c802f00346e4808712be00049b8400d801e003451b82e516f64b1c1db8967071e0e2c908808d1361005665f88a4801f002461c800d1741002648583a900ee372400a824b05ce008c00780170a42320c3af86f9001202e400f88211032206c3d6882911aa009c010829f055600a401c801a8053318c072801704960e64485851b181a207c023813316ba05bc08b402198c60394125839907524bbc01591c9103e11240998615022e0b6c03983e6803f002400a82e70a42320c3af83a90046003c6e48077121600840138c6300521854315862f003e4bbc01591c9103e150c486889515261324a1d8c7a80570ea41f792ef181a472440f86ab006900a603b83a91b92005417380090042008c00785211906007c97782db2392207c110822f1a31007e14f92bf003d009e1d493150c6206244af9265050217bc8e4881f05560ae40ad83e1063d00861d480150046003c173852119061be400b8077004e0d7414f926518c6039403b83a91b920054011800f05ce005c2908c830df2009c1ae829f25de49941f7936f05e2092c3af83af105e0e6410d803b0052006c636832500560c54334839318f64e54010827c8077086c1ae817b053e4bbc60640278012005417383a90046003c0e6801f81b62d72004c3a9001209f400f801505ce14846418023001e009c37c80170496372403b83990076303401e8045252a011e0e686f9257e059c41081830f9231b46a281ff0c8e31ea022c03d0752002413e801f002a0b9c2908c830046003c6e480771216042c07285f718c631ec31885ef0a7100f600a82e7073201dc1d48dc90496008c00780170a42320c37c800904fa009c01d8c0d003e07343af89d7003647240bd83af1dd206b4417812f2712052c057821a807709fc4af92ef066e318c14f817501dd00261d480150046003c17380171b9201dc4858393003a271400d82ab001200e68e480ff26e200de5368912801324d40048930803f005408981030752008c00782e70a42320c37c801713ae092c6e48077058e0e644858027039a4b2c63d801f0a2231d40348b1718da318c014816704360a7c2be882f021a493c30a92ef0bde14e48e44029802a0b9c1d48dc900ee05f40c1801b0a36303200fc6f90ebe005c15f829f257e19b440c814711ca24dc38e401786e20dbc641839716b9005603b801506b2299a00ac3a9192e09f400a801b006e2a246e4807707320dbc0e680170172148454680d9019a007c08a81e514b20d040bd8c17105a20bc40787c90436351406e8a871702202200fc3a9002e02e401b8c9704fa148454680d9039a0dbc00a801b1b9201dc05f882f10521f2440c859503fe342495f850b0a22051c178829f150a0c6c34e868b02be038a00bc01712522a3200bc3a9192e09f45448769002a006c00f86f906de00dc00b8029022a0d1c05f871b105219d41dc4029869e1a5418d83dd0a262a1c40483b50d6a358a00fc6f90752325c13e801500362a243b48037073218e432082bf03960a7c54392bf1032206c4148449030a1a7c4048114802f1be41d48c9704fa00545448769006e01dc1cc890b002e18e432082bf03960a7c1548a87257e206440d882908921bd4927869f002220243fa4017802e051c1d48c9704fa2a243b480371b9201dc257851302c22a1c28f874b0562202401540158752372403b890b0072007413e803b002a0aac00b8089018a013495b8295038a170400f86e5009e10bc259401d8726030200ac0770752372400e803912522a34485803114ce00ec154815b002a00a201dc039057d005628d83a912160a7c15592bf103220a492780e9002a00ec14b828305a612cc1f0813f037a1bb201dc5db12260c1c2594015853a178400a401d803a020c28f92b7012500e61d48dc900ee036406d80cd04fa00ec01c801d0106051201cc3a900760ae405c80771b92146c485815b00720c7c34a80e8807702e44858077075237240188a670a360fbc932807102b600e4074852702662a342fb8a93150d00e6485802902b601dc1d48dc90062299c1b787ab0a36296401b8a89182e20b44178829101e1f2440c85950a1600e41789313042a0d6c5418a850de611c201cc90b00ee0ea46e4803114ce0dbc5448769006e00b418d8a8d0cea0654542846b0e5900c664580d9006100de1d4824f048e0904543801b15b6289a01ac32518d900ae1d48115002e051c6e480770732242c018802b001e092c1738c0d103e05c413e836f039a312441787c903fe040c10d817b02da006a015c3a914b203a40158171144d00ae48580770752372400b803114ce0454351948d04820dbc6248829005618542a18357151900c6153838103be024c07a402d872a0c5c18a81590cdd009e178836f039a0d3c1d48dc905ce092c03b86f926de207441088191036203c414924f004e207c07f92fd04fe)) (q (ReplayFast.packedGroup 5 0x21c31380c3001e00140068679000e00ca002c0090022001400080c3001e283c04380170066004c2648b91270e2c940b8837a802f192400040118002030c5cf400f810e2cdc00040098002137c04340058002021c26f800509ce0022006c00101862e92004c00509b600040618087000a001c2648627001228840b6800f016218ec94d800c801f00040618795059e32ac006cba5173e2c9442380671711002600280010186021c003862700121e540a981b7059a010c15f82d30c22081c2114009800a00040618087000e0004061890b06921842003c6270cf248bc009816a800b021c00080330c9100064858009001e00340438dc914e200445ff8001022a1d8400380311832005c45a814904fa08fc0e6801b186e0d8c00281cb187a19bc0d389a28037021c45a8031183209740c7801b05060a0400e85ef073e020200ec25d0e9618543188c310a6234140728c3d04f630ca00dc555073e0a5200bc4c9001a002448580871b92001c0188c1900222ffc00081150d4629c4272816d09b630dc1b18c33049a337c0c18899101e001413b833505e200b418a8c3d0726072c13e4005a62a001414b40078a420034004808706b230640088bff003605ec538824500021fd408a837d1372003c61e800706da0e4c13e83c9002e06b417980df01c2052c65c4007801a002461e808706b23064538801b048a004400087f5022a2ffc1be800f192e09f442483c9002e24c4178810b000e0c5200bc3730df207340bd876102ce14bc14f861724ca30c2000c00d1b92021c00b8283001200840008c3d072a1a3c0b580d2800300346e4801d04fa00240088bff0002006c0bd8a71048a007c60c837d001e008c010800d003a09f46e480870012144c61b8695101202f406386af0bc200ba011c6f906e6021c08f84f701ba03948f88095186202a461b4021801a372400e827d001200445ff8001003605ec5388245003e3064043801705060df4007850b015a30f442486f90042190408f81c301ba039461b80951862137431884ca8043003c00680091b9200040568c3d0eb6007400f88490a1609f4538801b048a306434a83dc803b00346e48087002e0a0448580db07260c244e28095055205741bd4001800200346e480db003900060068009003e30640088bff14e2021c007827d047e0734000802107de49941928c311866039430b832d187a1d6c13d4021801a372400080c5003e021c00b82810506004415582a905a624fc485829d07c2029c37684b3037a0c1c1ce400180120034538827d047e007c60c80171b92021c14985e107ce065c3e88c3706c600042c181cb24ca035c61e401f801a) (q (ReplayFast.packedGroup 3 0x5545a38b5d15664dc44189156800f0004001808701e249941d68006801b000404380f106da01fc00c829f057210b40aa91f5248e4dc411d800d2392023c48d8015112100360008087242601fc00c85ab237a17ec5828c27187230341d781cd02f60cca004c0f1262a0b5c00382b9248d001e0058019000d001600580f100324a7401282a71b4a0014003c1992909001613092470a0e18043544003a6aa0006000838d0002192404380010066004c0618005230203e43e9800301220e941159401008200fc64d818105924a4a001c0330026460411786271216079c02985a7000628dc5c88ac111f648ec48140058002) (ReplayFast.packedGroup 1 0x1065e00040018087001209dc00c8971000a002c909807f072a001c15c800d085a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31517 : (runProg 6 (evenMask 217) (s31517,get4 s31517 0) p31517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h24 h36 h82 h86 h88 h90 h92 h100 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s31517 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7479,(R u1 Z3 1)⟩,⟨Z693,Z4708,Z693,Z693⟩,⟨(R Z1896 u38 38),Z5604,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6595 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z173,Z3733,(R (R Z7676 u92 92) u118 118),Z173⟩,⟨Z949,(R (R Z4860 u36 36) u100 100),Z949,Z949⟩,⟨(R u106 Z2168 106),(R (R Z5786 u36 36) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6738,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z4000,(R Z7797 u104 104),Z353⟩,⟨(R u90 Z1265 90),(R (R Z5015 u36 36) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u127 Z3154 127),Z6996,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4331 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R Z5219 u20 20),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2533 113),Z6340,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,Z7151,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7612 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z744 79),Z4753,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5661,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u127 Z2834 127),(R Z6632 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3764,(R Z7705 u104 104),(R u1 Z211 1)⟩,⟨Z1037,Z4898,Z1037,Z1037⟩,⟨(R u106 Z2184 106),Z5863,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 Z3024 63),Z6838,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4044,(R Z7820 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1341,Z5056,Z1341,Z1341⟩,⟨Z2377,Z6100,Z2377,Z2377⟩,⟨(R Z3224 u118 118),(R Z7036 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z578,Z4452,Z578,Z578⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5274 u20 20) u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6461 u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3372,Z7171,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z7638 u92 92),(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R Z4782 u20 20),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2038,Z5728,Z2038,Z2038⟩,⟨(R u24 Z2875 24),(R Z6667 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3817,Z7740,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R Z4927 u20 20) u36 36) u100 100),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2237,Z5960,Z2237,Z2237⟩,⟨Z3068,(R Z6868 u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z449 65),Z4110,Z7839,(R u65 Z449 65)⟩,⟨Z1400,(R (R Z5117 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6150,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7108 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z613,Z4546,Z613,Z613⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6524,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,Z7372,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3690,(R (R Z7658 u92 92) u118 118),(R u65 Z116 65)⟩,⟨(R u79 Z793 79),Z4836,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2108 u42 42),(R (R Z5764 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),Z6700,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3866,(R Z7768 u118 118),(R u15 Z305 15)⟩,⟨(R u24 Z1190 24),Z4986,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2278,Z6008,Z2278,Z2278⟩,⟨Z3108,(R Z6925 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4188,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1490,(R (R Z5156 u36 36) u100 100),Z1490,Z1490⟩,⟨(R Z2505 u104 104),(R Z6265 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3269 63),(R Z7130 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1787 u36 36),Z5486,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,Z6556,Z2688,Z2688⟩,⟨Z3495,Z7422,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3560,(R (R Z7571 u92 92) u104 104),(R u1 Z8 1)⟩,⟨Z713,Z4728,Z713,Z713⟩,⟨(R u102 Z1905 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2774 u38 38),Z6608,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z181,Z3741,(R (R Z7680 u92 92) u118 118),Z181⟩,⟨Z960,(R (R Z4865 u36 36) u100 100),Z960,Z960⟩,⟨(R u106 Z2172 106),Z5824,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u90 Z2998 90),(R Z6746 u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z360,Z4008,(R (R Z7801 u104 104) u118 118),Z360⟩,⟨Z1280,(R (R Z5020 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2347,Z6070,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R Z7016 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4352,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u86 Z1535 86),(R (R (R Z5248 u20 20) u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),Z6412,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3322,(R Z7155 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R (R Z7616 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),Z4763,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1983,(R (R Z5670 u36 36) u100 100),Z1983,Z1983⟩,⟨(R u127 Z2846 127),(R Z6640 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3773,(R Z7715 u104 104),(R u65 Z226 65)⟩,⟨(R u86 Z1052 86),Z4902,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u106 Z2188 106),Z5868,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 Z3036 63),Z6843,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z406,Z4063,(R Z7824 u104 104),Z406⟩,⟨Z1350,(R Z5070 u20 20),Z1350,Z1350⟩,⟨(R u102 Z2382 102),(R Z6122 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u118 118),Z7063,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z583,Z4468,Z583,Z583⟩,⟨Z1606,(R Z5303 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z6472 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R Z7335 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7643 u92 92),(R u65 Z68 65)⟩,⟨(R u15 Z765 15),Z4802,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5739,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z6672,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u102 Z277 102),Z3842,(R Z7749 u104 104),(R u102 Z277 102)⟩,⟨(R u24 Z1130 24),Z4953,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2242,Z5980,Z2242,Z2242⟩,⟨Z3075,(R Z6876 u118 118),Z3075,Z3075⟩⟩,⟨⟨Z460,(R Z4124 u20 20),(R Z7846 u118 118),Z460⟩,⟨(R (R Z1415 u20 20) u26 26),Z5140,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6163 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7112 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4560 u36 36) u100 100),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7378 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,(R Z7662 u92 92),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4845,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u106 Z2115 106),(R (R Z5774 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2952 113),(R Z6711 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3875,(R Z7777 u104 104),(R u15 Z318 15)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z4991,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨Z2287,Z6015,Z2287,Z2287⟩,⟨(R Z3119 u92 92),(R Z6959 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4210 u20 20),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1497,Z5179,Z1497,Z1497⟩,⟨(R u49 Z2514 49),Z6280,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7137,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨Z1808,Z5497,Z1808,Z1808⟩,⟨(R Z2696 u100 100),(R Z6564 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3501,(R Z7446 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7581 u104 104),(R u65 Z19 65)⟩,⟨Z720,Z4738,Z720,Z720⟩,⟨Z1923,(R (R Z5616 u36 36) u100 100),Z1923,Z1923⟩,⟨(R (R Z2778 u22 22) u38 38),Z6618,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z191 u100 100),Z3747,(R Z7684 u92 92),(R Z191 u100 100)⟩,⟨Z969,Z4881,Z969,Z969⟩,⟨(R u106 Z2176 106),Z5828,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z3005 106),(R Z6806 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z366,Z4020,Z7807,Z366⟩,⟨(R u90 Z1324 90),Z5046,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,Z6082,Z2358,Z2358⟩,⟨Z3188,(R (R Z7020 u104 104) u118 118),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u86 Z1540 86),(R (R (R Z5258 u20 20) u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2542 49),Z6430,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,Z7159,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3619,Z7626,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u79 Z752 79),Z4767,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2002,(R (R Z5709 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u127 Z2852 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3795,Z7724,(R u65 Z237 65)⟩,⟨(R u86 Z1059 86),Z4910,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2210,Z5872,Z2210,Z2210⟩,⟨(R u127 Z3049 127),Z6857,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4079,(R (R Z7828 u104 104) u118 118),(R u1 Z415 1)⟩,⟨Z1364,Z5094,Z1364,Z1364⟩,⟨(R u102 Z2388 102),Z6132,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3239 63),(R Z7075 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z588,Z4500,Z588,Z588⟩,⟨(R (R Z1653 u88 88) u92 92),Z5432,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2596 49),(R Z6484 u92 92),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3415,(R (R Z7341 u92 92) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R Z7648 u92 92),(R u1 Z89 1)⟩,⟨(R u79 Z785 79),Z4810,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2056 u36 36) u38 38),Z5747,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,(R Z6682 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z287 86),Z3849,(R Z7753 u104 104),(R u86 Z287 86)⟩,⟨Z1155,Z4958,Z1155,Z1155⟩,⟨Z2261,Z5992,Z2261,Z2261⟩,⟨Z3087,Z6891,Z3087,Z3087⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4150 u36 36) u100 100),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1452,Z5146,Z1452,Z1452⟩,⟨Z2470,Z6168,Z2470,Z2470⟩,⟨(R u127 Z3260 127),(R (R Z7116 u92 92) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4574 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5465 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2669 u20 20),(R Z6543 u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3463,(R Z7382 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3706,(R (R Z7667 u92 92) u104 104),Z139⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4849 u36 36) u100 100),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2122,(R (R Z5778 u36 36) u100 100),Z2122,Z2122⟩,⟨(R u113 Z2958 113),Z6721,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,Z7783,(R u79 Z334 79)⟩,⟨Z1235,Z5004,Z1235,Z1235⟩,⟨Z2302,(R Z6023 u118 118),Z2302,Z2302⟩,⟨(R Z3123 u92 92),(R Z6973 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),(R Z4240 u20 20),(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1504,Z5188,Z1504,Z1504⟩,⟨(R u113 Z2525 113),Z6310,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),Z7141,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z678,Z4676,Z678,Z678⟩,⟨(R Z1814 u100 100),Z5505,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,Z6570,Z2700,Z2700⟩,⟨Z3517,Z7460,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7598 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z730 15),Z4747,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1968 102),(R (R Z5653 u36 36) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2815 63),(R Z6624 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,Z7692,(R u1 Z195 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4892,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2180 106),Z5856,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u90 Z3009 90),(R Z6819 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z380,Z4036,Z7814,Z380⟩,⟨(R (R u90 Z1337 90) u92 92),Z5051,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6094 u118 118),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3197,(R Z7029 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z562,Z4427,Z562,Z562⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5267 u20 20),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7165 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R Z7633 u92 92),(R u1 Z42 1)⟩,⟨(R u79 Z757 79),(R Z4776 u20 20),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2025 u104 104),(R (R Z5714 u36 36) u100 100),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u24 Z2863 24),Z6654,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z247,Z3811,(R Z7734 u104 104),Z247⟩,⟨(R u86 Z1110 86),Z4919,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2223,Z5942,Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z6862,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4092,(R (R Z7832 u104 104) u118 118),(R u65 Z437 65)⟩,⟨(R Z1389 u92 92),Z5100,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2394 102),(R Z6142 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z602,(R (R Z4515 u36 36) u100 100),Z602,Z602⟩,⟨Z1659,Z5442,Z1659,Z1659⟩,⟨(R u49 Z2610 49),Z6494,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3428,Z7357,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3684,(R (R Z7653 u92 92) u104 104),(R u1 Z102 1)⟩,⟨(R u79 Z789 79),(R (R Z4828 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2102,Z5751,Z2102,Z2102⟩,⟨(R u49 Z2926 49),Z6688,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3860,(R Z7761 u118 118),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1177 u88 88),Z4964,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2271 106),(R Z6002 u104 104),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3096,Z6897,Z3096,Z3096⟩⟩,⟨⟨(R u90 Z488 90),Z4172,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1469,(R (R Z5152 u36 36) u100 100),Z1469,Z1469⟩,⟨(R Z2501 u104 104),Z6256,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u63 Z3265 63),(R Z7121 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4580 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5470 u36 36) u100 100),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2680,Z6549,Z2680,Z2680⟩,⟨Z3488,Z7391,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3724,(R (R (R Z7671 u92 92) u104 104) u118 118),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z939 u17 17) u20 20),Z4855,(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨(R u106 Z2164 106),(R (R Z5782 u36 36) u100 100),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2986 u42 42),Z6727,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R Z7789 u118 118),(R u79 Z343 79)⟩,⟨(R (R Z1259 u17 17) u26 26),Z5009,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2326,Z6032,Z2326,Z2326⟩,⟨(R u63 Z3128 63),(R Z6978 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4324,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z5211 u20 20),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),Z6330,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),Z7146,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,Z4688,Z689,Z689⟩,⟨Z1885,Z5587,Z1885,Z1885⟩,⟨(R u49 Z2717 49),Z6584,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7469 u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,(R Z7481 u118 118),(R u1 Z4 1)⟩,⟨Z694,Z4710,Z694,Z694⟩,⟨(R u102 Z1899 102),Z5605,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2744 113),Z6600,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z175,Z3735,(R Z7677 u92 92),Z175⟩,⟨Z950,(R (R Z4862 u36 36) u100 100),Z950,Z950⟩,⟨(R u106 Z2169 106),(R (R Z5787 u36 36) u100 100),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6741 u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z356 24),Z4002,(R Z7798 u104 104),(R u24 Z356 24)⟩,⟨(R u90 Z1267 90),(R (R Z5017 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u127 Z3162 127),Z7008,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4332 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1532 90),(R Z5236 u20 20),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z6348,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R Z7152 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7613 u104 104),(R u65 Z28 65)⟩,⟨(R u79 Z745 79),Z4756,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5662,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u127 Z2837 127),(R Z6634 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7708,(R u1 Z213 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z4899,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2185 106),Z5864,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 Z3025 63),Z6839,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4046,(R (R Z7821 u104 104) u118 118),(R (R Z403 u88 88) u104 104)⟩,⟨Z1343,(R Z5061 u20 20),Z1343,Z1343⟩,⟨Z2378,Z6108,Z2378,Z2378⟩,⟨(R Z3225 u118 118),(R Z7056 u92 92),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z579,Z4456,Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5275 u20 20) u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6464 u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3375,(R Z7172 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7639 u92 92),(R u65 Z63 65)⟩,⟨(R u15 Z762 15),(R Z4783 u20 20),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2039,Z5730,Z2039,Z2039⟩,⟨(R u24 Z2878 24),(R Z6668 u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3823,(R Z7741 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4934 u20 20),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2238,Z5968,Z2238,Z2238⟩,⟨Z3071,(R Z6872 u118 118),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4112,(R Z7842 u118 118),(R u65 Z452 65)⟩,⟨Z1401,Z5127,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6152,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7109 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z614 u92 92),Z4547,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6531,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7375 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3691,(R Z7659 u92 92),(R u65 Z117 65)⟩,⟨(R u79 Z794 79),Z4837,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u106 Z2110 106),(R (R Z5765 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),(R Z6702 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3868,Z7771,(R u15 Z308 15)⟩,⟨(R u24 Z1191 24),Z4987,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u106 Z2280 106),Z6010,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3111,Z6931,Z3111,Z3111⟩⟩,⟨⟨Z496,(R Z4194 u20 20),Z496,Z496⟩,⟨Z1491,Z5166,Z1491,Z1491⟩,⟨(R u49 Z2509 49),(R Z6266 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7132,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1788 u36 36),Z5487,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2691,Z6560,Z2691,Z2691⟩,⟨Z3496,(R (R Z7427 u92 92) u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3561,(R Z7573 u92 92),(R u1 Z9 1)⟩,⟨Z714,Z4733,Z714,Z714⟩,⟨(R u102 Z1906 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z6610,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z184,Z3742,(R Z7681 u92 92),Z184⟩,⟨Z965,(R (R Z4866 u36 36) u100 100),Z965,Z965⟩,⟨(R u106 Z2173 106),Z5825,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6747,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u24 Z363 24),(R (R Z4010 u36 36) u100 100),(R Z7802 u104 104),(R u24 Z363 24)⟩,⟨Z1287,Z5030,Z1287,Z1287⟩,⟨Z2348,(R Z6075 u104 104),Z2348,Z2348⟩,⟨Z3175,(R Z7017 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z544 79),Z4356,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 (R u86 Z1537 86) 90),(R Z5253 u20 20),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R (R Z7156 u104 104) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3615,(R Z7617 u104 104),Z35⟩,⟨(R u79 Z749 79),Z4764,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1984,(R (R Z5671 u36 36) u100 100),Z1984,Z1984⟩,⟨(R u127 Z2847 127),(R Z6642 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3774,(R (R Z7716 u104 104) u118 118),(R u65 Z227 65)⟩,⟨(R u86 Z1053 86),Z4903,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2189,Z5869,Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6846 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4064,(R (R Z7825 u104 104) u118 118),(R u1 Z408 1)⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨(R u102 Z2383 102),(R Z6124 u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u118 118),Z7064,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z585,(R (R Z4476 u36 36) u100 100),Z585,Z585⟩,⟨(R u24 Z1617 24),(R Z5307 u20 20),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6474 u92 92),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3395,(R (R Z7336 u92 92) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R (R Z7645 u92 92) u104 104),(R u65 Z70 65)⟩,⟨(R u15 Z766 15),(R (R Z4803 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5740,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6674,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u86 Z281 86),Z3845,(R Z7750 u104 104),(R u86 Z281 86)⟩,⟨(R u24 Z1132 24),Z4954,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2248,(R Z5982 u92 92),Z2248,Z2248⟩,⟨Z3082,Z6880,Z3082,Z3082⟩⟩,⟨⟨Z470,Z4132,(R Z7848 u118 118),Z470⟩,⟨(R (R Z1416 u20 20) u26 26),Z5143,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6164 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7113 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R (R Z4568 u36 36) u100 100),Z618,Z618⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u113 Z2636 113),Z6540,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7379 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7663 u92 92),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4846,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2116 106),(R (R Z5775 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2953 113),(R Z6712 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R (R Z7780 u104 104) u118 118),(R u15 Z320 15)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),(R (R Z4992 u36 36) u100 100),(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R Z2293 u100 100),Z6016,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3120 u92 92),(R Z6964 u104 104),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4214 u20 20) u36 36) u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1499,Z5182,Z1499,Z1499⟩,⟨(R u49 Z2515 49),(R Z6286 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z7138 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨Z1809,Z5499,Z1809,Z1809⟩,⟨(R Z2697 u100 100),Z6566,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3503,Z7448,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R Z7590 u104 104),(R u65 Z20 65)⟩,⟨Z722,Z4740,Z722,Z722⟩,⟨(R u102 Z1955 102),Z5638,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6620,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z192 u100 100),Z3756,(R (R Z7685 u92 92) u118 118),(R Z192 u100 100)⟩,⟨Z1006,Z4882,Z1006,Z1006⟩,⟨(R u106 Z2177 106),Z5853,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u90 Z3006 90),(R Z6811 u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u24 Z369 24),Z4028,Z7808,(R u24 Z369 24)⟩,⟨(R u90 Z1333 90),Z5047,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2364,Z6084,Z2364,Z2364⟩,⟨Z3194,(R Z7021 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),Z4363,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5262 u20 20),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2543 49),Z6440,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7161 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,Z7629,(R u1 Z39 1)⟩,⟨(R u79 Z753 79),(R Z4769 u20 20),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2015,(R (R Z5711 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2855,(R (R Z6648 u104 104) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3799,Z7726,(R u65 Z238 65)⟩,⟨Z1063,(R (R Z4911 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2212,Z5882,Z2212,Z2212⟩,⟨(R u127 Z3050 127),Z6858,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4080,(R Z7829 u104 104),(R u1 Z423 1)⟩,⟨Z1366,Z5097,Z1366,Z1366⟩,⟨(R u102 Z2389 102),Z6134,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3241 63),Z7077,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,Z4508,Z590,Z590⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5433 u36 36) u100 100),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2597 49),(R (R Z6488 u92 92) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R Z7342 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3666,(R (R Z7650 u92 92) u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z4811,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,Z5748,Z2083,Z2083⟩,⟨(R u49 Z2914 49),(R Z6684 u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3854,Z7754,(R u102 Z288 102)⟩,⟨Z1167,Z4960,Z1167,Z1167⟩,⟨(R (R Z2263 u36 36) u42 42),Z5994,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3091,(R Z6894 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4152 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1464,Z5147,Z1464,Z1464⟩,⟨Z2477,Z6234,Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R Z7117 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4576 u36 36) u100 100),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5467 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6544 u104 104),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3464,(R Z7386 u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3716,(R (R Z7668 u92 92) u104 104),Z141⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z4851,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2125,(R (R Z5779 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2961,(R Z6724 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7785 u118 118),(R u79 Z335 79)⟩,⟨Z1247,Z5006,Z1247,Z1247⟩,⟨Z2303,(R Z6024 u118 118),Z2303,Z2303⟩,⟨Z3124,(R (R Z6975 u92 92) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),(R Z4242 u20 20),(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1510,Z5190,Z1510,Z1510⟩,⟨(R u113 Z2526 113),Z6312,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z7143 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z684,Z4680,Z684,Z684⟩,⟨(R Z1815 u100 100),Z5506,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6572,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7461 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,Z7604,(R u65 Z24 65)⟩,⟨(R u15 Z741 15),Z4748,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z5655,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u63 Z2821 63),Z6627,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3761,Z7693,(R u1 Z200 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4894,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2181 106),Z5857,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 (R u90 Z3010 90) 106),(R (R Z6822 u92 92) u104 104),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨Z390,Z4038,(R Z7817 u118 118),Z390⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z5052,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6095 u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3199,Z7030,Z3199,Z3199⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5269 u20 20) u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6454 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3355,Z7166,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3637,(R Z7635 u92 92),(R u18 (R u1 Z43 1) 18)⟩,⟨Z758,(R Z4778 u20 20),Z758,Z758⟩,⟨(R Z2027 u104 104),(R (R Z5715 u36 36) u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u24 Z2866 24),Z6656,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R Z268 u22 22),Z3813,Z7735,(R Z268 u22 22)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4920,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2224,Z5956,Z2224,Z2224⟩,⟨(R u127 Z3061 127),(R Z6864 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4098,(R Z7835 u118 118),(R u65 Z440 65)⟩,⟨(R Z1390 u92 92),Z5101,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2401,(R Z6143 u104 104),Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z7100 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z606,(R (R Z4516 u36 36) u100 100),Z606,Z606⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6496,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3432,(R Z7363 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3686,(R Z7654 u92 92),(R u1 Z103 1)⟩,⟨(R u79 Z790 79),Z4832,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2104 u42 42),Z5752,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2930 49),Z6692,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3861,(R Z7764 u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1179 u88 88),Z4965,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2272 106),(R Z6004 u104 104),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3097,(R Z6899 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z489 106),Z4176,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1470,(R (R Z5153 u36 36) u100 100),Z1470,Z1470⟩,⟨(R Z2502 u104 104),Z6260,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u63 Z3266 63),Z7123,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4582 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R (R Z5471 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2682,Z6552,Z2682,Z2682⟩,⟨Z3489,(R Z7393 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3727,(R (R Z7672 u92 92) u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z940 u17 17) u20 20),Z4856,(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u106 Z2165 106),(R (R Z5783 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2987 u26 26),(R Z6729 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z3980,(R Z7792 u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5010,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z6980 u92 92) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4327,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1527 90),(R (R (R Z5212 u20 20) u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),Z6332,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),Z7147,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z690,Z4692,Z690,Z690⟩,⟨(R Z1892 u38 38),(R (R Z5588 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6588,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7470 u104 104),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3555,Z7482,(R u1 Z5 1)⟩,⟨Z695,Z4720,Z695,Z695⟩,⟨(R u102 Z1900 102),Z5607,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2745 113),(R Z6603 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z178,Z3737,(R Z7678 u92 92),Z178⟩,⟨Z951,(R (R Z4863 u36 36) u100 100),Z951,Z951⟩,⟨(R u106 Z2170 106),(R (R Z5788 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z2994 106),Z6742,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z357,Z4004,(R Z7799 u104 104),Z357⟩,⟨(R u90 Z1268 90),(R (R Z5018 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨(R u127 Z3163 127),(R Z7009 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z536,Z4340,Z536,Z536⟩,⟨(R u90 Z1533 90),(R (R (R Z5237 u20 20) u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),(R Z6404 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R Z7153 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R Z7614 u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z746 79),Z4757,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1977,(R (R Z5668 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6636 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3769,(R Z7713 u104 104),(R u65 Z221 65)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4900,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2186 106),Z5865,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3030 63),(R Z6841 u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4048,(R Z7822 u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1344,(R (R (R Z5063 u20 20) u36 36) u100 100),Z1344,Z1344⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6112,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3226,(R Z7061 u104 104),Z3226,Z3226⟩⟩,⟨⟨Z580,Z4460,Z580,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5276 u20 20) u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6466 u92 92) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3376,(R Z7325 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3645,(R Z7640 u92 92),(R u65 Z65 65)⟩,⟨(R u15 Z763 15),Z4800,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2040,Z5731,Z2040,Z2040⟩,⟨(R (R Z2906 u104 104) u118 118),Z6670,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3830,Z7743,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4935 u20 20),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2240,Z5972,Z2240,Z2240⟩,⟨Z3073,Z6873,Z3073,Z3073⟩⟩,⟨⟨Z455,Z4116,(R Z7844 u118 118),Z455⟩,⟨Z1404,(R (R Z5128 u36 36) u100 100),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6156,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7110 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4548,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5453,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),Z6536,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7376,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3694,(R (R Z7660 u92 92) u104 104),(R u65 Z118 65)⟩,⟨Z810,Z4838,Z810,Z810⟩,⟨(R u106 Z2112 106),(R (R Z5766 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2946 113),(R Z6704 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3873,Z7775,(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),Z4988,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u106 Z2281 106),Z6012,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3114,Z6941,Z3114,Z3114⟩⟩,⟨⟨(R u90 Z497 90),(R Z4196 u20 20),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1494,Z5167,Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6272,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z7135 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4634,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1789 u36 36),Z5495,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2694 u100 100),(R Z6562 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3498,(R Z7429 u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7574 u92 92),(R u1 Z12 1)⟩,⟨Z718,(R Z4734 u20 20),Z718,Z718⟩,⟨Z1912,(R (R Z5614 u36 36) u100 100),Z1912,Z1912⟩,⟨(R (R Z2776 u22 22) u38 38),Z6612,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R Z189 u100 100),Z3745,(R Z7682 u92 92),(R Z189 u100 100)⟩,⟨Z966,(R (R Z4867 u36 36) u100 100),Z966,Z966⟩,⟨(R u106 Z2174 106),Z5826,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z3003 106),(R Z6772 u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z364,(R (R Z4012 u36 36) u100 100),Z7803,Z364⟩,⟨(R u90 Z1320 90),Z5042,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,(R Z6076 u104 104),Z2351,Z2351⟩,⟨Z3177,(R Z7018 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z545 79),Z4359,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1538 90),(R Z5254 u20 20),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7157 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R Z7621 u118 118),(R u1 Z36 1)⟩,⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,Z5693,Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6644 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7717 u104 104),(R u65 Z232 65)⟩,⟨(R u86 Z1057 86),Z4906,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2191,Z5870,Z2191,Z2191⟩,⟨Z3042,Z6847,Z3042,Z3042⟩⟩,⟨⟨(R u1 Z411 1),Z4072,(R Z7826 u104 104),(R u1 Z411 1)⟩,⟨Z1356,Z5091,Z1356,Z1356⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6128,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3235 63),(R Z7066 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z586,Z4484,Z586,Z586⟩,⟨(R u24 Z1624 24),(R Z5309 u20 20),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2594,(R Z6476 u92 92),Z2594,Z2594⟩,⟨Z3397,(R Z7338 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3661,(R Z7646 u92 92),(R Z87 u82 82)⟩,⟨(R u15 Z767 15),Z4807,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5741,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6676,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3847,(R Z7751 u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1135 24),Z4955,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2249,(R Z5984 u92 92),Z2249,Z2249⟩,⟨Z3085,(R Z6883 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z481 u42 42),Z4140,(R Z7851 u118 118),(R Z481 u42 42)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5144,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,Z6166,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z7114 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4570 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z5462,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2645,(R Z6541 u104 104),Z2645,Z2645⟩,⟨Z3460,(R Z7380 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,(R (R Z7665 u92 92) u118 118),(R u65 Z129 65)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),Z4847,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2119 106),(R (R Z5776 u36 36) u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2955 113),Z6713,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R Z7781 u104 104),(R u79 Z328 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),Z4997,(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨Z2295,Z6020,Z2295,Z2295⟩,⟨(R Z3121 u92 92),Z6970,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u106 (R u90 Z501 90) 106),(R (R (R Z4216 u20 20) u36 36) u100 100),(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1500,Z5184,Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z6292,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7139,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z676,Z4644,Z676,Z676⟩,⟨(R Z1812 u100 100),Z5503,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2698 u100 100),Z6567,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3505,Z7449,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,Z7592,(R u65 Z21 65)⟩,⟨Z723,(R (R Z4741 u36 36) u100 100),Z723,Z723⟩,⟨(R u102 Z1957 102),Z5639,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2806,(R Z6622 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z193 u100 100),Z3758,(R (R Z7687 u92 92) u118 118),(R Z193 u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4890,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2178 106),Z5854,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6817,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u24 Z372 24),Z4032,(R Z7810 u118 118),(R u24 Z372 24)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z5049,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6088,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3195,(R Z7025 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),Z4364,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R Z5265 u20 20),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2544 49),Z6446,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z7162,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z7631,(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R Z4773 u20 20),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2016,(R (R Z5712 u36 36) u100 100),Z2016,Z2016⟩,⟨Z2859,(R Z6651 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R Z7728 u118 118),(R u65 Z239 65)⟩,⟨Z1069,Z4916,Z1069,Z1069⟩,⟨Z2214,Z5890,Z2214,Z2214⟩,⟨(R u127 Z3051 127),Z6859,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4082 u36 36) u100 100),(R (R Z7830 u104 104) u118 118),(R u1 Z426 1)⟩,⟨Z1367,Z5098,Z1367,Z1367⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6136,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3242 63),Z7078,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z593,Z4512,Z593,Z593⟩,⟨(R Z1656 u88 88),Z5439,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2598 49),(R Z6491 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R Z7346 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7651 u92 92),(R u1 Z92 1)⟩,⟨(R u79 Z787 79),Z4812,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2095,Z5749,Z2095,Z2095⟩,⟨(R u49 Z2920 49),Z6686,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3856,(R Z7757 u118 118),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1168,Z4962,Z1168,Z1168⟩,⟨(R (R Z2264 u36 36) u42 42),Z5996,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3092,Z6895,Z3092,Z3092⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4160,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1465,(R (R Z5149 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2478,Z6244,Z2478,Z2478⟩,⟨(R u127 Z3263 127),Z7118,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4578 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5468 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6546,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3465,Z7388,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,(R (R Z7669 u92 92) u104 104),(R Z162 u20 20)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4853,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2135,(R (R Z5780 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2965,Z6725,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),Z3885,Z7786,(R u79 Z340 79)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5007,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R Z6976 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4243 u20 20),Z512,Z512⟩,⟨Z1516,Z5191,Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6314,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),Z7144,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z686,Z4682,Z686,Z686⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨(R u49 Z2707 49),(R Z6576 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,Z7464,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7605 u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z742 79),Z4749,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5659,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),Z6628,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3762,Z7696,(R u1 Z201 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4896,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2182 106),Z5859,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6824 u92 92),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R Z400 u88 88),Z4040,(R Z7818 u104 104),(R Z400 u88 88)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5053,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u106 Z2375 106),(R Z6096 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3200,(R Z7032 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z569,(R (R Z4432 u36 36) u100 100),Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5271 u20 20) u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6456 u92 92),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3357,(R Z7168 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z7636 u92 92) u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z759 15),(R Z4780 u20 20),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2028 u104 104),(R (R Z5716 u36 36) u100 100),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,Z6660,Z2871,Z2871⟩⟩,⟨⟨(R Z269 u38 38),Z3814,Z7736,(R Z269 u38 38)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4924 u20 20),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2229,Z5958,Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6865 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4100,Z7836,(R u65 Z441 65)⟩,⟨(R Z1392 u92 92),Z5115,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6144 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),Z7102,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z609,Z4538,Z609,Z609⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5444 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),Z6512,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3434,Z7369,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R Z7655 u92 92),(R u1 Z104 1)⟩,⟨(R u79 Z791 79),Z4834,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2105 u42 42),(R (R Z5762 u36 36) u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6696 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z3863,Z7765,Z300⟩,⟨(R Z1180 u88 88),Z4979,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2274,Z6006,Z2274,Z2274⟩,⟨Z3099,Z6900,Z3099,Z3099⟩⟩,⟨⟨(R u90 Z491 90),Z4180,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1471,(R (R Z5154 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2503,Z6262,Z2503,Z2503⟩,⟨(R u63 Z3267 63),(R Z7126 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4584 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R (R Z5472 u36 36) u100 100),Z1782,Z1782⟩,⟨Z2684,Z6554,Z2684,Z2684⟩,⟨Z3491,Z7394,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3729,(R Z7673 u92 92),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z941 u17 17) u20 20),Z4857,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R u106 Z2166 106),(R (R Z5784 u36 36) u100 100),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6730,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u79 Z346 79),Z3992,Z7793,(R u79 Z346 79)⟩,⟨(R u90 Z1262 90),Z5011,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2330,Z6042,Z2330,Z2330⟩,⟨(R u127 Z3151 127),(R Z6981 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4328,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1528 86),(R Z5216 u20 20),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2531 113),Z6336,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),Z7148,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z691,Z4696,Z691,Z691⟩,⟨(R Z1893 u38 38),Z5597,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6592,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3545,(R (R Z7472 u104 104) u118 118),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R Z7567 u92 92),(R u1 Z7 1)⟩,⟨Z707,Z4724,Z707,Z707⟩,⟨(R u102 Z1901 102),(R (R Z5609 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2750 u118 118),(R Z6604 u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z179,Z3739,(R Z7679 u92 92),Z179⟩,⟨Z952,(R (R Z4864 u36 36) u100 100),Z952,Z952⟩,⟨(R u106 Z2171 106),Z5823,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u90 Z2995 90),Z6743,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u24 Z359 24),Z4006,(R Z7800 u104 104),(R u24 Z359 24)⟩,⟨(R u90 Z1271 90),(R (R Z5019 u36 36) u100 100),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z7011,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4348,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1534 86),(R Z5245 u20 20),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2536 113),Z6410,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,(R Z7154 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7615 u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z747 79),(R (R Z4758 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1978,(R (R Z5669 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2841 127),(R Z6639 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3771,(R Z7714 u104 104),(R u65 Z225 65)⟩,⟨(R u86 Z1051 86),Z4901,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u106 Z2187 106),Z5867,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3035 63),Z6842,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4052,(R Z7823 u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1349,(R Z5069 u20 20),Z1349,Z1349⟩,⟨(R u106 Z2381 106),Z6120,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3227 u118 118),Z7062,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z581,Z4464,Z581,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5300 u20 20),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6468 u92 92) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3378,Z7331,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3647,(R Z7642 u92 92),(R u65 Z66 65)⟩,⟨(R u15 Z764 15),Z4801,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2050,Z5738,Z2050,Z2050⟩,⟨(R (R Z2907 u88 88) u118 118),Z6671,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u86 Z276 86),Z3837,(R Z7748 u104 104),(R u86 Z276 86)⟩,⟨Z1129,(R Z4936 u20 20),Z1129,Z1129⟩,⟨Z2241,Z5978,Z2241,Z2241⟩,⟨Z3074,Z6874,Z3074,Z3074⟩⟩,⟨⟨Z459,Z4120,Z7845,Z459⟩,⟨Z1413,(R (R Z5138 u36 36) u100 100),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6160,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z7111 u92 92) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4558 u36 36) u100 100),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5454 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),Z6538,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R Z7377 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3696,(R Z7661 u92 92),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4839 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2113 106),(R (R Z5767 u36 36) u100 100),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2947 113),Z6708,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3874,(R Z7776 u104 104),(R u15 Z315 15)⟩,⟨(R u24 Z1202 24),Z4990,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2284 106),Z6014,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3118,Z6945,Z3118,Z3118⟩⟩,⟨⟨(R u106 Z498 106),(R Z4208 u20 20),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1496,Z5178,Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z6276,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7136,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4636,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z5496,Z1791,Z1791⟩,⟨Z2695,(R Z6563 u118 118),Z2695,Z2695⟩,⟨Z3500,(R Z7437 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3575,(R Z7577 u92 92),(R (R u1 Z18 1) u17 17)⟩,⟨Z719,Z4736,Z719,Z719⟩,⟨Z1913,(R (R Z5615 u36 36) u100 100),Z1913,Z1913⟩,⟨(R (R Z2777 u22 22) u38 38),Z6616,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z190 u100 100),Z3746,(R (R Z7683 u92 92) u118 118),(R Z190 u100 100)⟩,⟨Z967,Z4879,Z967,Z967⟩,⟨(R u106 Z2175 106),Z5827,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u90 Z3004 90),Z6788,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4018,(R Z7806 u118 118),(R u24 Z365 24)⟩,⟨(R u90 Z1321 90),Z5044,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2352,Z6080,Z2352,Z2352⟩,⟨Z3182,(R Z7019 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1539 90),(R Z5255 u20 20),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3618,Z7622,(R u1 Z37 1)⟩,⟨(R u79 Z751 79),Z4766,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2001,Z5705,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R (R Z6646 u104 104) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7721 u118 118),(R u65 Z233 65)⟩,⟨(R u86 Z1058 86),Z4908,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2199,Z5871,Z2199,Z2199⟩,⟨(R u127 Z3045 127),(R Z6849 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4076,(R Z7827 u104 104),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5092 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u106 Z2387 106),Z6130,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3237 63),Z7067,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z587,Z4496,Z587,Z587⟩,⟨Z1629,(R Z5311 u20 20),Z1629,Z1629⟩,⟨(R u49 Z2595 49),(R Z6480 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3412,(R Z7339 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3663,(R Z7647 u92 92),Z88⟩,⟨(R u15 Z768 15),Z4809,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2054 u38 38),Z5742,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z6680,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u86 Z285 86),Z3848,(R (R Z7752 u104 104) u118 118),(R u86 Z285 86)⟩,⟨Z1148,(R (R Z4956 u36 36) u100 100),Z1148,Z1148⟩,⟨Z2252,Z5990,Z2252,Z2252⟩,⟨Z3086,(R Z6889 u92 92),Z3086,Z3086⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4144,(R Z7852 u118 118),(R (R Z482 u26 26) u42 42)⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨Z2465,Z6167,Z2465,Z2465⟩,⟨(R u127 Z3259 127),(R Z7115 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4572 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z5463,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2647,(R Z6542 u104 104),Z2647,Z2647⟩,⟨Z3462,(R (R Z7381 u104 104) u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7666 u92 92),(R u65 Z130 65)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z4848,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2121,(R (R Z5777 u36 36) u100 100),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R Z6719 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,Z7782,(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z5002 u36 36) u100 100),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2300,(R Z6022 u118 118),Z2300,Z2300⟩,⟨(R Z3122 u92 92),(R Z6971 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4224 u20 20),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1503,Z5185,Z1503,Z1503⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6304 u92 92),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3292 127),Z7140,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z677,Z4648,Z677,Z677⟩,⟨(R Z1813 u100 100),Z5504,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2699 u100 100),Z6568,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3506,Z7452,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z7596,(R u65 Z22 65)⟩,⟨(R u15 Z728 15),Z4745,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1959 102),Z5650,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R Z6623 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z3759,(R Z7690 u104 104),Z194⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4891,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2179 106),Z5855,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3008 106),(R Z6818 u92 92),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z375,Z4034,Z7811,Z375⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z5050,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6092,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3196,Z7026,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),Z4424,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1545 90),(R Z5266 u20 20),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6447,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3351,Z7163,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3633,(R Z7632 u118 118),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z755 79),(R (R (R Z4774 u20 20) u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2024 u104 104),(R (R Z5713 u36 36) u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,(R Z6652 u104 104),Z2860,Z2860⟩⟩,⟨⟨Z244,Z3810,Z7731,Z244⟩,⟨Z1075,Z4917,Z1075,Z1075⟩,⟨Z2217,Z5918,Z2217,Z2217⟩,⟨(R u127 Z3056 127),(R Z6861 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4084 u36 36) u100 100),(R Z7831 u104 104),(R u65 Z434 65)⟩,⟨(R Z1388 u92 92),Z5099,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6140,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u63 Z3247 63),(R Z7080 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z600,(R (R Z4514 u36 36) u100 100),Z600,Z600⟩,⟨(R (R Z1657 u88 88) u92 92),Z5440,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2609 49),(R Z6492 u92 92),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7355 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3670,(R Z7652 u92 92),(R u1 Z100 1)⟩,⟨(R u79 Z788 79),Z4827,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2096,Z5750,Z2096,Z2096⟩,⟨(R u49 Z2921 49),Z6687,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3858,Z7760,(R u86 Z290 86)⟩,⟨(R Z1176 u88 88),Z4963,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2269 106),Z6000,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3094,Z6896,Z3094,Z3094⟩⟩,⟨⟨Z486,Z4168,Z486,Z486⟩,⟨Z1468,(R (R Z5151 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2479,(R Z6248 u92 92),Z2479,Z2479⟩,⟨Z3264,Z7120,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4579 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5469 u36 36) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2678,Z6548,Z2678,Z2678⟩,⟨Z3467,(R Z7390 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3722,(R (R Z7670 u92 92) u104 104),(R Z163 u36 36)⟩,⟨Z917,Z4854,Z917,Z917⟩,⟨(R u106 Z2163 106),(R (R Z5781 u36 36) u100 100),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2966,Z6726,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),Z3886,Z7787,(R u79 Z341 79)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5008,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2319,Z6028,Z2319,Z2319⟩,⟨(R u63 Z3127 63),(R Z6977 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4320,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5192,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),Z6328,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R Z7145 u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z688,Z4684,Z688,Z688⟩,⟨Z1871,Z5508,Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6580,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R Z7468 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,Z7611,(R u65 Z26 65)⟩,⟨(R u79 Z743 79),(R Z4751 u20 20),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5660,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6631 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3763,(R Z7698 u104 104),(R u1 Z206 1)⟩,⟨Z1023,Z4897,Z1023,Z1023⟩,⟨(R u106 Z2183 106),Z5860,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3018,(R Z6832 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z401 u104 104),Z4042,(R Z7819 u104 104),(R Z401 u104 104)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z5054,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u102 Z2376 102),Z6099,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3201,Z7033,Z3201,Z3201⟩⟩,⟨⟨Z573,Z4440,Z573,Z573⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5273 u20 20) u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6460 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3359,Z7169,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3641,(R Z7637 u92 92),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u15 Z760 15),(R Z4781 u20 20),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2029,Z5726,Z2029,Z2029⟩,⟨(R u24 Z2872 24),Z6664,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3816,(R Z7739 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4926 u20 20),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2236,Z5959,Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4108,(R Z7838 u118 118),(R u65 Z446 65)⟩,⟨Z1393,Z5116,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z7106,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z612 u92 92),Z4544,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5450,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6514,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R Z7370 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3689,(R Z7656 u92 92),(R u65 Z115 65)⟩,⟨(R u79 Z792 79),Z4835,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2107 u42 42),(R (R Z5763 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2935,Z6699,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z302 15),Z3864,(R Z7766 u118 118),(R u15 Z302 15)⟩,⟨Z1181,(R (R Z4981 u36 36) u100 100),Z1181,Z1181⟩,⟨Z2275,Z6007,Z2275,Z2275⟩,⟨Z3105,(R Z6920 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u106 Z492 106),Z4184,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,(R (R Z5155 u36 36) u100 100),Z1478,Z1478⟩,⟨(R Z2504 u104 104),Z6264,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3268 63),Z7128,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4588 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,Z5484,Z1783,Z1783⟩,⟨Z2686,Z6555,Z2686,Z2686⟩,⟨Z3493,(R Z7397 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z172,Z3730,(R Z7674 u92 92),Z172⟩,⟨Z948,Z4858,Z948,Z948⟩,⟨(R u106 Z2167 106),(R (R Z5785 u36 36) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6736 u92 92),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z349,Z3998,(R Z7796 u118 118),Z349⟩,⟨(R u90 Z1264 90),(R (R Z5013 u36 36) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z6056 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3152 127),(R Z6994 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4330 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1530,(R Z5218 u20 20),Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z6338,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R Z7150 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z692,Z4704,Z692,Z692⟩,⟨(R Z1894 u38 38),(R (R Z5598 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6594 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3546,(R Z7473 u104 104),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31517 ok31517)
