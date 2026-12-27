import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s30961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490145) (lf 882786898073387028) (lf 57349)) (node (lf 10994520702001000833034) (lf 119852807847960) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 59929625468997) (lf 9150666024534118629430) (lf 59929625468997) (lf 59929625468997)) (node (lf 7718199347) (lf 882806688410271800) (lf 7718199347) (lf 7718199347))) (node (node (lf 909820593553129611) (lf 89620667334684) (lf 8560199070791429079082) (lf 909820593553129611)) (node (lf 133602945179827) (lf 963856087936139292) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951382) (lf 117654187327564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1121531563521933496) (lf 1099000918181838922) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840616371454885892) (lf 79170474541072) (lf 120953527566396) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 981879282807078956) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244316) (lf 1004410478170505224) (lf 16913244316) (lf 16913244316)) (node (lf 8658034801) (lf 801715507710803976) (lf 8658034801) (lf 8658034801))) (node (node (lf 221199) (lf 1116978477548142616) (lf 221199) (lf 221199)) (node (lf 11806208975238779568160) (lf 1116988373153349678) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161895) (lf 1004411578487455764) (lf 7584161895) (lf 7584161895)) (node (lf 3440943) (lf 1098976173398310924) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1335443) (lf 3375473) (lf 765703200144965670) (lf 1335443)) (node (lf 8633913991695749628042) (lf 117654187327512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 1080966172667281466) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582258228) (lf 122608834625596) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5301739535) (lf 981879287706239020) (lf 8560181060790966075442) (lf 5301739535)) (node (lf 33538661834773) (lf 981870486714220572) (lf 33538661834773) (lf 33538661834773)) (node (lf 1549304248956272664) (lf 9150548944137946316878) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 9298289549712696230074) (lf 134148204101727) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 774698305845559312) (lf 1044942872938086468) (lf 12282159239)) (node (lf 66524816023577) (lf 9298086849239174463532) (lf 66524816023577) (lf 66524816023577)) (node (lf 13060808272824844976194) (lf 81370235961356) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3318163) (lf 1044909887320457224) (lf 3318163) (lf 3318163))) (node (node (lf 1826967) (lf 819750793317302296) (lf 1826967) (lf 1826967)) (node (lf 11953940561512599404548) (lf 98961147297844) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 1004403883113906214) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 107759387836428) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107762072748165) (lf 3219847) (lf 828753598149492774) (lf 107762072748165)) (node (lf 61026049810471) (lf 774704903452196892) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092909203) (lf 1117005965339246656) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748852) (lf 945863686705791044) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1224996691971784712) (lf 102265520914490) (lf 7305793459875714990136) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 6862972516317008347180) (lf 134702591025331) (lf 134702591025331)) (node (lf 8191345281055680184474) (lf 1117024657037197396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946140) (lf 6124985639985762959368) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 3959644179) (lf 79171280175120) (lf 1098993765584830546) (lf 3959644179)) (node (lf 1126004372998078634) (lf 810743596075876398) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 107764957872140) (lf 1876069) (lf 1876069)) (node (lf 3424531) (lf 9002920909869565952008) (lf 3424531) (lf 3424531))) (node (node (lf 1400995) (lf 981883680853491736) (lf 1400995) (lf 1400995)) (node (lf 118211393151111) (lf 9150512901047276126260) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 105014501408806) (lf 7584210991) (lf 7584210991)) (node (lf 3293511) (lf 7231871355800711905300) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7305658333200028598407) (lf 102265520603160) (lf 909818391442309158) (lf 7305658333200028598407)) (node (lf 11678351504) (lf 9297969746852769595420) (lf 11678351504) (lf 11678351504)) (node (lf 6241820741) (lf 138546787385408) (lf 6241820741) (lf 6241820741)) (node (lf 8121131113) (lf 945864779774967878) (lf 8121131113) (lf 8121131113))) (node (node (lf 12013723795) (lf 117658683703382) (lf 1044936275868319800) (lf 12013723795)) (node (lf 101717107957927) (lf 9297969755648862617644) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057749) (lf 9298276037806919712880) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 8117315064743311228936) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 981863890047156240) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311925) (lf 95663149383726) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 127558314950668) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 81371108376588) (lf 3178789) (lf 3178789))) (node (node (lf 1035923583015338118) (lf 102260219002904) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291233316286277107722) (lf 9298239976024551850036) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 122607492366386) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3277139) (lf 7231952420594004721684) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155655) (lf 3195235) (lf 8560199058696801173524) (lf 155655)) (node (lf 102816082665643) (lf 138546787221528) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249052438445024641036) (lf 102261024358458) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16443662515) (lf 1004413779926663224) (lf 16443662515) (lf 16443662515))) (node (node (lf 42333143965709) (lf 1134996726765027356) (lf 7231952437086679138354) (lf 42333143965709)) (node (lf 133603213631667) (lf 1116978477548437532) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120885333) (lf 131948912312396) (lf 8120885333) (lf 8120885333)) (node (lf 8389615707) (lf 115455969452114) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 1080943082922508304) (lf 7748542345840383574084) (lf 810733704834072708)) (node (lf 66524816023607) (lf 927836086473424940) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 945830694914506760) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 7305739390291907379208) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 819749693805658136) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 819754093328646196) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712016103) (lf 990873288258060308) (lf 16712016103) (lf 16712016103)) (node (lf 3227955) (lf 990893079265738764) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 765703203366191142) (lf 1409359877)) (node (lf 7315234859) (lf 119853210615832) (lf 7315234859) (lf 7315234859)) (node (lf 1974417) (lf 113254932774976) (lf 1974417) (lf 1974417)) (node (lf 139104933028083) (lf 122610311200828) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745239183) (lf 1135001675037114412) (lf 8560235103986494619698) (lf 11745239183)) (node (lf 64324987412501) (lf 1134992876326518812) (lf 64324987412501) (lf 64324987412501)) (node (lf 104575551798932480008470554) (lf 1135020364117311566) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 765686706262343688) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910037) (lf 9150359758868735950864) (lf 8560235114981610897478) (lf 1677910037)) (node (lf 136351858475188) (lf 1116987273641623596) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876163) (lf 122606686879756) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 7748515291257270468616) (lf 3227913) (lf 3227913))) (node (node (lf 2214830097) (lf 95663149137944) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 981883680853590068) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 882796792805621798) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522881) (lf 1044946171204288524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764803079) (lf 3506557) (lf 1044926379994873894) (lf 4764803079)) (node (lf 11142328850567594819598) (lf 783712101364776988) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970752647314) (lf 6443139136) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 1004423676336767044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 10939433024) (lf 8560172056890246201400) (lf 1319057)) (node (lf 134152768102578) (lf 783720899605282860) (lf 134152768102578) (lf 134152768102578)) (node (lf 1810525) (lf 1080981565830070358) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 7231790284410349322248) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 963849490866470928) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026805) (lf 9150404811357684154414) (lf 35738222026805) (lf 35738222026805)) (node (lf 860261) (lf 122608834625548) (lf 860261) (lf 860261)) (node (lf 3326229) (lf 8560280116893024223240) (lf 3326229) (lf 3326229))) (node (node (lf 1315106070263595012) (lf 1135006070465789976) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1908935) (lf 1080962874132299828) (lf 1908935) (lf 1908935)) (node (lf 16175194343) (lf 1099000915765919782) (lf 16175194343) (lf 16175194343)) (node (lf 3244363) (lf 747678909252026388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9739988966106397196292) (lf 117658683621400) (lf 9003001991155533185062) (lf 9739988966106397196292)) (node (lf 16107536528) (lf 9150404801462079504412) (lf 16107536528) (lf 16107536528)) (node (lf 5704818709) (lf 113255335444556) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 1044943972181205062) (lf 8121032761) (lf 8121032761))) (node (node (lf 14161436819) (lf 131952334995552) (lf 990899676335603772) (lf 14161436819)) (node (lf 135802102669479) (lf 819749696624312364) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725987057693) (lf 122604673400840) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 6789167505832317108232) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280076) (lf 783712100156669976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33538661785629) (lf 927837186387722286) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 134153237331980) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 91263491948556) (lf 3309861) (lf 3309861))) (node (node (lf 319497) (lf 1135009369000722456) (lf 319497) (lf 319497)) (node (lf 129207314768011) (lf 100060658925622) (lf 129207314768011) (lf 129207314768011)) (node (lf 1657395039200723048) (lf 1004410480989077554) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3227993) (lf 828743702544842772) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 8560235087493820203028) (lf 1138821)) (node (lf 129205167038635) (lf 1117005965339246616) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322920488879339945998) (lf 102260219150394) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 1044936275599810616) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000834017446539126980612) (lf 819749701120606252) (lf 1044932977064640562) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 981870486714155036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120885273) (lf 1135039055815114828) (lf 8120885273) (lf 8120885273)) (node (lf 16980599019) (lf 1044957723861254236) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 6862891436130552741904) (lf 9002920942854914785348) (lf 810733704834072708)) (node (lf 4362543157) (lf 94564443062316) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 1044940126038065160) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 8560117987306438590472) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 927836086473162776) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 9150404814656219037748) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 81371108990996) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3506487) (lf 111055640952844) (lf 3506487) (lf 3506487)))) (node (node (node (lf 106501) (lf 3277173) (lf 8117369124431514189862) (lf 106501)) (node (lf 4094009357) (lf 138546787385368) (lf 4094009357) (lf 4094009357)) (node (lf 63228026216531) (lf 6443073600) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104933028021) (lf 14966161468) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222791) (lf 837768497676632116) (lf 1098976173398786098) (lf 11745222791)) (node (lf 3825639445) (lf 1080949679992864796) (lf 3825639445) (lf 3825639445)) (node (lf 138003542139091) (lf 1117010363385823316) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 882780298318807048) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3825410069) (lf 810727103401459728) (lf 8560280153176907939914) (lf 3825410069)) (node (lf 1531963) (lf 9150548925446248644652) (lf 1531963) (lf 1531963)) (node (lf 1892547) (lf 97862910623756) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 9002893888271801679880) (lf 3244301) (lf 3244301))) (node (node (lf 4362346521) (lf 1135002771930857496) (lf 4362346521) (lf 4362346521)) (node (lf 12027664488512300269574) (lf 1135006070465888308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792233005) (lf 909832139229970470) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227973) (lf 1098993765584617484) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 774708755769425936) (lf 7748515307749944885286) (lf 10134560903)) (node (lf 11745419407) (lf 810733699129049116) (lf 11745419407) (lf 11745419407)) (node (lf 7852433491) (lf 117654187327552) (lf 7852433491) (lf 7852433491)) (node (lf 16712130743) (lf 107764958199876) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 138549404860480) (lf 8117477220718175928376) (lf 3422724115)) (node (lf 134152768102548) (lf 810742496027377708) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332555816989) (lf 9298239994716249522262) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 9002677715489687502856) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 1134986279256686608) (lf 12550627467) (lf 12550627467)) (node (lf 33539064504365) (lf 927837185984954414) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852564549) (lf 115461539381260) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 765693303332175884) (lf 3391773) (lf 3391773))) (node (node (lf 30239724199943) (lf 100061195714584) (lf 30239724199943) (lf 30239724199943)) (node (lf 1908873) (lf 8855401024664405458996) (lf 1908873) (lf 1908873)) (node (lf 16040943791) (lf 882798991828877354) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 765693307761541140) (lf 3359055) (lf 3359055)))) (node (node (node (lf 5033271307) (lf 136350381572120) (lf 9002812842170206535722) (lf 5033271307)) (node (lf 32439284424723) (lf 7896044218846057807900) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 1135020364117164108) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775456441) (lf 1099000917913403462) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29139004497941) (lf 702640708586242064) (lf 909835981346619452) (lf 29139004497941)) (node (lf 7010591510958326464662) (lf 837764094328520748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718491165) (lf 1004393985495842824) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958079) (lf 6789203534629336137736) (lf 1958079) (lf 1958079))) (node (node (lf 990879889489084564) (lf 85766202163224) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 95509714816837451367415836) (lf 963865983540953134) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 1004393986301149204) (lf 15638257831) (lf 15638257831)) (node (lf 3195179) (lf 91266713174028) (lf 3195179) (lf 3195179))) (node (node (lf 7046750217) (lf 117653516058648) (lf 7046750217) (lf 7046750217)) (node (lf 1053962173196812426) (lf 1116992771199598646) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974511) (lf 1004423675128807474) (lf 1974511) (lf 1974511)) (node (lf 3391835) (lf 909808493555843092) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3244397) (lf 9003001981259928535060) (lf 1204359)) (node (lf 6862972516324592599178) (lf 131948912214040) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197967) (lf 102261024522298) (lf 13893197967) (lf 13893197967)) (node (lf 68727597867093) (lf 1099000916973879352) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1171471) (lf 94563100811308) (lf 7748515314347014651954) (lf 1171471)) (node (lf 3825639475) (lf 927827290783072284) (lf 3825639475) (lf 3825639475)) (node (lf 8120967193) (lf 1117005965339295822) (lf 8120967193) (lf 8120967193)) (node (lf 16846315707) (lf 127550597431391) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 702640713149677584) (lf 9002956971651933814852) (lf 5838675991)) (node (lf 8120639541) (lf 927836086876094508) (lf 8120639541) (lf 8120639541)) (node (lf 942181) (lf 1098983321566609416) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 891787497708158984) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 1080958476085461016) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 7896044232040197341236) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 1004396186532397094) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 909834881834975244) (lf 3522875) (lf 3522875)))) (node (node (node (lf 565253) (lf 3424633) (lf 7231952430489609371686) (lf 565253)) (node (lf 11068532865973856059404) (lf 6641602571436743295004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438002440724053245970) (lf 113255335444544) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513076) (lf 1004411581708681284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9346855575561) (lf 98962489499700) (lf 990893079265771576) (lf 9346855575561)) (node (lf 7852236853) (lf 9298239962830412316700) (lf 7852236853) (lf 7852236853)) (node (lf 138003407855819) (lf 1135026961187029076) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 990866690986311688) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 9297969740255699828752) (lf 1098989367538319434) (lf 1269787)) (node (lf 102816351084699) (lf 1135001672419639340) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 122607894986764) (lf 1925283) (lf 1925283)) (node (lf 3408145) (lf 7748542312855034740744) (lf 3408145) (lf 3408145))) (node (node (lf 6510092321) (lf 98961147199512) (lf 6510092321) (lf 6510092321)) (node (lf 14430101703) (lf 1116991671688069172) (lf 14430101703) (lf 14430101703)) (node (lf 110016824868412175078228012) (lf 990896932522786854) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162439) (lf 1099005860212703244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 94568939094040) (lf 9002893904764476096550) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 8043591149838238384156) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 1080983764853276736) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 1098986069003329604) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 117660831105108) (lf 9002956965054864048184) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 8043591158634331406380) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 1135026961187078234) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 7231871349203642138632) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 79171280338960) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 1080959575597252654) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 122610311200780) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 909808493555515404) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427527) (lf 1116992771199516696) (lf 127005338427527) (lf 127005338427527)) (node (lf 58829979639883) (lf 1080962874132398132) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 122606955888682) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490127) (lf 7231925398996240449556) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13624270987) (lf 819744752848519196) (lf 1044928579018129450) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 9297996768450533867548) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 118211661586583) (lf 131948912214092) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 1044946171204460618) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 83417800140907063963435012) (lf 819734300642705424) (lf 111057922768956) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 94563100786732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16913244378) (lf 105012487749640) (lf 16913244378) (lf 16913244378)) (node (lf 8658067577) (lf 7453286321284087955464) (lf 8658067577) (lf 8658067577))) (node (node (lf 120957017759892) (lf 963856087935844376) (lf 120957017759892) (lf 120957017759892)) (node (lf 516143) (lf 1135002771931168814) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 882810540257738772) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 990885382684229644) (lf 3326251) (lf 3326251))) (node (node (lf 7046897673) (lf 136347495432216) (lf 7046897673) (lf 7046897673)) (node (lf 42336231399437) (lf 1116992771199696950) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 105015708975160) (lf 1990771) (lf 1990771)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 9002893894868871446548) (lf 90117)) (node (lf 10994736881380318609451) (lf 6443073560) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 51132458639373) (lf 102259682181178) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577896691) (lf 1004410481391730744) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 981874339434151964) (lf 990885383758381098) (lf 15944059559947)) (node (lf 102816485367955) (lf 981870486714056732) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553853078) (lf 1117010363385823308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410315186360) (lf 1004423677276291154) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 83418980840616371656237060) (lf 963849490866044944) (lf 1098999263142838332) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 94564442964012) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 891787499385962504) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 9002812823478508863496) (lf 8658034785) (lf 8658034785))) (node (node (lf 778267) (lf 1134992876326060056) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 1135002771931267118) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098345) (lf 909808494965243924) (lf 8121098345) (lf 8121098345)) (node (lf 3457327) (lf 101159096745996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3408241) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1080981565829988376) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 1116994970223116346) (lf 1974479) (lf 1974479)) (node (lf 112434528969722038816768052) (lf 122609103093820) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5301985295) (lf 94568939520044) (lf 7748542335944778924082) (lf 5301985295)) (node (lf 64325524299827) (lf 85768350105628) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549304248956256280) (lf 981897974907617358) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 134155384815724) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 774698306382430224) (lf 9003056050843736145988) (lf 14429642887)) (node (lf 8120639513) (lf 963864884029325356) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 122605478772748) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 74774038937608) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140627507527822) (lf 95661806960664) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11953940565910645915652) (lf 927840484519837748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 105014501015590) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 1098986069003108364) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3375485) (lf 9002839861568947552294) (lf 1105927)) (node (lf 11142112669538808283150) (lf 774704904257503260) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970954113218) (lf 1135020364117164096) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 945863680263340100) (lf 2023543) (lf 2023543))) (node (node (lf 1224996691971768328) (lf 1080966176089964602) (lf 7453367412465659838520) (lf 1224996691971768328)) (node (lf 134702322573461) (lf 783720897457799212) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1135039055815114836) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105000128732) (lf 6567707497755597504520) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 6107389979) (lf 1116971880478670864) (lf 1044956067077619804) (lf 6107389979)) (node (lf 1126004372998078618) (lf 810743596881182766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 107758515421196) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 8117513223126915891208) (lf 3178773) (lf 3178773))) (node (node (lf 1466531) (lf 98962489376792) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 963869282075836468) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 122606687453222) (lf 7449927727) (lf 7449927727)) (node (lf 3342663) (lf 7748380189865518874644) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 10939269144) (lf 8560235097389424853030) (lf 1122313)) (node (lf 16107552940) (lf 6863008536317934354460) (lf 16107552940) (lf 16107552940)) (node (lf 7852499029) (lf 1117024657037197376) (lf 7852499029) (lf 7852499029)) (node (lf 66528306077753) (lf 1004418178912763974) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 117660831187030) (lf 1098979471933669432) (lf 14161207443)) (node (lf 101717107957911) (lf 6863008545114027376684) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555767837) (lf 122609640030271) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056431) (lf 8560036922513145774088) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 1116971880478933008) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 963865983540887598) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 12818677772) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 1098959680723648524) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 981886979388424216) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 9298276004821570879540) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13577380161132323242088) (lf 882803388063408178) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293523) (lf 7748461254658811691028) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 155659) (lf 3260771) (lf 909808495837659156) (lf 155659)) (node (lf 96218878664843) (lf 113255335444504) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 1080966172667019322) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 1004418177973239864) (lf 16577880275) (lf 16577880275))) (node (node (lf 42334217707533) (lf 1134992876326379548) (lf 8560118010396182773810) (lf 42334217707533)) (node (lf 133603213598867) (lf 1134992876326354972) (lf 133603213598867) (lf 133603213598867)) (node (lf 5839167513) (lf 136347495694412) (lf 5839167513) (lf 5839167513)) (node (lf 8389615675) (lf 122609640243282) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 1116971880478343184) (lf 8117477227315245695044) (lf 85771907383428)) (node (lf 3825655833) (lf 94563637755948) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 1004418174752014344) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 7453313342881852227592) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319067) (lf 837764092583575576) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 819754093865517108) (lf 565315) (lf 565315)) (node (lf 136905372803301) (lf 1004423673115541524) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 1044936275599491084) (lf 3277107) (lf 3277107)))) (node (node (node (lf 73733) (lf 3506545) (lf 801731997163995174) (lf 73733)) (node (lf 33538124898317) (lf 1135026961187029016) (lf 33538124898317) (lf 33538124898317)) (node (lf 16107815056) (lf 5637767232) (lf 16107815056) (lf 16107815056)) (node (lf 136905641320629) (lf 127550328660028) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892722831) (lf 837765199141748782) (lf 8560280139982768406578) (lf 13892722831)) (node (lf 4094107701) (lf 8043744272225569259548) (lf 4094107701) (lf 4094107701)) (node (lf 104576584825608357357961242) (lf 981902372551442516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 801715503818178568) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 2214797333) (lf 6641611572038928285712) (lf 8560280150977884684358) (lf 2214797333)) (node (lf 136351858475188) (lf 1135001672419541036) (lf 136351858475188) (lf 136351858475188)) (node (lf 1876131) (lf 105014769303564) (lf 1876131) (lf 1876131)) (node (lf 3293449) (lf 8117450172732132589576) (lf 3293449) (lf 3293449))) (node (node (lf 4362346525) (lf 963865983540641816) (lf 4362346525) (lf 4362346525)) (node (lf 56630687948871) (lf 98962489475124) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930637) (lf 1004410480183771174) (lf 68727060930637) (lf 68727060930637)) (node (lf 3547567) (lf 111057922768908) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3539325) (lf 91266713354278) (lf 4764852231)) (node (lf 11745452199) (lf 783712102706954268) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 131948912214080) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 1044942878508122180) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 10939531328) (lf 882806689282687032) (lf 1204243)) (node (lf 1098979476296319124) (lf 6715425585324827770924) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817045) (lf 1117010363385905238) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 7748299118475156291592) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 79171280273424) (lf 14698127515) (lf 14698127515)) (node (lf 35738222026797) (lf 837765192497971246) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 111063492804620) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 9003001974662858768392) (lf 3424537) (lf 3424537))) (node (node (lf 1368103) (lf 837769590141796376) (lf 1368103) (lf 1368103)) (node (lf 1630345) (lf 1116991671688134708) (lf 1630345) (lf 1630345)) (node (lf 16175194319) (lf 1004400584847409194) (lf 16175194319) (lf 16175194319)) (node (lf 3293515) (lf 9002758786880050085908) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79174032212100) (lf 117660831105048) (lf 1044926380263669798) (lf 79174032212100)) (node (lf 1466419) (lf 837755296893321244) (lf 1466419) (lf 1466419)) (node (lf 7852433429) (lf 963883575726948428) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943288) (lf 108858899685446) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 136350381572192) (lf 1044942872669356092) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 9150404810258172526636) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556749) (lf 666607518017028104) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023647) (lf 765686707470549000) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 810733698323546136) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570810925) (lf 927837187193028654) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 134148203995148) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 882796790993436684) (lf 3326245) (lf 3326245))) (node (node (lf 860199) (lf 5100797976) (lf 860199) (lf 860199)) (node (lf 1053962173398212802) (lf 100061195796534) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200706664) (lf 1004411580500721714) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3277145) (lf 9002839851673342902292) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 945837292856688660) (lf 1204357)) (node (lf 129204227498123) (lf 117653516222488) (lf 129204227498123) (lf 129204227498123)) (node (lf 12322920488879339913230) (lf 102261024456762) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 1044957721445335096) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017453136398098442) (lf 837764099630121004) (lf 1098976173398392882) (lf 81000834017453136398098442)) (node (lf 8929061900174174208146) (lf 85768350040092) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120967253) (lf 1135043453861691468) (lf 8120967253) (lf 8120967253)) (node (lf 16980599003) (lf 120953527591004) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966516703364) (lf 702640711002193936) (lf 8117513256112264724548) (lf 98966516703364)) (node (lf 35737953542169) (lf 1080958476085723180) (lf 35737953542169) (lf 35737953542169)) (node (lf 12987084341976450695200) (lf 1044909887320743944) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304157634800) (lf 828737105475076104) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 1826977) (lf 94563637493784) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 837768491032854580) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 122605479493652) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 120952453562380) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3309941) (lf 801732000385220646) (lf 4630618117)) (node (lf 7315365933) (lf 1117024657037197336) (lf 7315365933) (lf 7315365933)) (node (lf 50033618214931) (lf 131948912148544) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641205941) (lf 134148203995196) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13892706439) (lf 98966985769012) (lf 882806686598266936) (lf 13892706439)) (node (lf 7852204085) (lf 1116978477548699676) (lf 7852204085) (lf 7852204085)) (node (lf 121510733439131) (lf 1135024762163740756) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 891787497707765768) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797321) (lf 810727104206766096) (lf 990902975944425546) (lf 2214797321)) (node (lf 33539064487979) (lf 9298122878036193493036) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 122607492284428) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 7453376393276635529224) (lf 3293453) (lf 3293453))) (node (node (lf 6509830169) (lf 819754091852234776) (lf 6509830169) (lf 6509830169)) (node (lf 12027736546106338197510) (lf 98961684267060) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824881924623630630956) (lf 1004413778718703654) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3260741) (lf 1044956066809085964) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 8117450189224807006246) (lf 11208302727)) (node (lf 16040452263) (lf 810733699934355484) (lf 16040452263) (lf 16040452263)) (node (lf 5704933397) (lf 1080981565829988416) (lf 5704933397) (lf 5704933397)) (node (lf 16577880279) (lf 107759388057668) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 10939531340) (lf 8560199078488010473528) (lf 5570207763)) (node (lf 1499191) (lf 7600869300864496861228) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 9298276023513268551766) (lf 51133398294605) (lf 51133398294605)) (node (lf 909407) (lf 6272640657369000624136) (lf 909407) (lf 909407))) (node (node (lf 14698111115) (lf 927820694518611984) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504349) (lf 95663149285422) (lf 33539064504349) (lf 33539064504349)) (node (lf 958565) (lf 115455096930316) (lf 958565) (lf 958565)) (node (lf 3490077) (lf 828743699054886924) (lf 3490077) (lf 3490077))) (node (node (lf 56628540203047) (lf 963870381587218456) (lf 56628540203047) (lf 56628540203047)) (node (lf 127556637982856) (lf 9298122882434240004148) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040911055) (lf 1004410480452206634) (lf 16040911055) (lf 16040911055)) (node (lf 3408207) (lf 9002776801278559600660) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2885902347) (lf 136352529055768) (lf 7231952432688632627242) (lf 2885902347)) (node (lf 63225878470707) (lf 837755299040804892) (lf 63225878470707) (lf 63225878470707)) (node (lf 1761367) (lf 117653516222540) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 1004418179181199434) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46731190542357) (lf 774698303697911824) (lf 1044943972181000252) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 837764095133827116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105181121531399715726983244) (lf 1004400582565707784) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1827007) (lf 801715504489578504) (lf 1827007) (lf 1827007))) (node (node (lf 990879889489084564) (lf 85767007469592) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 95663954755630) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 1004396185324437524) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 828755793682972684) (lf 3244331) (lf 3244331))) (node (node (lf 466953) (lf 119852807749656) (lf 466953) (lf 466953)) (node (lf 8634058124478159274122) (lf 1135007169977516086) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952553) (lf 97863783407666) (lf 17248952553) (lf 17248952553)) (node (lf 3490139) (lf 1044916484390223892) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3309933) (lf 1044916484659019796) (lf 1335431)) (node (lf 8633913991695816810658) (lf 136347495596056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16040714439) (lf 1135009369000935482) (lf 16040714439) (lf 16040714439)) (node (lf 68727329169461) (lf 107764957872188) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973579) (lf 927836092177694764) (lf 8117450195821876772914) (lf 1140973579)) (node (lf 31339638579221) (lf 927827291588378652) (lf 31339638579221) (lf 31339638579221)) (node (lf 1549304248956272724) (lf 1135020364117213262) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846250203) (lf 127558314983528) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 9150287701274697891856) (lf 8560280149878373056580) (lf 5838921751)) (node (lf 66524279119897) (lf 8043708252224643252268) (lf 66524279119897) (lf 66524279119897)) (node (lf 876647) (lf 1098953083654496264) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 909801896486076424) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 1116987273641295896) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 837768493180338228) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 860285396503117862) (lf 16040943819) (lf 16040943819)) (node (lf 3244349) (lf 945863679390810124) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 7748461264554416341030) (lf 10000343173)) (node (lf 1417386) (lf 6862963500321660567580) (lf 1417386) (lf 1417386)) (node (lf 102158438020455122562727954) (lf 963883575726948416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863540) (lf 909834889686761540) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 18143082815497) (lf 100066497396790) (lf 1044936275599523896) (lf 18143082815497)) (node (lf 64325524299797) (lf 9298275991627431346204) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 131948912312404) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975708) (lf 1044909887320064008) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1946378251) (lf 837748699823554576) (lf 8560280157574954451026) (lf 1946378251)) (node (lf 138001260109995) (lf 6862999539014284247086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 12818284556) (lf 1990851) (lf 1990851)) (node (lf 3440913) (lf 8117477194329896861704) (lf 3440913) (lf 3440913))) (node (node (lf 10805813393) (lf 927840484519739416) (lf 10805813393) (lf 10805813393)) (node (lf 13893165191) (lf 1135006070465986612) (lf 13893165191) (lf 13893165191)) (node (lf 110016824881924623227781164) (lf 1004423674323501094) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3211591) (lf 134148204101644) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 107213926793240) (lf 8560181054193896308774) (lf 11208417415)) (node (lf 11745468561) (lf 810733701276532764) (lf 11745468561) (lf 11745468561)) (node (lf 64327135158341) (lf 1135026961187029056) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 1099000917779185732) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 119857706909780) (lf 8560280143281303289912) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 810742497369554988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 1117024657037197408) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105583) (lf 7305658325498614562824) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069845) (lf 1080943082922999824) (lf 51129237069845) (lf 51129237069845)) (node (lf 68723570860061) (lf 1116988373153087534) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547845) (lf 127550328659980) (lf 16443547845) (lf 16443547845)) (node (lf 3473695) (lf 945837291111350284) (lf 3473695) (lf 3473695))) (node (node (lf 127005875298439) (lf 1135007169977434136) (lf 127005875298439) (lf 127005875298439)) (node (lf 99740291233317385855918146) (lf 1116991671688233012) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 1099000916034355242) (lf 1974385) (lf 1974385)) (node (lf 3539279) (lf 8560090972305744085012) (lf 3539279) (lf 3539279)))) (node (node (node (lf 11476885643) (lf 837759151358033948) (lf 93465736609834) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 85767007764508) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116164759) (lf 136347495596108) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315284712) (lf 1044957722653294666) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 83418980732527781374738436) (lf 837748699420622864) (lf 1044950569250865212) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 927836086473326636) (lf 1515577) (lf 1515577)) (node (lf 14832844956) (lf 74773166522376) (lf 14832844956) (lf 14832844956)) (node (lf 8658067569) (lf 7748434226463977652232) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 981870486713761816) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 963865984212058158) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 882786897200971796) (lf 15503777959) (lf 15503777959)) (node (lf 3391789) (lf 1044928579017981964) (lf 3391789) (lf 3391789))) (node (node (lf 1333122668064718856) (lf 138546787123224) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 59929625469003) (lf 963870381587464246) (lf 59929625469003) (lf 59929625469003)) (node (lf 7852679251) (lf 122607895019576) (lf 7852679251) (lf 7852679251)) (node (lf 3375457) (lf 7748515297854340235284) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 8560181044298291658772) (lf 155653)) (node (lf 10994736874783114616842) (lf 131948912148504) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 59928551661581) (lf 102260219052090) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 1004411580903374904) (lf 16846332147) (lf 16846332147))) (node (node (lf 42332338626571) (lf 89620667432988) (lf 1044928579286925354) (lf 42332338626571)) (node (lf 133603213615283) (lf 85768349941788) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798001593970114710) (lf 119853210615884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410180968632) (lf 1044950569250971730) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 99516339626131) (lf 981863889643962384) (lf 127550597431356) (lf 99516339626131)) (node (lf 4362543159) (lf 1116987273641459756) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1004411577682149384) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 828737102253850632) (lf 8658034753) (lf 8658034753))) (node (node (lf 188431) (lf 783720896249823256) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 6863008549512073887796) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 1004413777510744084) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 882806686598234124) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3441009) (lf 8117333095634495160358) (lf 1089541)) (node (lf 4094009387) (lf 1117010363385823256) (lf 4094009387) (lf 4094009387)) (node (lf 1695889) (lf 1135009369001033786) (lf 1695889) (lf 1695889)) (node (lf 112434676543674628493180980) (lf 122609640030268) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731956875) (lf 107213927219244) (lf 8560199075189475590194) (lf 9731956875)) (node (lf 3557187605) (lf 1080949679992766492) (lf 3557187605) (lf 3557187605)) (node (lf 1794139) (lf 1080977167783559246) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 666607512983797768) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 7895981161854204739600) (lf 1098986069003436100) (lf 14429905047)) (node (lf 136901614297269) (lf 94564443127852) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 105014500835340) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 1098953083654209544) (lf 3178761) (lf 3178761))) (node (node (lf 1318945) (lf 95662612267032) (lf 1318945) (lf 1318945)) (node (lf 97926681115943859833552900) (lf 98961684168756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1126030764498567338) (lf 122606687060006) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3473729) (lf 1044943972181000204) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543577607) (lf 3391869) (lf 882796790993616934) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 9150359765465805717532) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 981902380672499858) (lf 117653516222528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 1004418178778546244) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 1135009371618508858) (lf 7748515317645549535288) (lf 1187983)) (node (lf 134702591025301) (lf 783720898799976492) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029609626) (lf 1135043453861691476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468896988) (lf 6789068426640514777096) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 10537361555) (lf 1134986279256588304) (lf 9003056064037875679324) (lf 10537361555)) (node (lf 1126004372998013082) (lf 9150395804158429397038) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 122608700391436) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 945830695786921992) (lf 3277077) (lf 3277077))) (node (node (lf 434221) (lf 1080962874132037656) (lf 434221) (lf 434221)) (node (lf 1630405) (lf 981883680853753908) (lf 1630405) (lf 1630405)) (node (lf 7449731119) (lf 1098983323579875366) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8117315071340380995604) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13745036271623) (lf 10939367448) (lf 9002956955159259398182) (lf 13745036271623)) (node (lf 131953073684624) (lf 819740898383806492) (lf 131953073684624) (lf 131953073684624)) (node (lf 6241820693) (lf 1135039055815114816) (lf 6241820693) (lf 6241820693)) (node (lf 8121131065) (lf 990900776048754758) (lf 8121131065) (lf 8121131065))) (node (node (lf 12013756563) (lf 1117010366271782998) (lf 909834881834975292) (lf 12013756563)) (node (lf 135802102669491) (lf 819749694476828716) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057741) (lf 105012487356424) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056415) (lf 747672312182259720) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 1134986279256850448) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 95663954690094) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927751) (lf 7248535564) (lf 7449927751) (lf 7449927751)) (node (lf 3227941) (lf 765703198936973324) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 102261024309272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314800843) (lf 837769590544482358) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 882810542271004722) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342675) (lf 8117396136133673811988) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309923) (lf 9002920916466635718676) (lf 9518817189505810874372)) (node (lf 129204361732267) (lf 963883575726948376) (lf 129204361732267) (lf 129204361732267)) (node (lf 43435743043599) (lf 1116994970222854202) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 1004423675531460664) (lf 16577880243) (lf 16577880243))) (node (node (lf 42334217805837) (lf 783720904101576748) (lf 9002839868166017318962) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 85767544733724) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967255) (lf 138546787385420) (lf 8120967255) (lf 8120967255)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966516703378) (lf 1134986279256260624) (lf 8560199085085080240196) (lf 98966516703378)) (node (lf 8120639543) (lf 963864884029259820) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 990866691188293640) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 7748461248061741924360) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319063) (lf 94562295316504) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 7896026217641687826484) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 1044916484390510612) (lf 16712016101) (lf 16712016101)) (node (lf 3309875) (lf 101162317971468) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4630585349) (lf 3539313) (lf 7231925408891845099558) (lf 4630585349)) (node (lf 59927477723179) (lf 131948912312344) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 117653516156992) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 127558314950716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222795) (lf 95668450885678) (lf 9003001997752602951730) (lf 11745222795)) (node (lf 33538930286613) (lf 963856088607408156) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 117654187327572) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 828737101985054728) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 783705505637187600) (lf 9003056051943247773766) (lf 31337759285257)) (node (lf 16644513974) (lf 963864884700430380) (lf 16644513974) (lf 16644513974)) (node (lf 1925351) (lf 93464864047116) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217))) (node (node (lf 6509830173) (lf 95663954444312) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 1080962874132135988) (lf 47834057990151) (lf 47834057990151)) (node (lf 68727060930605) (lf 891817740720455718) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 1098989367538040844) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 1098969576328626214) (lf 4765048839)) (node (lf 11745452175) (lf 6715425576528734748700) (lf 11745452175) (lf 11745452175)) (node (lf 6241820755) (lf 136347495596096) (lf 6241820755) (lf 6241820755)) (node (lf 16712130791) (lf 1044942872669577284) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 6442999872) (lf 9002893914660080746552) (lf 1543675923)) (node (lf 1098979476296319124) (lf 6862999537914772619308) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555817037) (lf 1135024762163822678) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007711) (lf 8117233999950018412552) (lf 1007711) (lf 1007711))) (node (node (lf 12550627475) (lf 1080943082922934288) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026781) (lf 837765193840148526) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 111057050353676) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 1044909887589253128) (lf 3473689) (lf 3473689))) (node (node (lf 3691372583) (lf 100059853537304) (lf 3691372583) (lf 3691372583)) (node (lf 1908933) (lf 1135006070466052148) (lf 1908933) (lf 1908933)) (node (lf 16175194287) (lf 122606955495466) (lf 16175194287) (lf 16175194287)) (node (lf 3342667) (lf 6789167512429386874900) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 10939531288) (lf 9003056034351061729318) (lf 1138699)) (node (lf 32439284441139) (lf 837755297698627612) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045637) (lf 981897974504865868) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 122608834936902) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1220629) (lf 136352529055840) (lf 107759387836476) (lf 1220629)) (node (lf 135801968418983) (lf 837764092986343468) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995575837) (lf 1004384089891045384) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023615) (lf 8560054936911655288840) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 819740897712504856) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 9150512897748741242926) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 134155384815628) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 909818389160312844) (lf 3424553) (lf 3424553))) (node (node (lf 3825524745) (lf 113254932676632) (lf 3825524745) (lf 3825524745)) (node (lf 981897982089117834) (lf 100062001102902) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194345) (lf 1004413779524010034) (lf 16175194345) (lf 16175194345)) (node (lf 3293529) (lf 882786895388966932) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 9002956945263654748180) (lf 1335429)) (node (lf 129205167055019) (lf 119852807913496) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1116994970222952506) (lf 13893198023) (lf 13893198023)) (node (lf 9224480056519836713138) (lf 105015709368376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 81000834017453136196747268) (lf 94568939257900) (lf 7305793456577180106802) (lf 81000834017453136196747268)) (node (lf 8929061901273685835922) (lf 1116978477548535836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510256153) (lf 963883575726997582) (lf 6510256153) (lf 6510256153)) (node (lf 16980598971) (lf 122610311331932) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 702640711807500304) (lf 8560235113882099269700) (lf 1237015)) (node (lf 66524816023605) (lf 1116987273641558060) (lf 66524816023605) (lf 66524816023605)) (node (lf 843877) (lf 74774039224328) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 9002839845076273135624) (lf 3162371) (lf 3162371))) (node (node (lf 1269911) (lf 963864884028997656) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 837768491838160948) (lf 1630403) (lf 1630403)) (node (lf 7315742795) (lf 1098983322371915796) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 127550328635404) (lf 3391803) (lf 3391803)))) (node (node (node (lf 172037) (lf 3342709) (lf 9002812839971183280166) (lf 172037)) (node (lf 7315234829) (lf 1135039055815114776) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 136347495530560) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 134155384815676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13892968591) (lf 98966985932852) (lf 891813885987225656) (lf 13892968591)) (node (lf 64325255864341) (lf 1134992876326617116) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 119853210615892) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 909801896485683208) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3825410057) (lf 8855247882485865283600) (lf 1044946171472969802) (lf 3825410057)) (node (lf 94905178124558541550665754) (lf 1080958476085887020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 105015708942348) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 8117459179931387346952) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 837768490630152216) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 98962489573428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016382146554406048989228) (lf 945860936248999974) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3293509) (lf 120953527566348) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 89619861962768) (lf 8560172046994641551398) (lf 13355786375)) (node (lf 131403384971431) (lf 810733700471226396) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 1135024762163740736) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 122608700719172) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 131952334995532) (lf 909828287046959160) (lf 5570453523)) (node (lf 31339772796967) (lf 810742496564248620) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 1080983764853325914) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 6789149491433807593480) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 963849490866536464) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 963865983540789294) (lf 68723570860085) (lf 68723570860085)) (node (lf 827461) (lf 122609640030220) (lf 827461) (lf 827461)) (node (lf 3522845) (lf 81367887151116) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360903) (lf 100062001020952) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 981883681256456244) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1004411579963850794) (lf 16040911023) (lf 16040911023)) (node (lf 3440975) (lf 6789203541226405904404) (lf 3440975) (lf 3440975)))) (node (node (node (lf 5033517067) (lf 774708756574732316) (lf 8560118005998136262698) (lf 5033517067)) (node (lf 11289668611578937106450) (lf 8855274910680699322396) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5839151175) (lf 119852807913548) (lf 5839151175) (lf 5839151175)) (node (lf 141303956283577) (lf 1004423676739420234) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 46732801155093) (lf 783705503086870544) (lf 990902974870536252) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 9150422824656682041388) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105181121531399715726983196) (lf 860288693024784392) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9445859000902036996286) (lf 7231925392399170682888) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 120957017759898) (lf 927827290380009496) (lf 120957017759898) (lf 120957017759898)) (node (lf 516155) (lf 1080959575597416494) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1004403881905946644) (lf 16040911015) (lf 16040911015)) (node (lf 3260715) (lf 93462515236876) (lf 3260715) (lf 3260715))) (node (node (lf 860217) (lf 6442975256) (lf 860217) (lf 860217)) (node (lf 51132458688581) (lf 100061195894838) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 122607492759602) (lf 1974505) (lf 1974505)) (node (lf 3244381) (lf 81371108704276) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 9003056024455457079316) (lf 1204363)) (node (lf 8633859947400709554314) (lf 138546787287064) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893165199) (lf 963872581281824826) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389332) (lf 107758515421244) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973575) (lf 94568939421740) (lf 8560172053591711318066) (lf 1140973575)) (node (lf 64325255864371) (lf 9150512887853136592924) (lf 64325255864371) (lf 64325255864371)) (node (lf 1549291054145634328) (lf 8043744299713359953998) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846250171) (lf 1099005860212703327) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 9297861653864642740240) (lf 990899677409542212) (lf 12282159251)) (node (lf 4362543129) (lf 927836087681400876) (lf 4362543129) (lf 4362543129)) (node (lf 942183) (lf 1099000913752653832) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 945830694041911304) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 1135001672419213336) (lf 1237135) (lf 1237135)) (node (lf 11953940565911115702338) (lf 8855274923874838855732) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040943787) (lf 1004400584578973734) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 990899676335603724) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 8117396146029278461990) (lf 13221568645)) (node (lf 1433647) (lf 774704902110019612) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 113256140750912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 909834883244310596) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1224988445433233416) (lf 102265520652346) (lf 101162318004280) (lf 1224988445433233416)) (node (lf 7852171285) (lf 6641611587432091074604) (lf 7852171285) (lf 7852171285)) (node (lf 138003407790235) (lf 136347495694420) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468946164) (lf 74774038544392) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 3959660571) (lf 9297996761853464100880) (lf 9003002015344788996178) (lf 3959660571)) (node (lf 138001260109979) (lf 810743594733699118) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 6375833612) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 8560199052099731406856) (lf 3457297) (lf 3457297))) (node (node (lf 10805805200) (lf 98961684070424) (lf 10805805200) (lf 10805805200)) (node (lf 15503909063) (lf 927840484922605620) (lf 15503909063) (lf 15503909063)) (node (lf 1957999) (lf 1044940128051331110) (lf 1957999) (lf 1957999)) (node (lf 3227975) (lf 6789149498030877360148) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 98966985670680) (lf 7748542329347709157414) (lf 13355901063)) (node (lf 16174669997) (lf 8855247889082935050268) (lf 16174669997) (lf 16174669997)) (node (lf 46734814781461) (lf 131948912312384) (lf 46734814781461) (lf 46734814781461)) (node (lf 9150697582724241866934) (lf 909835982755938374) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013707411) (lf 13087014996) (lf 990893080339775544) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 8855247897879028072492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1135039055815114848) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 7453232278088559411208) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 963849491537641488) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738221977645) (lf 1135002771931004974) (lf 35738221977645) (lf 35738221977645)) (node (lf 134155989721284) (lf 127556167467020) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490079) (lf 990873288056143884) (lf 3490079) (lf 3490079))) (node (node (lf 819750800901554310) (lf 102258876825624) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99739700883462732043010058) (lf 1135006070466150452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856946281) (lf 860288695843356722) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162451) (lf 9002812830075578630164) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13624369291) (lf 89620667170844) (lf 8560172049193664806954) (lf 13624369291)) (node (lf 102816619602099) (lf 927827290380304412) (lf 102816619602099) (lf 102816619602099)) (node (lf 1108007568553951430) (lf 138546787287116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812360888) (lf 111057922941002) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980840616371656237074) (lf 79169132363792) (lf 1098993765584617532) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 94563637657644) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 122604673794056) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067553) (lf 8117369107938839773192) (lf 8658067553) (lf 8658067553))) (node (node (lf 270351) (lf 85768349646872) (lf 270351) (lf 270351)) (node (lf 1564855) (lf 9150548926545760272430) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 93465736462348) (lf 3359023) (lf 3359023))) (node (node (lf 1400875) (lf 5637767192) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 100062001266742) (lf 51132458688525) (lf 51132458688525)) (node (lf 7852679219) (lf 882806686598291512) (lf 7852679219) (lf 7852679219)) (node (lf 3408225) (lf 8117450179329202356244) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 7748542319452104507412) (lf 90119)) (node (lf 10994736881380184383498) (lf 136347495530520) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59929625468941) (lf 963872580610555962) (lf 59929625468941) (lf 59929625468941)) (node (lf 16443662547) (lf 909832140437930040) (lf 16443662547) (lf 16443662547))) (node (node (lf 24740957921293) (lf 1080953531236483100) (lf 828760191998033970) (lf 24740957921293)) (node (lf 102816619585683) (lf 1080949679992602652) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272597) (lf 1135026961187029068) (lf 6510272597) (lf 6510272597)) (node (lf 2056315) (lf 1044957723190165586) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626117) (lf 79171279847440) (lf 1099005860212703292) (lf 99516339626117)) (node (lf 35737953558553) (lf 1135001672419377196) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 909801897895477256) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 7231952413996934955016) (lf 8657969249) (lf 8657969249))) (node (node (lf 516111) (lf 810742494416699416) (lf 516111) (lf 516111)) (node (lf 11806492703664705601568) (lf 819754092523339828) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136905372803303) (lf 1004418175557320724) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 909828284765110284) (lf 3162419) (lf 3162419)))) (node (node (node (lf 872488965) (lf 3457393) (lf 8560054953404329705510) (lf 872488965)) (node (lf 3020251149) (lf 1135024762163740696) (lf 3020251149) (lf 3020251149)) (node (lf 16174932113) (lf 9298239979323086733370) (lf 16174932113) (lf 16174932113)) (node (lf 112434676557187076642734132) (lf 120952655151164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 9731956871) (lf 1080958479508570156) (lf 9002920932959310135346) (lf 9731956871)) (node (lf 7852171315) (lf 1116978477548601372) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 1117005965339394126) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 747672307484426248) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 774698307187736592) (lf 8560199086184591867974) (lf 963870385950048390)) (node (lf 12416630964) (lf 1080958476085788716) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 91265840758796) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 7453367386077380771848) (lf 3211529) (lf 3211529))) (node (node (lf 2214830105) (lf 927837185984806936) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 963869282075672628) (lf 125357547602052) (lf 125357547602052)) (node (lf 68727060930667) (lf 882810541465698342) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506497) (lf 990902974870536204) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 990883183661121574) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 9297933718055750565916) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089988771729391762) (lf 119852807913536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 990899676537126980) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 10939367488) (lf 8117450199120411656248) (lf 1187977)) (node (lf 101167217918100) (lf 7895990184446622285868) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956382669815962) (lf 981902372954128470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 666607515668217864) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 79170474967056) (lf 1099005860212736104) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 819750793988456494) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 108858027065356) (lf 7047258181) (lf 7047258181)) (node (lf 3293461) (lf 9002956938666584981512) (lf 3293461) (lf 3293461))) (node (node (lf 827437) (lf 1116991671687872536) (lf 827437) (lf 827437)) (node (lf 13356277897) (lf 98962489638964) (lf 13356277897) (lf 13356277897)) (node (lf 16175194347) (lf 1098969576328912934) (lf 16175194347) (lf 16175194347)) (node (lf 3195211) (lf 8560036929110215540756) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 13086916632) (lf 8560280133385698639910) (lf 1677860873)) (node (lf 16107552912) (lf 819740899725983772) (lf 16107552912) (lf 16107552912)) (node (lf 7852433477) (lf 1135043453861691456) (lf 7852433477) (lf 7852433477)) (node (lf 8658034793) (lf 1004423676470984774) (lf 8658034793) (lf 8658034793))) (node (node (lf 14161240211) (lf 1080983768276009050) (lf 945863679390810172) (lf 14161240211)) (node (lf 101717107859607) (lf 7896026213243641315372) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555702301) (lf 74773166129160) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056383) (lf 9002758780282980319240) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280084) (lf 774704900767711256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 1080959575597350958) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798663) (lf 14966161420) (lf 7986798663) (lf 7986798663)) (node (lf 3260709) (lf 828753594659684364) (lf 3260709) (lf 3260709))) (node (node (lf 466983) (lf 1116994970222805016) (lf 466983) (lf 466983)) (node (lf 120410416439435) (lf 9297996782744185028662) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723052) (lf 882803389875388466) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178841) (lf 8560117993903508357140) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 8117513229723985657876) (lf 1106053)) (node (lf 102815948431499) (lf 113256140750872) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339946054) (lf 1135009369000771642) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315731) (lf 1044940129259290680) (lf 16846315731) (lf 16846315731))) (node (node (lf 80999653353768227677749252) (lf 810742501865848876) (lf 882803388063383602) (lf 80999653353768227677749252)) (node (lf 8929061901273753084066) (lf 963856087936237596) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6510272537) (lf 1117024657037197388) (lf 6510272537) (lf 6510272537)) (node (lf 16980599027) (lf 1044956066809110620) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966046916740) (lf 6641530507245635469328) (lf 909834884116725828) (lf 98966046916740)) (node (lf 66524279136281) (lf 981879282807177260) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 8117396129536604045320) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 94563100622872) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 819754094670823476) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 1044957719029415956) (lf 16712081641) (lf 16712081641)) (node (lf 3424567) (lf 107756703416332) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3178869) (lf 7453286337776762372134) (lf 1409392645)) (node (lf 59926403964941) (lf 136347495694360) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 119852807848000) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028069) (lf 7248535612) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13892706443) (lf 1135002774548742190) (lf 9003056040948131495986) (lf 13892706443)) (node (lf 64325524332597) (lf 981870487116922908) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510733439179) (lf 1080981565829988436) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 74770817318920) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1677893641) (lf 6862999522521609830416) (lf 8560235117180634153034) (lf 1677893641)) (node (lf 16644513972) (lf 8855401020266358947884) (lf 16644513972) (lf 16644513972)) (node (lf 1990887) (lf 105015306240012) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 882780301003620360) (lf 3178765) (lf 3178765))) (node (node (lf 2214797329) (lf 1116988373152940056) (lf 2214797329) (lf 2214797329)) (node (lf 12027736550504854511682) (lf 1116991671687970868) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722466349) (lf 1004411579695415334) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195205) (lf 1044950569250865164) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 7453367402570055188518) (lf 9597689991)) (node (lf 16040452267) (lf 6862999529118679597084) (lf 16040452267) (lf 16040452267)) (node (lf 5704933445) (lf 138546787287104) (lf 5704933445) (lf 5704933445)) (node (lf 16712130775) (lf 1044957722250641476) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812111379) (lf 131952334995520) (lf 8560181064089500958776) (lf 1812111379)) (node (lf 134152566751380) (lf 810742495222071340) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725987057755) (lf 9150666042126304673878) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007679) (lf 8559955857719852957704) (lf 1007679) (lf 1007679))) (node (node (lf 14698111123) (lf 1116971880478769168) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311931) (lf 95662612414510) (lf 68723839311931) (lf 68723839311931)) (node (lf 893029) (lf 122609103093772) (lf 893029) (lf 893029)) (node (lf 3490073) (lf 9003056017858387312648) (lf 3490073) (lf 3490073))) (node (node (lf 6912663591) (lf 100060658843672) (lf 6912663591) (lf 6912663591)) (node (lf 1613961) (lf 963869282746941492) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 882810541734133802) (lf 16040943823) (lf 16040943823)) (node (lf 3490125) (lf 765693304540315668) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2885787659) (lf 13087014936) (lf 7231925411090868355114) (lf 2885787659)) (node (lf 63225878454323) (lf 837755298235498524) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045589) (lf 113256140750924) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 1098987168514957382) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944596496389) (lf 1135039058432458864) (lf 1098986069003108412) (lf 15944596496389)) (node (lf 135801968320663) (lf 837764093791649836) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718556701) (lf 860278797419986952) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 765686710691774472) (lf 1958111) (lf 1958111))) (node (node (lf 87971467575444) (lf 837755296490422296) (lf 87971467575444) (lf 87971467575444)) (node (lf 68723570745373) (lf 9298086850338686091310) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 860278798225293332) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 1044926379994693644) (lf 3162411) (lf 3162411))) (node (node (lf 7046897703) (lf 5637668888) (lf 7046897703) (lf 7046897703)) (node (lf 1053955576127045770) (lf 1080963973643763766) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194345) (lf 1004418177570586674) (lf 16175194345) (lf 16175194345)) (node (lf 3359067) (lf 891794094777925652) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 990873289130475540) (lf 1138823)) (node (lf 129204361715851) (lf 6443139096) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714443) (lf 1135009369000869946) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 122607895412792) (lf 2007157) (lf 2007157))) (node (node (lf 81000834017453136398098436) (lf 94568939356204) (lf 7453367409167124955186) (lf 81000834017453136398098436)) (node (lf 1482805) (lf 1134992876326453276) (lf 1482805) (lf 1482805)) (node (lf 8120868889) (lf 113256140800078) (lf 8120868889) (lf 8120868889)) (node (lf 16846315739) (lf 1099000919389798492) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 702640712344371216) (lf 945863681135755332) (lf 3691192343)) (node (lf 3825639449) (lf 1135001672419475500) (lf 3825639449) (lf 3825639449)) (node (lf 876645) (lf 122604674187272) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 882780298319200264) (lf 3187075) (lf 3187075))) (node (node (lf 1269903) (lf 94564442800152) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 837768492375031860) (lf 1663171) (lf 1663171)) (node (lf 7315742763) (lf 1099000914557960212) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 7248248844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 828753594928267302) (lf 4630683653)) (node (lf 59927477723149) (lf 1135043453861691416) (lf 59927477723149) (lf 59927477723149)) (node (lf 102157552558725185994768402) (lf 138546787221568) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 891820484734795844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 98966986031156) (lf 945857082320977976) (lf 1187857)) (node (lf 4094074901) (lf 9150666010240467468316) (lf 4094074901) (lf 4094074901)) (node (lf 121510733373595) (lf 1117012562409111636) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 945830694041518088) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 84626873552489231146975240) (lf 9150395787665754980368) (lf 9003056054142271029322) (lf 84626873552489231146975240)) (node (lf 94905178124558541550600218) (lf 1116987273641721900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 101161445556236) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 8560181037701221892104) (lf 3375377) (lf 3375377))) (node (node (lf 6509830161) (lf 98960341893144) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821735768159698950) (lf 1080962874132234292) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110016824881924623630434348) (lf 1004418176765280294) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3342661) (lf 127550597431308) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 89619862126608) (lf 882796793678037030) (lf 11208351879)) (node (lf 131403384938639) (lf 7896017197248293535772) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045651) (lf 119853210615872) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 1098986074036666436) (lf 16577781975) (lf 16577781975))) (node (node (lf 82814444134824463330082835) (lf 113260637192270) (lf 8117513249515194957880) (lf 82814444134824463330082835)) (node (lf 65424767508519) (lf 7896017206044386557996) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398294557) (lf 1117012562409160794) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 747672308961034248) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 981863889644453904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 95663954591790) (lf 33539064438813) (lf 33539064438813)) (node (lf 16443580645) (lf 120952655151116) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 882786895388639244) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 1080963973643681816) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9150566944242804670516) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 1004423674591936554) (lf 16040714415) (lf 16040714415)) (node (lf 3457359) (lf 801722101559345172) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11476787339) (lf 810737553593761820) (lf 828755797172748330) (lf 11476787339)) (node (lf 11289920815357227335731) (lf 9150422815860589019164) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 5839052823) (lf 6443139148) (lf 5839052823) (lf 5839052823)) (node (lf 136905641238713) (lf 1044946177043005514) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46732801187861) (lf 810727101253746704) (lf 1044946171204288572) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 9297996777246626889772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1004403881100640264) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105473) (lf 7305712368694143107080) (lf 2105473) (lf 2105473))) (node (node (lf 120956816408724) (lf 85767544340504) (lf 120956816408724) (lf 120956816408724)) (node (lf 516151) (lf 1116988373153251374) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 122605479100436) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 882798990016725004) (lf 3309867) (lf 3309867))) (node (node (lf 860169) (lf 131948912050200) (lf 860169) (lf 860169)) (node (lf 59928551710789) (lf 100062001201206) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 1099000916571226162) (lf 2105585) (lf 2105585)) (node (lf 3277149) (lf 1098959680723976212) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1098959680724369428) (lf 1335435)) (node (lf 8633913990596238000266) (lf 981902372551442456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714383) (lf 981886979791339578) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582389300) (lf 122608700391484) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3154255887) (lf 963864889196724268) (lf 9002893911361545863218) (lf 3154255887)) (node (lf 4094074931) (lf 963856087936303132) (lf 4094074931) (lf 4094074931)) (node (lf 1549304248285167640) (lf 963883576398102606) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846119099) (lf 1099005867393450088) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 774698305040252944) (lf 9003002007648207601732) (lf 14429642899)) (node (lf 8120705081) (lf 9150512896649229615148) (lf 8120705081) (lf 8120705081)) (node (lf 942187) (lf 105013292728332) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 990866690986704904) (lf 3293443) (lf 3293443))) (node (node (lf 1564823) (lf 810743593928343576) (lf 1564823) (lf 1564823)) (node (lf 11953868503918561476612) (lf 9297996781644673400884) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846250187) (lf 860288695038050342) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 1044942872669356044) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8560118003799113007142) (lf 13221666949)) (node (lf 25841409253391) (lf 774704902915325980) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 1080977167783411776) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 1004413780731969604) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971784716) (lf 102265520750650) (lf 1098979471933276216) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 6715398563727063498796) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675210) (lf 138546787385428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 1098953083653816328) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 79170474868752) (lf 9003056058540317540434) (lf 6107144219)) (node (lf 855786745484361882) (lf 810743595539005486) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 14965768204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 909801898767892488) (lf 3490065) (lf 3490065))) (node (node (lf 1368227) (lf 963869282075574296) (lf 1368227) (lf 1368227)) (node (lf 14430036103) (lf 927840485727911988) (lf 14430036103) (lf 14430036103)) (node (lf 7584211023) (lf 1044926379995160614) (lf 7584211023) (lf 7584211023)) (node (lf 3260743) (lf 747678906030800916) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 98960543219736) (lf 8560199068592405823526) (lf 13356032135)) (node (lf 16174669969) (lf 9150395794262824747036) (lf 16174669969) (lf 16174669969)) (node (lf 64327135158293) (lf 136347495694400) (lf 64327135158293) (lf 64327135158293)) (node (lf 2039929) (lf 1004413780866187334) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 136352529055828) (lf 9003002001051137835064) (lf 14161191059)) (node (lf 93696104730988573316399126) (lf 9150395803058917769260) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555767885) (lf 1135043453861691488) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105535) (lf 7748380183268449107976) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 9150548910053085855760) (lf 33537050976269) (lf 33537050976269)) (node (lf 35738221977629) (lf 927837185985052718) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892455) (lf 127550328922124) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 1044916484389896204) (lf 3522847) (lf 3522847))) (node (node (lf 1035927981531652258) (lf 102259682131992) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 99740291179273090748661770) (lf 9150666023434607001652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926084186217) (lf 1004403883919212594) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195219) (lf 828743699323617300) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13624500363) (lf 927831143905607708) (lf 882798992701292586) (lf 13624500363)) (node (lf 100617462112403) (lf 85767544635420) (lf 100617462112403) (lf 100617462112403)) (node (lf 999917328870719638) (lf 981902372551442508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315284664) (lf 122609103372362) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 83418980840614172431630340) (lf 79169937670160) (lf 1044956066809086012) (lf 83418980840614172431630340)) (node (lf 3825655861) (lf 963864884029161516) (lf 3825655861) (lf 3825655861)) (node (lf 138553297944732) (lf 882780300131205128) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 8560090965708674318344) (lf 8658067521) (lf 8658067521))) (node (node (lf 778273) (lf 1080949679992307736) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 1080959575597514798) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 891794096455729172) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 1044932977064558604) (lf 3408175) (lf 3408175))) (node (node (lf 32438747504683) (lf 117653516156952) (lf 32438747504683) (lf 32438747504683)) (node (lf 59928551710733) (lf 1116992771199860790) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 882810542673657912) (lf 7986896947) (lf 7986896947)) (node (lf 3473761) (lf 8560172037099036901396) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p30961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d663ac8188a0a341447e5846920b149c601b83a2a41f483c1d1476d90761db23c7c83b0f1d49be104833ea4db05240b7526b8c460e8c3da8832a0cb034453b4fc39f864192934c08b22dd499e3a3883284af1bd412b81a2a4cb017c2bd83c2a4c702c4056802287470e2c1d1526188a211ac2338ffaa4bf1a4c27b86be888f0e64223505188d6119c7e04fc3a4be3f0c2389050a4bf117c22d8fc0a4bb04f40b3525b88e2117c88a5259835a20140b387558f561d5292bc6950681495610a8340a4a7125c2498489144149462e485c70a7d20e641d8838a49b0c8c186831f13993a96926925102c6059475252519d9a057c75c524f8ae21642926cec71d5e058478f4fad80a600ec0354bf187ee10147d64af5a006114c88c4a77871600dc07f920f0745111e309844693b32fc44ec4a4595ea2a2453b834b1489492e0a3816ea4931c3c35e50659f96419422e9058888f03a4223524789c613b464551b58e1e46d491a853ea4670e5c2d1853e95eb48cc582834d15e90d0e1bd8342a48b165c0378521040a203c3bcc79d0ef12fc618e830b17e127664ec830513f1490e06f8448a48348d491c523f8076042c91ec01900d548ee0a88344a473014c0f152378a1a143c22152358af215d437a523386ae0d8c60652318732037c223522f8d2a0d0a60ac46508a63d0a54acc35152a0d3460a51b58e1e46d2916c399088d1cae3fc872aa30306fc2b881de8efb46043be522b813e09221a2c37b068948a61bd86950689489e0a48174a44b168c03f821ea4472e447d345d58baa174429f522188ea127a1cfc38b073d3e9e03782069f3b0f4c20d83c29f333e647d38f9d07ee3ed27d3cf991f4e0fd47d04fab8a8e0e8a7d3c3fb1f333eac7d384011f312e463b7872e86070c0c9109223170e0c845c85223860e0c3c5d752218606271c4d98309136d487e37086d70d05487637d86b2a2eb0e3c2cc9175243144761fe83f92239486e0199216a43301d410352178a9a0e923dac7f90f6948560698035057a117c8c79189a31203fa3a3c7f90e8d484e2f985ef0de948461918622a41f1edc3a4c79d0e913cae7a18f4b08b63caa8b2c57b22c948362e08379013e091a905c5e7241321144238822870f1bf41b981b906ca0e1a903c6ff0709481628287070a25480e2a5802b235d48062a586a90b7147fe2a7859700de469c10291fd8ede1d828fdd1d50e1a1bd28fcc3950a22143c1e151f78ce219e437a51f5825e11ac07f51f384b201e405a83ee8f0f20fc3c351f1a3e216b42d78c8ca3e32c442d58b38a3df07cc0f49038a3db154c2a79124a3d703a422542db86ee0b6a8f4c487091e27f28dec3732379479e01683a083c306fc02f825303c147961709164a3c7121c2478a1ca3c3052c0a383eca3bf143c8b58023028a068a8dfc3730e0e46fc8e2879f23bb213c3be51db908e1d428ecc5e923af46043e851d58d221a3c29f51d38b3617628e8c1bf03c145960df9164a39f167c1f783eb003e1a5c29f51cd8aae19dc2c851cb830202fa8e4c69309ee1b028e3c5c10bd147162e081cd0491470e27b86c2a38314140dc91bd0a261e9c400c803100146fe1bb8305237b06e41c451bb86ee07342e08249030a0b728dcc68d02860cd28dbc37b0d3a46d62e386f4a36714341bd869f0de905e630980e9052105de0bb818b02f146c618e830b17d121062b4804d07691c9e3b188410e4d46be15c823303911a1634a86f48d031a1436c8680a35b20643b2410982b204228d5c6a7080e16e28d4c7170f59469e0188235039146962ca85b4a3470ae411281c8a3431aa428b519f818e01aa8cec3a10b72466e3d88819906e20628ccc2b9232f1aa431251958cb6049417a47c58f8a20fc3d651938f8a20fc3b0519188be034c080518f8aa60af40e4518d8cb60494240518b820246263b38745903e1d128c1c7c5107e1cba089c66d0ce61bd2086c113002604322ddc397230516de2b882e700b6078a28bc5bb0a2e16da8c3c0d9021146162ca83fb0b71460e2d1807f07dd036e29f85d90c0a1bd206cc0db01b2068a362c5110bae1082361c6c30dae1b128adc1c30586456a3e0c7f90f81460642788208f7320fc3e247178e2e1ee28bfc0dd021d1dbe41f876ea2fb0074088517b80061f862cb82048e3b1c743f048138ac20eca38cc719102545e606f810aa2ef0074085478b8e3a1e2a3ddc7190f750e9e1c983a6a2eb0f7c3908776a2e716e43e2883f102d45c637d85e88f970e4c2ad83a68e431c843e547898f121dce41b8772a2df06cc28280670a2645b606187ff0e7b20a439e516b823e048c0115169824204740115167813e03028b2c05f03c5061e0c381810d160cdc35a91638f26213c421516186e60e1a320c2bf01ba0a4231dc6410a4e18ea181d16122c60c6c18189cca2c745845f8830113f1458618a82fd06262762512c4950926121c512515f86a230128aec44d08c243128adc0dd0c120a428acc18d032a05d2641ca071916123c6415157828e052c1f85155a2aa435420290c2a2ab0ffc1fc90caa2a7101487251518dbe1b740b5816d0345453e0c7819702e93e4e7c98f97080644027c9c40508023e4a8a6d14f229a0acc14c9092a29f0aac8a7514da29a453e15c829f2119453684382a7217d403e2278461201d452e015803500623a928a4c1b90709) (ReplayFast.packedGroup 6 0x7b441d842317812f7e2ad863c97972f6c5ef8707175e2ee49508bcb1f554b8636c86e10d81207639a881ca5bf1a4496ec22104754b6e34a86c0a5b3037c08752d789ca13345f18bd70e1e472296ac6530de94b4e1eb92d18b8a1042306c60d0de91d6e2e282468e431c843ad52cf80660252966c5a104414b2e34e8344a5331c543b081c8a2df04f41a6816894bf0d9c94c49c7926e297c5dc808903522f6c27389c717be2ebc385921706c6144c56f87ff04ba4b2a4e3c08909ce1c1c8b789c6a5972d1439e92ca86eb0d6c1ba52cb813e02fa964c4e90dfa144a963c7ff101a1cf43fd91dd013e17048e3883b03e20302955c36725554b163458336a5871bfc960d1610d6a4afe40587a0a57b06d404592a8a57703b409b52b98372485a95bc18125514ad63b587b6a567477439b468d8d1a0f5c25652b1841a1692957d16905ed4ab60518412a55706ac27492168c8f1a7c26345c383960b721bac68b027a0dd427486fd035a14143fd87fd0f26476c4058337066a059c0b486b50d6646ac03785970bfa034404485b5102e1dbc3c3875f040a09e432385c30da94a062df9280a553458494280bea54f170494492a5905a179a3aac75510954a8e0a1868d066d2f062e28bc0a5430c744e3529f8ae24a7602991d0a45748ac289529b8ae2474294cc6ff22c14a5e0a584c4a52b16fc2085293827e1374948c68909594a3e05085bf018207dc2f4528d8a9e210e11a91a7235a16e20c3c68b0d6a061c42191dd048d4a2e0aa869f098917ae07981668bcb17ac36385e4a51306ac943c70922c14a1639f87a69797137c5e552838e16458290bc70b242d4a060508410a4ff20342f4527d827a05a293dc693098920b63d4882c8e9f1d3c3d352738b7e17a2937c51324d7200441552558fa21cda926c5c50491490638e87b2a4571ad440587fca43702845e05217a2c2481e3d391ff9002144a8b6c1b7011645b42894051809e01440d151f58e3e1d6a8e5d1cb02d147ce00b806aa3cf15449354521901214828e7c3b90905470605080c08f331e6440251b581d2184c1494111801e006408851ab8d66152c35a51a3837e46d212bc37f04ad46761c5919ca33306fc939518f837e49028bac39723e52bd69308af4a2cf00a48fa51498aa6466288ec54b23553eae1b991c093b30dec937484f86fe4952426c3ff2239211e202921a908b00b47d5483f80ea45d241dc379245520de92689d890630dcc90348298716485a413c23523fd207e1c591e690270e34409480f806a463a401c55323451fe61cb91ce87130dcc1c4424786f2091a1f1c38f07c51fce0da91668a27141428943af871a0eba1dac38d07690b761bb82dc84930de4124424386f2090a1efc38f07bd0b7e1bb82de85b30ddc16c424586f209123d5c37322910e161b9838487070dcc1c1438186e60e021d0c38b07410e761c5839c874b0e2c1d24439872210e21d8c38d07610ece1c683b2876f0e341db4435872210d221ec391087910de1c884368953141c25444ad8a0e12b2208c50b08211d063d587408f531eac3d447998f561e620c4c80303111d4e40187528f9f200c3e747d990061f623cec8030fe51cfe401873e8e9f200c3a7400d8f3a00323b5c79d0ed51cd63ce87348e5b1e74396471f8ff21c7a3f6c7f90fd91cce3fc87328fc71fe43f1480d9052209a3ebc8290fad1e0e414878281af20ec06b480b908e21123f8c8470fe11e5642387948ef7211c3bd46d5909e1b52391c84f0e451fbe42787ee8fa3213c3e84793909e1e4a404c81f10611fde40f87f68fd7207c3f547f5906e1fd23e4c8370f911e6e41b879a8e6320dc398475f907e1d7a38ac83f0e291f7641f87dc8dab213436a452190161482403c8090a411d7e40385208ebb203c290475b901a14820c4c75d03111d5e3ad81888e831d7c0c447238eae062206bc74101ad0036391800c8e3f1c7c006471b8e36003238ac71500191d460d685050a261ff44238751027a059c422868b0d661fec427879305520cd28d7c54b235d49e601f83a6866b0dd419a433786ea0cda255c5070955103e285840e8827142c20943dd871e0f721f0c38f07c10f6e1c783da88770e4421d500f88d2403a92bc37b24ad48e60df9238a4670704919522f86f648ba921c399248547962bd91e4a4ef06dc90251bd8e1646f290cc599243147861cb91e0a3d7184c8f551a78a9e469a8dcc375237121061c6884084b30dfc12c44218a22108210cc1c1043108760e0821c8437070410d44bf8a1a12fa1f9c39707e50fb61cb83ec87d70e5c1f5464183861902179c37d05e50bde1be82f685f30df417c44438732110a1a3c37b068d0d061bd8340867f0dec19f41e3837e078a0efc1bf03bd07960df81e4843f070410f428d83860a32148c1c30521112e1cc844a888b0e6422241dd837e0772242c50f0909120e28784828903143c24042f186fa0bc217ac37d05e90a560e18294851f070c147429383860a4a110c1c104410f0e1ca83c287df0e5c1f743f1872e0fc2224c399089111f6287847c88ff143c23f44c78a1a131a261c50d0985130628684c0898b14342625157872e455a932c39524c948de1cc9236a44b0704912518d8a1e46320bcc1c302f146561be91948b6f06fc2db5275807e1f2a3a5c83b0e9549ce8b281e30ae20f4a0f0c57b03c1)) (q (ReplayFast.packedGroup 6 0xdf41bd92fb057e07940f38d3493430c2419089a099eb07940f381e919e94e660f581e4a72f0dfc1335395894e0f828d6d1ad0b69352e09880fe8f130ccc3c44d2b9a564dcc6a55185903a46128dfc0a3237d4e4e1be832c9713181c91641e5971234940f253918c0e14fa9c7c53504414e3603780711b9e4dcc71d4e4b861e0c845724d6f8a92155472541e5971235bc0f2538b86f60df49c4c0dd05294e1e2578442a0cb1b7c3768682865311c483241e583ca4cf41e943038cbe0c0c1948dfe8c7314d431c5385801e4e0e00c810ea6b70dec1be8e5726b637929c0c06f01214dfe14f8e1aa6e70dec1bf93698b4601fc1104d6f97120df41bf8d6f0a46077a9a9c5970ebd039e6418c8101ce27fa6e2c297064d370600983a6990711cc641848d0922280a6b7cd6f1711369e2a282a91b4d36f638e87be9b73124424c895c92bf257c485848f12c536d628580a30311369e2fe936e9adf0df41bf83a7001e07720f2c37d06fe15ec02f81e49a4b0df41bf918099df163c33d4b899712369c1e68dbd079e4da25c4ccef1b722e242008dc0971333bc6dc8461007215545c48297074a1edc3b5937299df4d4c6778d6f17120a5c6928dbd2692369c2aa803903921da43da937f007215546778d6f033e1bb424183a3089e119c6da8baf1b894dfe69283c91b794dee03887691b5b1ccc04a4d9b882a16ea692cd251b6a15fc9a98cef1ade2e2414b819f0dbe1bb42408d9b1b4e49d46e2867b078a19842288dad1b6311d46584d9b8a9200e42278bdb039134962a4935319de35bc5c482971a4a49e46d3803903921da43da83a30742119c6e28607248612bc6cd8db0a6ef15841d74d2599de35bc2a4935317120a5c2939231248612bc6d88d251b4e00e40e487690f6a00e42a483a11b370fdc6e04d25833e1bb41e2848299df366c5c4829719de00d49bb87690e8e349407c4cefa6f611a40978cef1b4d4df60388094a6f7366c9bb8b89052e00d43b487471a4a04029bcc34d06ce306a9bbd353006a2e2414b81c90aaa15246d383cd1b794dd633b832ca6e74d4c0e4537182e205845514cef879e33ba9b7c66108d6188a9b6c01104414dae3b388090c3d4da60fb8ceea6cf2d1c18789a29b47181c31b4d259a4a057c6d14d9b81a603446da93631b354d962488438a6c70dec1be936181d2184c14a45b3903216ca9afd34101211e260018005040e1e2413d535d895e13fa933cc63061e2fba575cb05060e2baa908c5fd01a2499c13c878d0f0e1d1c417921101fd499e185830d01fe499c3114bf397e60c2c4fd535b8c120a3a9acc34d173d4d5e40e8094a6ab01bc04a53438666165c7d353418e621d9299fca51149e0d3c53052158cc224da6cfc60101aa10e25c4c37b06fa4d0c5c48d9b051e05e497d933f0c1236d46b78b8726aa37141119215063a4d025c4d34306fa2e246e282a7170e4d1c6cf831d13654d160e4862310121d9a5c4c37d268a0df45c485571b7a07d49a0535586fa4d0c56593539b8208d46924b89a686368c1be8b8706f62e140c88199069a29340b78dc11a4a49e45c484051b4d4d0e1be832726854d262ac9278a6874d0c9a48d9ea6a30c145d2534f86fe031c9a6c5f504cd4d2e3039242a6930c1418589b6a68f0df4193534585324d029a1d33f1b360a7c6d15341864e367a99fc37b06fa0a3c97d86091ade0af46e2533d86fa0dfc99dc05303b94ce62e085e6a5531c240da92a88c231104242460d8c22183299bc68b0d694cd604481a902d14b4605192d0a667055434f84c2814b02940538022a6634a141c4532f827a4cb634583348c93192408d82dca65715541d14cd38932123c66953298b7e179a322c645061e19aa992d32523e22cd2993c4dd09ae32fa992d1f119ba16c464453238922125c65652738b0649ca990c12509094c7e2678982a63b1a249155133828a05ba885cf99109a442c202913281cf126464140e381ce038c0d1531b933a16ac4cc53198b5e28d298bd31709ca13a44b953179412139c4c1531589ca139c26f8aa8a62706c41b086ff06260e12988c6ff0d121364960530f86f605240d1530d82920d1297bc11b25ed4c2e01f810ea50706e49415309829248ba983c6090c794c168ee879f0711472e0d4873f0ea6472a981c20906892d165a280bea59306b496453018d121ad297ad2f502cd1f5e3eb87fea5ff09b48dc52fd84da0cd297dc0dd05194be6092848296db028404f8b6c830f07fc0c3522b8dfa48aa97bc64905b51f6e3a087daa4ab495406052f58ea61e5a3a8c4e90ea14bce09f84aa8e43104c20885610e420f82978c09125df1cd43db52ed8e321eba975c69d04220d12974c03b00a2008a973c03b25cb014403552e3814607f43ad52d79e4607a48254bcb841e2f2a962c5570c794a863ce84aca4374a148de51d7835e019c0604be3a2c205a43a987a697b74ad41d14bcb850e008a49bc93708522f2a5dcc13d17712f062e091c50efa179a0a3c145028e008a5dcc35b25892ebe3039230968b1cf43ab4adf83960bda4e3d1d708211f4e3f887d2926f271c49b8bdb036e2f2c2fb8b4515be2ee40458bc1175e1c2c28987ff0e7a02fc211921a97af05249144bc189ca13345f191c917ad2d165e5893717b606dc4e3825d175e2d14385809f17724b5c2898fab0ff61ffc8ee873d0182) (ReplayFast.packedGroup 6 0x2104748848d09220f645144e7182e64f5c73883cb03e23472a00c4a7196a123465553d78a1e14446e492651ce14e569eb8e8108c24fb42868e8d094e32da06fc50f0a1a147c2fc939501be3a329ebc6e50dba14342368cb7197a133c35f8cc4a3f303741495173854e3782733cd851ccd3a7e05b8e9b8bb610aa733ce7527da3a0c74a83ff1d2e05cc36e86eb0cf611443308c7a9c9f143c28885630ac236ec9328e669b0b361493a8e9f1d3639241fc803302e6151c9f58e8300e20e3c287850d0a2245cc6398c7518d20e94218843307b21eb438a875f00860eb47275173a7d6113c7414e9b9d3e45cc23083fd1d3545ce1fe93eb0dca064c0cd850d1c8a129c9eb8c8509c605d45484e9fa7d639cc73a8e3f0806115474dc1930336143463a8c7709a205d45464d85a7d6064c0cd850d1b1636140b88d87094e3a6c2268aa09d37362c0b28d769d0f152473dc0310391393e2af91f91ccd382630480dd05860a4a6f6ce23053e36cc7048ded05c2456a716c55522e528ae38b87dd087210dc28e83d7075d05ce5158e7b1c9e49d40b94d8f9ac2143c74f8cb09ac3143c99141739ac238b451593eb1d0e05cc28781930336363c0b7815f08a63a6a9f4c1930336143493a93e89cf728ac9f58e87089e39ea74dca9f091e2a8a748c04d0ad20eca73dce7b1d2231da73dc173091e143c7488c72945728ac73d94011c9d39ee5158d61190639ec1ff8e9a994312646504e9f891e32f238dc71d0e3528ae74f850f145631ca74fce9f282611ac6c754158f924ed2a09ce9f27da1144743532389324c8aa08c05523f1503e37286dd0a1a1af427c540d874a4ad48b9540b8a1e143428883ed07d60074a04c5350895501e286851100fe168c1f9531f8c120a4a50fc50d09f105ce0b98a1f0dca1b7428684f91d2228044fe842f1d0e48dc30386bc9d233a6ca008e4f190639ec1ff8d609907143428883ed07d6004429283a694571b74375867b190505ce0b98e910a1a28ac748850d281228a2709d2bf0d6128ae267940a82e73a4428681731456384c5184a218a1a503a4f1c50f0a1a4f924e0c403074905ce0c9819b02ea05cc4e0810c82e738b47488193033614346c7817302c625ee4be897b099a25ca4e0c9c11d221b9436e819303361afc16281732821270637286dd13821afc74894071d221434a0649c19d22143451089c113c6504498f9413145213a4515541389a2137451854118a1a18b491b8e87089a503e50a8a1709a225da4f1ca2113823a4437286dd0326066c716817305860d0c360850d280e27cc4f1834f145550365148a2b2817138450a5407a80e28c4a04c4d5142d501e2678e13899628724e0ce910a1a270c4e084cb1379288670982ab1c591d6e051875a943f501ca048e910a1e143450f84cb1441502628684fb0a1e064c0cd850d0a22287c50689ff07ae358474d8e7b080a0fac727816f0a4a49e2a03c50f142550160d69403a7f6144aa00cd61080a3a6a9ffc7090b7e06d493fd27f07114ff6383927727f749ac2f453f98e120e0a93fd27f0f494fde95f86b2a7eb113c9f68d54a7e7014c9f8c03b233d037e06f844aa7df12445e753ed8a1e14349f353eb8c0e48da9f4c16f09f54f9e06f8444a7cb0e648f552b785a609e26a4cd4924ca34a25f1c4f1011206a437d8367256e2f8a9f1c69f02aa0d129f0c36706b62772960c6ff0d124b029b1c54d26c54c7e4bd931f12f936e638886828d0b1c3c342495f9b72257a9b2c7470fc64d9407f53df8ae24ee29cac07107fa4e52777c2271ddd4f7615382bd1d85462e118918aa7af10b426493d6a7b70ae411881c8a3230aec0af9190a7b31a4c25f53d7897e129c1fe8c74a3170adc0af918b03914f564fe93d3893231da9e8c61d279f16ac2c253cd843a14b48e853cb8b460fc29e4c24b23a14f1e03883ff01214f1627c814b0a014f0e27c85012783052c26353b580e216549da53bf8ac24ef602483b2a32f0aec8cb815f10661d1c8c853bb8b2e08bc7d353b985c2078a9dbc6950d794ed61ff83dea7670b841485189a312469a9d8c40507414ebe37086d9275b18d435e53218cb64c828b9c03903911e6e038859507fe45cc1ef437183920dc43cd8764a75700c40158eb09a57083c0a8833e8f17035414f827b1a5607223bac0350666034410387750ede1e2c3b0827b0a320722983c2c3260d358e3038d3b895e490a697c70b0a2534ae3c387609a3f06ac5f1475d81aa180421d42759a7635446a08d2f1a3e00e42aa829f275607243b087690f6a358c3c3876f04ea34ac1fb84690749074e1fb85950b7107460f2837b06fe074c0e8875d0e2a164c0368220a75708cc6b1427581a20794199859704ea073410153a9801609ea5c2c34f159d20f63d4883c96772cec0e68b84a74f1c141c44ac1839a2b029d2c36715ed2f9e29285350c6d298e1bd837d17ca2f9c1b38a62a7430d6c602539f8e2a1d0a6a8c26b03ca35442aa8553273d352e2298d4a9c1f079c707539b8b2e16d29b1c3a5233616d26b4c3a3248210e26a8c1e503ce35049cd8d1f00724d8c6a88d35274a4e8c6b482bd2742203a9d1c37b06fa4e8a9d2cd63046634ea9d1c60905820a3a9d0c5fb08be034c3b087690ece1f743a38809087203fc2488622a73f4d6c72b82c12739465e22f85fb232d4e760f38dfea737))) (q (q (ReplayFast.packedGroup 6 0x11649f584691c8911662378527246e156ca07845888df0f3c287850d08de3704222446f83ee114c685445988b23a5c22f8e8288b311bc22c8e8c8ac7143c2888e388a2b14543c6415b835205840ad8b448a2b0f2c7108d230ac61454297857f0a92011c6a4803523164fac2298d729a93143c28680cb01a6112c6b945638a2a14c49eb8d490796158a6a4c50f0a1a17ec2fe8d7323d6364a2b1c57f1bb637346d7805327ae158c3c382bd1b1e077401a8545049637549b788350ed6200c71045638a8a20bc2b182bd26dd14566a48d930a2a37326f6c7471a97034c6a54dd988be188a6a4d4111b5e014c0d086eb04d6352417a81e29a9350446d79239253a158c01a82a50a9208f46d78d2304963754113806f03921d843b78787040a147c6c745638afe376a1e3c55f0ac615841e381f71a0a50446a48ded1b2535262af85630ac207dc68294110a2a37646a44515a82214526f6c29f1c4137ae170829100324ee26c9c50f0a22364a6ecc3c70ac20aac7104da18032078a6c7c2d305c237ac0688278878f363c2b08563078e4f5c33086eb0afe1b7433d8da11435363e375857f0dba0f1c33d8da11b1d14566d7805327710f1e2b08563078e4fac6b943c79b42143c28a83c7178e13f62478bc2878f13f46d083c70ac615843c6c1f71a090f1e6ec85610ac614742af857f078e36bc91c805327720b4c6f580d504f21e343a38cb724ea169a65bc03501fd145627e8da11bb215842b185150a3a157c16282c1196e00d40698ded01fe1d0c3c381f71a0a0f1c6d78deb256e48e26f6c035025e34141e38e212316348a27ed3951b4215842b185150a3a15fc27e8e4f1bb6145428e80d3006e29dc1d18d8f0f5a1edc3ee8749087210ec080848f178e18c499344fd8a1a376c069803714ee0e8c6c787ad0f6e1f743a484390202123c0ac8bc70c6213f26d0c5610ac636846f693d69b4315842b1857f08a211ac6d08d729bdb15842b1857f27d635cc2298ddb808e348a6ecc5630ac237360fa8d489b434fb42d34d939bd649946ce4d738a1e14446db92651cc5341628785111a0a49946784d498a1e144470292651b41348e28785111a912c3e0f581f719e128fe51f82990556378251fcdfb053e377a50fc72d0f85198e33193ef1385198e2468499137d169e0238d228867150c9a944318456059404a43ad880a0eb21ecc5a70b090eb68ce86a3143d042697683a0808f011c0b983d90212364c21883ad27da3a2a218c50f0a22158c2b08e30875b10c4a0386630a92143428883ad0b260faa218c06f280e198c018850d0a221cbc3b08e8703ee07ac14b8d171b8600ec7d680b7011e05648be83ec875b0e443b7875f1f4e18042fd83311bea3824751410987b2011ca03866302e6042421884330a22143c65b8d8703d635c49328d810b2e01bc018854903ee33b41d68405079e35f2219d407047510c6a058046875b0e44287850d0a222c3c5848b0d08660eb421891f482130f642cb8047280e198c01881730a92143428883ed07d6004400e8525147e35cc8d381f703d60a5c08492791bda16d42ed842b074202dc6e5c7b70e6a4e026b9c5970a221da43b2873310324e0474f85b4947f101493c81f703d637b2084c81b0e6604249aa43d9808e501c3318d731bb2372c11d8dcd280e376c51f83d902ca375a6edc50d080e13ec6eb4dcb82b200c4a0386e503360d146e68e6d0ed2469c8d7829f1bb638246e54e6d8e66501c286851107da0fac0368525012a49e42028dd29b17014c8cf4663846a089c6ec40df874a4bbc04a404781be14346c59173008e198c1ff803100e216540b985431cda1a8c2dc881b0e6602540ac84fa9cdb287c06f4e3f818e388e01d923d021d37b668093f31b55198e0188173008e198c7118ded234d388e9f68e730ed21ed471193e91c7d388e1c8844f108d198e0b98e811c464fb473985fb0a861aa48d782b90ece20242288624808f011c68b81f702e5011e73f803b008e4e0c9f8404780e20e3c9f68e8b02e60a5c33182bf1bea00c474380d50ec21c54021804727e2345a023c50f0a2201240238e319cda49946e14663852e4fb4745817303421bac70b8663058638c417a8df50a9200c474380d50c021e2c3b0871506661e1c0218dd904f20b547388dc28cc7385c14b93ed1d1605cc75185450bf6198c7438767101211443115173846a08c47184ded83ea07ac6f64e67857245ca72fc3f9074136c697783a09b17037c6c2c193033605bc1ecc50d09f5037e0c9819b1b0a037c6c5817107b132de28785110ac615846b892651b010f666cb81730dba1bac33d866108c60f6465e84d1154d037e6c28e6701be36c472f83fd27da1b74375850d0cf65004253844d196d5006746846318f5397e7338d8501be36c49f6850f0a1a397c746844d2801397e33081729b6305cc7408e5f0cc236c272fc6dd0dd619ea6d8ce8127da39cc22b93ed1ce6143c1e28db11cbd1f6e3ed8410a72b143c28885630ac238e66d592651c7139c612581dc81bf399c6c281730dba1bac33d80df1c7e396c330846307b2129c4e0d3ed1c890f662868cb681bf1bac6c286dd0cf6399c0b980df0cc24e5206fc17301be158c2b093d681bf05cc019854708c227043d687b91d02037c38b838b0dd61b7433d93951ce20ea43af83d91b924fcc1e943d98a1a) (ReplayFast.packedGroup 6 0x112295bc12505ed16ce2d98764a2eb45d459852a7a26a3edc1fc9120a54306ac1b38830a4e31fc43d0524581e204da91bd3dd1da20a9478152178dc61b6c9d65211857a11c428147518dfa1d42667ccdb1466123c66751f5864627da8f5c05b03c547168da82f8a33b31e42d68c7ca31716b461b4cc1a31628cc660849519b5465e4fc8c5f092a31328c8c155068d463e02f91d0a2e7016c8b9518ba31228b42498a18a313126424b8cbaa2fb265c2468994a2eb12642488b2c9663266c59b848f166145ce17381e2a2df0ffc20851398612262287ac7170769439657085ab15a13eee1d483d2812f038c225409381ea2902001c0970006024a7d5c0d30e2920e615f816e904b20e4412425584aa176257bcfab06c20d2457b4fab95da0d545834f919f220fdc7c74e9f87f23e5a740cb1715de0d3c57c4101a73e0402739d12522720fe47dd4e71837605ba736c0170439398e293852305c24ee472fc0190529127e37f849e8f1718043c54e4f806246223bac2a10ee938e615a92109c6308bc9224e1f8a9a4672699c6531a65383e01993b09c0b00c48c54ddb8a96465a6eac4cf2639373638492a68ea30d543a84dc3a67a463a6e0c37f22e936d62338d548f5f494c3d745038aaa140a6d9c54724e11a161bd86849b5f0b149a34da7805e46420e9c54d03a5367e1bc8db49b3308b49a1468d81464b4a0a1c1430d19364e0db92169b1f0de48e24d738aaa35ca3f0c22f0fc1362e01c93aa8c23194c3084d8586b64cba52fc1ab14bd213e34e884e908f0e2c4234845871621123d5c70b0f5535ce01c83a09ad3151c40f47e180de1f826aac5510745352625783f09a6714f429d916b00460efc2414d298076043a691c65b25f1338e2b5856d0de9332e30482c10c7931fe2b893c8955708249f14a8f8296130a0b8c195031a05c202cc0590345295e19281de944b289485782bd1fb5289615382a5203928860f281eb1c1d23ae30682928157144405581a290d706fc1ca857b23a921a6434886b0a7d2396472848f11d5287e0dc81b1145d25e64bc840107ee43d24bcd0e907f643924abc95712f22e9407889ee92f303dc07989b692af25c452880f514fd21261a4834d14b5204e1a4834d14ad1ebe5128a2f144a122c665478d8b4601fc27b83f08e47173c29f46cf8e163eaa333c5ad0df6179a209c0a10b7e104a28ac07d096e0fc2281c039281912a636d86e30d75128e386867a893f13643449301262221240bd92a0881b019c49143c78b7e4ff21d6c45308d611a46948e5a832706ac8b7412b86120c1c517404b80964fac095819327d23a0a0c9c12b0a2a012c1e3857f08ea143c0c9819b27d249d42d38171081a0eb41e78d0f025e25e2206c5a70a1e0f3c687812f13fd0eb66ac802f01120eb41e78d0e875b012409783b5143e01a2095c5150096143c0c9819b0a1a1324095847524ea05c41d6840d1902136c663440d8a1e143463f43ad8a1e14345478aab099a2ab2095c4c900964fac0c9819b0afe355402380ed08b205c41e78d0b025e2882025c12b0afe012c2d393ed008e348c2a385151a6635549fa860101aa11d401c8d6882b711d46cf412b8afe012c2d38047075a456c17081f51a71012e09583ad1a92014c0318d2308b214542a3803707461ecc3f587b70e921eb438b80c7093e11d402584a30cd2056c3c693eb1bde03441528a7682b7382c03580131ae5012e1d684591a4600dc28a854707461edc3a4812b08ea056c23b848d0095056e08180fb052e032c0688d731bde182414882b105c2382a025cd2308b214542a3803707461ebc38c83c70b0a1c1c0958d490f5a1c5c28681ad02b606040258813081a028425484d112ad12a628986670ff61fbc254415b835a018c281815b0a261fec3ff87ef0e7a0304333813f09561b3c39146678a1a24120adc4d10a0614349f5895719c6056a24fc4590a2a0f1c287850d076a127c24e80090096199c07d81ad1b0a31fe27384d118fd361628785130ffe1cf406089029ae7143c2868607089504ae1d68d490a1e143409586070896004c6c5412b9a92348c22c8547006e0e8c3d78719078e04ac24885850bb614446b0c0c7085504ae6b98d2308b214542a3803707461ebc38c812b0f5a1c5c1e383af076a012c2a383c70a1e14346b08cab195a161438385bf0a261fec3e8841107ae31ca6b9cd2308b2151c01b83a30f661fac287850d1ac235cc24d8cab099a31ca6b9c4c908b203b428a81930336123c23a93711aa9352628a83a90afe0f4a691cd231a534fac7224d239a5211640698549006a348c6a24d298afe011c6a24d23a316387a3c6c2c10f1933c615282b71bc11e36372819b0c120b84148828f00321e324bdc2b7056237ea218d35117150eb669484311b56151c28a857f075a36cc287850d008e00bc72f83f908b21ecc404897b1b6e0e648f593eb1b3a369c6e4497b88ea31ca218cd290326066c2bf804701da11642188dbb02e20f3c0b08cf1025e25da218c57f008e03b46c243ad8afe10c46e185431906501c6cc8dc30b2e34a41178047005e0eb46d544318afe34a40238dbb280e366422c897b1b56151c01b83a30f6e34a439a840300de10c46d2497b81da36ec0c9819b0a1a34a40b88161079e33c4097897a8f1b0774237c24b0689116622c846f08d211ac72d446f88a6)) (q (ReplayFast.packedGroup 6 0x3aec0f78ea6a817502ca47948b1daa485c6c2548989921b02772d48903e6079c77254899e2607a482050779f1a089c83b540ba8161b8c36d9489296a52dc3749491165152dea46948f294952d637186db291252d2a05c24f281552262b591cd0d79502e37186db0b3a5084a44940aa96b523ca41548d846a5232a41d48320d607a47a6548383ee07ac772441b8ae6106c2ec5469a8d2520aa38c82d28e152ce94394b1905a51daa57c46b1d913d9611882251ec93d1e23684551e8d52b677081eb1e9152ae0f48f6ea08707cc0f49042a953529c1138ed2a94f3a9c0f58ebaa94b409c0f481f7044e3dba5edce2d0aaa00e45ed503fa07e0cb253bc0d308ba29daa51ce2d256b4ad46b9545d87a61094a2e514785a240fe17082ce8e4f00ac034872703913b8e2a491469dab40fc76a81f503ce3b8a76aced51e2140fe0f981f703d240faa50c5490a9e1554890549f8aea4742a4ec12f142d3b560f58ed4a93700b48f3447188e23b24765845b1da111c6a4d847108ba3d1aa4dcf3108be3ca2a4cc5fd0c493b4e77681eb1da5525e2fd8624a92b525479081eb1dad52560f481f7209148be0aa922ea9271b8c36d86bd242e18b492854038e0e500aa48c6310945523e1298262a04f07dc0f49026a91b08a47545085844e4212777ceef1d79522e36d86e928d945068a0912508a2445a8a0c44f08ce4502a44c2c10d794dc63099370a90f00d47645483a9062a12a33c59d0bb150d6a33943495d72bac4c654858dc61b6c36053fb8e0e4fea3ebc7d725a1520e6048357160552062688c74a27313ec3604a6995d644e44cd4309861229a2a3ed47d191551fe2d79476a8eb2c5424c898ea32f465ca11d42328e950d6a219434a8fb280c24b8c76a0f708d47ca4f979f2e089c83d547b951a12544b9430986420c225ffc1b110d904ae0958bff06422752a3cc709071151d6a3a89f4a8ef1c242f3526ba4d61792a3ac49313dd51ce3d78c4d284627baa34d46914e60d2c52154718e12178aa37c12f1fbd32c6658848f143551b6318867ea8d720b4943546986c60d345795253a646494ca15d42b142d502e92b940b245d0e4e1ca839307a5519ea2181b1035625f2a32d465069e0d9c5395465984a0d3455a546384124c32255c689027e13742554a6994d20c1c4c04bb98dc61b6c35e92170c5a17523ccd2c90f322ee25ffc12b17fd51862728512928b24444a2510f8b36105c1f5510b8de21bbc2ce8221289e01dc0d14f9989e2252a426cf99221621342038403221d51561aa8c0292770d84a2a45eb89de17aa488c91112260d6c49d545f8b564cdaa2ec5730bb1516e1a9835515151be638286f8a8b3028404f8b6a92230d3c1b38910a8af133c54150879fbe0a94843545586aa302aa12c80b0d5d4dc60748448876f09f4a128342809b01341db40db8b3a036a1e0c3c100c12df62478b7c96f712642488b7a94cf299c9b85453820a05ba9ebc6e30dd24f5a184c971061225b237cc6f918c134ae13e8d2a9073052441c8342a8a3083c040544f80f65102a26ca8518120d6c630544b869e29b216cc11705b1333e667944d289628b2a26c49909223322a25c48d144551261fc9000a88f182414854458e061c1462e40a7814e0182933c9d7061227da600cc0124cd510e0dc81ad036625c2a20c59d044150fe00e8292a11b029c090806085430a84846543d98ca2a1c1ad8c0aa87742fc7ef82a9210d316e54584d118b550e63169248a7fb0e649fe543786920d7c1b08a788c2b1854418543593ea069c5424f9d9f3a15cc1e954338b360fbaa18c59d043950be13692f6a85b01ec0d1542b891a284aa14c97d01ee270aa13c27d245e50960ca82f4a847126424b8c48a843167410d4a6781e203d4533541f8b5a16bc5dd541d83860be230ac7d90f4d10fe21f8614a83714bc29a85d8a8330c4c49b53f5827a367a51dca3b14720d3456651a38de21b8c37786e924a2468c0e081c327e928ee1af83491475505e17a82f302424742a05c15104394fd6a0b82f88eab13bc3aa4b29a7ea266c5948b36a7eb4fd4a058b24a82f06541a354138292504613e8342a81f06fc0e182f2a5eb1b8c36d86bc9b0b15ac2c847239b0a0d6c09e92f48ba7174c3914e9fa1f23a7c8765013a026113c8004e4b86da28f21ccc399072a11f2575ce4b15d550360e183990c2614faa05d3f51652264a42dc85910b614fa452c8a3114a14faa00c3c300ba0be2049c093130e264c07b8966a7fb45ac24153f5892e124c4cb53ef811a064a9eec4df09c22c5a9b7c48326de11f23e9c0770439050e0a187d30d194f5e263819509094f26344813f0eab1acc3aa8166a75b0d9c52153ab89ee4a5a9cfc27d23294e5609282f894bb4e7c9ca8a5ca73f03c40798bc8a72b03d455253838db61ba433d4093a706024c51c538381e203cc56a5259a4b2144a9b8ca4d01e62e2a600c321060e3002055c1bb01554dbe08f8448a6a709f4917927d832a0be2262c1ad06ae49f225fc4c5097e053c91647ab8e16481c3d5535189a6315a9a3c499131932be2478caea6870364093533d8de21bbc37482f90672068a997cb2b09ca2c2a594c49509322ca2993c0e503454c76189830715954c468aa8f8d1f0a0fdc7c352f98d5a1aa486f4fab9f561d82976cf4d1e7a0ffc75d43b78ad20eda969c155029a) (q (ReplayFast.packedGroup 6 0x34c6a881e5033e1bb41bf81cd0902114c5648ac715c739442478e4e95832b8c0f2837b06fe3a5c5604ae386fa0dec5718e979c3608cc7284e95805e057c04a4e7586b6300a724c37b244a38ec1ff8d409c530dec1be9361051a0b0c9c58e411cae17e422895089c1b0dec1be82bf051937c62fe8e5685ab0b546f24dd7a02611a422991169b7706c40da89069ab3165c2dc4d0f951a31f42748c7688b337c46ac80311b76343c1e884589b7735646dd8e971c1a39d40188df108b2375c1e68e489baf501c6eb806f0aa600c46f88e29103e101474a481fa5e2207a714c511006237c422c80b70bea10aa706cdbb1d2e154c6ac80311be211641e68e4907f2207c3db876b1c5a0ae47144dbb9ab200c46f8845903d207cc6dd8e0d0ae254d62fa91cc9d07031c1324df19c5208cc74a445982e607ac0818e971be23a0c22c82bd0cc24d12741c0471ab137c62fe85fb1be2278c74154e98dfe16b4a7480fca5e7135c97955338c9e11f20a9c1bb02e9053e0a9814e9097212c35855318e221c3c31b552fa32a4dc48c6552d81e22f1aa94c1550c8e111ca94552b82aa54a634f83429097212c3d4916088bb3a2422e8e52aa4f193c8e75525907a19aaa91c46b1b19053e0a78022aa43119c23184511c8e12bc721551f96d6096c58e54d9a9b214faa8ec7950de9546e0ce8484aa33065c263464782aa191aa8bc6970d3614fa6decdbd0761541e2a89506a2ef00448bb55158b56394aa89c24b0af5544612d857aa9ff53fca8247c580660f743e283a0aa1f142c28380750b320f8aa86c7110c9e19ea085c0190215542e1199200a34308dc8d055098cca4d121eec50b0a0e0f72279c5070a0a13caa83c45b07464904a82c5070a1217ec21a48298a0e142422d85fb2a0a20a2279c6a709e554169208434aa071c5c1d855018a1214140978453093a53e4a7fc7dd0fcd0f6e28585070b2a0f6aa7ec12f09394dde285850926ed53ee3f5849c87bb01c41ee439f806e11741cf924129f3141c28480d3086d050602483b080e71dbc039820702821c52a7bc59507c14a9605192a48f5706e43d554f58c5218bc2e954f386fa194437a53cb80fe4f2a2c5c58b0b0e14faa78c65709054d162a99344a2c7183c30586f48c0b15c40f14337a2c60cda301c6050c061bd2a77c1b506ca4582a76c105020e498a926c0a3249953ae326864b0a7d53a636586b0a66306d499854e789921b3aa72c58f1b71538e9e39183276953860da806726634cc406054dd8b125372347c6930d1e1b84251862f26de0ef48ea54df87ce1082a6ec58d23a9536e38686baa9b3007c1f854d78c52128aa6ac64f090553362bb86f4a27f028ca66445588aa11b489f54d3837e0962a68c35506c23012a67c1b522c153362e085e70efa0922952c5c525a24a9412454cb8f6a35ca8afc60708852bc68af94cb15aa0d2457854cb86ba0d2c5cb515f95fa457c5d254ada95a448aa64c5bf2965531e2df80fc970b2b345c28ae0a8cb063c0cb8e7128a6041c052544d86c21bfc9fb9312a88b167c1f551c5824a348c8c6857b238950e631886c28f2b162c2c391d48eff1dfc8ee87950f3e0cdc0bd9286a54b1f643c24103809605ca07ec709254a0e0a002c103000a03f2a02c707280912b61eb85bf0df616ac26c86890bc220ac3ce87d9095a060420853aba78a39c42805365882e16ea4eac31d060a2752991c34f15714adea32944ca4771c1c37e8c649507138c2658a829c1f15347074ddb805e376a381c20f24751be638186f8a55b1c04a22518f8d1e50e28bec5c5255936d60168db4a2eb1a4c9d54f9d8cb64ada2bdc57b231d184608f86108fb7142c3ed4bf981a64d925e0c37917810e4e1c98f9c861b2fe41868c3497f30c1418f8bf8861b0c345f44a1b863a0c7c50d4b31966245d48be4c8fa646323a470d4c511c230d2a62c31f064627aa6e5cdcb074150ae2338bdaa647322424c8a04996340f40f590da91cb11e422548e1863a281a438c7af264632c465e486d90da2394438486da85621b424888e0a85712642468868a6474c8ca154f97a4c23e5aa61d44104752c8e4c98b25091e2c8a452c487092a265244fc53f10b62294247889e9eef08d41148f76a4c308cc93054c18b360faa842d0851f6d498611a82291ee915ae2b585d8a02b0ee46914af595ea4984234844f202932be6578cbaa97f312453f84d1188d1d3e3a78380a97b1fd43d854bb89b6139c65a40db818e036a7b2c231044a3d940f58f7aa95b44fc22e901ca93f41140f590eaa8bb448c0f590589f833f040f58ffea8173dac0f58f9ea6db45140f59068a0a7414c0f5911a81b717c406d4d8f863e28ba5dcc1ab29611bc61a68c1284ab52b40fb81e920cd036ea0592170dc61b6c35e86311b0a109412a80db04b615d476a40dba42e1b8c36d86bd0c6236141c9862d0dd2503c5dc80db0242527c76a4255a816485c37186db0d7a18c46c286e9065a08ec2ce825b04aa51749a9936d074d1bbe0518d8e8aeb15d40ef40db8de21bbc36d86e9281e0bdc2e9857501b608eaa38d47128f1314e2478c52985b27ac2478c2c995f32bc50c8a23890e288a657c495195d52e65f6830b13e952de5f7830b13ed52d681b81e91e0949be383926f0bcd52c6a589478a94b09f492b42558aea0952a48d4a52919523e1188f7ca917) (ReplayFast.packedGroup 6 0x112c29391630c16493c33c82f49dff020c20283ff212e03242158415212a102c23983b10f86099c3bc8ef89dfb018c202808303a237a4203909b07fe425c2fa85f1084617dc84e8efb212a07c481692652332196c8c686f5095e511277dc0830bea018c7dd4ef787fe1014041909708164a942dd8ef69df3020c202823d04963bde3f0906e9b7b0ffc2028083212e005c03f91d120de08f43f048078b3e12d41f847df86864da2396d16308911066a7d87be80f301e420c83ec8c3b020c202803b03d23bd221dc297234d03ee25a944481070ffc1e683cf010642940fb8ef881070f3c1e6843b01063f6c0fb8ec281070f3c1e684070106428c77e4083a4ea0f3439692790a8214942938d3b0c3a020c07d90af0062012423a84510bf61f7c3b0817d21211f7e38b87dd076210d420584a507d518761e7872d0fbe0f6421cc1f71e050f6623a8561071a198422885fb087200241da87bf0e2e1eec4048811100e0f6430e47df83ee3bea396c72d079e0f140fb8ef68e5b0f341e290a0887317ec2b0854b08ea198421c87df0fba1c6441793d081f70f3c77f4083879a42a2006c12f01a60e44017804908ea36f428e83b50f861d24396800d01f6020c0344dbd825e034c017804908ea10e485587e4944b1c9c3b480890e8e001221dc3ff080e404c21d8013019600741d385250ab628940978dbd08d642b615e8e4e9b7b429c6a490ac944b10ec0099013074e15642ad80cb025e28942298dbc944b03b40fb8a251c9d10ee8ff843b20260f340fb90a901a6153c7029090a3eb156c31f50ab8e921cb407d808900d110ee855843b20260ffc8fa50aba026101c85551ff8876404c1ff840708a636f485591f5a0fe0f340fb90a4a1570f34851c1f7215536f61e681f7215110ee80983ff080e14d429383a7002210ec23584531b7a0f341f881f7215612bc8544dbda146181c853443b8a4e0e9c00885350bf2404c1ff840723ea0f341e290ab214a42846a483ef07e20124854840b094a034c23a8dbd087547d60fb901381da0ffc2039013079e0f341e28eff1dee15848fa87cb0026101c77e854f07fe3be488b8efb01a6381477951f58a9e48dc78191a70cc21d9c3b188090e324f3c3135013879e3bf477c90130f96004c2298efb222f181c83fc4af0891404e2358f029fbb155c2ac909e9f630a9c15c82bd1fad3e9e7d382a5056e424a7d3cff7053e3f72217c42f0d964bca7d0c4e30d9d3df694280bc9d2f0d349444169827a0d6c0b445ed8e1a17b4a8e4e6da67e50dca2d8a6a9caf149c93c4e5180e205941fe80949c93366414f876f0ec2469a720c535089138ee28792d49c53183414a4e1b8ae228ce12891d082fb154c9ed40c3980228ca05ec0bd02fa030a6ffc1950685347e37f813f09ba347a6f8c0a12551379605092550825373e32a82f705f20a041974daf8df6517a6d6c5230a5e18fa6d3c1df03ba14b47364d79a4d649da6b7c70723fd354610c8077285935060e6809f0b8220ec95980c0967718c43404aeb8a5a14d4149941695d30c5c191893695cf4dc49904ae3857e0cba565cacb2832281a565c315064226e2564d34303452b1e1128f7c9583070411d4abf957e2c5c1a78aee957f0d941a58c1694d34dc49a582c894c729a457548438aaa1524864477f889e119c7d8449f806207249a0808e88bf0c7c8fa43d794660c74631430387ae127a16ac31d146d09ee29685250b2109de299852b0b2109d60e094d284e746348b242719a4615ec7ce426d86fa0474993821b8ca20bd2100cf7720fe089c7d041d19c36086c14b81d1044607941bd837f0402373c9b48e3b1ca235042ca83ff0a9e469c9c6803110861da435186a90e66395c74a80951af205641ad82c50586298c16a8dfe8403079410083331bca09b472b93a3273909b60e88201066637946a8803106fa0dec9b08e4104360a5c11188030ed21d1c6d38d79057e03747148dfe8403086c1bd837d040237949b08d511c8200c413882bf274609b46bc8e570ed21d1c6d34271a73a0792100c1e5273a080413680311a8109b610d829703a2088c1be81c9100635bc9ba8e568403086c14b81d1044607943b0876f0f0e079c6ff826d0a3e09ec13b800b039a0802136c7870ede086c14b81d104463e9c103827500160b146f8827a843707941bd837d06fe086c1368e1b053e2cea136c21b1a8200c49bf821b03a2088c1bd837f1c360ccc6e793691c7639446a0859507fe153c8d3938d10861da41ad8dac84370744111837b06fa37949ad93611aa24bec1478e41006235e42fc845f057a0c0c9a241d186fa2b0474b81d104da35e410d8de526b60af45638aca843707941be82a504360734565426d9d2e074456081e506f60df497d8de50436073456582a70532395c6d78dfe84370df41bf8abd04da2afa0e8cd41052e07448d38e5083a34e341be81d115ca0dfc55f829715820dec3b087650f7220641388dcf244a086c71d8e510b2639242a793b5108653dc2da875b069e1a243bf42719592379456083331c3507465648de5052e386c560827304e20dec1bf83331b9e489410d8e3b1ca235042c9838f1c92153c8d3803110861d843b5834f03a22b0a564c1e5159235e415f939c95930a5c563837d06f64d8472080d31aa2067c376848108a62ba45718ae6958f0df41bd93611c82))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc2ae4a75a87a386c53a8367184d386e1a693229bc751d458846398a4a18e2629c9f718a631726dec0e923192fe624a8cc891cb047c2f148478c0e11223f1c6e90db61a0a3efc6290c5e14fa3edc9fb06aa27723eac7d51fda119c7fb47d588d211ac87747c186da303a195c64f0cb60caa3b8d0c508a24332394d00308c63ff2392c46908ce407a30ec5a1068515de2bb864f0785182e423803325e1178e32784808a873ffc23591228a2b01c4048447b986211062498c2a88770e541de811f0902110429f4437824a0f0a094c129019a32da21ac45317f1081e19993a9040d10b638686bd0dc2128a1f4c20904b10f9e2d784e724dd0ece8d48d72872f12545d242738d5e48242f14241a41e00120aec65b2729023e25793708107084434e834680a301440418405011e42740ae81eb20590576041840504823bd41e59095011e42742b083e7213211d41ff909702ba0fbc20583af0f861de42128423080e426c77c826504e608ea0aec42d010610141208ef5011e42741e5909507ce426423a856107660ffc84b839703a237a429685390b4641bc0ae84a507d210d4816929d047a1f843bb87c10fc60ed4004843708a63f64974825101b110d62028083011e10ea0aec3ff080a020c84b815d07da01460088405010607441d982411dea37a42168051233d0576041840507fe425c2d1906f04823bd41e5909507ce426423a808f213a15840ae442d810610141208ef5011e42741e5909507ce426423a8561080e426c1ff9097096e01f49e583ed20de05762058423084a05741d743e7880a020c1d981d11bd2101c84d83ff212e12bc03c80e307ce390428a43e7810610141ff9097080e426c6f481d1076612bc1208ef500a20f9c1f883eb0022109403543e7880a020c0e883b304823bd46f483ff212e101c84d84af00f2068c071910f27960f2c29685350b3e112c691847b24721bd412c80c70bee035a120c08f0766101404181d11bd2101c84d83ff212e018c1209099095e01e407183d3082a0fb41f5807d0a6a23940d142738b4601fc1258515100e1f7a120c083011e018c1e98083080a10b4047909d07fe425c20a823f03e240b211fc27324c9023e2028083080e426c1ff909707a20f2477a90950092023c2d1807f0b764f2c6a4840b094a426423a83b10f7e1c741208083080a0f4477a83ff212e101c84d808f00fe16ec211880726ca150c065c1e920590036229800c811f020c202840721360ffc84b906f0bea023c05b80cb047e12bc887807904b2099a11fc083080a0f2484a906f019640b42b4808f016e17d41e88ef50092426423a83b502bb1f0c3bc87e1047a035e11d82648197101404185f500de0f2484a838d07a23bd40248027076607446f4840721360ffc84b80d70eee1f043f1871f01960574129823f094a12bc25a90990a8611d4120c5fb08a210d211fc5710bea0f2484a83d11dea012411f919923d6005c1f683f1081614d413d83b129aa11d42259098847f37a40e885f502ba094c12883d11dea08fc2db81f3211108fe0d1807d0a2a201c13d91f7043505762b8918123a2005c02d8057100e068c25b8515221e09eca7986790435035e04780b70bea1dc2047c59700de08bc0418405079242541c683d11dea01240138de3080e426c1ff90970c161c94394876f0e2e01cc38a87310fc24eec065808f047a0cc40ac80d7205a3bdc2b8918107ce0ec4691941708ea195430e909881af3a44420823f04824b4423b84750fb61f540ae80d687cf0ecc202808303a237a4203909b07fe425c2b885b71b7a0f9c8e8460b880a020c2fa83c9212a0f4477a8049004e0ecc0e88de9080e426c1ff909700d204d484481e9205a16dc305827b0a2a068c02b8e1a8c17020c20283d11dea0f2484a8049004e01a409a90890bea07a48168571239a427c33c860b0ede1d84401908e8c1715c420280830bea37a4203909b07fe425c77c8dbd2302201ca79841723a50f9e02b81a3096e055a1d9c40501060ecc1f3902d00be014c1e9860b0766020c20283e7205a014c02f80c9212a3bd477d876f0ee33be4133461d895e112a305c40501060ffc84b840721360ecc00b880707ce40b402f909500a63bd477d80c90856105c2a180270ec205f4847454383a237a484f8fdd0226493a1f3c40501060f9c84a83cb07923bd40f8909c87cf072c1d984050106063c0c683a90a8601821d9c083080a0f9c81683b31dea150e1e8843b83d642721f3c083080a03240e88de9080e426c1ff909707ce099c8e884230bee14b491a84b507d50f9e041840507663bd41e5909507a242742b08543071a0324203909b07fe425c11e824b1df241bc3bb87710ede38c43e087190ec217e41f3840b0856176c2c2865f0cd2422421d832e87cf15841d7847308ea4e1c84c43b3880a020c064840721360ffc84b8efd0856102c20a909500920ecc008801307ce40b41338ef90eee1f041d8847308ea426425794091a910f9e04180630c3a01021d9c1e9010610141ff909701923bf42158415212a0124205902d07ce07740f18ef90abe1ddc3e083b287cf020c20283ff212e032477e842b082a42548168049031a3bfc13381bf010610141ff9097082a4254024838d082e102c013839703a237a41258ef920de1ddc03787c10e3e4efc1d880cb213a008c1f384752132) (ReplayFast.packedGroup 6 0x153c2cb878908924172436c86d1105218e43183828f1739cc19881c30a5606fc0e0903320521e2c830859900ea48643ba876f1f921d8493c8e2d20ad218e1b38ac111291e2e1cc853d0a5614e429994d88f1318043c4878a8d6b22ec1b388788707097c35a81cd07051ad60e086c7047622421c1c1bf0d8e0e0c14b82ff064e40da1c1c3311ce6070c0e083410d0e0cfc0a481bf204204e412f852b10c621f443b88830dfe0c141c187a70f3e1e843ce91dd1016493443691130d6a4a4430b883f07ee0b3c93c904490db135444048639ce6218c27784dd11b5218e0df90471ce6070c0e0833f029213fa42bc1c11f2d1b1e0e181bf03820d0419f86e124f910460e08eeb04523c8a13ad20f1111097e13a88cb110e09d40df888d10da097c42b81b5115a235c05085f510c61b1c0e0949100c60f3c8e08f770e6e234c1fb87d108224af2443c275037e2234436825f10ae06d42fa88630d8e22b446b81c12906018c8e0873d0f4a42140fa838090db09d4474886d018e2ffc384888d115a09d446b85bf10c61b1c0df81c1250e52cc3d29491101a5022436c863044609a2431c6c7111a22b413a88d71146096c42b81b504ba23a438492870f4e1e9439f880d251d1b1e13a888d115a1b1c46088cb0696228c12d857784ba10aa13ac88d0aee02a412d827510c61b1c4368895117a4e541a880db116521b6436834b06ca0d7446280db116121b6449834f069222a406d888e90c722342bb80a904ea16f4063825b04be218c45388950e0e06e494192b929661e9440685e90afe4e34203889690c715dc44681bf0382031c12f88ad038614ac00f85390a66218c46783ef118e16bc9d494831dca16441e691cd0cbe080419b802d03d2071423391e70bfa40ca431c577018e4ea4446857725061e9440692b90e1602a413a85bd04be22b40fb85e9003e14e41f788d5099a139c27288e7110e45d4477422b837e07049c694a90456409a428c1c3037e057429e852b0a7214cc915886c8aef218c4468851115a070c00d852b037e070400a842b0b9a09742fb85f504b24efc0cb818f033a453c0b784c924f21b3c17d82f100d620dc1e985770d05218e431888d10a206fc0e088cf04ba17d47b2889490c722344568e9a90a32144a03886290a322344568851085550262bf85e890a34a0c3d3873f257206e444681bf0382173412e85f504b2026442894090181214644684c9115a007c29c885128124ea41e783ef109a2152a04c063037e07043a89483080e524444b5407892a23229fbc6ff29dd4f6e0509330a7a316fca585041a08207ac87053cf83620c7467753bf8d8e21d444a887d06ae22f243ad3bf10ea0d3444953bf86960d8c43d53a9838223b29d1c0a125e54e760da9478a72b225446883591179230e45388cf0696230a9c8c31f0b0633ba363c1c303820cfc1a081970dc609d2208c6c708214e360df938b8ea2529a5dcc5bf17714e1e7b381e91d594dfe0da94c8a6b70d3ca6748af863a5382456c0b50bae09d2455c5bf037252ca446c8ab03822b047cb888c91572b0444688ad06960d944559327115d1afe34986bea6b3139c95c53438df616b43585341835e019c09b533f8bea164299bd04d03d23c92739c1551ce54c9e0e181c124ad4c8e2e882589fc73f8c22784531fc13f8e7f1846921894bce3829330a56725e43408651064d17b61cc85ec8e47069c27481310e4549fe0dc85bf19dd49761258262a23319342be51138dfe4fdc1c1511186c22a5a880c4e90d9d43e61cc86990d3a162a876c2a7268943662338451222511362318461089a44627fdc35b17613bbe0d681ab03522502739c1c303821a7c1a34d6f898e130434985009a3f347c1b0835f1551347e5e6836714a933be384927e97e3137c36749798e2233ba476d48d1ddd238e3f992b31075237e32882f691bb1a5492443379ce62fc488883ff1f4505ee0bd833687eb25e487c90ed07ea440246cc1b128f121ce13e82c690df0d6c92e4869a84a1ff2433c45322251dc62268ffa8a7735bc415453786ce347a298c367257114a63b88467089e43621ccc86f0732219c24a8872873321bc1cc853b0a5214dc29888df10d22362437c8dd11be238c1cc88ed092e21ba978c6ff26614ba638485e890e7124c43950fda1fa113c8774d41835e019c6a052d58dfe1aba46fd2d511ba219e46f8866a5ab121c245886e90d3125443452a984622f6a944c6ff070549ae0d5813f02cd4956344944ca46f066c37a522b8ca20bca907c149067d404e284850708793f768098fdca41316541fb85b49bff09f417982f10dc237fa8ffc6e10dae19fa8e9c70d28d9467e0d8831d28f1466637086bca15713340a1418786b2061a854c5c124dd3e9e7d88fa6a14716fc937509d85d2078a3a8c1f729550dd6964875106e905a604481688733193c1cc509b84fa0b2284cc0f70c361d5284bc35b266d237e24c848f212e237c32788d8a12f123c1cc88d88d8b02d4362509584fa086a847c60f088541be2c7950ca05b16ac937501386ce39b27eece6d286e4d627ecc4ef15253eee191831f13f53bfe15c8fa69dfb1bd425c872c82a30544a284efb869e4cda77cc4cd09ce137c55045e389d206b49154395872a0ef49c885e29def181c31f4e9194ba25fc07b89c49c831944718c70d0d05386e251832e984f)) (q (ReplayFast.packedGroup 6 0xb8467e48c585720af46bb8cf11bc2037414b92fb052214bc46281df19f92316372819b068a092c67e446f85c2460423792fa834328fc0d08e19057237ea379c01d043d068651f8cf11bbe068437586f30206072c17b915b12f51bce4bd8557147e33c46ef860903860a5c37986e503421b74287819b0dd6456c70482f7068a385c983863f118a34e411a839904220172678c29f04d633c469f4903920e240c246890a9a7f09ac7288d87008e34fa6c3ca3f1bf60a5c6c0c6771ae3155c560d2c50a5e4cfa51fcac127d60bec0d0850f0dd614447458d71055628fc71282f708ea49947104d7195824fac74581e70562143c2888d7124ca361c23a8d809d170c4418b850f13e1399e10a83449ae30ac46b84ac185660aac71a4a3f85f6456c51f432985520ca252ccac109d2133c52c497b92f635d41558d769ca3399c71a829f1bed36968c28e50848300dc1204cfd9b4a07a467e4e7f8aa60a9ca4c4df58a1e14346fa93e51d151896312851f2401042e007810a9cab17d49274c87825e04c467b4b0f83962c3a641c67f10e131d65658c3513d60c6c5d044d598ea13546424c739906321c28789ffa3d227fc24a8c729bd3125c6454c879406143c640848b18ed135664684d518ed31d663a84e10996321a63acc7d099e31d2548ca9109c65202548ca9109962a326b3c67b10e1353e2fd85fd1c8a278c6f44c839906353c6b383fd1cfd353e20383fb1a9d320e6418e9b1caa101c6a24e9b8802100c6b34e7389ca1b3a706c1f503e64bb26ddd3e112de0d3c4b84ca1802247ca5ffc6330c5614fa5bbcbff135212645bb4bff892612544d74bd58af6348a506cbd5142212345064bd5891e32825e5c0dd0586043a591d3e3052922f645e811f08fd2b0652d84dd17a923be27292b891d31bec2d5933891cf403c7fe4169835213c40b4422b835208aa452c5570c7d017659188a5132e122c596405980ba016246dc58d0b1214fa46bc089239523560aa869f282123460aa869f2666111c1a148cf89ca481210ec07f0b460872465c5bf0b5e52ca463c58f256523160e592350ae2040a461c70b240e46f2460c363257122fe10893af0a7d22f623e8d230ca60a42000c001001203fa45dd22504ba4da2299c5330ae215bc030802291671a4c35e48b18df616ac98043e7835a0f9a456c6e90db619f2454c4e52059229e01f92d8914715c40df85570ce6044c30185a10a7d1f7e2b994cc87330e643ef48a18732545a0a7c399029d051e1cc8146913f0e64a32489d87325372347c3990d1d1e561cc879491370e64a754897873253b244ac399255d224e1cc94f48b170e642c548918732524a447c3991795174e1cc85d2911b0e648d140a5873202922eac3990ba922261cc9250910f0e648fd48858732477a441c39923a922061cc916890ff0e648b540238732008a29fc3990a7d198e331893690fb17f4876487b87fe1014827487983d63f9a43bd0271da521d60ae832c90db163c3278db890c73d9c0f58f8a90c3066491b485b8dfe4d6a42bc3652511215623190d890a71bfc77d47c58b824ba23c5c3f90f891dd6192909482fb00c40be45eb837236ea29cc64b29ad13fe385923a884f03747064411873208f412f926284eb06b492c422b89ba4f220ffc1a70bd5008627694ba803f0d24a2d401b828a514a00ac1c1002a07fc7cb40158036108c0e0823b004209d429c801f07de45d400a825f112e226c45090ab1145006e56084fe802b070c0e0802124ae2b04449822b10a607fc00d801500d6218403384108457070c0e0802124ae23040e181c10042495c45e88bf04ea06ec0ff85392572132442a41ff9582109c12f822b03fe0704930878a845708ac0e181c10042495c45f85af044a1e2a115cac10eea215c46a80c70bea08ac44b485790ae2b040e181c10042495c46148578eea2b0406381bf038217d47b28ed5112a228c44e82fb17e121560bb817522ae213493a86c28f1313dc0a9477584be08f456082608d6b04f499a452b847a099a13acac104ea109e451853d0a5614e4299889d092a216a1c1c1ad240909d613a81c11f2e070c0e0802124ae097c0ff887b06c622f213acac104ea070c0e0802124ae097c11e88951146098413188750e161ad43cf91dd0f1109d60e181c10042495c1c1827511790e0e1c1835710ad0e0e3ba888504be109c1118382884f088c0e181c10042495c12f887d10ea4a0c3cf91dd0eb6109a3bac2750eea21f23c5c1c1291d1dd60e083571eea021c046885484eb088c0e181c10042495c43a8f968043008413a885682f71a2c37f8efb02f64b0a213c42710fd09d613a80210446070c0e0836506de4e54907887c84eb00840e181c111a21dd41a5836304ea23123bac85700411b1e06394948043008412f823d15822254454889311460d3c941879f23ba13fc13086c7249a1dd23c4c75b0eeb109c44d46c78732070c0df825f039a22440ae853d0a5614e4299889e8d6b45849418bfe89ff097c1c1c23d04c5008601081c1047622a2010c1c303820cfc0a486c704be0e0c35a81cd10c621f418280210386070419f814910fa0d8443b8e7310da13fc0e181bf038240c4812903d0f16165c03a86a90eea41a41628fc480430e641b0825f1ce6073429e852b0a7214cca6c8e73066214f40e18021037e07048309023205e) (q (ReplayFast.packedGroup 6 0xd9453c4e9b9b76260a55fc223157e300c1ac8c369d230d8c1b78357181d3a3603081469d17180c2b282ce9ccf0d741b4836b1515049e32781269cb732a49688b829ca331dc3678c2a9c8b12645e34e3b92be0be2699c5a50a7d184603d821e887734cc21d86108d3b1a7434c88da9c6b26b45bd8b809c5336dc80c4097812e0ca236dc6e90db619fa6decdbd232937d61bd8329078e37d2712c6ed033e120a710c89b0cf5386627494569c2f1a7c8c84d9d802e3672705c6dd2459297652e8e911431380e4e081dc910f221c42643478dae0d1a6fdc9ff18ed37de3868684917b143c0f1417982f222f2623cc47185613346244c45988a31826fac6990a7d37be71d86570a7d315629a821e988b27ec2478c54834306844f78c45091e31226f0c3bd0af906860d08495091631426cbcbed1b2e317a6efc42324c9374e0d988fc9b9f3e347c383fb1f1110fe450843e9b93038c9164dc3a892402a662cf571ec20fdc7ac4cbd8b624c62553ccbd198a13a45534abb957613845594db788d211ac232911e92bf196432a853e9207257c4814dab8b3e0ca26d0c66f0cea0ca26cec01d024d19062b286409b2f0c3c4fa4d8786de27ea6bac1351ae92d265a48307135d23ae47590bc9afb0e341c790f09aef15e484e4d7582623b1a6b7d46f1e0923ae47591049adb35bc27d4d678c62354638686bc9a9f169c8d984f89a97352c1b283631551352e627836f14fd351630392329a7f40fc1974d1d8506008a68bd0bf057a3f7a145c28b0a7d342e44d84589a0b10842154d019b9e0cb267bc6030a7d243e2ad8ef691ef33dc48788f701ee23c2487c0f301ea243a67bc901126203c448b4cf38a92153c7db4ceda4464e02040c0810045300607081268187300493380c299d3153c2a9901e971b2e9c4df83071719338e43f847e8a2b00c428a4c838fd6126a36fc6ed0dbe19fa081c235020531ce19c823a961f159414846ef96ae30f43778bec87e7167c1f94ac98d26055a04bc8a1012d29de1bd90f90651296603881028faf2964570411d8fae4b22075c11d01d528fe9f1937093e30f9434d95190841278e2088258843b092c10e49c180b6015c0d1497b81d2184c9d948eb83f23c8a087c01d021d0eb601d83ac918b01ec0d148a383560c4c922488787de0fb42cf84c28d07193c34140598796120a023c04700b120d602392e49067011c45147df808e1f7a2f6c0470bd91d260238efc8e5b011c396472b808e2b2237ac0471aa11bae0238e2884db011c13646e5808e23aa36ec04722c5180e02386028d0b011ca794623808e338a306c0472425169e02386848acb011c3064563808e4c3a071c04701c5144602392e684af011c12b450f808e48d2286c0471b8511be02391f688b3011c4434113808e044a1e3c047236d0eb6023918681b3011c06c4329808e1bd20d1c0470345025e0239163012d06864fa848713e1066e0e692a482b712545e74103a34e00c49af404782061b7428786eb1ace0f440234103808e0f444bd404b88ea04c44df40478336011c0818d00808f012c17d86dd0a1e1bac64180390336012c0f38d05008e4fac685844f26561eb43db87dd0e92056c6a58cf319da0b0c1e3410398e611649f481028337012c09a82fb18e6116428786eb0a1a21c469f91d309f105ce4f78a1d069e2782081c04b05f635b2025c329009605cc68e88c50cee040a0b9c6dd0a1e1bac30b817319da11ac43892530cf6066c2fe85fb0341066e30b83cd033505ce2a9804727da342c2fd845102e6188c41a876b008e33a48d38d168337340401c8a3e82e7143c929410382e62c3c081404b80960ca2099c24b0475012e02588c480d3149c2c8404b8dca1b740cd86eb00d20c940258617026619ec2fc85fd0bf616240f483ad1bde36dc0e193b914ae236c00c8e6705290eb6287850d13c6112c6d08d9c80970eb40258677079a11ba1d6c0690dba1bac1d682c50cf60f3428843ad8ac629dc1d645638b4e19dc6cb41338cbe1b7437586170cf625e41e68617008e1444a4d802b268a088c0f48dab24ba374c1138d4480d3197c0238c730a1e012c2bf86770b1e00ac1e6851108de154c4e08d4f0c4620bc41987170e8e1cac3f681e90ac601240348d7d27da3914910847502660ed424d8bd1240a15949fd49c18cbe19dc237802b008e2f6c8f385fd0bf627041198df4938338944f18de088df011c72d8bdb08de38d2288c3ad0a22396c6cb844f27da3a32288c3ad08ce11444e08d7c878f011c2878bc71786123c69f4069808e31cc288812f000226ec4e189c5078e01a2025c6dd0dd605cc33d8b0f0095321e2468936865335d467b8c870652380c53bc1f7079a05ca194c0470aaa29dc70593eb13c638641948dde9aeb35d49f68e0b0dba143c37588710d0637ec1e68e03089e011c5ed82331c2d0ca62a883289adb1b7428786eb190534fe023850f1a7326f44e18487137d33f62fd843299e34a6c12e924e947f011c68091e71a390686287850d19e64f946854047808e06844bdc10303d605ca0d0c047034219dc462c50f10e1011e6788297118a37dc71a82b71b2e037469480471a3911be1198ea2808f231471a8047056e365c6788df703420a5c372819b03d211bc6e44047856e011c6b648c5857233c46f082bd1aee037414b8d29057233c46f081a1118a) (ReplayFast.packedGroup 6 0x194433d4cc5891e2dc2657ccc51b860ffc2028ff89447288c6574b2f891e2cba5e8cbd9138a123c5e8542583ae44629f6d3ed284950f66d583eaa86f16ac65f507f8a6a0faa6a4cd490a6a41faa16cacf063a261aa12c9b9063a2e82a0dd4470c123ff607280e11ffa0a3aa0ccdab07e1504618b83111319503e18b831105fe2732a04c5bd2961501e2cd859f08de09ea33ec70d0cf950165d2831d13794fee94e85230a5e143c35b863ea7db0c5c18889eaa7d718fc9f4d41b0c0536ae2cd8daa888b12bc22253e1837649b29eecdf7064d4f5635b9338a7931a1445e4b6396c6123c5b24c3b93da123c61d53bf86de0d8c5d8415b8916056a9d6c74b26814ea62d0859d1b414e963428326a72b0c4418b89eea42b0af490a487ba0ae21ec7b54e21984e3882961c6cb2585276e18e830513b548be13e922ea71f4dbc438538daa564f2a9afd43307de0fb434d8da0a6b70fbc1f6853516454c6627b8176a30b0ce49c7829493a70c744fe445f93a64c621ebc45f07ad0b5616a8c6693a706844ea831d060a121c4e94bf9a30a2b94185898c94472fe45118a2c97f3122c5fc53458292486299cc6e10dae19ea997d3cb2a564da2995c48308fa047c88b40698a5e01a298cd25117d60c2c4f7531594de2aa41a78a7e953f2a8c54f848f12ed48f60c8816ea12346349b88bd4a00f004c91e4fdba00e0adc14f8fdaa00f42441528ff29eb711a42278f5b07f2401a989c6ff27b528ae5158742a48b42941529008a1cb06340b74a778e2229da733d41f21c9293e27392449477293c51d4a479cce291a527c35d149d22c626c88b0a61f1824591468f913a1a3a4f8c5cf13e14c1e01c932aa60312bc29283f1003a149c22452fb802a14fa287c1cb0a1d0e561ca94d4903f1bec139402d805a207a84cc36d21310f662a283d8a5d30d94a7452738e0249ca0bdc34f02f5471627394048cb7196c8e2488f8386223a448c01511214b9e2758ab4a5cb47ec9228aa292870c8c4a152bda32a075ca0651b1856e0ae47f5428b829a0a2a714c4611c511ca66db8728a1574f8c9f24d33802a34ca714c4671c51273e8d889ce97532ea4855836106ce296a959d28f13ea0c5c5d552af86220c5c4fd528f86220c744e1528998c230c42758c48a50730dc2748a7a91030bd4a0788808633458c5288319151149f600b91d0a4cf0c7c18e89ae94230c7c18e8a109b1f363c18e832318bd42ae5d5836d15092ea655a8c6106be2f725d1cc4f06da29fa44ad40f11292cf659e8b9317522eac8558ba29b2f12bc9f2412b8256365a931c30717f91b7e68583990dbd0a2e00a828b0689496607281a294e70c746dd8a72a4a74f1c40e91a4939f27ac18289cea4a30c7418289d0a493005405252079e0e101478950d187fe4342539c31d240e27a2424ca7310922eac1a98c08909321241af8b9a94e72a144248a72a48b13b42788cbe85070a0c19f4285850a0d02709ccbf18320d3c62448318dfe384c4184ffb8d8622cc27d428b84220a2c1a147c19ff62e4a00fc01f0f8134ce4448d3294b30ffc52c523b89c230da91bc1b313d548d63ca9248a447488c75a83f71d79488e20283f91e7d486603d8220a3f74c548fd521381c61cb28fdd1fb1a1d481e1a68e9aa3f713842718a96a3ef13942738a8a90d31bf44348512a3e74eac0bb51e989ca137c62751e789ca137c64d50ed932e2cdc1908b029bdf37bc1944a3995c228e45674b8595ee2e12725d0ed1319291e5238e4b160d43c64c6899721da43c28efc70f0d81436e86d8b02a3ab21348e5c07d07d946de4e091d0a347181c1675191a0662c928c3cb0709ca2be284ad0951319461618e8305131143c687887aaa2d70d6c57651698c064b128b1c311063e24da8a9c34d2749444e2bd8ed494730d9c51c50f1933a13944c750ed933a0d3c4c550dba75a2ce286cc34f15e542760828107004542564ce836712cd291e1b0835f148d421624a8afca0ef528c78b506983e6079c76b5025a04a41860fa905d83e63c82817d02f03ea079c824504f9d8e07a47df499ba3de3c1a456c8ad160a0c744cd48ad863e0c8c4c645b38b6607222e3c5c70b922ffc4564c878396077c287c1e50a1d2b5e56d8c8715ad40fe0ae857b264140f64c79039962212545854bd597aa0572819d3dd265d2c364c78b0d091e2c42358c6ff0d624afc9895031a07207c47834285850a0a24193502fa06e07ac85d502d9e3e07dc87f4a83950652fa530ce6714a20d94530435786ae2942814c2cf204f111c57a50259e0a07dc85d4a4f86960d8c5275023868a05345878340a0430df444080230346039417c500b9e1e07dc86d4ef9a3ba3782084c54702121612616cc2d186137860e6924c89af2a446428c7709ae2a4a548cef915212ba65748de106220c644fc4de1a01624da32bc6571bc1406681c81eb2191402e191831f136d3ff61bd81a29f9300541cc86bc9f8b4f5463d4f97852e18ea563cf9704622b1a0aac15509f53e46191831d1511197643f88810cb929e67488a7914d60d645454f879a4621c26c7cd8f13e93dde75682351e253dd61188f8c9ee708cc11a8f829eaf3d5c7c84f65a4c242127acd1e11ce13d5e1ff91529dfb42f47c1840521653bee83b823504523dca77bd4950466520a769c4e70d9d3a8e19d82c88cbb15b432e4a798696)))) (q (q (ReplayFast.packedGroup 6 0x682290c9bf090e26f20e3c1c7039f163c76a817304963bea0e3c1cf038e33d430b81c50a4221744e289b712f2272438686290c5e26f424389bf0d06193c2bf858911b6116493f85cf137514860e781c719ea071424784950a421c34314862f116a2e945e48bc30d06193c2bf858911b6116493f85cf177914865d181cf092a123c0e38cf5038a15fc2c48bd309fa347c7728e67179113f62c688511f3a09c48ca8dbd231a4af498f85d10d3a044a0e7c1c719ea07144e18bab09fa2f7442b87a30f421e3c40581cf17b221b4a72858f179e190c3288ed50232170c5c744fd916e1c34314862f178e056c341868f02260b6e2ea8172839f185c9748bdc838f071c34085890b1e163436d91ff038a197c5fd86a30e1a37dc33f86430c9e2f4416d89c310be21744db89b3137e1b7c8de811b090e073a16dc70d0cfe193c0ad84fd0e1a19fc32191ff0db637dc351865f116e22e45d58b8f0dbe06c4a3c8117039f164c3d1878f05ba0b6c0f481cf1e2a189c2fe852097f71a042c7857f038a34a44e189c5136e2fec4e44d298d02163c13486810b1e15fc0e28d29092a2f245d2842524fe2ef2694cbab17b22f740d885ad28e210942df8bbe9a3f45948f594d497a72f445d38bd317f746f4427c7a5101a213a463c6730cda231a5d1ced524ba3bea5cdd18d22ca11f423f857923d525e68de92bf25d1239e7bb823311a307a481b48c788b2180c452486786fe05ca418c9cd1bee4abc1b590248ccf0dac4188666909f16b42f248318d964d0a403c27103ba15ec0ef812329e11dc607082928e535044a1646579f0608d485e4511954631241a68c18882351e41c492ad19b50d16a2a8c3684c72e6c1a78bdc84c30d241b08c168323347c5d18ba482e70984214826280b305cc1be8327065a0d1416286310c56031c1bf8ca1200e099c1e78191033e0664376816f0a020164211922d110e478a1a2c17306fa0cb406386ed06fe25e413341738a220f4406383cb02e609a42f883cf084632841a285f70c064d7c20883271a464d7c337805d158e478c9d4821f1a9e2132208cda10cde098400a8411158e017423e936f0962169e426903c8823092c9d49424868b031c0b98269118e0f4499c8d6712f2192c1e780150bee38842f886852a1a108c1309007245a0d14167884f247e10449128835109a478a1a2d007057e409c375935b1bf6234410a91d5068905ce0b9851187960fd67c3832c82e7031c0b9864f07a20f2c6918327002a32849fe803b0906065423e83f5018e05cc32783d10796348c193801508fa401c33a86330a2217c412e933b0cad144631980c7079600541e8947504cd0fd6837933904ce4c0c9b082ce82e7031c1e58ca1002a0f440b9853902f60c9c32884a30c5e0fd413385f10b4e511c11d43f58ca24de20bdc6312672359a0b9c17302f60fd430b80c707960bec03181a11bf632cc73986ff178e285c4ac8361115e4f6c04f8c9716e6108c3628417144636842d586871061133e1b08cbe87eb031c1e7900702e634a40bd8b89088a375c33a83cb19420f448f183f5084609749af93fb1eb632bca05845307fe4422222d00f088a11943b84445a01e219c47343f584ce10ac3628417100e36820bdc0c7200e34a417d88c704ce0fd451181a10bd651e43d0880b1bf6111411d81fd041205dc0bd8a4f153d111626484f90d9e2aac7098cbf1b5e30621fac0c704ce0f2c1e7900715ea10ac36284450e521c948f18db708c210147ae41a59c521ca20b9c0c7079e0f4417d8063064a05cc07682c51f5a0afc91f883504760fd46fd884d0b76168c9e59157084654ac28881a514460684a3c87a30e962fec7c9949e87eb0f3c1e883f508c2118ca2e43f5a6da414a0b9c0c7079e0f4461383250796401c650801505f634cc3378675171251d4133933b084617c488c935f1b4222846fa84f90342478c1fa8e8b1c2605cc367848f099d3a2e807905308ca3f02699c0c7079e0bec8148d3304ce08ec0fe82091bf6288c0d0817b0992293c0bb8a9e82f71b3c65f8c190b5605ea699c2cf088e0f44063933927060f3c6138325200e328400a84230bee25e49ad8e211d161bac32688d104220fb469954758c5617546d0823b0b42092ca12d11917fd1046063900707a200ec1628fad08224e0c12c53a1a0f644129bcc5d528494db6233936c952f305c61b834d152d4c569bc93152742313a1aacc0906aa3182591cb2326e14de69bc9314a8df30c4609834f19194d6e8038ca10a0213e4211946d0b764d6aa36d3c10c8e1a5c14a5465890e1254513545f999a122c5184bfb9c2605cc2478137022e2fea41ac03b02da05ac41a545b8c9e036c386868f0651515e0108aa282a3054401154538cf61b7446d526195fa1b3c5924ac7a4c22b1aa28cb2716322bf493f8b24a84b509422c40f781ee03d44b951e3a3c637ea888d1111742294c1b38bba929323fc4a5848f129143667258495167243645814f9b88a23e6a873c46708a2439a888d111186e0db453d511186be44428f1c9ff1902122c5014831834217ac4188cb29a97352c5958afd06ce2902659ccbf23c632ca655c08d0471133e65984cf195543960ca90e4a89b1a0432795331c62243aa24cbc3178e123c4de5447a752088292cc2b71c59038607092588caf195c39688a106513fe62e4857c9b87) (ReplayFast.packedGroup 6 0xd3c4db426384c62eaa307d3e326e2183a42ac855223e113c89e4f75a206119c874460f86820cfc30792d29ee74d446184f5d8b8252c27adc5830bc93a9e5ab913f18793a6e2c191c689db135c26984ed155d3a2e26f923a9d03052c0a944c182961302687d2e51a1d399e624835f154538a679881e920b1388637086e91bdd37ee80a842a817b022405e482d905a17926fac6e10dd21bb46f74ddf9ffa0a426dec47f10e128fe51f93609b774dc48d18448979f2f3c24589c2867701fc19d82209b6f0fe420291349883258c0448ab297930c7c4c046f198621bc45494a11942231041918bc886370c6c2da4ac983be143c34a81cb03ca077c0ee8e030a1e005c00c8ac89b4f52b492d901108b63ffa379c5a106761bcc3754d8795f21b3c5884d299a52436a699c9270112290a694cd2918c20dbc5424d2986ca0d8c55a4d1da3f63f6464642b582e617c412c429d9a3a0ad414e8fd69a3b3fdc14d9092918b220c35e407780ee2312372c0dd0dc92f9668e8be512e134761b18d868d574be487186ab21b9212e37f884a97cb0d944c149cb93960c741858be49397277418289ca8d430cec3504a89aa5613e253bc711002a29dc37243c182460f02190c40506410f0605983c0861f481c7564309861229944b8830f15110c8601993628637466c1d0431586420c6c18a89f486370c6c1898c5e97f72fec68e8403080a437268ecf8d08023e22517d30d27c6511215dd22927c6472a151c2a305763f52190c93717560c844e14315862a28ba55fcabf1d01289e5138a31091a28da4d9c9b313f60d644ee4a079f8a51f424a8493140d11ee23d8c3499070dac1ae8c368e071c0c68e834097ff2ffc2fa81c707a609742bd4bff8bea3b525fdd0cb218e101c7c24bf9a4560b6a5f9ca8d18560d346084bd38a9e46b40e44bd19e2a0af47624a1b943627bc1918c4c92872f4418e894297a323f418f890a979328444f64bc385660a647814bbd842214fa5d4c2c927120b42241cd2309052e8e49b8493092e270a5c7cdbb1d3627ec1a689e893b7276c5f946a18b421a825c3c24b1da92cce7e78f55045e3fd256ec5bf115118860e0885917fe231a2ecc3bf00c113f627e8eac8b9f079c76c4217842e096227ec1f71f15073e19486230bb1071e0e781c715ba2ccc340805d0c6213f45fc919504fa409416186211c9513f60e385cf039e2ccc56e868100ba005476a90650fc6487c1348173015226145cd8b870c9e18ac31880c9078a038c27e8d2326de40cc9878e1724c212548784b878c560f4c06483bd08f2068c0718bff089212ec2d245cf9666073c56e85cf1b712cce1e68b32916f22dc7f0846b21992cce56e81cf0b122ccc1e48b87039e01747ce8bf896672b7459983c90b12073c5c3c85700b92cce0e781c7052e3b944cd9387165f1014a514add839e2ca24e6c6230a7d213e2eb80b504b107e6427948b03f207b47b7445f893225ca0e7c1cf08be21c24dfcddf07a5117e4df845f049609c44ca445f88be3bea4dfc9bf1da926161258172870f019c4a541cf839e26144df8db90c9e0e1a0e7c1cf130926fe2fa898493774c5c95c49b386ca0d2c4f449958496369a1e1c3c307a5257e4af82f293173e7443849858cae2b1c92e89851dc92626a0b9180930b079c0f982351d4d25e62a3854d21c122de23384691fd522d650285ad1411217e2ab859090bb236c42cc59d0b42044a42bcd231a3d214685f84672165213e7c58ead03e23d9a32bcf731eea195a418d18b18651f5e0cb825882af0ce40ab464984d219240b946dfa7c64c3427d4621826a04c4310467f88d6285a324c0c504b1190e3d986611905189e66f84911999120e8f584828c4307d4767461ba3a61b846b345198c4e146431041c7838e2ca40e381c50c36270c49b84931379186e0e381c5126e126424b8bc6878710941e145d1842a05ca2e1c24f286114ee29d85e485b7503c16d89b7060a26ca16dc31d06162e1a0e3c1c705b63b542e1916507a6513402e4521891e14842d58b328b870b6c3408ed5038e1f8c90f87291bee05cc125805d232a36f498f9025261a4f8c5238ba90fae1b3c56744fd966a47c487081f71e2509962ea826485b716242c681c709fa19b42e18cf50c52005416d84588b8713f402e88a50c0e0f24a9944fd838e1ca42c7857f09fa2b6c56e8acf24fe09a42128ad289fb1b6c27e81c70e5233d42c4858f0b1a15fc2e18859132e26644c68989037251e493f87a30f3e26443c791dd0ba21b7c22c86430c9e46ec4ca8985285e192405a898b0396085412c45d18b1e2664394898d132e06e4a3c87a710022674467898e8b87071c2e1870d0cfe173e327805c8b8713f40e387290b12163c2bf805d1a3e09a42129451092a2ce430d90431e2914865978b3489fb071c2e7805c88bf07cc476431793824a6a0e3c1c7062e21b4a7283878ca2117a18bc1c7070e1f8c90f83170ba226dc18289b31bee27241b29024862f071c1c3921f0fc60c4417f831710610e1e0e38cf5070e170c42789c3136e0c144d984fd0a41213e18e830b17562e1c24784fd174d170e1c38cf5038e0c4417f8317139a13f40d043878afe071c8ff86db0b8617444e189c5136e0c144d98df71392213c1c345d1863a0e5e1cb8baa8b87071c18882ff062e27342e185cf8792348a2e1c1c70622)) (q (ReplayFast.packedGroup 6 0x29a308cfdd01ce4e2ca4a9483080e29e452240a78c920ca42d0861080f7005488f832d018a032489182e105c60b9411d8041034601ec53080a710e1448e12d832d17ab2f54438511f865a3f74438511b83ee12f2568cad1138606c45d547d3837605d408281070fa50efe594887f00b9029e1df80a6997b3d7c2358fb898ab16bc6324ad1836606e44db4acf95b62b3c5688e7315c1314e1718c55034529ae637875b16c922d62148cbd085222d251ec179180121fe32784a28a43148499240a790fe029a51dc42918a50d5e51d8a6b147a0d5a350c5650d420ca288ad16b160d1eae57c87ab16213c0625e812f195d3aae75580511e01444e03492c4a1fb2ed486d92b917412a269848a888fa7492477a46f584b643f230ec7d30c3a1bd27cdce9f05564c4267bc77f1f352fae3408e310c7d229645286b7022513ae275919095a7156c33a93a919ed21862c4946708dd12f69118ad2886301f425e886085ff10c418882ff17d5443634a8d50a20701c4a7b50fda43208ea166c44705992b9e5739194a08f1ae435b8860a04315548f6500b80fa0fba603cc07201512f625e83f0897f1a4c25f427589c609d262ac07b067231543b84ccb8ab6332a530d41d2041291e14f82b91e0528e65238a6114713c7e0f39054896f12dc8e54db7a1fe3c7c0f8904695db36dc1ff910c947b2bb41a98a3ca1433a7c15c83369eaf2eac56d836314b53a7e7ab8e9ea0cf16bca414a6b94d60d5a70cce19196140ce5d686cf17b1406e645927318dd055e03d81569def44b415390a0833730f45f6819b16ad3a2e56389951ded32ae2d88caa94b317041f346e78dce1af2070c1a301c2296270cc1e720cd2af62f58abc9ba717ac6e981af12810d168d982e52a55098613083449ba717ac55e89f4815b0df4a1e83ed07d60ba40564c5b9c32316a522d469148a1b3c9a344bb89760fb2587c2552716101ca414ad9a03610147af4ad39e5e3c9c1ff8eb082f3348c0bc4a61a77e2982566d28923d230ac7459288957b06dc6e9428d851a2c3a0a1cad315a22af456c8143159913ae81984eb1671136665f84d919692bc65789494a1e30d74a594eb99f6607dc75c4e179c2e0b948d94c9f8a0a14242858c9e923b13a42738950922b246448a84e5123943be31588da85bf045c16f50e9a31a500260ecc1d09162792873cba10f562ed286dd0db178e2f742758bb4a1b7436c5d984e11775436e26f84e5179942ae763909383ee3fca7a4cb8f00ce24424eac9d52971301e0f981f51e912a065408353180d32e65c79315092a4ada57bc263092a1f6a266c4cd09ca32e2269c4df09a613ac66c4897802a225a517c5bb145d0aee2dd82ba94b301ec8c2478982961e221b5c23514b10cee1b58af6842f168c19d40ad815a085a7e4c4c910991a6638392c68877149c21d42858d320a1245fd327117d3dce3868fc88d630d843584c479ee6311a847c0a116891bce2e186f29933282c64b84991931416682c893696932d245ad506d90aa05940b18f52972301bc9aa8b91040941960a3817494d70da451d835114d50dae1ae835106d6303a42acfdf217205847c1445788ae0da41af8b0288af290c1ae8a8488ab115c42a84548de71bcc1944da79b4e07dc23840e585220a3c072922886af28ec5c98357159d41664c3849915b53a368a791591d1a05d2822c52f0caa505a81bc9c103c539165dd8ba1069e2e5268bc93d2362345a5d1c93717463912814d11307a52e9e1e484209733499c5ad494597b642ca49ec2b105560acc7fb429d853a50ea145c29105160a3a2f0c7010bc124464a28911127a0d3448e41858e120e2445787a3030a4eb24d3c5bf0b82269a2bad1650d8a15d2409cb9910262e9a7eec3c51a4538d61e28d0496fb4ecc29793b896f72d749688c42851b0dec146448d9c6a2dec24689ae96f738d45bd8b7c9e9f453c8ac80609d831a741a142578b6e095c18b4abb820e21fc77a4897912e05ba553c6cb24dd254e2df895293572a9c55d84e309de337a221c44315e912362468499135535a687390fc967b4bbc6b4461f8cc2187a548cef5021513b659e8ba089af2a4427684d6980b47dc9414b4d96820d245a6418f974a30141a98a7e82df065c0c7816e867b0b8c172833d10c2068a51bca37057239b67a781e920d928de15c89e983ee07ac77347db8fb60d241b089e88f8307ac760401f8f8239b47ee801e8aeb15ec0ee857500ae10823e0cfdd0f8239b24c0ca3709d22602813cba114f60d4c6015011a08a07a478b4f2da15646d26fac5c101f912066fa84809deb05b40b581a2821f004408740cb81963bd276cced903d63cb2807c55326d607227fec9f9146e0d9c4c04fd99846317c1a68ab2947f0b3c51f8af481030eec20e84150101391672289bc9eeb3f647ba4f739ee6137c2658c2e867b068c19e87709e8f2a9453f891726fe2a62795c693211d30960af8fb290ab07dc61244579e5607dc7a3445588aa115a226c44d10a9115e88a845722453d1e8a2911b08b644ea612cf471e52115c7984c1b8b7e326a1aad4d1189e0d2460d426384c60d541b08349184920b6416947889af2a44a2b84d698fb31f4615834f18213f66230846321dd399e6248e6706922f5c60c4e218db23882267c4cf18913f065d286cf178d3e4e1968f87a31a21c24dac9b51392) (q (ReplayFast.packedGroup 6 0x294c1928a9517f20d3424b8c108de32fcc5298a450c362a5a22fc97314f6117c5228a9714a650e459d84c905f61b3c3784b95802a18c491a445f94a6291454b86f1113a117a4b9ca95172a25ca682c4c90a252e5624c8a9288bf117c54a4a6d8e1a3fea529d027172a29b41a48a52972b0d341af8b9497f32fe45f9ca95092e2fca5fcca45152e29ec601835317422f3e31888c502f52916522944b14f529161b38e74939b487c3f193c88f133cdc0f990ce8ee7388423e473186624da221cc25b038d0246048903503d207ac21c8f028e5b3e9c5ed443987a242ba048c439215e02441e88f02812342c47c08439215e0144048443988721cb41259071047a42c47c080310a921f8402887770f6a0e841e7909e8e5b05cc111872d1e063e048588051018e0f3c7d68731213d1cb639681f7215d19f6328867c8e5b3e0494f8f030122014485846f5864a086a048c09121621bd43bb87b51ae61cb2048c09126991cc67d394a2812342c411a854f0056024412d873100e201bc853932f20e11cc605b802d0e5b0f3484f4091816e08d439680910e5e1dbc0b986f5847a092c37a472d80e201bc853821d20e11bd63f090708dcf12bc9e54241825e11a412046bd80de1dcc3988819277602541ad8d588aef1a2c1ad85e28547506400e872c85173df49ce4081833200f4030808125c238c40b7408185460664040803d00c2132435b85771c6218bc31487e31bee193c326828b23c6068498493111dfa1e3436786bd179e3f0235ec1a1069230747334577833200f48b542a38332020401e80610d86127c264867d1746465c50393111dfa1e341a48bd70d9e399c611849713c90a8615182a11fd515bea9788708333066404082da877710541e9419980c23904574808181020b1c0cc8081007a018427b937116760a5c11183bb1f0e20da1ddcfe310e22e6c5ed9018833305dc040c0810d860b0c970915905ea018459d8837007a05be5fd8a068103020429a84f700c22cec0b780c7033105be030803d1676020411d85a3041a05ba040c4f700c22cec01e80810852463c5ff8199906a0f2c376938e8103020406383cb0332389441a419980c22cec438408180c200f459d816b020a041c00a819908560f4c04084150776008c105816e833313dc0308b3b007a109412d83eb02df0f4c2bd8871140e3e7441b9310807b15dc35e81770476156c1d38011002a05bc3c686e7002600f400783c521ca06640bb86b904761bd498c88470f1a1adc00a847f0f120ca44e6856f00c2088429691d110e219bc76a49cd82ee1adc35c8199065208ec00a8211113621c23c4c8890baa10ac9f094408deb18243019309049e5102373c55b078a108436285d32882182498446bda4ea15de03091c3093e15dc93c852724860f14251847d10e115be12d856e8bd71b0c77a91510dcd15de2bb8d17052e127c0308e1a8aef127c87291c300c215dc2518ba28aef0b3c9b8849f078a121425188708adf1b142bb45338bd60e2224fc6d92331018603085570a66127c2b791c30476096c293852507921af4110810f275e4e3a35ed1c30d2a1af436c938e8adf01842fa855707922732299c0610a4a14cc2fa8557238608ec9e592f502de0f2468245339ce24f8437a449f8b1a01820a3c49f096501861e885f50f124e5c11d81470b2215bc0308267049a082c29989cda38608ec9e589cc8a6736142c8827b002a444c7e18107020a456429949cd84ce1b1421547898bea051c2c8856f0ada01a43c4938e828f1c3403080150476051c05b825b118a18c43149385021e31fc522837b04221a544e64a458cee38241108bf910b237746fc829f1489231600a8db0828f17d49cb8147047501860cc8061118a031c685823a918b0f3402080610e1a0664872816f002a08ec8b781bb1ce24f8492591330dea14cc42c88c4a2df08ec03081991a1717d40a3c01504ce083412785891a150186872816f26320f342fa80150b22493c6c2856f04760f449e58041084201840a38e71085506660cc923c913b005444e8d669f871ae435b8603139919ae382866a88874dbc221447188e207a47e1516b84761e348aed311140d41368f08174874b52f41d24e8d802a3a3210cc21f043214b42ce837f08b140ae9aa881d1ab1386682682a7205532c665881f51c314516916844ca27f2c0c618808d150944f606381c69bbf041c020433d867a377a6f5c5270a4637aa89dc6fd09ca49a267ec39119f9049e3428126a26b12c49094a418b563d6a4b3ca4112cd435e18e83889487176c13440bfa9621e9c39f87d922de02fa520ca43092a29027d1c4bd1d3e07a411882331ee13e4e5638b289c2b2b6c24a8986938f17048e380a3138d381e304853e839f36ac0e74db1913a35425fccbf915d134d60198db1259d33de7a882291ec13156a3587c494f329e461881b1140529e60dc923694c330c450183131769291669a8e1526e60dac70348318446071a3bfd15d218e113c86b455d85d2077a259c77f19ee3e8a13fc5fd201d055e41885b118a9029e8b28e03032a535203dc07b037639c4899814b1b763e4a03dc07b02e60cb405386c301521574167827f05c62b1c06481a302ae12cc7c946118b7e0f9a2aec07b1651029e167801500f60bec214832d0e26451c140827d05c60b940b980c50192068c308855d0baa) (ReplayFast.packedGroup 6 0x2e2dd8f7b078a3e942b48f6f0a3a157c28d876f0fba0814005806d07de0fb42928535094a0e9c21e800f00263ebc0f18fdd245901ce0978049006a0e342a78d5b1abe4ef41da840b08e611d423b85bb1f5e3d947bd84470b2e3dfc15280d103921c9c3b08769014201cc3a38b45035203e2000c0e907fe0004094c2331f29000607483f707fe3e7c472854f0b2a0e3c0008f5f24ea49e41e783c51f72148c2938ebb1f4a00ac0f98f8b02521d843b3876f0f0e20241f184351efe17f43af85691ede3e5435482070c263dec7d792311fba092c0ef443581ba0afc9d9938a87c70ae47ca4129a35e3e52000cd5d00023ee43e583cf001e004c1e28ebb1f4a07cc3a88f8b019e3ebc2298541052e0a945be8f7e819f156c3038b89108e3f7425888bd0d7254c433a87128003356c6af82bd101e11ac21a87610ed23ebc3dc87470fda04a41e78ebb025e459c000800b019e03447bf844726e211cc25283e3093a1c9c0db908e936b016416849b38b62525a472c0e907f60ffc7d948b591ca4634148454181a600a40978475145603fa074c0e91f522bb486983cf1c1903a67d4840722622bb473b80e9007e49d493c83cf078a44dc29185410a4e3cf487b91270d52480c15c87610ece1c5c4048613225e45e4918816b02da11cc7ee8841206e417a309c451292d03a67d48aed0a9e08d48048613225e0f3c79e802f078a07a4893905f071a01240749081049622d489b87cb0c0e003c009922d1fba077245ac12f08d6203c15e8a248c270f3c79e83c5116903a60fe806f136603a41708613164526ce80490a5248a034494c48b5801a449a378c6a90a3110d63b388090ed200d415e85fb086a1bc2320c8b508524c6a21dc5350875109e21386408ad716742b5495f8a9a4822463c1b121ad14f61b78caa899b137c266437f8a7a0dfa146c6e90519015e02b8a3283330bec0cc4283815e537a0a6c14d050512ee55e8dd280fb01f425d4699836e1a62208d1bd0821228e2ab88c68637153418d4703802a1c0a1bdc37b204510ee29e843a90cf0054832461f802a3b022a2c5450c3d0dfe297837e8c43155c310485597ca4252130c2611c890d461a892a28e831fec8ee880506f21d04124811515bd1f6e19381c68eff41a4a5a474fa0da21547c4815f1fc91bb622f9494830f1bec0c345f383620d7c3a788a28b8705dc6a545919a3a343a112c2250e121bfc648422598661bec61b406b80d640741e88ed103d207cc7e582251fd515661ff925280d701ac0fb8ed0844b08942fa8558844b407c2b881df05c2024494d80171fee17d411285910b860ccc29282211fa5156611283311b2a092c1298fd30be61dfc0484225a03e15c4112929b03be005c17085c30b2214942ac822120063f4c11483d11da21bb47d38e2c8b2315ec2b8859110ae0f348018f63080a478a2e1c3d11da200ac3ed817304ce088c1e680b72536005c2e187b7084a1cd47b19433278e40323edc57103be0b846ca87db0ab2400c2e187b70ed63fdc1198eff1c5908961e88ed11b2a08f41258253044a3f4c2cb802b19d208a4101876f0ec2072414b87db1bd63e9a3edc571037e164434e846e844b092c7e98253047a36542f983d11da200ac7fb8fa7044a407c6748597039247f410145f385c24f7c73180190dd619e42f9924e8eff0ccc7fb46eda03e07dc80e87690f6a0f342e1d0031c1e3d8a2c9c46f038d01ae2e1901f0b260f4480e81f51fd6031c1e8901d200e3fdc035800f1ec6101453d81eb294602447e5829716f901ae06383d1203a01ac02981eb1f95170e1e790028b2708cc7fb4485a7ae4f0421086e12a3510fe3ed89b486ff194c21f43219366392a178d24f04f6257a15ad23f02df0ad411d803b06fe031c8ac8fad02de2f2c178416fa2b60f3c1bf80c707a23eb465083cb0642456400a816f04ce088421181492a560d0c1f7934b152e213423f80e682df0f3c1bf80c707a23eb4650832104ba08240638ca10442093c1bf91591f5a382417883cb229e0f441e78d6108424f2c2428baf2a4e20dc0b74485951e11fc90f883717f6039a190d1590446164c10685a30422099c376884d1c12176c9a582f1139e1dfc43190190642410215ac03b018e01ac02a8ca11f5a0dfc8ac914f079e018c15a8173090a085470482f10b8512168a782b504d2108c8ac821f02922f2c178952b06864d2c3708485110e273c32b8b0c856b0ad413445c3a29e170c912821f084221342d08269139e195c8ef8af912422c249898b168ddb4a2c966929686ff0dfc063939710690dfe2148ca1106a0dfc376837b10ce020411d82210a4a14d4a7286368d571aac85f90b90d4e42f206fc03301bd0d660bc844686970cec1ac8bb115c20d2c5cf43598d462e141ac836517252fe64ac92b9127d2fce1ff91a500e24d5a54bd0f9243d2a560fa90189487290c2c2456b849e15aa240cf15054e3bc20cfc481033e37ba224c1eb08910cf62b2833c88932a5411a82331ed1053e0a78448952b412c1188f7094f708c414f94a286ef0ddc1b98ae4830f17042d6818694a7069c9fa49e793ce0c741918c0c93cf279c18f89dc948b0a0482249739b3a01da2aec6e10db2143c2ae428d8db20b9414646f18bf6376222fc45f12e60d3437889ea92e7277c378c6f112e60cb45228a97179e294a4b9c6f108be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x312c2df872b989e27bc62481b3115230aa08fc64f0bae473c1dc86c5023e1caca99457da2261c3c3a841dfa5c215f40ef4a338cae1d3c4b34335a3720cd409e8aa0944b259c0d581a9123d218e51288629457406454a8f1e944b079c0fa8f6e94432884820840510c528860f381f51ede101483542a38df642620e8c1d10545033e0e880ce894b0744252497383a225ca4e6c1d122691dce0e88772938307444e641cf83a2073a3e9c1d10fa526ce0e88c52867b074419e40a783a2029a452c1d1114926260e88ad290c30744430495f83a246da379c1d10de523960e88aba84af074412b48bd83a22a42451c1d11de922160e888a291030744705477183a21dc241ac1d1106918860e8862090b3074442c487983a2506242ec1d128b520ce0e89406905f07449d4481d83a237223f6c1d11b551f960e8943c8fbf07449f447d583a2514a3e7c1d11bdd025e0e880968f2307446d0478983a2380a3c3c1d113810eb60e883ac808f0744023474983a220ca396c1d10fbd17b60e885ec8e5707443a446eb83a21caa372c1d10dd51b760e886dc8c070744301462383a2188a306c1d10c1915960e8856481c70744071446f83a211ba22cc1d108b11a860e888848227074408940d983a20362194c1d10651068e0e881a28c3b0f3c0e345939656267424a8b38884f07440e0885c80ef074403b8220883f039492b40bf836a16fc05080bf2739106e8a99114868b4ae451d428d83a2164a070c1d1032e093430e40ab95c60d14055824f02e502ae0e88ae3068a037415f828d0f0e15ac33c872d01c2062c0c6826701560432070c1d115c60d1406e82bf051a1e1c2b5859d0cf21cb420d841f02f2109c07082bf270a30021a2c1d10cf20afc23786e50d2a0d12213c2e305c24cf4885434583a20afc06e828d084e1b941a286a08f0f07442f78a768e5b0744104824f0dc9145630b82ce81ef056428a89fd01ee26e228ac0f101e62eca1f8c013050e22021f0c1d127d50e86233846900d503e6068815f01f10dc615b803506e109be14f8e7a8457080c7f687870afe42ac10183cf1fd9080e7fa8203046a3d52101c7891fe61cb4763879100723fd42a6802d040614b413783a129461eb43db87b103ea1ee439a88191fbe1f3c1258ca104424cec7aa82e12a563ec411583f11fe108ae2ca895f03a6145403885df07c208ac96747cf84de3fd42a6803907421eb43b78fcf1fea3d5411d87e1047a05ca137c26f1fe9080e3c48ff30f9e3fbc2b0872d1d8e1e447fa929d047a092c7e7820304df10147aa42039fea165c01c87891fe61cb4763879100a615341c583a129461eb40fa876f08663f7c10193b904de3f5a3e7c72d07963b1a3c8cfbf0f1207ac7f947898e5a0f44763472d80c642ac016872d0bea09a23a8c1d122d11cb603181f3209e3f7c2b88223073654d43ea872d17b60b846e2472d87361f54396402d885200b411187511fda00e412d80c71d8e07dc7f981f3209e3f7c2b89181239a0b840358d3f1fae197c3ea887c8f0f0f347f9402d818e3b1c8498ff5005a3d5420283cd1fd900b67fa8f55046a031c76387511fda153421480b7005a413c037925d1f9d1d460638ec7079a424a1bec2532535079632891d283a307441e683cf06f907460e881e506fb4e643a88d1083cb016451081d183a207949a781e919c907461be81d126ea4d3c67a41d18ea207449a78cf91a320ae423392a88ea307a40f243179a4a0c5a3a1d0472789143e35b86b90a1d1c9e2b889888c4b21e47de45fb82f23cb21c8c39101a604020b1c3ff02c515a69c692248acf0ffc8d2407ba72601ea0b1c2370b2a01c4900881d1d2900de01b816302c23e5201bcc2521fd00a60178029006e3ac22afc6a90a961892151c4af221e0a8a2a0c0c7194108b6599822d046e3d42252c2e71c0511de88d8000825b4c4425e812d195d10f60fe93e2886b031c204c2fb038d0f8e1188fb68757170412442d3844605ca13cc32511bd081e3878ffa83bf220c36041299012452207fc00b080e0004094927501fe0f1489583cf0f963cdc0078013025e445c89480d308a607a40f98e4f20b6433c14b82a516fa0142094c00b078a000420381df025203fc1038063225649e4980912908a209e48d381e90f120a5c77b8deb20b509e62fd87671012452487941298252081e1e283cf1e6d04a60948407000211ac09783c5225644a42579371215a034402841df878a44b2094cddb078a43ca07fc3c5200903a698083a70022004c6a440738a9e1f943ee876b105e26cc0e4400b8002002c7af812900e649d41f18fb880e70f147d2854f079e01cc0248eba80e70f147d2807307aa0f3c93c8ebb0a4a00ac0e487610ede1c5c1d88841076a102c28d85bb07de3dec03692a5040901ce23984751f5e395c918400b80020f3c75d80350a9e07cc7c5800b0f861dac9c580e9044608747b2400b8a9e00041e28fa5079e3aec02481f3025e00d41cd83d500e6157c28e85690ace3dbc00583b108e611d423b8faf088e3dfc15280d1040e1e1c13c82d305ba1e443e7840908ca03fc3a2876703be07241258f64840f00d407687430ec232dc0e48cbd1eca156c6a2400b878a3e942b48f6f079e3aec0f98f8b006a0f5420583ab0b763d94952800b0ec203a640781c91f720a5c152855b1efe0e9c30480132765) (ReplayFast.packedGroup 6 0xec43df87bd0e3a1fac3e493b51cf224b43c3845108c649e474293011d1d1e1e1e695051d0a03a43c384071d1d24b628485051b1a548ca7e48df913e142c2848e371c9a0f4467f804907621f0c3b58027235e387244fc3c5079239321d9c80304f6227c1e283cb19fe237c235845108c635ec7218e47125a07c46d480272a260eca496c4152a4241fc69d48df913e0f1413d88030cc2142c28385090a0a126c3f387b90fba4ed4a828e3d1c8610546cd87871ba2101c1178e47095e2c6a44fc27b1006198428585090a0a227c71b88df09361f9c3dc87dd276a541472e8e6101d21e1c2038e6491bf09ec282845108c6398473280e91cba0ffc11a8b10913f1984284850526ee1f0c3df876b0fd6126c235845108c6227c1e780c7119f35ec72388c7906a48fa44fc57f07a6469c0fb82971a12229c675480384f600cc38d827b08ce103c019827b1aaa1eb438b8787080a3a6473583d10f13050468a47878a0a31da207c74304f615443c580330a16141c1e487891aaa103c3d98e991cf21fdc20284f3082a1e1c747478988ce09ea207c27b0066103a3c3c4af18d91d0e13d80332a0e3a2416a87ad0e2e1d0c73083c90e363a123a1d37702823a141e88d088e37119c207464387620124689440f8a1214142074455a3524dda207c6431aa90ece6e88e3d1c3a0ecc401440983ea07cc68940d3a9f2034c38d427b84f63a821d9d1932a1d0b562a693b084f709ec16a8e591ad610142048e6f07660502204c27b03ee0f2474e41418a1614240a043db87ee0f6a16ac2d5079a3a7216ac1f704f7346c6b58235079e39642028e3307a23a7495a925903d601ac9f98dc684370b6c10d8ae882430f4409083cf05f61aec136c2fb11c2273c32894e48243099c03bc0c700ee102412d812103761e248c0842523c238344e74121881201dc182819913b60bec4e785ab1dc901de13d8ae90ca2102412d812103760bec062826d00ee15c416a40778376257c0ca814915d601dc11d42d58242102412d827b27da03140dd852d04764d140d18e0d05d64cba13dc1bb08120bec12d8a45003604842bd8199085208ec16a8571062e05240a59219289e4da413d8621079a2b9c8a39231278a4514207884d13a50b56204823b05f6096c5228015113e066409081bb05aa1d0c0a4921908aa149432886368e8706ec0908409002a227c11d8787034639c484e812500fe38348f1445584b606540a4944f05ea38243a1817685ab40942bd91470592426c08382eb26d2068c03b88a3029614946038ae727ce0e9c7e4845518f9048617d80150812231c0cc82d511be096c872823b269204849f688cf084a16ea467c1f30979048646f8121148a427410988da85ab0bec16a8ee4918f0bec76a42d588520f5c47085ab1f760b52182c429296e10a418e830513ad15f62be863a86ab0d545d28b97069e2f3242ec33707fe101422891088d772884515440f909a113461541e59352079418e8b5283cb2d4c5b981e504be21745b8840f16f21c3434794e70d81103e20786ba90bb123c4d446bb91de2d82207c02d125a079420787a710021aec5a08b4d06ba0d7c1b08ac514962de40a4870d26121a5404092eb1aa2472496d8b730c124dc47b98791099222d42e4927714451aee5b986bb16ea103c3d38801005a24b44d481af03ca49dc264943910b91aee4d4802d125a1aec2118b691157028445746bb8e162dca207d1bd16e507965bb8b72805b07942078b73005a1aec19380c713520c742148b75091e2dc4403842516d249fc2bf8ed4881f0794207857b1352348c6628b72881f1aec016842903ca26a418e8b7511b21e9c3ec8b730d9e123c2648b71202a0574691865b231a2da41d493710b7e103c1ea928a8d7707945b9802d085207944d4831d16ea23643d3880103621aec42ecb79119e2d8235dc1e516ee07944d4825f10ba33120f2c25b03c9116650b952d15450796463802d152e2a540f28459197e0d942d684252992325a22cc1e5005a231c54b86bb152a1094455836518361162455d2b91156479c63446bb88522af222cc42906ca287418e8abd2961079650d802d04be231c54b8a95018e11642d786bb03ca109450541e585f60c44928831d03ca26f2505ca95296216fc64a8c97091e282a35dc70d0c9e1a3c0e3832905f6502222cca1b0e1a097c01680c718ee2d844fe831d1ca213244ff84590d1e1aea50dc02d118e2a5c54a8429143610443d2880d084a32642df927328fe31ea55ec5af23392a5e2148b75005a286418e80c704be32ec3678cc11446132454b8cc308b21a3ca6d4a97885239cc63c4a95837206c450b48c7805a097c5628a9508522c9c3848993118e1e9c40081b1063a2c9455e8a9716552af62148425164a2c9c58c927f157715fc1df4a9588522c9c3848993118e1e9c40081b1152a2cac5928a97919e2c2a54ac0c716521166314862f0baa18c40e386770cde1e4419384590d2a075c5784a9199822ca42d78a06951f2a3c4e882fd13792a3e189830717152a3607b8a8c8fcb498c50b475186521a4c3f2402d8ea22d4c5d2825b15fa2a3c53f810d12ae0da40164a8f9892096c0d0842918962bf40548c2b0b5e031c4f781b3037610940e38c39064e16fc092926f0346052c6234751a846313412f81a1084a21743a88c3894ef16b493747518852)) (q (ReplayFast.packedGroup 6 0xeea0cfc41501aa0e9420785070a0a11f4a99847f0dc206542618419196903560328d63009a0094284850507ba0f6c20a80651ac60e8c0268025265654cc36c86e1002a03542028a0681ab105c02680650a0e141474480d50aae113c0cf83e519690f6e1d180651ac60f6c64f85bb0a1654cc563823b16322c7c24b899087b70134012850b0a0a31bc1e4840501a90cce1ad875481ab009402680331d1237cc74c80d5089e490419943a3809a009403285090a0a456c1618e090746358c8bf801107b6105499083dd990232b4202844f1d110f6e25b83ef0b764b2a1d1c3a307670e94285850518dd0e8e032915b0c1238241d1901524610e960268025080a100c74943a38a0e14242829333074610549908cc68747142c2838509231a3272047c0072a0501ce0448960809b01cc729802500e601346bd83a307b60f742118409011e0ee403283b32656193c0128073009a35ec1d183db07ba108c204808f0a0e14141d28cb5197613dca1b43a5804a01cc0268d7b07460f6c1ee84230812023c2838505074a106666b84971451023e0ac802f0a0e14146428c8909ee323463b8e5308a616b4721808f095e38f2204c07307460094026817707b50f76012804d00e635ec285850518de141428585071946394c20383b31c8e12bc7218453192d0f6e6bd850b0a0a0f741ed8a9a87bb14141ee83db15250f7600a842300ca141c28283db155e2ac47298407076616ac723841707ca12d455a86b906521f3c70e93af056e296a1d1c0250a1214141d18aad193e1094640808912b90e8e03983a30a0e14242828cc7193e13dc2118c81199a545466443a380e601341d18e4687b7057c70e43a588a6390c25783b31ca50e8e264817680e70134039427b8ee654cc5f3408f87ba460c9be4073879a0f3c03980650f96004c00783cd078a0f3c01283a304f60194a80808f03d2119420481f71b7e3a3c70880cf1d090e8e1e683c5079e344c68193770f861dac67d814184620adc743407399d607dc6c6404d80e601340a083d119fd050602680650bea07cc0f48e011b5215c48e64073809a393403981f719fd01ce72681eb27e636a2026d27500c9009603280731a42009493a8d42804b01346a380251aa60e940398d2100ca141c284850507920f2c6af8ce7108a1eb43d987dd0fd61d7424d8d310cbe3e1c8ad402580e634840328025058a34dc02681411a8d009603280731a420e9428385090a0a4b64086802502b215541d187ad0f661ee43f587f70832126c6ab865f09ea1a8c31d43a5809a351c0398d2100ca142c2828461089e355c6a98baf0c0e11e469d8d4d07b604346b283a511450f6e0268d4700e6348403282c51a6e05060fa83c91abd01360398d2100ca01343de87c9028211842278d5707b6354a0a0c04d0e2e1eb4983404d80e6348402681411a4e4fcc673441980e6348403283db8c0e34ec6a683db1ac90e961fb841d18dd035630080d520250cce2a383a280e701cc1998d4280e711a40398d43074a339c1e58d4707a2357c200c4551b650e960398d430a121414097849d0fd61ecc9834073879e0f14673808f1a8d0196032807306670f341e78d5f03ee339a13dc1f71cd1023e2848505025e10640a0407380ca350c13d807300ca355c236803904f615440328d651aae10041d284f280e701946a180651aca01cc6a9808f1a9a16541fb83db0f72205c2504073807201946b2827b08b620a4a828073057234f2047c0651a7a141c28284af0dce023c696860f1a620ccc60f44a180ca359413d950b1a79103e284850519010136285850900990ece1ff84051c79019603287871ca600cc2078e6b04f6119c38d8d551d321eb41e887170f1101961d9822304f6142c28485050cca0f141e683cf00ca128430c866109361f9c3f487170f721fd49bb93b50a961de230cc50b0a1239a4689804907621efc3de87f70f924ed43a1854b880e13ca250c50b0a1212843df854b0c8639a22a5c5090a0a19849bb849b29fe3982250c5090a0a1c743f5950509361984742406588a2019468481f71d090196285846309421d0c03293b50f921fa2250c50b1a06344c686937701d21ef4a0a8d0680cb118c235854b0a16142428280270e864ed43cd94e30f8e18643dd84a100ca0ec46bf803f0e5d1de672e80e91cc91cbe28583ff276a1ee4397917902b24df23a1c74303ee3a3a3a1c0e903ee39e2332c27b0a960ecc111850b0a12200c1e883c90e8633fc71b804907621f0c3df87bd0ef21dac38e87eb0f924ed471e866508a2118ca908e431c8e4dc43738de71ba2366470e4665804e1424282849b2a0a19947218e01039207a414b82a71b5225ec6f3474390060f2413d854b0a0e14140198743080a0b543c587b30fee233c72e846709e6227c73248cf80660b543d888190f5a1c5c13d854b0f1610143a1880307a20ecc111850b0a120ec41d78141000e146c6838d351c3e44740ac86a326ba3432401c27b0a960ecc111850b0a0e142428288031c9a00cc3a1840f080a0b543c58e690f5a1ec473c871710320ebc28d911d1d1e227e2578c84900709ec40180330e35200e13d85090a0a07dc67f83cb018e38dc9bb86610f7e1fac24d846b08c6233a1d9c8030766394c3c3c3cd079e3a640fb8d148767200c13d850b0a120ecc44f88df079a0f3c7348d130092) (ReplayFast.packedGroup 6 0x7dc7f343bb927a2f420c3c2fb030e0ec400a83b3077617b432882da87770bec0c3807907620ecc33e82da87672e5459d43b18762066617d819922790ec60cc8268875b01e4361418795d220dc17d818709ee15ba0c3c6c325c2509c8ac818705e90e965a489a126cd0e8e27089fc873f491c63d4393a8f62a4a1c5d52b06b2191a19ec20904d10ce619c845308d23ca219ccec9089e3b2a199c50f1b590b964dc89870b5e2712148d5330c0e4dba143c651190d09ce2f8832884333af41198eae837b201c76a41978652228443c418b837a0eb2015c02b290d039648a891d1f322592054c0f106be08aa047c2c1065e0b0404786090c5e19bc11d80a8811f0b04304862f0cde02a419382e104b601e4086870d011e01640e1882f0a7e0104072931f0d2a223c396908c81cb0074143822081531c340e180e505c205cc0a180a90d0a096434a943f0431039614880e5003a1bca047c2c11b02332c38683270582156c30481c3011e062c0cb8771067a0ce42ea8265847605ca047cccb05c20b942ad86090386099419485d502e6070c304855b0ba601e416094850476023c2b983590b7635b2132c55b03861b8c35b83c503bd086e1e9872d008f031c1e980c9018a109402384370345080e74181c6833f0bb42bc81e30313006437241879c1205da0bfc015111105b63e580131711050e11e825f0ba90386127942080f31c348e4807926124dc43188629116a2f5c34a80150c5e03848ad917f270a49e46fb888d0076224c2b5839281c301e431481490d2a00543178e7101c21e4444988890855038603c81491ce21c34318862925b62f5c34a80150c5e02040708e310ba2226a03cc17f010201e40e340e18cda183413288a480f303840bf870d0c6201e48728177010213248e49007108e4c7c10d83cf1fc6195c93040e182fe031c0c3407980f2062438691c9002a18bc318810f04322b1c0708631021e1c3493a88790b4d0386317801500f20624318810f04322b1c0bf870d239218a426486b724f221e419488930baa40f47cd814280f30624704870d2392005431786310dc21ba4327889b25c219440b5816d270a1bac0ce80e100f216920c4c17f0101061e04081c683070c9c0eb864882ff19bc00a862f0c6205fc35b888303060c9c0eb817722b2382417c418382fe1adc318817302ee043c96f417f8e1a47240bf915f0cee19bc00a86290c5e18c43c888930baa22240b9826700b20c9c01e81bb018a1dc41e992650e5a43a20bfc66f0e1a472400a86290c5e18c4193936f024a196c8c685d526e20ca443582f8804b00943a04165804a1d62069c0250ead02ce0128188815f009436a408f905e3dca039c49911e501960fb8ec4809b155c301853e809308cc92c40258a0e14140328049155e142c6518025084a01cc6424049811e142c282804918de1094211894b1912013425785050a1232042858c6f07721b145b28a030a0a142c6378509190240546a08bf6809b14242828c810a1631bc1dc8a032a6637a463b4049804a01240268405015e36440af8e2e80930194285850515360124212891880930094026850500ca2a4c202850b15361424556808f015e00cc1cd838b010a0e8c1dc84af1b223a24735845d01a610040248e9907a23452047c0b300ca14141d2808f152503566998b1081670194012804d0a0a101454980b301aa058471340d5815e080c02640b3815e00940af81651b11023e05780251b2205847494065815e05dc057804d004a141c2828065190a10146c8846919690196059842309920564026802500ca185c36986cd0a12141427b80d5074632046448c8d0772023c73e881f0a8e1e2a047c025009a00cc28585090a9a0b542d6878b0f5a34d40478e5c81ab13dc0598423099205640578025009a00cc28585090a0a105425780d50a9a101416a93250f5a088c38b8d35000e0ec46bf839f1cc10356057804d0736019430b86d30d9a1b242828d911cd611742008cbb04e632fa059c0af009a0e6c012850b0a0e141465180b318de10141d984af192e11746c840b38a0a142c057804d004a31bc1fc8d8308d2325a057c04d004a03540cf806507b6181c91883bb01aa142c2828c6f11a602cc057927b22ea05fc30385d30c6a04320bfc1970a16141463783b9084102be28283bb01aa02cc9458c1318ee03b403286170d9a060c0bf86c9191a0ccc03283db0c0e02cc28288d30a1631bc91883bb01aa4a5c3718187015e10820c3c06507b6181c918850b0a0a0ee463740b38a0a234c2858c6f00ca0f6c303923107ba1404057806507b6181c918850b0a0a31bc46983bb07ba140464684c901aa228c23c81250d8a10848ad8b650ba6172ca958a071912304c3198187021e530c58840af833a02cc057841d213a535431d43dd87b60eec258850511a6142c63780650c0e48c406a86b922ea0f74194864f140d0f762e9921702190f6e1dd80d501da0194282840f18ee0f6c1ee86b7098e0654282850b18de0ee423f43dd81da03541dd850518ee0f6c2858c6f081e14041dc848487b7191c2828c1300ca185c366818302fe1b249ec84c1191a0cce1998a928777141c28280d5190a0e8e0268025033f0fe42028e7c81ab03541d2850b0a0a31bc20a841701aa0e94207804d07360194282819f269612e414188d3140e193c08993fd0076))) (q (q (ReplayFast.packedGroup 6 0x16864a391c118d115665e4897081df03bc8d585588b3b06ac2688d2e851314d41448220859b48fc0e3414f97120b32071c1a301c6053a2cdc54f1dc516466ba8d6e851f2ea414744cf899e2f1a2c3c5c1005904ae214812b061915f69e98c7a8ae3099c09982688adf07d40f98eba8017002c7db40dd81ba4c2a2b5c73d01790a764cc8b35092a2c9a035c06b0539120e8fd84830b210e2618f858327220e2436895248aa31ea474b454b94be49c49494547a4ba2b1a29cc539018e14045878a068a73031c2148539165233048338a068a73096c8f9853913160cbc29fc2bf17a914e6063832d1da9128e49d853884534b8403c84a2844f089c11482351ef114e65d6834f173914c60748ede8a5f0d7c1ae8966830b0c740c242eb846641ea137c35305d5067e36c819e846308c413745098246176220dce91083512960ca84a485431b5c284406b80d60a82218c7ed086110ee329843a876317d41d8402b807200aa1f8c01d07e1149e2f7856a86ff149c1bf43c3818e0f0a178c29715ed09de13b82f0824f049c194450f845e40aa056d4c1015906160d881848a170c4c2f945098dc62732283c7d31ce114160e0898889eb0ab4494808d1235131e96194b28983509ca5286590caa22fa10fc24f043e1a4419443a38dfa518219fc4e1257103de07b8a09140627ac19f8393262e14c219fc0f7141227ac1d18365131e0cfc1a789df041226942828a791406130450286cf240a1a6403b88fe874714144f592b914050cfe50180f714120e8c27a833f14f227ac50180f71412130450288ff0a0a364c93786cf06c20d942e089b9131e269426389ce8a0b03dc50483a314050cfe07b8a0914060e8c19f84f593d6280c03b86ce867f03dc50489eb140613d41b0834f0d5a26e44ef86cf02920cfc13e89ce89eb23fc07b8a0913d6280c1d18d9289e70dbc0d684e90b5a29dc36585e2899720ac8b844c781ee28241a7836713be0e4c0a4827d13b1107620e8392893b0e4c086849c84eb1c0474d40f7940e131c13a83930c6226e408680f704560d7c4f5427584ea44344ef427584ea131e03c818714061c344fe89eb24be280426586ce84eb13045028a030e0e0e4c09e8a6d0c6226e407b89fd06a609d220ec10d083913061368a07140627ac8de87a7100227fc4f58a030e1617d421488ff036a219426184c10a25130e327906f0e221a3c29c862f11120ca2260c3a3141112e606384388883110461a44a1879a0f3c0418ed5038e039c12e88068107020c8f184b910da128225cc3cd23c60f3c0de825b0c39020e1e683cf078a020c8f144a1879a2cec1e7868124ea1f8c1e291e30c9e53540ce8e35265605dc2c88c06893b03dc0324219843208d41188f22893711a40324485a79608ea241ca4f25ce343a113cfb5044e420a23fc59d0b4211ba23ec2e7034511e6393922a88db082411d44658e4a4004235912488bb19342c38ff888b71c442154455818e401a210c5cd0b92172c93e9432883b03dc11543b78ca209f46ff83b704b61c9c90f441994060c7461843e3a60608243eb437d962610a449042ef8a5e149c8e88e3a85d704f497e42b3880e0e4a157d3d51aa10a6630191f4848f08ac158908682234e8411983e281a7034c3c18246806b41a40f982fb204a0f341578111053200d477942af83e641a417d9025079a3c9415981119e463c5c0889077080a3aba088c223130a23b2025c7670391010e0bb8ea5072500d62b88557002a182429f8035083218fc31e86e903c216741be807909063c642fd8111055e3c74025822a806b010c161822b052e15c479185f50a9e00d42ab80150c1214fc42f88590226523434d81c926e21da46f68f1c80870b0c1158035052e15c42ab80150c1214fc37481e10b3a0df42cd8f2309063baca4680431afa3c6c2a7844700ea07247d58f1c855f0a5c15982b105323c941158ef308322f2c007837c855b0224045896683c72efc9e88bd8837f04344ab8064812f024c0868064810751341e9406b855e0ab4035405b8a3e403a026c04d0842016c2db857103c60bac165857100b6078c092841d1a72056ca24404d879a016c02681250c09013602d860500b60df4177855708aa016c0ce818d0ae206fc0268083012d01362ab845500b60134041c67319e10136026842121c901362ab81bf0ae20bbc1948883009a065417584550106088c210841d0b6e3f8c163801f128911562db843787a2071a210c5b727e6071c02d8c7f0475107614b805b2536094c20c857103c60bac2db914c883315c40df88850af9105e086822a845b08b467b82271fa1103e652924d16fd03ae17080ea881300048a1440185ce19221eec25522e6301a1d2cebf03ee3ee2184c2b7057201aa095c3a514c60c240618a5902550f6e9ee832e85ab188c39683d2846f09a4106826680cb0b547f3823700ca3f8216ac237079a3f8211bcfe91ea60b5476283d105aa3b147ef8237080a00cc2a683db1ae6528c3d88625052e345c35e8fcd04960ccc94e42d5880a0e6c03182d480cb0f3c03243db9ea610047628fe50e9e05dc1c9840307b63f8216ac1c71ea608d40188fe105aa528c00a81f703d21edc68b8fe71f7a1dac2fa8557249e3f7c11d885907b910061e78bfb0e9e05dc1c943dd846a153c01381e9235e09bc7de806b1faa15c470343db879a) (ReplayFast.packedGroup 6 0x73c4b882fd12d9073e189830114c9048e13d8557039e17d492783411f3a20dc2ab81cf002a0d042fa83c904720ec409583cd07a2493c13d857f0106266c31682971f3a185c213849b08c20b0c091844f248607a481d4123802a54ac25d9197198210443678cef0f4e048c36885bd0ea60f0414182df213a0bd44b1442797b6239c77243b18aae073c5604341839e21c2095c1cf10e209ec2ab81cf0bea493c7ce842506820f3400a83c90472281c095823b106e16ec988412b9652195c1d8812a824712ec091842712a633ba213c12319de4ffc36882df194d048e61e89f518be2fb49568123104a19121dcc17714650d0613d84b8839f17d40e7425f821a1642126d42901e603d452d4203934e500a0e7c24d039e162437186210405073e126826704f6097c1a08079113a12741e681ce868309ec1268267018e097c04183410772460421384cf24ea0194097843f11a1133e12683b92302099c1a0825f084e09ec0638083039e098446841cf8cda19cc13d8425039e4c42213c27b018e0054336867321de1fb41e6931101ee05c424a946f2969097e12683b905b618ac12f42038476080a1a0c015049a099c101869d02260d04304842704750d061a084250a4d080e13d8202894f305476643b9849a19b413d8589282e182412fc42704c902d605a8ba6849b0f4413d81c7049a094c3a4823a849b097c126827b068f08ec0e3425f84f6071c11e825f0b120d1c442824f04750d1e11e825f0c5643bc2139322867b17bc6c243178ed2072217acab31916308c7ec86b485bf19ac41e93a68553153c2d9427b879219dc1fa42399b4609ea0fdca0d194d05a63ef8636824716fc09141558b7e476494a40c38852298c2d780c282471c042f4408381060f3418740838246020c50341239e0e3ab40e3822329460a5c01c8f131ae61edc39a87ad0ede1ec42a6855702463ba47828a7b1de21824213863c82472064111938127361f8405b85db0a55005e091852502664a6c00b92dc8247237436180610ae2096c0648155062d047e00a87950225022e02682f48043008404585ad04d1022e0458c191892256465f885b0f4e1cfc50b81230116306465f8e131892256442d879f0f264cb4135811f0f461d2c010816702d203b40fd8a1722b21bd45fe87e5022e4d020fdcc1910b61e8440584c9094d05a6624895910b61e7c3c9932d04d61e84405868b02ce05dc26485152439047e50b811f189225640b380ed0309047e5e38c4912b2022c60c8cbf1c26059c42d879f0f261e9c39f868b0456047c154932d024706048eb411f82461ac2010c16712b231245518021178e285c078818480432a8c0458c191892059c4ac8e97004232fc3d3875302d205c2075c5ff0e4100866248167011630644ac8aa31d2e1e9c3a9813d0a221c343188171266a132435f80208117022c07581fb023e32fa0fdcaa312b231240b38be302e103ae0458a1712b231240b3811f197e07ec1b28b25233e05c42d587090f461e7c3d2878f23ba203407588e9265251dc90781e5192e1b44135827d109e2ff40e582de83f7285c045811f197e256462481b502ce4a1c3d0880b03f605c445885ab196a1a7ca0987e5217907ee4ac811f197e01640338f23024716ac0b8411f8d2a359a075c1fd041248340f2408b84ce059c624870912b2285c2858a1718922f1c189808b023e04640b3870912b214cc3d1876d0e960cf442781cb03aa09a49a0806703f603b4078857f15460524a31860f13b2487c0758b7c823f285c65690150af9022e0b38c490e12256450b8bc7062614cc3d0877b099e32b409181fd04122c941ae857d023e1c340b89325011608e2091c4cf195a285c2be9527023e0ee40ca8123147a0d1a2bec16718921c244ac850b9156325a267ca1717fa045c0b38c490e1225645e383130a661e9440687a110161e8c3c792f7099e2a8c033850a899f09ac5e39309197e133c2ec8cb5155615f22ecc8b102e115f659282a70ccd137624185011f690abe03c88c5055d129e6d7817082cf312c0b385d885a7354436188c527a9059e625816702e215f41698b27197639cc2f68cc085a700b411e82d282cf15f46258aa502e23b4c65d40ef8d121bfc0d8813f06ce13742a58537094e03bc0b345d99432256c18e81710bc62a9465d85d9011639cc6608b270bdb16b466145e382e2256c044895b0bb3019c18e8cbb1efa46f22becc4b063a2862255c02d0b8227bc4648c4902e206cca0191c50342465c2648acd0afa29fa206c40d1325129e2a584ab094e4b022eac09f25e117460978ea48b970d5c34a8a388b93069401645b795ea00b22d6c07900c210b22d2c10d11ee01922d0c33d109d15f6347807929b505c62d69395185605c4214802d084a31e463b91bd0f4e1f6463491bf22fa2fd41d48d2313fd05c62d6939518ee30ac8de87a70e7e03dc0d98297128e16dc03384c90b42169463c81850afa27fc0768171151916962d280f68b5b2ecc07b8c2b03620c7463b91bd0f4e1cfc2d6894700ce16842db84c90b92120c2118c79030a15f44ff80ed02e305c4a9345c9a87215f22dbc0f7185606c418e88c318ed16b607b8c2b063a31dc8de87a710021c2c0d88bb31f8a16b468294388b5b394426484831d0213522d3c0f7047a00b42d2c94700ce30ac18e81b118ee46f43d3873f0846)) (q (ReplayFast.packedGroup 6 0x2dc85d8f051f0642cc1148405217908a659e8002829b15fc081825b001608a474f814c84531094109c5bb04750536214817101ee29e424a8c31191231545b24119818e3b52081c23b023254441e4825b020608a4040853f0299040e21285bb018e04641e481bb04b6002c81484cf057e0f840814119884a0054063800b1bbe03140dd801b04b60c1c0918061047616ec1d18d232302142474686a109f20464109837f05924d84a36437f857e0cb41bf88da820703dc0818170874710940dd825b047616ec1838015001601dc1ec83a287c32a2491343d9885221c4148886112e60ee634e92cc87474c448f14321983a306213bd22b04ed0c1e063800b07a505a611d948326d211da0a6c539065a020208cc015041e0532053c08123e5024e0fb8fb6801705a41ec800b078a0f3406381191fba53540c683a30126029c21280c7060e3a2c4c643079d162c0c57d91870366428a049c3cd0126002c08c8fdd078a0f64a6a818d0746109434082fb2672031c1dc8307014f096c0539482860f031c214948324ba0c842df830716110ee60638223158e2654a4143a3818e10a4a4180a704b6092c563829c82330f34049800b07b21a0417d9339084a031c2149483023249740d08a23158e2c341838321a96203f4a1a81b1261a0c82183c5bf060e39cc590411983960324062868105f6088c12d84a50aba068c33d86f7023230b451d8c450772179c41588211002477475383a3036630ec92689a2877328ec2df8c3b060d04661f0811901ee29e41dc8f5d16c50f8609c83e1296206c40dc8a3087c316fc2e08b6e827310a451a8cd1091e337208cc139085239cc1f08cc916fe103c6528a2d02321e140d88d9e87c30c1ca5880fd286a06c41a7814913c90f6604983cd085a05a60b48870871710a45484255944e334c31341fb99665194a2f414596c629ac3ad838a82071254a37400b81260f141e680c7085202dc00581f703d603240fd8681028a11cc7ee887f064e0a5c12a80f7077216041ec825b014e4e2c76d91a702061d8400390f487b34c941d2c49502e109560fd83cd0126051443f80c7001607dc10c8681019203141e284250852095412d829d0b56164a0a2c0c7001607dc10c814504b60172149cb0d08520a4a0a2c3cd012607ec99c93830d020324062800b03d607d41e28425018e051412a80f7077230b446c8b630f3e47749268c6f0717123c635425583d607dc12a838b1e963b9c1d284a507fe068c25b8f4087170e2c0d184a527163b8476d83ff07b214c476e438b87160f841ff83f507b23ce425b8f4287eb3cd425b8f3287c33acc1ec8eb6871701f49e28eb907fe3cea12ac1f707f6101c75f94a71d6a3acc1ec84a51d6e01f40d141fb801607ac0fa8425085205a40738ccf28e6160c2d78a1f28f22cc43cf825b23ba123492681fa82d30f340638fdd065a10e40de400b884a0f34214816904aa0e2c1dc8001001616ec11a823b05390f0621486cf145a2dfc6528cdd0362185496843b9885203dc64483b1892a059a1c5c425071603dc1d893cf0b7e31bc24a8c68876303dc618849509550e2e1e6809326724e0c34084250b5e16ac005840707fe0e2c1d8870707722634583848f10fe2bfa1dcc25b028a2d744e38c4287630514630438b85f610943678307279e051451843078b7e1704a8f4255878a10941e683f5018e10a476a82fd0872072c403848d01ce333ca3985c107fe287c9e7842719dd05a61e680c70cbe05a421c812e82d3197c88f4145979e0f6a061c3b11651024e049825b078a0f3406183f5018e04be0de88708187024c11d87cb0022003c0b4803d079a031c38680c313823b52061c70d04b6023c41782210d2a54ac89c409381260324062927502d243940d1814b028a01e41e288471b79024e0b483c5084a024c06186310e1a172c1ab86c105760e2c27d40c3879a031c59488711fba3a2a049c09324ea031c0618967025e1324115859101e60bec930412f8186259c0499275018e174411540c3812649d4063822b025e0862049d435084a10a407b82550126132495c898d13ee25c430889ec812703dc0b49275078a0f34063842925c2024c47583b91c62030c69183c0812749d41158169084a50d407b8255078a024c31882910659024e214809314ba255c465935912e90956214899713ea28b44658a0e82d3142c280816924ea0f340638255060e34a442a84950b850c1e4758591060d095606381690a16156c1e283cd0906140412a8a392059095612a82919a460c94438425582e6031c196866f0c56050c3c8825505221a7c65c902c84ab3a2c02e41698a16156c21283cd018e10a412d851502d219d43e584830a020f84007832503ba095228ac50b079a031c2418501180d05a612d855b084a10a438981688a1749d49d5927502ed13f6810812b2941133e88d84b980024a9a259c4b310ba4502227c5c1279d0abe8a08235096508a6157822885bf0b7c4534427935e4a9450843c1999e16bc598418985c206249dc42938a421902144c289177a0a4a0a8c429053a2ae41b18c64829b1c0c9f1814d288a05421d8d4d500b9022e04582f2868313c426343078c8203da180c4050c150bf62b784fc85eb4e54a0242df975e111c16442c380560722141c30904560af499b42398b464c8a0e7c1cf14a225ac1838a4c839f) (q (ReplayFast.packedGroup 6 0x30ba05bc07505f6000ca1a80a500da002c0638a4916ba268c1858b4700522d2c9cf8b55090e00b2014d2c90ffa202c8ed84e906b615dc345813d0e4621bc90e85a903fe00a471c407580da029407586cf084a000ca1a807516ba2d4456e8b4e80eb01b405280eb0d9e1c1c00194350a261ffc40687fb0fa24774212804d0446002c06380b70b82471c937810500ea03da082c5c111522dec0828c4280eb15fc1c98c37185204746f0924d0eb62fa40e58075064a40c40fc8495060103ae0018482814b01b400191fb02760294212800301d601b42148139060a48ac7ce827d14ea0d1209cc00b08521b3c619813907aa4c4209dc42500da10a407584ff000650d417d832523f6144c36787fb17de2d6477c8c3e827331945ac8a87023a30fa052c0eb009a002c063951107a6000c036804d085216248c0885714ae0edc53a8139014a28ea077c1c107722182075c06d0852000c1eb80eb01de04ec24c8c628277440424c8ab681df126467040eb885225fc51a910113ed01de535877d203501b6212807700da318437d89f500062a14077804d0446002c06380b704b603ac4ea813b187a2d5c05185bf0bce3a9c4158821039607b40f791dd04f23cbc75e81550eb60454019859907f2294c67640eb987a2d5c05186fb0016031c075813b1e26432c7c68ea703e205541fc8c30827716ac61840eb987a2d5c05185bf0df623344fa8003150a50d4005832509fa2fb4377819b022e2f040e687810f0a47742ca8d9f0b561e3c3ec8821027604fc16c82dd01d617a203bc04d04b601dc0368a31233e1e94406879f23ba1e9c3ec800b018e2e0c3e284251952396c6468105a49a0f540f884bc80ef01b40019435009a01dc082831d12fa03dc1b38340820b52c42df85c104b610945b54077884a01b400185ab01ee467c3cf91dd063a03bca1a804d018e0e4c63783670b7e33bc12d8b651bc249345fb81f100ed040e2d580f681df01b400180ef0df601340818a8518be160c2128c3d186216fc25685ab09e2315c2f088211046477440590971812235455586ee8207000c036804d01de363ca1a94790f4a203408194b10b56109480d4103a86a363ca3c85bf0b82040c12d8b8082071e9440680ef084a290463740efa86a318466f93910b7e1094654406d885231742148a2d063a10a40268223016e28b40018ab119ba4a843d3879d0f42202c3a980ef19aa1e7c8ee8425194a32240368c2115564f8c9718b7e80db13c495087a110161e9c3a983670326214c1ff825b078101360018429009a01b414e8cdd156228b41b781a718ba1bfc8b087a70f421d4c3bd8425194a4c94644830309e214f49f78cd503fa4f8c6104077864a3c12036c04d000610a42129325286a34a403b8103083201b41c941039a52040c9928105227e1372082c4c7119613c454d410398c232a44658c8c80ef2c0c4cb8b1d063a531a036cc31177231ba026c06d020a000c214943500ee13cc1b792c909d2040c3fe88c118161dec0268c331baa14f421e8c5880ef50d42148077150e0e4c45485bf084a29f203bc36500ee4ae2036c00300da051c4c18495155101b6214806d18c9051e001814710aa26ec4fd4147820a1254212817109ce0f9c46085bf188504160018967020a2c1c4ce831d0d9e139c58b41058006259c96488050f52297c57c8967259220143d48a5f035a10a414e88a90b7e109457d41038aee4b243fe91db09d21314117879880db10a414e806d06ca029695c84e900ef13941c9406d88522ae40a89359192101362148156803710a40b390a90059000e001801b2279012e33c867108fe1f5200dc0030096031c0b9823d005a06ec8998e71029636ec00d817700164eac57a8dd7067209ec03c81f705d6378a025c01b000606ec00582c502e608f4016804b0d86489c55f8f748097041c00a8105014a228c0258325024a21c2025c107002a0414052816b0992000c0638173047a00b415f82c5003601dc0dd800b065a012c02682af158e0a84127828c809b187c4628abf0f55012e196804b0006031c0b9823d005a0b140dd94951d164ce41df883921b1012e00180c702e608f40168107002a041405280770376002c4c28ac70096228c026810280970b14083817510ce11340a581d503b24f9c68f832c8037006c0638003057e002c02584cf0ad22b1c162806d02072ca402e83d3077a0c9468f406d818e10a4a41864927060e2a025c01b0852000c0638173047a00b400582c52042041c00a8105014a0afc03b81bb02b20a5c05b804b106615a48ab8ac702ea141c026884f07de0fac03684af028d012e42684bd066e228c0f48467009a21ea00dc0030376056414b800b018e006c13d90211b1649b40628173020612f46578f01066e09040f4846b10f600144c287450402012a081c27b001608f42e480770376031c21492251066455c0d1804d109e0fac25784710059006e00580c7099e10947ac40038016031c0018e710296040c00d8485099d029e4ed834f1395006e08180031ce2052c0dd924b27c2031c005801b04b647cc0538171047636ec9668da71ace023c196903f01cd040e001806123e5000e063825b001602dc081814d000601dc11440038446056414b82bf047652846c5830706fe000c399831686ff528c7c74307a65e3a7a114c14d0206031c11181590016) (ReplayFast.packedGroup 6 0x1c3403e839301e249ac4598c84814701f401286c301b60294051807d0016031c0708065116e527418740e180fa0094001800b064e0cbc0b9870d0ca208f40e885b681b70294051807d0016031c65783371e0219fa052c0a300fa0094001800b021a043c06285eb014a036c98890a1064e270c5e3812502b5036e01284f7084a0fb2052c07d004a000c08680c50bd606ec005842909522fec4269227244a100419340a3803646f45f887a5101a01f400d80250852059c01685c10f8a51fc55d407d80360094001842900fa01e4a1a80a50146036c3678bf109ce059c016896714aa16bc2e090f081b7009403e80790006043406d801a8147009403e80790006043400d80a301b7011c071822a81470294012807d00f2006c051852f06264ae49ac84df12ed028e052802500fa01e4001801b0016031c051831d12d5028e03c82fb021a1c349ac84e706c60d5c2e580a30d821b7c98e868526ca04b2052c00301ee05c4052849514c10296012807d00f20e4c0b8801b00063e84071841c80fb281c052801b085201f406d86cf01c2139c55b849912fd036e2148cdb08524624516407d814a109430b801b01b601f49fc87a5101a039c2d794c70bca160c65340e780361c244cb8b3703620e2203ec0db014a109400d80250006038c0dd80c500fa2b6c4cb8b37069212445798b2d2612158c092941a80fb006c00184290b5e0d74568807c81c714bc7ab40db814a109400d802500061b3c03684e701c2036c15d835681c3029400d86cf00da132421281bb2099036e0dc8967119625d424c8a9c814b006c0128003030e0c54565831926b214bc18c836320b1028e4c388c112d501de0868065008f093422c401b804a006c5818c4900ee028c06280030376011a051c42918ba30c42d7819900062eac4fa80f50016019465790011ec2100c80b842509ee03ec88783da80ef000c086801b175627d462480f508ae08aa00dc01b01ee006c4c68025000601dc08681bb018a011e5638047232d01de00d8077131a10a44fb85af004a000c00589ef12ae465c03c846480ef263421489f70b5e009400590011ec232bc046840312e2405c3c6822c803706cc84280db00ee132424a81710b5e006a03bc0a5232e0094386800300ee132408689570d82172c11540778366036c90287ff101a1c1c0519197004a1c34842849500ee370c2bf85870bd1036e21483b0816f17ac11540a5804a0eb48cb40a38006031c3ed4077885201e40b3802d14fe17041f38c2a808f01e438693b701c203642f5810f270a127c093821f2599009621a8003008e28e4012841c808f009453c80f7008e10a40b88495186232249928425296616fc63740478192011c01280030696489c2648c831b0d011e03b80250006436c023407d83c62eaa03bc003159d011e8738ba106ca2eea012d13d00ee005417d8003159e0324012800b008e09ec8508003064e0f24691858d0b1219e42128651018e10a441985bb0ff2236c8058257050a0cec14992d6808f01f40058047097101f600580c70afe446c023c4250b76000c1938173018a002c063842507a6028c023807d201608fc11c40a3885205cc0018573030501de0018327004a01dc00580c70ca2028c1738ac70ad23e8a051c4290a8e0be203bc0c9018a000c19389b3158d010624a89fa804b0cbc001c003014601040128631011e448a020c0a3004a000c318832d014601dc063800b0082000c00a8025011e18b431880c5019205cc11e802d0f5e0574092918d03aa038a051c0c7038e000c091807b8016031c12d902880ef01dc0128003058a18c4063812b04b604ba03bc003058a44f203ac00b17f5000e03d8077004a01d424f82fb0006031c2148a6d065a50d405180a51bc62b1c92e93530dd9029600580c7099d028e214857f0792348c0738b31199e51cc2d7882c80f701d4012825b04761b0c001800b018e29b427d832d245e028c03d82bf021645dc110852d23a205741e140a387920a4203bc02500ea1b0c001842514da16ec25b832d0476009406d8429018a032423e864880eb031c0e3825b00ea009400580c70d8608ec264902903fa10942dd8003286a002c06384290afe01dc4708d8f07ae12f409a820280ef002c2149311191e00a403b40758c360092036c00b1f9101362d7853a80531b3c2204025809a096c0368003085202943838025005250d403a84110d9e1e9440689ab09320e247ad82750d4e26c203ac707286a301428987ff101a01d4051849916b617044548c3480eb319c13a8b5c80530094036800300ea3014001806d014a00940268075286a1c1c111800b018e144c3ff880d01463e441918b9918ce00a407589e68147268c13a89f880eb0c7c18e8ffd13024ae2012c06d000601d4012831d014626c49558968814701d4012831d014a0bec001943500da013400585c101ee4c5c45492b913b629cc3288a45273e0fc4695877511aa112c0ca84250a02221a012c075000650d4052806d0016031c05b85c1023a00944548c03072600a407b40258b820beca1a870713b62a2c6078651027a10946218c0501460094289411d816e01d417d80a500da01341118003018e04744ed865111aa09f46ff8c5b0e4e13ec603411da86a3014075c5c111520cc4383851328061fec0f791dd0fde0eac9268245030207f441f93e32522))))) (q (q (q (ReplayFast.packedGroup 6 0x33402a806314c6036c07080e3836e486c8e040e1931a126458240db963e12644c840d381a603247ce80cd106e195a06cd3db18dd034e43880cd80aa10a438883b30b1e108c34183cf0d02185c25d805d03f606848f180cd06ca28bc74f40cd83f606848f185b106ca23bc425868b0641032602a8985018a3e4a063cefb1661015602a842927e6097465082c7253a4cec11d852d04fa0882062c0530b1e1c444e04055885200548038ca104ba031441a803b02de42741648055018e21c42c78680818f005421182710876338c14a8a69145e4a2a062c3cf05a20b1c30481230852401c0408015018a1c4434185c7184e487c0a7823b02ee0f2c88c92332785031612e8081018e3e7421480630189031e16882c70c1210a46509007106e0a540a492eb08460fbc8ae40c5824202de481947304aa175424640a5a8b24bca047c5c511c501f62ed865726222c2457c837d27462c52022c045019a1c5203dcb03124e4f6c58e40779f221562012d1af004a1d9c28f812880eb1aa413f406d86f2034a02fc1b527ee4a148e04047848e0aac15b80648053154c2cd401d803a00444f1820b04d1007e00182668033016400f905100da07dc014805f0032011c8c0824b147d011e8a3801980ea0064174804704a6000c9a6401980ea2bd48c0860504a60064023832b1101017e8b2806d03ee00a402f914700eb19e4197405f83c2017c6bb91650652451c19783c9267101b61d094af1e61011e57a81a50dba0ca4258844280530e842a1401f839607a41d0801f00520f44a2e4029839607a400f81eb08d60f447ff402584661aa4154401fa95e38a200dc1e71dcd002e0198dca80070324062801f004a052c0d1801b0006011c193825b094a0cbc01486750256002c0639483271601b42678405080e414c25a821a80db0324062801f004a052c0d1804700060c9c09291e2808f00a4095807b0035009600d80c7001600a409583d32a220464001801f005204ac0648025018e011c03684f9244e0984816406d808e009426a404780060cbc014866f0cea007c02384c900da443c2188152808f0bec01486170036096c0018429008e1b3c03a8077206628b492a8cd480ef1b3c2d58077135a270c1b08df480ef23640d887a12962202c36592d480eb006c12d80250852336466e8b83146223643d387d9084a1a3465440478036096c012800b018e10a40238c6118ca27ec5ae84ff0366170428994030ff610948ee87d10209011e00f80290c2e006c12d80c9004a000c214804718b227dc62e868909fe06cc28987fd10161acc25184f9244d011e2d586fb00ea01dc5ab804718ad01de0d9802c80eb1bec4f989a3008f1a242e0920b0d5d00b65538868803f00a4095801b004a000c00580c7005a065403a801f18e6011c76a832f064e19bc17c407580ea00a409586c680eb002c014812b018e011c00d402d805204ac00d800b018e00b4023d51107a500b606480c50346006c11d802902560094001800b018e3b54a4a832705c6007ca9593cb099e4442014c02d00365444063800b00520f4a016c0c7000600b4197801b064e1944014825b01920314012800b00ea068c17c8c73008e525203ac0030036096c01683270052031c005832f267200940ca82e3292a0d0c023c16904c100b6063801b04b600a400590288053006c00180290192031406c825b004a002c0638425079200b40e18179047607f42dd80ab008e2ba416d93ed0b1a16241448e9f097a083c09a843e808f006c12d8025085201dc07b8a79044a30b49828144805b000c2bf802d064e0b6c212801b04b6000c214914d047616ec03b80f7176e2e842278b3e805b0f2400d800304b6348c016914d0cc6194423c402d80060cbc212801b0052096c214810f01de08ea014c00b0052069401293aa8053032401280030852059c01682f50b82011c54a8075005233ba03ac35524da0642014c029008f10a40b3802d0b82009439540298afe10a40b3802d0b82000c17a80250016031c07e93f90f4e1f6421283d302e20ea42d5917d193500960018029065e006c12d8029004a19bc386801b0016031c00a80470fda0e6403a86c10d2a4da411d40758d6e0b52023c02500f2000c0868029011e0bec03a84c9008e01f411584fb2a56117a023c0470d9e255a03ac02500f2000c386800b0d821a54426845f083900a6001802915d2006c040807480ef002c9884075800601dc0df80a50d9e132403a40a580061272014c02500360204001800b018e0314064825b025638c408686290e1a194432782db159220740328077037e3f8c3678a9f02c207e2012c025030e29b4012800315d1009621280250036000c01486c325ea132407d83db01021b3c0df4029804a00a4051c3a501ed00a60018029065e006c886870d004a002c12d806d0d9e22cc85084ec8053002c988801b010200943618a6d099200a2012c003004a01dc0018025065e44344248047082d01f60058cae804b006c00180810b5a0cba00dc4350146281c21a80a301ee0e94012807d00361324361401b886a006c05180f70852322446c879f0f26000c5da8b1106ba0094386807d014a4edc0628c13016e536c3498c8506a207f411340b789ee05c464280f509164bfc6408bf7024a02da052c4350036028c07b8429191223643d3875300062ed4588835d004a) (ReplayFast.packedGroup 6 0x16740548a1483b701e40a68a9e8117043411581db066a07e40458a6713a1076e4f080f114dd022e135829b05e6022c0ed89c084033124551810d0152285a0ffc34906be29ba0fcc26f25fe2a820f6c34906be25ba01bc4db006d06ce2c781b2807300e426a40b58bae02d2041c27b0105067e374819e83cf088c74541ab8a6a06aa0f1cbc3090107862fb827283bf516497841ad835a06a409340fd888e48c4167408783620e4c58a808701f907160e2812a83b3108c0bf8751097e135a0ebc143003d075638686c083a74bb41e784b883a303dc03380cc833352140cc408192ae063c115400380060202046c003011901ce00182b48097000c0394015802a012a00ec003003900860018020839b000c2d041c3800610320e0c0030b4906ee0018dfa8367005426141b1800613d20d5c01505dd069e001845a834b000c11b418b8006062a0d1c003070d065e00a81968337000c5124199802a077a06ac00301a9064e00a909c8323000c521418780062fe20c1c003097506060018f4881cb000c072417780063d1a0b7c01511c905ae0018c4082d3000c4a14161800624420acc0031291055e00a865c82ab005434e4153802a236a0a8c0031ddd053e00a8394829b0054347414b802a226a0a3c0150b15051600a85d2827b0054441413b8006240209cc003121104d600189308263000c497412d800624e2095c0031265008e00a80228253000c49141278006249a092c00311e50486001891e823b000c47d4119800624aa088c0031219043e00189168217000c49f41058006252a07ec003129d03d6001893481df000c47a40eb80062492074c003120d039e00188f881c3000c48540db800623c206cc00311f9035e001894081a7000c21540cd80062482064c00312a102ee00189048017002c01a40178246005a00dced50246410c00d8f148173373c20390d0816f1124088403989a6133426c40359e46032478b8035007249d43e5822b002602e414b82b1054a3c1477986092766525201cc0c91e2e0f1478c8eaf006a00040018f25017600e41538297016d03267578035292a3c8c0068035292a000c2ed80c901023baa05cc035017100e601a82bd017100d601a80391d5e0f3478b827b0bea3c8c10c8f25080a383c90894a30f5a08ac15380690ede03347794039879a3c5c001858f019e08ec091826704963c943bf8467007100d601a8f0480733abc0918f25007217d432f8003269a3c8c10c80cf080a21f411d85031de6092c0558282819f000c13440cd857e47e419893bb01563baa064c0030bb607f411d826881734094a4a8f230172032411e824b1dd6209c75740c99e46086400085490006157475791a70eca20642b38f1b019217dc2f8832902e608ec10b932e817352542ed8f230006020405c8eae8193020406b40bb846a00c42a781c90ec61c642b08f250cc207ac2c28ed70bb6020405cceeb01ae08f441340b78456037477940b38e22071c6dc921f04ba0a1a052ce5f03b901f600a81c700c6029431a812302e602cc21186e10d261adc44183cf079651147fc884d00fa075c18640b3814a071c09183cf01661aec50340b391221c3c19481c700aa10a428682ed059a0b1a052c1c700aa081a046c4f5055a023418f891281271c3c2118750808b1a548ef4037835614dc2a5836707fe4b02013c0931d79003600584050066086400684050432072c589823b03fa092c5b38003129a027c12187850e7e03040d780f6801b17dc2f8831b204a16542cb8f1b1dd622ec9e5824b0aba46ca005c1f7000300347ca910505d6000487584050a9a000c70794a30f5a1edc3d894950f721cd440c8027006e43dc02280a50016108c2dd9078808b44147ca800121d610140068f2100ce03da01bc4050066153403894f726fa4f1c2b381d30d1206a409f82a2804f44147ca800121d610140b8400d80d6016485d4001879e3e54882800d24ea441c0138001080e03fc87f80e921f6114423a8f21000652545cd895500ce284a013c00d24ea441c01f83cf00d642eca4a927902e2148c231845100ae45cc87f90fb114645e2006cf95079e3c8401391051c5608ac00690f700020e3c038859505d600dc88382bd101e0dac5e9928d0ec21da405d80b90f72011439994f707be4df409f85bf0166132a01bc06b217644140068001006e08ac1e78f210f96003c009817108a607a487d80cf2091003601b822b079e3c847ca83c521e603a487d800d08a605c201bc22b1f2a441401b90fe80d701ac05b90eb220a10147ca406b80d608ac09880f6806f00dc0bb82b2816f0f3c82e406ba0c20bec03540a5924208ec040c24b04cd01ee00188c680d74fcc817405580d610a4650805508460f3c03d931117f616ec1f684c9106a3bec2578fe324c101ee50385f707a21a0c8f14073991602944a5405580aa17d4039406b8846020402a842900c60f44039807b00d603dc23d825d016e324c4a78b6d25e102de37c849901b2252a035c07b00aa0f4403983cf0796108c040842900c6328412e80b702f24c441f786391746388c035407b87a20f3c388868304ba36e4326929d0d76478a039c5f10bee2ba416d921f0d09015606980cd00aa01cc59b8b030e0a10a403190ed084601ea039c0d3019a015421480c900e624a2064c42301a60334064805501b63e7459840db81a6)) (q (ReplayFast.packedGroup 6 0x194405686851c2e1fb43a88697028e0d2c005408d817e2b1a043c223011a531404340bf884616ea059c49b004502a604e80c0814b226405440958e220c946434071899202e46e783fd21a900ee01d80f680bb49d4594906f00b901be24a8128808708d475d403b884601541c98063019a2c4458491c10e7a1ffc24c92c9162a024c58b402380460f44019402380863e1401d8023008600cc86580b3108600c48aa807100fe41cc0b9823d00de209a03fc053049615049e64071808628aa01dc03b0046010c019807120e605cc8658f85006202cc421823d104e0a5c037807f12ce0154067407f97f60f2c7c28089218205e407584751b2e4312037c59700de08f4102876f102e1ddc39980951ab20db485940718086008c03f403b8046010c01d807120e601fe10e8a2a80e33e1486590891c9242ca01dc0431f0a010c86590c30b2a0e3c84480b3108643246fe803122aa01c401d87610ed21d943dc873310324ed405f8095278e46942dc80a10d1206a406085df0bba379439b80af0ac217fc3af403b908608c485940238086008c7c2803b014a019201dc043021200ca011c0431f0a010c01990cb0166210c01880ed218e043c85986ad00463694861402380fe210c515805304964a7499d93690af20cc41f88371004600ec032410f81da2fec8638031219602cc42190730b2e4d542878b910e661a8c353823d0ed243348d38a2b052e36b494e40ed81da04269f98a2a81db432486580ed0f9a1f0c03280b307964304084840b047600c42dd90b321864c449bd8140821343242b08065075e4ed4239847521864314257915f27ca433434082cb242903b6032876b028242ca059d0cb046642ca052c15f2165010e1e780339e2600cc78380a5021e029430b801b068e092c0198f0701da010c78787cb001e00448e881dd0a5a0ccc4398220808703b40218eac814b3ab47bb80331e0e3c5405980650776203c3b0876f02123c4476a81131dd2209c9dd823d066215ec784838d0ac233f42198f0d0bf217f477880a51fba111a089cf7702123b5405980651e2a3ab42a7824b006a058c354815f1e161cc41b840b380663c1c01f8f15269202cc01a8f111d5a3ddc743876710123b542a786a900663c1c30981c71e1a04cc0de82de821f49d4032410980660f3478340438992101c02140bf87fe440a059c29722fe078a019cf1300663c54233839b061e05c2019c39b0c2e006c01985db0006020e11d80ce80670c3c7568f771e0e00cc2a680350166145c2da91a10d46146c78a80831e220424a51865f1f2d02ce78394cb103502a65888b17019a0dd457740a3948e00d204fc1f720a9024e0098680811712845ff4081814630c203cc397136d01b616980138246022c009806d010218bc38680930d2a05347958445078a1f2c0cc801100f1024e03681d480f3033c09992de802718bc04981b30f96004c5c4862902fe047c211801124f2027c036808100f21c3436092e10d2a1a4c1f981d9094e02a40fb84088153117c81640938c5218bc0bf811f013e01b403c870d0d824b8434a869309ae053404989bf109a117c6db409f80da52141e780790c62048c04f810d0f2201b4040814d1e56111204fc63100da18a431792e117d5025e6588461145501b6314862f0e1a1adc036809702fe047c34283290f22193404f9239205d027e0599494812f18a431781d701a6025c35b862f0e1a0ca40a581130d0a01b403c84fb07ca15d4a4a40978c5e1adc38683290296193c03c83cb01a613ec4f88455171101b6314862f00da05fc0eb406d8d6e1c34194864f013e18bc3188685031e01b43c8808100f2025c0e78b8d01520d8c98e89868153122c4db40978cae025a04fc06d0d6e1c34194864f010218c403c8813090e2122045c63100f20432036c62f0d6e1c34194864f010218c403c806d0a5e0d241af818f14e2122c0f6406d8d6e1c34194864f0f221a14040862f0c6201e4036818f150206fc0e7835309162772036c62f0d6e1c34194814b0c9e1e4434280810c5218c403c8357083e07f42d182152a5201b41b481cf037d01b64b38ac306ee04840cd8ae515fe2c0404f811b027e059403687f1085d020605f8631010202a4317870d0f221a140458079021e2a3c0b881c11dfa3e0c1e7808904be25da087c1ff031e14ba05fc0810e1a02a43c886850c6201e417f81be8153020438694890c5218bc0a1817f02ce079403c80a9017e50d401081870e0e4b1c1c140bf815218a4317817f02ce051403c810f14fe2a640bb81b50e1245846f887a70fb24a041ff8170815318a4317817f02ce051404580790152043c53f8a9902e202fc1898976815318a4317814302fe059c0f2808b06be042c054802081170204314862f0c6201e43868a55174a022c1b1834d15aa2e5c0c786c1099204f20c7c68506520dec108814a827b2f1c09a814302fe07940b380a98d320e0a045c631174a04d4040870d178e52246c940818c6202045e3863101022e9403c8a550d2a2e5c1a68693178a04d42688d9281031a543188079010207fc0c7408180f202043cb86930116042c6248a8314fe235c0b8408b80f202043c9879f286a0c441c040818c6201e410086950c6201e4045810d0101022e3188079021a510c317813d0d261a5434386e10e1a1c2c0ff808b05f60e143d3880103b6) (q (ReplayFast.packedGroup 6 0x2efc5da80bd02020e4403680d100763aac7a282e1012646d202bc5c10fe61f140f8883a80930164023c9c300f204ac9478067000f001c0194023833a015c17b4007800e01ec03983d11f1a018c01193070f6e1dac03290e1028242f2003c00700c6008c03d93070f6e1dac039806500920f44000400780f6025403d806300464c1c003807300ca1edc3b5804907363bf2003c5830b020f2c003823500fe02ca003c063004601ec98387b70ed601cc03280490f661fac3d687170aaa2f6c05f90b5000e42dc023807b00c6008c5ed829706b1001e910847501e20ed400380de817f01cc032807b00c6008c98387b70ed601247c1407f844601fc77d4073818201ec0318023260e1edc3b58073234e02fa060c2971c7d02fe9f983d110c502ce0f58f6680e701cc03d806300464c1c3db876b21c642f40be8f8c80f7018c01180b308ce118405f807b21bd02fe0318073016502e61118042816302c400f40ad841a4c8a052c23d003d020e07b8067019100360068082800700340014097801a09da00ec00d003902560068166804300340104093801a0732048c00d0375023e006829c811b00340d2408b801a0b92043c00d082101a6006806880fb00345114071801a29d2037c00d027101ae00680f480bf00344e2405d801a2f6202ac00d18b9014e0068be0809700344fb4045801a2eda021c00d019d007e006801e807700345ee85ab17b100e600680d2804f0a7c0484011a9061aa4007c9e91cd900360068045004e0c9402c80110bea00ec01c825d0be2133c1e280430f9608ec007850503ba1172021c0270bea003401c817b04ba011402c8711002200eca8693390cf602543258b0f01fa4f0a01cc0390bea00340228027064a01640f34039804e01b402282fb0022108c02e804309d600e2021cb03024e2c7459c8067262500e624a9260804f01141968059002217d401d88711a460f142674011940e004407b9039084617d4006817b04ba0114040802701ee0bec01c83a5020900e601c8b5f0baa31c201cc0a101c6014a013c02701ed004607b8011004f0e940d14011808a016410c400d808a0c9c19787110bea370c0098011001a173414c4011808a0cbc2fa800d04ba1c441938dc30026108c008808101ee40f42d38495038a012c637805f191900462fa804500b2009a006c045064e0cbc3288711002217c48d990911a9e00ec01c884d01ee011402c815900ce003201cc045064e0cbc328871100220f1c2fa8dc30026016401d890f0c8e004c27c8dad00720f742ad92fb0c120e9c00781aa80230114193865b02e60cbc38885f51b8608ec417822100221f2c022832f0e2217d41938dc3002601644df804304c25252021c5f5004f00ec267400d9b1602042fa94a10076176c10c800d1e4e3ac47978bf30b2a01545e9400d9ae61ec440c804303d61edc39a80810bea00eca51800d004e3cfc9be805586be00d2006c5f50076176c8d285171d6a3b741b0800c808717d401d85db1e9a3cf402191a480a74bc4646404b834603da022c045011600ec02580552622014c02281c704ba012c01d9311079a0114097405580e202e486e4053879a00ec43686810126487c0b693c28097012c0228bfe80970f34022803b1c19011602a842307a2018c029825d00d60204022809304da012c08281df1919012e03e8392808b015403583930102014c12e842300c60114037804b00fb1b3c88080e501c631c2037c06b04d90116035808100a60974211805500c601bc022831f012d0116035805500a6018c211825d00de1324022845f0d460e4c040822307a2176c025802309c625e41ce87b11032145c85e406f810201bc367804a80df02041868c750982117c95c808c80d7014c12e805508460f2c1e883cf00c600ec98881d3109a01bc3348169106e363c6918a0d173207bc047947280a70f441e780630076014c035931103ea074a035c42300c609b4056405382e6092c03583d1079e0154031803b109a014c037c0930a0101ae211806300d6195c066406b87a201ac049806e80d701541c983d10bb60c3463a8dff00fa106c052806b010e07bc7b44053a622074c33481b103de014a056cefb0199025e1cf8392811b0c7c645406f87a20f3c02a81710a02025a029cf6d1ee20fdc7b5403b884616ec11d808d007602b417d805300bb04944c88997131a2fc40e180e280a70234029806f024d014e029803b017e0c940b9823d0cbe016404685f5052e16ec03380c1078a017475d8ebd19e63aa475985610322204440a876f0ed645ec0e4405d878a00ec04680ad055a478402e8175031a030a02ec1730b7617c4046805300760f140628259017e03ec02e81e10f224c340cf82ce818b067406140c187a64594a539483104e21da05fc08d165102b617d81d1019900ee01d82130c3900ee2fa808d17fe01541098967035a00ec1098bff011a15041f7852d0bea16ec1e586bb2472031469188ad018d014e2dd823b018202b407583cb079e018c2fa80bf011a035402980cd17f603ec2fb817313820784286825105da348c0c5804715ad03360668b1081ab218c35d80d5019b020406680e3161103ae04682130e5103060568213038d02fe05685bb00aa0d1a056c5bb015a02fc2e68dc10b3e078436c93a5065d02fe2dd8264815b084c21085bb02e6016419783270e22) (ReplayFast.packedGroup 6 0x5e0038831003e001c0e380550246005c010806908da0a3a00bc007038e015409182d1052e09f4010801d00ae005c01d942b0035015e016800700ae07cc0c088511289015e01a8a730065015605c804300b2015402b400b800e002a02ac02f003e001c19382e1292a0adc51b80550047001c011405980ae0afc1608019000e0a5c5ed804d23ca0f4a02bc00700a6071a02ac46d1c11014e00f804f800e2e1c11d404d809a07a404f404d800e3b62011c02303ee1f02025c0071e5e07a482b4041800e404201dc007133647bc2e7403983f616ac03e4007879e00ec9f98041052e001c1e880b72946016435d400780764fcc01c801f001a00ec9f8804f27e6018c127802d00b201740038a2b004200744f3834d00ed00ee020803b136900e61e880388077012c091803b00b228aa01dc1230096010414b803b2242015c7cf403b80c600ea025c041052e018c02681230172012c01dc1f5007501360208297003202e45ed404ba9462f6c2348ad8808300bc0318041055600ea020ce3f005e018c11582b1007701640034039879e527a011cfc703d23b3a00ec437008e003401183c90039008e127801e803b0074011819301620084011800d07a2064c7a7803b0aae041c03488bd02ae00e201dc021267e15b419e8023001a041c0348123007300e45d4801d112900e6751803a804700840348d711c7e071c011804523f2082400f40239c7e0d1a010c01f004204cc021402182460f341e8801f00da008c01080388077007c1f18042807300e4020809300a90086011804b00da010c00f805302461b6c264803b079a275400f804300da0f8c95b90b3217e119c010403b805a1b3c95c83e3014d008e025801f008600ec2c4858d0ca2008c04b80ad02a60a04086404b803e010c02994630792048c022804b024601340224055805a27544e780a711de276a026c3cd07a2071c09186db00a616242c68055016a01340d3856480ab01b40e3805f005e04cc11d808d0412503402a82f11ad1017e03681c7005a1b6c029813304760f8c0469233281a0a0402f8d69014e14a202fc06d00ab05c404a8ee50b5607ea01dc1230075012ea998d2326c1007600e801e80230044a4a404180661aac5fd8082806f023c1048070805b01540168095092a012a016c08100aa01cc0168041189d00b68cb8073008601548f48037036e16ac6bc802d0afe185c3408059008e520a01bc0550216125401b4055a32e01bc02a919700d6019406b8c3d0142054405c8b0313ea019c8eb8de50e6e1ce41d491dd23b60084277848b01e621bc6288c091a465354a99805f0dde06549b889d880e701b48cb406f80da3182032c0d700ca019c4fa4065a32e01ac0a880d7004227d4079806f17da275408b8065026d01be245901518a101ae03780b916062a1403581a1232e549c0ce90e522b208ec0b7820b003d01be5428055232e035c4fa81af00ce30f48e08de50e760ea43a581a11a4653544ea811525764392035c05501ae27d40d780672566001c193806b187a37941d48d23034101ae4fa80d700ce4acc003832700b202e45819197150a01b400f803504c605244ec82e1012501963a6856b0101005e00b8e5480bf2aac00f405d80860fa400f4057803e092c11e882720f9006600c803a809b16340a9814325610126438815d01722ca4023c133003d0116164914d005d00ee68b82d1005d00de01b8111008e03a201bc0f7008a02ec01d80db006e0362022c045024a00ec06d806f01d2054409d84e3009203dc026806d0b060382024c03b01b603a4022812500de13cc088404580de0124088804501de00ec06d80d906ce040c6e64049808a03bc01d80db00de03a40a880f709ce48143ff880d00da09d4070404581ee2aac08e80d90076036c0a880e909ce01bc9028551100900ee022806d022200ec09d4045808a03a2023c06d008b0384249813a807700ec06c833f01d100ee07484e1007603641a7811d06ca049407b80e9030601bc45485bd0b8203bc104813304b100ee04c818301d203641a7811d06c200bc1b9806f0df6225c07785c10a2649bc36787fb0d4a0bec8ee80af0492072c16b8dff01cd00be0228135003e2e8c017806d21b500be01780791b26011c01d846d0091014e90f812323fd01260228354808f011403c8fc100da458a01dc04500762b52022c03b1c2a00bc0228079008e2ba4367404580f2011c052802f00da011408c812d25720d3c2368130808b011c017804500f206e490288050f520294024919f133d0126023802f008a01e40dc9205100a1ea49ce8d9300da11b418e843e808f00bc2498937092a138403689c8808b017c023802e807700ec035802f008a012449b806d00a644ec02f4049807600bc24c805e808f125404a403b808e01b449b803b005e1264111808a808f507c01dc04721b600ea023c06d174500ee017803b24ee1ffc4068049008e2eec0368f5b126d00ee023803b005d01260178047009200ee096806d007624da024c7071af207dc8b64047805e1a8c03c836511de43f201dc493026900be01782fb008d00be02e812b009201e49ce87a70fb200bc1d483c9078a104c5df8415099e2ed2017c12b00ba01e49ce87a70e7e1e7c8ee87a5101a015c5a181b50e12012402388b913860c9c1978067030a22bc691828b27b602a4017815b0136)))) (q (q (ReplayFast.packedGroup 4 0x5aa004c005000e003413d8009014607a40238e18801b0034005800924ea0a5c11d802d003e0cbc1a48361026608240098c17009a001ca418405271500360028fa7001a09ec0fb8fda802f001c17e8019002e00ca00dc1f30035009e00381f503ee00ca012c03702c206145c74021800e520c007801100b6480200ec007006a0aac019401b853e422a006c005000e00d415b829f1d85002600282b9004d00160068609000a0022006c005001a037400683cd000a00bc184800a801300348fa801317bd00160218223000e006c15f914b052e0b0400683cd005207243b288190ece20243b487470ec21c5c023800b001e008ca4180112716057c235855f1c0a14648a48025000a00242c184910a3a0ed407f401b803e00341e6804e8033001c0fa81f31dda209c7a64017800e0bf40fb90e1104e41d2006c00d008e010a006c01700aa00bc0918019003602ac006401b800e0a0a00cc0070efe0ae400d40178172005c00e832d000e0154091801720420a5c15f82c30ece202400c801f0cbe19e42c48bdb0042094c23781550311008600380411c521bc4025401d800e01540918017052e0afc00c802b05f609f41708325005a010c5ed80411c52012c012801d0d8601840c1808709921e9c40092050a21007602080071c52012c354809104a9) (ReplayFast.packedGroup 3 0x520c9c58031234e1da43b387651012206400c8021058a00440078013201e17f4028402180da0b3c872855b029e00e48f14019806200b4002845f00e205840c0802500a216ac384933101120214068888b013a1c7a006c23b000e0f34017800304460014006803d00320b14008887504a9006601e8005059e43942ad8d010c6d003600383cd29064e2c8d3876510321d9c40487610e2e00c42a7802f000a0034162803f0022003c309801300a217f473f900f0a8a122407f91791082418a009c007001e520c00580f70abe125c010400da34e1da43a380310a9e0f3400580050046057c1c9805101f203447028495092e)) (q (ReplayFast.packedGroup 2 0xc008865f003e082c127800d04f640840e487690f6a003c00994a317b619e4338827b0b1a162400a81970965004e00280070196012c03a8e2880230014024832c801f001c01a80411b6a4cda006c00729064e2c597804c80170024006806d005e007c32f83cd0016088c17d8005000e08ec099808d0412) (q (ReplayFast.packedGroup 1 0x1c0018005004e007400d8000800f001c001800502460112003c003000e3b540048173130a08f400b400980a6000e021800b0012088c003823b1b16) (ReplayFast.packedGroup 0 0x38003000a0004091914c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30961 : (runProg 6 (evenMask 217) (s30961,get4 s30961 0) p30961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h70 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3762,(R Z7135 u118 118),(R u1 Z3 1)⟩,⟨(R Z1044 u17 17),(R (R Z5024 u76 76) u102 102),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z1941,Z5650,Z1941,Z1941⟩,⟨(R u49 Z2932 49),Z6455,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4162 u106 106),Z7465,(R Z244 u70 70)⟩,⟨Z1265,(R Z5142 u96 96),Z1265,Z1265⟩,⟨(R Z2238 u108 108),(R (R Z5803 u102 102) u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3121 u108 108),Z6628,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z484,(R (R Z4744 u76 76) u106 106),(R (R Z7728 u94 94) u118 118),Z484⟩,⟨Z1397,(R Z5368 u96 96),Z1397,Z1397⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5992,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z6816 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4919 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1627 u24 24),(R Z5504 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u20 Z2654 20),Z6136,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3539,(R Z6970 u70 70),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R Z7296 u94 94),(R u65 Z31 65)⟩,⟨Z1075,(R (R Z5043 u76 76) u112 112),Z1075,Z1075⟩,⟨Z2029,(R Z5702 u112 112),Z2029,Z2029⟩,⟨Z2988,(R Z6500 u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z309 15),Z4294,Z7602,(R u15 Z309 15)⟩,⟨Z1294,(R Z5173 u106 106),Z1294,Z1294⟩,⟨(R u44 (R Z2267 u36 36) 44),Z5826,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3175,(R Z6711 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4790 u102 102),(R Z7766 u118 118),(R u79 Z555 79)⟩,⟨Z1413,Z5396,Z1413,Z1413⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6031 u70 70),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3326,(R Z6836 u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z753 79),(R Z4953 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1735 u36 36),(R (R Z5533 u96 96) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2744 113),Z6248,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R (R Z6999 u70 70) u118 118),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3868,(R Z7341 u118 118),(R (R Z87 u70 70) u82 82)⟩,⟨Z1142,(R Z5081 u106 106),Z1142,Z1142⟩,⟨Z2125,(R Z5730 u96 96),Z2125,Z2125⟩,⟨(R Z3017 u106 106),Z6546,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4498 u112 112),Z7643,(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,Z5315,Z1318,Z1318⟩,⟨Z2343,(R Z5850 u106 106),Z2343,Z2343⟩,⟨(R (R Z3227 u94 94) u118 118),Z6732,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4855 u96 96) u112 112),(R Z7842 u118 118),(R u15 Z630 15)⟩,⟨(R Z1495 u94 94),(R Z5424 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,(R Z6062 u70 70),Z2541,Z2541⟩,⟨Z3405,Z6862,Z3405,Z3405⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4974 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1809,Z5564,Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R Z6286 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3649,Z7058,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z139,(R Z4074 u76 76),(R Z7375 u118 118),Z139⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z5114,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨(R u44 Z2147 44),(R (R Z5749 u96 96) u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3085 44),Z6579,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4678 u112 112),(R Z7685 u118 118),(R u65 Z446 65)⟩,⟨Z1369,Z5339,Z1369,Z1369⟩,⟨Z2360,Z5872,Z2360,Z2360⟩,⟨(R u127 Z3253 127),Z6775,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R Z4894 u112 112),Z689,Z689⟩,⟨Z1513,(R (R Z5474 u102 102) u106 106),Z1513,Z1513⟩,⟨(R u49 Z2597 49),(R Z6092 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R (R Z6899 u70 70) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4995 u76 76) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1896,Z5585,Z1896,Z1896⟩,⟨(R Z2880 u40 40),(R Z6408 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3703,Z7108,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3767,Z7149,(R u1 Z9 1)⟩,⟨Z1051,(R (R Z5028 u76 76) u102 102),Z1051,Z1051⟩,⟨(R Z1946 u40 40),(R (R Z5659 u96 96) u112 112),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2947 113),Z6464,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z262,Z4186,Z7568,Z262⟩,⟨Z1274,(R Z5146 u96 96),Z1274,Z1274⟩,⟨(R u44 Z2245 44),(R (R Z5811 u102 102) u112 112),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3127 63),(R Z6667 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4748 u76 76),Z7742,(R Z506 u76 76)⟩,⟨Z1401,(R Z5382 u102 102),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6007,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),Z6820,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4939 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5512 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2681 100),Z6155,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3557,(R Z6978 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7305 u118 118),(R u1 Z37 1)⟩,⟨(R u18 Z1083 18),(R (R Z5047 u76 76) u112 112),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5717 u96 96) u102 102),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2992,(R Z6520 u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z334 79),Z4310,Z7620,(R u79 Z334 79)⟩,⟨Z1298,(R Z5177 u106 106),Z1298,Z1298⟩,⟨Z2317,(R Z5834 u112 112),Z2317,Z2317⟩,⟨Z3195,(R Z6716 u70 70),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z569 44),Z4797,Z7784,(R u44 Z569 44)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5401 u106 106),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6040 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,Z6842,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4959 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5537 u96 96),Z1765,Z1765⟩,⟨Z2764,Z6255,Z2764,Z2764⟩,⟨Z3619,(R Z7013 u70 70),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R Z7350 u94 94),(R u1 Z92 1)⟩,⟨(R Z1154 u24 24),(R Z5091 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2134 u106 106),(R (R (R Z5734 u96 96) u106 106) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6556,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4526 u96 96) u106 106),Z7649,(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5323 u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2348,(R Z5857 u112 112),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6738,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4870 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1501,Z5441,Z1501,Z1501⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6068 u70 70),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3420,Z6878,Z3420,Z3420⟩⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z4978 u76 76),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5569 u106 106),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2837 127),Z6292,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3665,(R Z7066 u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4098 u76 76),Z7394,(R Z163 u36 36)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z5125,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨(R u44 Z2151 44),(R (R Z5789 u102 102) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),Z6591,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4710 u112 112),(R Z7693 u94 94),(R u65 Z452 65)⟩,⟨Z1376,(R Z5348 u112 112),Z1376,Z1376⟩,⟨Z2364,(R Z5956 u70 70),Z2364,Z2364⟩,⟨(R u127 Z3257 127),Z6781,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z695,(R Z4906 u76 76),Z695,Z695⟩,⟨Z1517,(R Z5481 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2610 49),(R Z6098 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R (R Z6921 u70 70) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z5001 u76 76),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨Z1917,(R (R Z5599 u96 96) u102 102),Z1917,Z1917⟩,⟨(R (R Z2884 u24 24) u40 40),Z6412,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3727,(R Z7116 u118 118),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7160,(R u65 Z20 65)⟩,⟨Z1058,(R Z5034 u76 76),Z1058,Z1058⟩,⟨(R Z2001 u40 40),(R (R Z5673 u102 102) u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),Z6483,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z270,Z4262,(R Z7585 u94 94),Z270⟩,⟨Z1285,(R Z5160 u102 102),Z1285,Z1285⟩,⟨(R u44 Z2252 44),(R Z5815 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3152 127),Z6692,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4756,Z7747,(R Z510 u106 106)⟩,⟨(R u20 Z1405 20),(R (R Z5386 u102 102) u112 112),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6018,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z6826,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4944 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2695 u84 84),(R Z6163 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3578,(R (R Z6984 u70 70) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3847,Z7328,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1093 18),(R (R Z5053 u76 76) u112 112),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2095,(R (R (R Z5721 u96 96) u102 102) u112 112),Z2095,Z2095⟩,⟨Z3004,(R (R Z6528 u94 94) u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z343 79),Z4374,(R Z7632 u118 118),(R u79 Z343 79)⟩,⟨(R u18 Z1302 18),(R Z5187 u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2327,(R Z5841 u106 106),Z2327,Z2327⟩,⟨Z3199,(R Z6721 u70 70),Z3199,Z3199⟩⟩,⟨⟨(R u44 Z581 44),(R Z4819 u106 106),Z7812,(R u44 Z581 44)⟩,⟨Z1447,Z5406,Z1447,Z1447⟩,⟨(R u113 Z2532 113),(R Z6051 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,Z6847,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z764 15),(R Z4965 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1787 u36 36),(R Z5541 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2773,Z6262,Z2773,Z2773⟩,⟨Z3635,(R Z7026 u70 70),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,Z7356,(R u65 Z116 65)⟩,⟨(R u88 Z1161 88),(R Z5104 u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2139 44),(R (R Z5739 u96 96) u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3051 127),(R Z6562 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4550 u96 96),Z7663,(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5331 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2352,Z5861,Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6747,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4875 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1505,(R Z5456 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2549 49),(R Z6078 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z6886 u70 70),Z3452,Z3452⟩⟩,⟨⟨Z934,(R (R Z4984 u76 76) u106 106),Z934,Z934⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5574,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u127 Z2847 127),Z6311,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R Z7080 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4114 u76 76),Z7422,(R u1 Z201 1)⟩,⟨Z1247,Z5132,Z1247,Z1247⟩,⟨Z2156,(R Z5795 u102 102),Z2156,Z2156⟩,⟨Z3106,Z6600,Z3106,Z3106⟩⟩,⟨⟨Z471,(R Z4733 u76 76),(R Z7697 u94 94),Z471⟩,⟨Z1388,(R Z5356 u106 106),Z1388,Z1388⟩,⟨Z2368,Z5968,Z2368,Z2368⟩,⟨(R u127 Z3261 127),Z6806,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4910 u76 76) u96 96),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1525,(R Z5488 u106 106),Z1525,Z1525⟩,⟨(R u113 Z2624 113),Z6108,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3519,(R (R Z6930 u70 70) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5006 u76 76) u96 96),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1922 u102 102),(R Z5606 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6436,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3735,(R Z7120 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3813,Z7169,(R u65 Z25 65)⟩,⟨Z1070,(R (R Z5039 u76 76) u106 106),Z1070,Z1070⟩,⟨(R u104 Z2007 104),(R (R Z5689 u106 106) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2977,Z6492,Z2977,Z2977⟩⟩,⟨⟨Z300,(R Z4279 u102 102),Z7591,Z300⟩,⟨(R u18 Z1290 18),(R Z5165 u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u44 Z2261 44),(R Z5821 u106 106),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3163 127),(R Z6703 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4764 u112 112),Z7758,(R u15 Z519 15)⟩,⟨(R u20 Z1409 20),(R Z5390 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2511 49),Z6026,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,(R Z6830 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z4949 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5526,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),Z6236,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R Z6993 u70 70),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3860,Z7333,(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1100 u24 24),Z5074,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2107,(R (R Z5725 u96 96) u106 106),Z2107,Z2107⟩,⟨Z3013,Z6536,Z3013,Z3013⟩⟩,⟨⟨Z354,(R Z4407 u112 112),(R Z7639 u94 94),Z354⟩,⟨(R u18 Z1306 18),Z5191,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2338,(R Z5846 u106 106),Z2338,Z2338⟩,⟨Z3215,(R Z6727 u70 70),Z3215,Z3215⟩⟩,⟨⟨Z618,Z4825,(R Z7817 u118 118),Z618⟩,⟨Z1490,(R Z5414 u112 112),Z1490,Z1490⟩,⟨(R u113 Z2536 113),(R Z6056 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3393,Z6857,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4970 u76 76) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1796 100),(R Z5557 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2778,Z6278,Z2778,Z2778⟩,⟨Z3642,(R Z7035 u70 70),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4058 u76 76),Z7361,(R u65 Z127 65)⟩,⟨Z1181,Z5110,Z1181,Z1181⟩,⟨Z2143,(R Z5744 u96 96),Z2143,Z2143⟩,⟨(R u127 Z3062 127),Z6567,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4652 u106 106),Z7677,(R u65 Z434 65)⟩,⟨Z1362,Z5335,Z1362,Z1362⟩,⟨Z2356,(R Z5865 u112 112),Z2356,Z2356⟩,⟨(R u127 Z3249 127),Z6769,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,(R (R Z4885 u106 106) u112 112),Z671,Z671⟩,⟨Z1509,(R Z5461 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2570 113),(R Z6088 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z6893 u70 70),Z3462,Z3462⟩⟩,⟨⟨Z962,(R Z4989 u76 76),Z962,Z962⟩,⟨Z1885,(R Z5581 u112 112),Z1885,Z1885⟩,⟨Z2855,(R Z6344 u118 118),Z2855,Z2855⟩,⟨Z3686,Z7097,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R Z7441 u94 94),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),Z5137,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2230,(R (R Z5799 u102 102) u106 106),Z2230,Z2230⟩,⟨Z3115,Z6619,Z3115,Z3115⟩⟩,⟨⟨Z480,(R Z4738 u76 76),(R (R Z7710 u94 94) u118 118),Z480⟩,⟨Z1393,(R (R Z5364 u96 96) u102 102),Z1393,Z1393⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z5986 u94 94),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3265 63),Z6810,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4915 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6130,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z6942 u70 70),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z5010 u76 76) u96 96),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1931,(R Z5623 u102 102),Z1931,Z1931⟩,⟨Z2912,(R Z6450 u94 94),Z2912,Z2912⟩,⟨Z3756,Z7129,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7136,(R u1 Z4 1)⟩,⟨(R Z1045 u17 17),(R (R (R Z5025 u76 76) u102 102) u112 112),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z1942,(R (R Z5654 u96 96) u102 102),Z1942,Z1942⟩,⟨(R u113 Z2940 113),Z6456,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,Z4170,(R Z7484 u118 118),Z249⟩,⟨Z1267,(R Z5143 u96 96),Z1267,Z1267⟩,⟨(R Z2240 u108 108),(R Z5805 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3122 u108 108),Z6660,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z485,(R Z4745 u76 76),(R Z7729 u94 94),Z485⟩,⟨Z1398,(R (R Z5369 u96 96) u112 112),Z1398,Z1398⟩,⟨Z2401,Z5995,Z2401,Z2401⟩,⟨(R u63 Z3270 63),Z6817,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4920 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R Z5505 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u20 Z2665 20),Z6139,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3540,(R (R Z6971 u70 70) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3827,Z7299,(R u65 Z34 65)⟩,⟨Z1076,(R Z5044 u76 76),Z1076,Z1076⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5703 u112 112),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2989,(R Z6504 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z320 15),(R Z4298 u112 112),Z7606,(R u15 Z320 15)⟩,⟨Z1295,(R (R Z5174 u106 106) u112 112),Z1295,Z1295⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5828 u112 112),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3177,(R Z6712 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4792 u106 106),Z7767,(R u79 Z556 79)⟩,⟨(R u20 Z1414 20),(R Z5397 u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2525 113),(R Z6032 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z6837 u94 94) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4955 u76 76) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1736 u36 36),(R Z5534 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6250 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,(R Z7000 u70 70),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z7342,Z88⟩,⟨(R Z1150 u24 24),(R Z5084 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2130 u106 106),(R Z5731 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6547,Z3018,Z3018⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4502,Z7644,(R (R Z379 u24 24) u40 40)⟩,⟨Z1324,(R Z5316 u96 96),Z1324,Z1324⟩,⟨Z2344,(R Z5851 u106 106),Z2344,Z2344⟩,⟨(R (R Z3228 u94 94) u118 118),Z6735,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4857 u96 96),(R Z7849 u118 118),(R u15 Z634 15)⟩,⟨(R Z1496 u94 94),(R Z5427 u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),(R Z6063 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,Z6870,Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4975 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,(R Z5566 u106 106),Z1817,Z1817⟩,⟨(R u63 Z2824 63),(R Z6288 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3651,Z7062,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4078 u76 76) u96 96),Z7385,Z141⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z5115,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨(R u44 Z2148 44),(R Z5750 u96 96),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3086,Z6580,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),(R Z4680 u112 112),(R Z7687 u118 118),(R u65 Z447 65)⟩,⟨Z1370,Z5340,Z1370,Z1370⟩,⟨Z2361,Z5930,Z2361,Z2361⟩,⟨(R u127 Z3254 127),Z6776,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4899 u112 112),Z690,Z690⟩,⟨Z1514,(R Z5475 u102 102),Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R (R Z6094 u70 70) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R Z6900 u70 70),Z3489,Z3489⟩⟩,⟨⟨(R Z967 u84 84),(R Z4997 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,Z5586,Z1897,Z1897⟩,⟨(R Z2881 u24 24),Z6409,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3704,Z7112,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3771,(R Z7150 u118 118),(R u1 Z12 1)⟩,⟨Z1052,(R (R Z5029 u76 76) u106 106),Z1052,Z1052⟩,⟨Z1977,(R Z5660 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z6472,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z263,Z4187,Z7575,Z263⟩,⟨Z1280,(R Z5147 u96 96),Z1280,Z1280⟩,⟨(R u44 Z2246 44),(R (R Z5812 u102 102) u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3128 63),(R Z6668 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4749 u76 76),Z7744,(R (R Z507 u76 76) u106 106)⟩,⟨(R u20 Z1402 20),(R (R Z5383 u102 102) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6008,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),Z6821,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4940 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5514 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2684,Z6156,Z2684,Z2684⟩,⟨Z3559,(R Z6979 u70 70),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3831,(R Z7321 u94 94),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1084,(R Z5050 u76 76),Z1084,Z1084⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R (R Z5718 u96 96) u102 102) u106 106),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2995,(R Z6521 u94 94),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z335 79),Z4322,Z7627,(R u79 Z335 79)⟩,⟨(R u18 Z1299 18),Z5178,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2318,(R Z5838 u106 106),Z2318,Z2318⟩,⟨Z3196,(R Z6718 u70 70),Z3196,Z3196⟩⟩,⟨⟨(R u44 Z578 44),Z4799,Z7791,(R u44 Z578 44)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5402 u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2529 113),(R Z6042 u70 70),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3357,Z6844,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z761 15),(R Z4960 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1782,(R (R Z5538 u96 96) u112 112),Z1782,Z1782⟩,⟨Z2767,Z6256,Z2767,Z2767⟩,⟨Z3620,(R (R Z7014 u70 70) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R (R Z7351 u94 94) u118 118),(R u1 Z101 1)⟩,⟨(R u88 Z1156 88),(R Z5095 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R (R Z5735 u96 96) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z6558,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R (R Z4538 u96 96) u112 112),(R Z7650 u118 118),Z406⟩,⟨(R Z1337 u94 94),Z5327,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2349,(R Z5858 u112 112),Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z6742,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4872 u102 102) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1502,(R Z5443 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2546 49),(R Z6070 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z6880,Z3434,Z3434⟩⟩,⟨⟨Z917,(R Z4979 u76 76),Z917,Z917⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5570 u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2840 127),Z6300,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3668,Z7067,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4100 u76 76),(R Z7395 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R Z5127 u96 96),Z1235,Z1235⟩,⟨(R u44 Z2152 44),(R Z5790 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3093,(R Z6595 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z455,(R Z4714 u112 112),(R Z7694 u94 94),Z455⟩,⟨Z1381,Z5350,Z1381,Z1381⟩,⟨Z2365,Z5959,Z2365,Z2365⟩,⟨(R u127 Z3258 127),(R Z6782 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R Z4907 u76 76),Z704,Z704⟩,⟨Z1518,(R Z5484 u112 112),Z1518,Z1518⟩,⟨(R u113 Z2621 113),(R Z6099 u70 70),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R Z6922 u70 70),Z3496,Z3496⟩⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z1918 u102 102),(R (R Z5601 u96 96) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6416,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3729,Z7117,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7161 u118 118),(R u65 Z21 65)⟩,⟨Z1059,(R (R Z5036 u76 76) u106 106),Z1059,Z1059⟩,⟨(R Z2002 u40 40),(R (R Z5676 u102 102) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6484,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z271,Z4266,(R Z7587 u94 94),Z271⟩,⟨Z1286,(R (R Z5161 u102 102) u112 112),Z1286,Z1286⟩,⟨(R u44 Z2254 44),(R Z5816 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3153 127),(R Z6695 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4757 u96 96),Z7755,(R (R Z511 u76 76) u106 106)⟩,⟨Z1406,(R Z5387 u102 102),Z1406,Z1406⟩,⟨(R Z2478 u40 40),Z6019,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6827 u118 118),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4945 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6164 u118 118),Z2700,Z2700⟩,⟨Z3589,(R (R Z6988 u70 70) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R Z7330 u118 118),(R u1 Z42 1)⟩,⟨(R u18 Z1094 18),(R Z5054 u76 76),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2096,(R (R Z5722 u96 96) u102 102),Z2096,Z2096⟩,⟨Z3006,(R Z6531 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z344 79),(R Z4378 u96 96),(R Z7633 u94 94),(R u79 Z344 79)⟩,⟨(R u18 Z1303 18),(R Z5188 u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2328,(R Z5842 u106 106),Z2328,Z2328⟩,⟨Z3200,(R Z6722 u70 70),Z3200,Z3200⟩⟩,⟨⟨(R u44 Z583 44),(R Z4822 u112 112),(R Z7813 u118 118),(R u44 Z583 44)⟩,⟨Z1452,Z5407,Z1452,Z1452⟩,⟨(R u113 Z2533 113),(R Z6052 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,Z6848,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z765 15),(R Z4966 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1788 u36 36),(R (R Z5552 u102 102) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2775,Z6264,Z2775,Z2775⟩,⟨Z3637,(R Z7031 u70 70),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4002,Z7358,(R u65 Z117 65)⟩,⟨(R u88 Z1162 88),(R Z5106 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2140 44),(R Z5740 u96 96),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3056 127),(R Z6563 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4606 u102 102) u112 112),Z7664,(R u1 Z415 1)⟩,⟨Z1341,Z5332,Z1341,Z1341⟩,⟨Z2353,Z5862,Z2353,Z2353⟩,⟨(R u63 Z3244 63),Z6764,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4879 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1506,(R (R Z5457 u96 96) u106 106),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6079 u70 70),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3456,(R Z6889 u70 70),Z3456,Z3456⟩⟩,⟨⟨Z935,(R Z4985 u76 76),Z935,Z935⟩,⟨(R (R u100 Z1868 100) u108 108),Z5576,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u127 Z2849 127),Z6312,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3682,Z7081,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4116 u76 76),Z7424,(R u1 Z211 1)⟩,⟨Z1248,(R Z5134 u112 112),Z1248,Z1248⟩,⟨Z2189,(R (R Z5796 u102 102) u106 106),Z2189,Z2189⟩,⟨Z3108,Z6608,Z3108,Z3108⟩⟩,⟨⟨Z472,(R Z4735 u76 76),(R Z7702 u94 94),Z472⟩,⟨Z1389,(R Z5359 u112 112),Z1389,Z1389⟩,⟨Z2369,Z5980,Z2369,Z2369⟩,⟨(R u127 Z3262 127),(R Z6807 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4912 u76 76) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5490 u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6112,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z6934 u70 70),Z3521,Z3521⟩⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R (R Z5007 u76 76) u96 96),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z1923,(R Z5607 u96 96),Z1923,Z1923⟩,⟨(R u88 Z2903 88),(R Z6443 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3739,(R Z7125 u94 94),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3816,(R Z7170 u118 118),(R u65 Z26 65)⟩,⟨Z1071,(R (R Z5040 u76 76) u106 106),Z1071,Z1071⟩,⟨(R u104 Z2009 104),(R Z5692 u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2984,(R Z6494 u94 94),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z302 15),Z4282,Z7593,(R u15 Z302 15)⟩,⟨Z1291,(R Z5168 u112 112),Z1291,Z1291⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5822 u106 106),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3164 127),(R Z6704 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4766,Z7763,(R u15 Z531 15)⟩,⟨Z1410,Z5392,Z1410,Z1410⟩,⟨(R u49 Z2514 49),Z6027,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,(R Z6831 u94 94),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),(R Z4950 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5528 u112 112),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6242,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3601,(R Z6995 u70 70),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,Z7337,(R u65 Z63 65)⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),Z5076,(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨Z2108,(R Z5726 u96 96),Z2108,Z2108⟩,⟨(R Z3014 u106 106),Z6538,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z364,(R Z4426 u96 96),(R Z7640 u94 94),Z364⟩,⟨Z1307,Z5192,Z1307,Z1307⟩,⟨Z2339,(R (R Z5847 u106 106) u112 112),Z2339,Z2339⟩,⟨(R Z3224 u118 118),(R Z6728 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4838 u96 96),Z7837,(R u15 Z620 15)⟩,⟨Z1491,Z5419,Z1491,Z1491⟩,⟨(R u113 Z2537 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3394,Z6859,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z786 79),(R Z4971 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1798 100),(R Z5558 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2779,Z6280,Z2779,Z2779⟩,⟨Z3644,(R (R Z7036 u70 70) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4060 u76 76),Z7367,(R u65 Z128 65)⟩,⟨(R u88 Z1211 88),(R Z5111 u112 112),(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2144,(R Z5746 u96 96),Z2144,Z2144⟩,⟨(R u127 Z3063 127),Z6568,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4654 u106 106),Z7682,(R u65 Z437 65)⟩,⟨Z1364,(R Z5336 u112 112),Z1364,Z1364⟩,⟨Z2357,(R Z5869 u112 112),Z2357,Z2357⟩,⟨(R u127 Z3250 127),Z6770,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z678,(R Z4886 u106 106),Z678,Z678⟩,⟨Z1510,(R Z5462 u96 96),Z1510,Z1510⟩,⟨(R u113 Z2575 113),(R Z6089 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3464,(R Z6895 u70 70),Z3464,Z3464⟩⟩,⟨⟨Z963,(R Z4990 u76 76),Z963,Z963⟩,⟨Z1892,(R Z5582 u112 112),Z1892,Z1892⟩,⟨Z2859,Z6348,Z2859,Z2859⟩,⟨Z3688,Z7104,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4142,(R (R Z7442 u94 94) u118 118),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),(R (R Z5139 u96 96) u102 102),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2231,(R (R Z5800 u102 102) u106 106),Z2231,Z2231⟩,⟨(R Z3118 u108 108),Z6620,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z481,(R Z4739 u76 76),(R Z7720 u94 94),Z481⟩,⟨Z1394,(R Z5365 u96 96),Z1394,Z1394⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z5987 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3266 63),Z6812,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4916 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5495 u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3528,(R Z6943 u70 70),Z3528,Z3528⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R Z5011 u76 76) u96 96),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1932,(R Z5632 u106 106),Z1932,Z1932⟩,⟨(R u49 Z2920 49),(R Z6452 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3758,Z7131,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,Z7142,(R u1 Z5 1)⟩,⟨(R Z1046 u17 17),(R (R Z5026 u76 76) u102 102),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1943,(R (R Z5656 u96 96) u106 106),Z1943,Z1943⟩,⟨(R u113 Z2943 113),Z6460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z251,(R Z4174 u112 112),(R Z7486 u118 118),Z251⟩,⟨Z1268,(R (R Z5144 u96 96) u112 112),Z1268,Z1268⟩,⟨Z2241,(R (R Z5807 u102 102) u112 112),Z2241,Z2241⟩,⟨(R Z3123 u108 108),Z6663,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z491,(R Z4746 u76 76),(R (R Z7730 u94 94) u118 118),Z491⟩,⟨(R u20 Z1399 20),(R Z5371 u96 96),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5996,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z6818 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4937 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,Z5509,Z1629,Z1629⟩,⟨(R Z2668 u36 36),Z6140,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3542,(R Z6972 u70 70),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z7303,Z35⟩,⟨(R u18 Z1081 18),(R Z5045 u76 76),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5704 u112 112),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2990,(R Z6512 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z328 79),(R Z4300 u112 112),Z7609,(R u79 Z328 79)⟩,⟨(R u18 Z1296 18),(R Z5175 u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2295,(R Z5832 u112 112),Z2295,Z2295⟩,⟨Z3186,(R Z6713 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),Z4793,(R Z7768 u118 118),(R u79 Z557 79)⟩,⟨Z1424,(R (R Z5399 u106 106) u112 112),Z1424,Z1424⟩,⟨(R u113 Z2526 113),(R Z6038 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R Z6838 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z758,(R (R Z4957 u76 76) u102 102),Z758,Z758⟩,⟨Z1737,(R (R Z5535 u96 96) u106 106),Z1737,Z1737⟩,⟨(R Z2750 u118 118),(R Z6252 u94 94),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3617,(R Z7006 u70 70),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R Z7343 u94 94),(R u1 Z90 1)⟩,⟨(R Z1151 u24 24),Z5086,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5732 u96 96) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6548,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4510,Z7646,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1330,(R Z5320 u106 106),Z1330,Z1330⟩,⟨Z2345,(R Z5852 u106 106),Z2345,Z2345⟩,⟨(R (R Z3229 u94 94) u118 118),Z6736,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4858 u96 96),Z7850,(R u79 Z645 79)⟩,⟨(R Z1497 u94 94),Z5429,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6064 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3417,(R Z6872 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R u20 (R u18 Z875 18) 20),(R Z4976 u76 76),(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5567 u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2826 63),Z6290,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7064,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4086 u76 76) u102 102),Z7387,Z146⟩,⟨(R u88 (R Z1231 u84 84) 88),(R Z5116 u96 96),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R u44 Z2149 44),(R Z5751 u96 96),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3087 44),Z6587,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z449 65),Z4686,(R Z7689 u94 94),(R u65 Z449 65)⟩,⟨Z1371,(R Z5341 u96 96),Z1371,Z1371⟩,⟨Z2362,(R Z5954 u70 70),Z2362,Z2362⟩,⟨(R u127 Z3255 127),(R Z6777 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,(R Z4900 u112 112),Z691,Z691⟩,⟨Z1515,(R (R Z5477 u102 102) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2606 49),(R (R Z6095 u70 70) u118 118),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3491,(R Z6917 u70 70),Z3491,Z3491⟩⟩,⟨⟨Z969,(R (R Z4998 u76 76) u112 112),Z969,Z969⟩,⟨Z1911,(R Z5587 u96 96),Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),Z6410,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3706,Z7114,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3773,Z7151,(R (R u1 Z18 1) u17 17)⟩,⟨Z1053,(R Z5030 u76 76),Z1053,Z1053⟩,⟨Z1990,(R Z5661 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6480,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z267,Z4254,Z7577,Z267⟩,⟨Z1282,(R (R Z5158 u102 102) u106 106),Z1282,Z1282⟩,⟨(R u44 Z2248 44),(R (R Z5813 u102 102) u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4750 u76 76),Z7745,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1403 20),(R Z5384 u102 102),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6015,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),Z6823,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4941 u76 76) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5515,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2687 100),Z6159,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3560,(R (R Z6980 u70 70) u118 118),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3832,Z7322,(R u1 Z39 1)⟩,⟨Z1085,(R (R Z5051 u76 76) u112 112),Z1085,Z1085⟩,⟨Z2083,(R (R Z5719 u96 96) u102 102),Z2083,Z2083⟩,⟨Z2998,(R Z6524 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z340 79),(R Z4326 u96 96),Z7629,(R u79 Z340 79)⟩,⟨Z1300,(R Z5179 u112 112),Z1300,Z1300⟩,⟨Z2319,(R (R Z5839 u106 106) u112 112),Z2319,Z2319⟩,⟨Z3197,(R Z6719 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4806 u106 106),Z7795,Z579⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5404 u112 112),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6043 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z6845,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4962 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R Z5539 u96 96),Z1783,Z1783⟩,⟨Z2768,Z6258,Z2768,Z2768⟩,⟨Z3632,(R Z7015 u70 70),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R Z7352 u94 94),(R u1 Z104 1)⟩,⟨(R u88 Z1158 88),Z5102,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2137 44),(R (R Z5736 u96 96) u106 106),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3049 127),Z6559,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4539 u96 96) u112 112),Z7651,(R u1 Z408 1)⟩,⟨(R Z1338 u82 82),Z5328,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2350,(R Z5859 u112 112),Z2350,Z2350⟩,⟨(R u63 Z3239 63),Z6744,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4873 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1503,(R Z5447 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z6071 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,(R Z6881 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z4980 u76 76) u96 96),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5571 u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2841 127),(R Z6308 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3670,Z7070,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4106 u76 76) u112 112),Z7396,Z194⟩,⟨Z1236,(R Z5129 u102 102),Z1236,Z1236⟩,⟨Z2153,(R Z5791 u102 102),Z2153,Z2153⟩,⟨Z3099,(R Z6596 u118 118),Z3099,Z3099⟩⟩,⟨⟨Z459,(R Z4716 u112 112),(R (R Z7695 u94 94) u118 118),Z459⟩,⟨Z1382,(R Z5352 u96 96),Z1382,Z1382⟩,⟨Z2366,Z5960,Z2366,Z2366⟩,⟨(R u127 Z3259 127),Z6790,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R Z4908 u76 76),Z710,Z710⟩,⟨Z1519,Z5486,Z1519,Z1519⟩,⟨(R u113 Z2622 113),(R Z6100 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,(R Z6924 u70 70),Z3510,Z3510⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z5004 u76 76) u96 96),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1919 u102 102),(R (R Z5604 u96 96) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u104 Z2891 104),Z6420,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3730,(R Z7118 u94 94),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7162,(R u65 Z22 65)⟩,⟨Z1064,(R (R Z5037 u76 76) u106 106),Z1064,Z1064⟩,⟨(R u104 Z2004 104),(R Z5678 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2961,(R Z6486 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z272,(R Z4270 u96 96),Z7588,Z272⟩,⟨Z1287,(R Z5163 u102 102),Z1287,Z1287⟩,⟨(R u44 Z2255 44),(R Z5817 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3154 127),(R Z6696 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4759 u102 102),Z7756,Z512⟩,⟨Z1407,(R Z5388 u102 102),Z1407,Z1407⟩,⟨(R u49 Z2509 49),(R Z6023 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,Z6828,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z747 79),(R Z4946 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5523 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2706 49),Z6166,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3591,(R (R Z6989 u70 70) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3849,Z7331,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1095 18),(R Z5055 u76 76),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2104,(R (R Z5723 u96 96) u102 102),Z2104,Z2104⟩,⟨Z3009,(R Z6532 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z346 79),(R Z4394 u106 106),(R Z7634 u94 94),(R u79 Z346 79)⟩,⟨Z1304,(R Z5189 u112 112),Z1304,Z1304⟩,⟨Z2329,(R (R Z5843 u106 106) u112 112),Z2329,Z2329⟩,⟨Z3201,(R Z6723 u70 70),Z3201,Z3201⟩⟩,⟨⟨(R u44 Z585 44),Z4823,(R Z7815 u118 118),(R u44 Z585 44)⟩,⟨Z1470,(R Z5412 u112 112),Z1470,Z1470⟩,⟨(R u113 Z2534 113),(R Z6054 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z6852,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),(R Z4967 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5555 u102 102) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2776,Z6270,Z2776,Z2776⟩,⟨Z3639,(R (R Z7032 u70 70) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u102 102),Z7359,(R u65 Z118 65)⟩,⟨Z1168,(R Z5108 u106 106),Z1168,Z1168⟩,⟨Z2141,(R Z5742 u96 96),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6564 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4610 u102 102),(R Z7665 u118 118),(R u1 Z426 1)⟩,⟨Z1343,(R Z5333 u106 106),Z1343,Z1343⟩,⟨Z2354,(R Z5863 u112 112),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z6767,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4883 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1507,(R Z5458 u96 96),Z1507,Z1507⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6080 u70 70),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3458,(R (R Z6890 u70 70) u94 94),Z3458,Z3458⟩⟩,⟨⟨Z960,(R (R Z4987 u76 76) u112 112),Z960,Z960⟩,⟨Z1871,(R Z5577 u112 112),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z6316,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3683,Z7095,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4126,Z7431,(R u1 Z213 1)⟩,⟨(R Z1256 u17 17),Z5135,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u44 Z2191 44),(R (R Z5797 u102 102) u106 106),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3110,Z6616,Z3110,Z3110⟩⟩,⟨⟨Z475,(R Z4736 u76 76),(R Z7708 u94 94),Z475⟩,⟨Z1390,Z5361,Z1390,Z1390⟩,⟨Z2371,Z5982,Z2371,Z2371⟩,⟨(R u127 Z3263 127),Z6808,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4913 u76 76),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5491 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6124,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3522,(R (R Z6935 u70 70) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u20 (R u18 Z985 18) 20),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨Z1929,(R (R Z5618 u102 102) u106 106),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6444 u118 118),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3745,(R (R Z7126 u94 94) u118 118),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,Z7171,(R u65 Z28 65)⟩,⟨Z1072,(R (R Z5041 u76 76) u106 106),Z1072,Z1072⟩,⟨(R u104 Z2010 104),(R Z5694 u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2986,(R Z6495 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z305 15),(R Z4286 u106 106),Z7594,(R u15 Z305 15)⟩,⟨Z1292,Z5170,Z1292,Z1292⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5823,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3165 127),Z6707,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4767,(R Z7764 u118 118),(R u79 Z550 79)⟩,⟨(R u20 Z1411 20),(R Z5393 u112 112),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2515 49),Z6028,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,(R Z6833 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),(R Z4951 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1733 u36 36),Z5529,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2739 113),Z6244,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z6997 u70 70),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,Z7339,(R u65 Z65 65)⟩,⟨Z1129,(R Z5077 u96 96),Z1129,Z1129⟩,⟨Z2109,(R (R Z5728 u96 96) u112 112),Z2109,Z2109⟩,⟨(R Z3015 u106 106),Z6539,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4470 u96 96),(R (R Z7641 u94 94) u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1308 18),Z5313,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2341,(R (R Z5848 u106 106) u112 112),Z2341,Z2341⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6729 u70 70) u118 118),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4848,Z7839,(R u15 Z621 15)⟩,⟨Z1492,(R Z5420 u96 96),Z1492,Z1492⟩,⟨(R u113 Z2538 113),(R (R Z6059 u70 70) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3395,Z6860,Z3395,Z3395⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4972 u76 76) u106 106),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1799 100),(R Z5559 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2806,Z6282,Z2806,Z2806⟩,⟨Z3645,Z7056,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4066 u76 76),Z7371,(R u65 Z129 65)⟩,⟨(R u88 Z1212 88),Z5112,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2145,(R (R Z5747 u96 96) u112 112),Z2145,Z2145⟩,⟨Z3068,Z6571,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4660 u106 106) u112 112),(R Z7683 u118 118),(R u65 Z440 65)⟩,⟨Z1366,Z5337,Z1366,Z1366⟩,⟨Z2358,(R Z5870 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3251 127),Z6771,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,(R Z4890 u112 112),Z682,Z682⟩,⟨Z1511,(R Z5463 u96 96),Z1511,Z1511⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6090 u70 70),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3465,(R Z6897 u70 70),Z3465,Z3465⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4991 u76 76) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1893,(R Z5583 u112 112),Z1893,Z1893⟩,⟨Z2860,Z6402,Z2860,Z2860⟩,⟨Z3697,Z7106,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4146 u96 96),Z7450,(R u65 Z238 65)⟩,⟨Z1262,(R Z5140 u96 96),Z1262,Z1262⟩,⟨(R Z2236 u108 108),(R (R Z5801 u102 102) u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3119,(R Z6623 u118 118),Z3119,Z3119⟩⟩,⟨⟨Z482,(R (R Z4740 u76 76) u96 96),(R Z7722 u94 94),Z482⟩,⟨Z1395,(R (R Z5366 u96 96) u106 106),Z1395,Z1395⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5988 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3267 63),Z6814,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4917 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5497,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3536,(R (R Z6944 u70 70) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z1023,(R (R (R Z5022 u76 76) u102 102) u106 106),Z1023,Z1023⟩,⟨Z1933,(R (R Z5634 u106 106) u112 112),Z1933,Z1933⟩,⟨(R u49 Z2921 49),Z6453,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3759,Z7133,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,Z7146,(R u1 Z8 1)⟩,⟨(R Z1048 u17 17),(R (R Z5027 u76 76) u102 102),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z1944,(R Z5657 u96 96),Z1944,Z1944⟩,⟨(R u113 Z2946 113),Z6462,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z261,Z4178,(R Z7567 u94 94),Z261⟩,⟨Z1273,(R Z5145 u96 96),Z1273,Z1273⟩,⟨(R u44 Z2243 44),(R Z5810 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3124,Z6664,Z3124,Z3124⟩⟩,⟨⟨Z502,(R (R Z4747 u76 76) u112 112),(R Z7731 u94 94),Z502⟩,⟨Z1400,(R Z5372 u96 96),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5999,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),Z6819,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4938 u76 76),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1630 u24 24),(R Z5510 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2678,Z6148,Z2678,Z2678⟩,⟨Z3553,(R Z6974 u70 70),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,Z7304,(R u1 Z36 1)⟩,⟨(R u18 Z1082 18),(R Z5046 u76 76),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u104 Z2066 104),Z5706,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2991,(R Z6519 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z331 79),Z4302,Z7611,(R u79 Z331 79)⟩,⟨(R u18 Z1297 18),(R Z5176 u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2300,(R Z5833 u112 112),Z2300,Z2300⟩,⟨Z3194,(R Z6715 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),(R Z4795 u112 112),Z7773,(R Z562 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5400 u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2527 113),(R Z6039 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,Z6840,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z759 15),(R Z4958 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5536 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2755,Z6254,Z2755,Z2755⟩,⟨Z3618,(R Z7012 u70 70),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R Z7349 u94 94),(R u1 Z91 1)⟩,⟨(R Z1153 u24 24),Z5087,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2133 u106 106),(R (R Z5733 u96 96) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),Z6555,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4518 u96 96) u102 102),Z7648,(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5321,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2347,(R Z5853 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z6737 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4869 u102 102) u106 106),(R Z7852 u118 118),(R u79 Z646 79)⟩,⟨Z1499,(R Z5432 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z6067 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3418,Z6873,Z3418,Z3418⟩⟩,⟨⟨(R u20 (R u18 Z877 18) 20),(R Z4977 u76 76),(R u20 (R u18 Z877 18) 20),(R u20 (R u18 Z877 18) 20)⟩,⟨(R u100 Z1848 100),(R (R Z5568 u106 106) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2834 127),Z6291,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3663,Z7065,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4096 u76 76) u106 106),Z7392,(R u20 Z158 20)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5120 u106 106),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u44 Z2150 44),(R Z5752 u96 96),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3088 44),Z6588,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4698,(R Z7691 u94 94),(R u65 Z450 65)⟩,⟨Z1375,Z5346,Z1375,Z1375⟩,⟨Z2363,(R Z5955 u70 70),Z2363,Z2363⟩,⟨(R u127 Z3256 127),Z6778,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z694,(R Z4905 u76 76),Z694,Z694⟩,⟨Z1516,(R Z5478 u102 102),Z1516,Z1516⟩,⟨(R u49 Z2608 49),(R (R Z6096 u70 70) u118 118),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3493,(R Z6920 u70 70),Z3493,Z3493⟩⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R Z5000 u76 76),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z1912,Z5597,Z1912,Z1912⟩,⟨(R (R Z2883 u24 24) u40 40),Z6411,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3725,Z7115,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7159,(R u65 Z19 65)⟩,⟨Z1057,(R (R Z5032 u76 76) u112 112),Z1057,Z1057⟩,⟨(R Z1998 u40 40),(R Z5662 u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2955 113),Z6482,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z268,Z4258,(R Z7578 u94 94),Z268⟩,⟨Z1283,(R Z5159 u102 102),Z1283,Z1283⟩,⟨(R u44 Z2249 44),(R Z5814 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3151 127),Z6691,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4754,(R Z7746 u118 118),(R (R Z509 u76 76) u106 106)⟩,⟨Z1404,(R Z5385 u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),Z6825,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4943 u76 76) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5517 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2690 100),Z6160,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3575,(R (R Z6982 u70 70) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3842,Z7324,(R u1 Z40 1)⟩,⟨Z1086,(R (R Z5052 u76 76) u112 112),Z1086,Z1086⟩,⟨Z2084,(R (R Z5720 u96 96) u102 102),Z2084,Z2084⟩,⟨Z3002,(R (R Z6527 u94 94) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z341 79),Z4366,Z7631,(R u79 Z341 79)⟩,⟨Z1301,(R Z5183 u112 112),Z1301,Z1301⟩,⟨Z2326,(R Z5840 u106 106),Z2326,Z2326⟩,⟨Z3198,(R (R Z6720 u70 70) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u44 Z580 44),Z4814,Z7805,(R u44 Z580 44)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5405,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2531 113),(R Z6050 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z6846 u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z763 15),(R Z4964 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1786 u36 36),(R Z5540 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2769,Z6260,Z2769,Z2769⟩,⟨Z3633,(R Z7024 u70 70),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,Z7354,(R u65 Z115 65)⟩,⟨(R u88 Z1159 88),Z5103,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2138 44),(R (R Z5737 u96 96) u106 106),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3050 127),Z6560,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4542 u96 96),Z7657,(R u1 Z411 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5329 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2351,Z5860,Z2351,Z2351⟩,⟨(R u63 Z3240 63),Z6745,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4874 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1504,(R (R Z5455 u96 96) u102 102),Z1504,Z1504⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6072 u70 70),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3437,Z6882,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4982 u76 76) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5573 u112 112),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u127 Z2846 127),Z6310,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3677,(R Z7071 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4108 u76 76) u112 112),Z7413,(R u1 Z200 1)⟩,⟨Z1242,(R Z5131 u106 106),Z1242,Z1242⟩,⟨Z2155,(R (R Z5792 u102 102) u112 112),Z2155,Z2155⟩,⟨Z3101,Z6599,Z3101,Z3101⟩⟩,⟨⟨Z470,Z4726,(R Z7696 u94 94),Z470⟩,⟨Z1387,(R Z5354 u102 102),Z1387,Z1387⟩,⟨Z2367,Z5966,Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R Z6791 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4909 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1520,Z5487,Z1520,Z1520⟩,⟨(R u113 Z2623 113),Z6106,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R Z6929 u70 70),Z3517,Z3517⟩⟩,⟨⟨(R u20 Z979 20),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z1920 u102 102),(R Z5605 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u88 Z2892 88),Z6428,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3733,(R Z7119 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R Z7168 u118 118),(R u65 Z24 65)⟩,⟨Z1065,(R (R (R Z5038 u76 76) u106 106) u112 112),Z1065,Z1065⟩,⟨(R u104 Z2006 104),(R Z5679 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R Z6488 u118 118),Z2965,Z2965⟩⟩,⟨⟨Z273,(R Z4278 u102 102),Z7589,Z273⟩,⟨Z1288,(R Z5164 u102 102),Z1288,Z1288⟩,⟨(R u44 Z2258 44),(R (R Z5819 u106 106) u112 112),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3162 127),Z6700,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4761 u106 106),(R Z7757 u118 118),(R u15 Z518 15)⟩,⟨(R u20 Z1408 20),(R Z5389 u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2510 49),(R Z6024 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z6829 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4948 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5525 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2707 49),Z6168,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R (R (R Z6990 u70 70) u94 94) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7332 u94 94),(R u1 Z44 1)⟩,⟨Z1096,(R Z5056 u76 76),Z1096,Z1096⟩,⟨Z2105,(R (R Z5724 u96 96) u102 102),Z2105,Z2105⟩,⟨(R Z3012 u106 106),Z6535,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z353,(R Z4406 u112 112),(R Z7637 u94 94),Z353⟩,⟨(R u18 Z1305 18),Z5190,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2330,(R Z5845 u106 106),Z2330,Z2330⟩,⟨Z3209,(R Z6725 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z586,Z4824,Z7816,Z586⟩,⟨Z1471,(R Z5413 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z6055 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3392,Z6853,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4968 u76 76) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1791,(R Z5556 u102 102),Z1791,Z1791⟩,⟨Z2777,Z6272,Z2777,Z2777⟩,⟨Z3641,(R (R Z7034 u70 70) u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4034 u112 112),(R Z7360 u118 118),(R u65 Z126 65)⟩,⟨Z1174,Z5109,Z1174,Z1174⟩,⟨Z2142,(R (R Z5743 u96 96) u112 112),Z2142,Z2142⟩,⟨(R u127 Z3061 127),Z6566,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z429,(R Z4634 u112 112),Z7674,Z429⟩,⟨Z1350,Z5334,Z1350,Z1350⟩,⟨Z2355,(R Z5864 u112 112),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z6768 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4884 u106 106),Z669,Z669⟩,⟨Z1508,(R (R Z5460 u96 96) u112 112),Z1508,Z1508⟩,⟨(R u113 Z2569 113),(R Z6087 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R Z6891 u70 70),Z3460,Z3460⟩⟩,⟨⟨Z961,(R Z4988 u76 76),Z961,Z961⟩,⟨Z1873,Z5579,Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z6336,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3684,(R Z7096 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4134,(R Z7432 u118 118),(R u65 Z232 65)⟩,⟨(R Z1257 u17 17),Z5136,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R u44 Z2198 44),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3112,Z6618,Z3112,Z3112⟩⟩,⟨⟨Z478,(R Z4737 u76 76),(R Z7709 u94 94),Z478⟩,⟨Z1392,Z5362,Z1392,Z1392⟩,⟨Z2384,Z5984,Z2384,Z2384⟩,⟨Z3264,Z6809,Z3264,Z3264⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4914 u76 76) u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5492 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),(R Z6128 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z6936 u70 70),Z3524,Z3524⟩⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R (R Z5009 u76 76) u96 96),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨Z1930,(R (R Z5621 u102 102) u112 112),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6448,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3746,(R Z7127 u94 94),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7172 u118 118),(R u65 Z29 65)⟩,⟨Z1074,(R Z5042 u76 76),Z1074,Z1074⟩,⟨(R u104 Z2013 104),(R Z5698 u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2987,(R Z6496 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z308 15),Z4290,Z7596,(R u15 Z308 15)⟩,⟨(R u18 Z1293 18),(R Z5172 u106 106),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z5824 u112 112),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3166 127),Z6708,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u96 96),Z7765,(R u79 Z551 79)⟩,⟨(R u20 Z1412 20),Z5395,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2518 49),(R Z6030 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,(R Z6835 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z752 79),(R Z4952 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1734 u36 36),Z5531,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2743 113),Z6246,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z6998 u70 70),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7340,(R u65 Z70 65)⟩,⟨Z1141,(R Z5079 u102 102),Z1141,Z1141⟩,⟨Z2121,(R Z5729 u96 96),Z2121,Z2121⟩,⟨(R Z3016 u106 106),Z6540,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4478 u102 102),(R Z7642 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z5314,Z1317,Z1317⟩,⟨Z2342,(R (R Z5849 u106 106) u112 112),Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R Z6730 u70 70),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4852 u96 96) u106 106),Z7841,(R u15 Z622 15)⟩,⟨(R Z1494 u94 94),(R Z5422 u102 102),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),(R (R Z6060 u70 70) u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R Z6861 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4973 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1800 100),(R Z5562 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2814 63),Z6283,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3647,(R Z7057 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4067 u76 76),Z7374,(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),Z5113,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2146,(R (R Z5748 u96 96) u112 112),Z2146,Z2146⟩,⟨Z3071,Z6572,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z441 65),(R Z4668 u106 106),Z7684,(R u65 Z441 65)⟩,⟨Z1367,Z5338,Z1367,Z1367⟩,⟨Z2359,(R Z5871 u112 112),Z2359,Z2359⟩,⟨(R u127 Z3252 127),Z6773,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,Z4892,Z688,Z688⟩,⟨Z1512,(R Z5473 u102 102),Z1512,Z1512⟩,⟨Z2594,(R Z6091 u70 70),Z2594,Z2594⟩,⟨Z3467,(R Z6898 u70 70),Z3467,Z3467⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z4993 u76 76) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1894,Z5584,Z1894,Z1894⟩,⟨Z2870,Z6404,Z2870,Z2870⟩,⟨Z3699,(R Z7107 u94 94),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R Z7451 u118 118),(R u65 Z239 65)⟩,⟨Z1264,(R (R Z5141 u96 96) u106 106),Z1264,Z1264⟩,⟨(R Z2237 u108 108),(R Z5802 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3120 u108 108),(R Z6624 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z483,(R (R Z4742 u76 76) u102 102),(R Z7727 u94 94),Z483⟩,⟨(R u20 Z1396 20),(R Z5367 u96 96),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5991,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),Z6815,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4918 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5503 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,Z6135,Z2647,Z2647⟩,⟨Z3538,(R Z6968 u70 70),Z3538,Z3538⟩⟩,⟨⟨Z1025,(R (R Z5023 u76 76) u102 102),Z1025,Z1025⟩,⟨Z1934,(R Z5648 u112 112),Z1934,Z1934⟩,⟨(R u49 Z2927 49),Z6454,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3761,Z7134,Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30961 ok30961)
