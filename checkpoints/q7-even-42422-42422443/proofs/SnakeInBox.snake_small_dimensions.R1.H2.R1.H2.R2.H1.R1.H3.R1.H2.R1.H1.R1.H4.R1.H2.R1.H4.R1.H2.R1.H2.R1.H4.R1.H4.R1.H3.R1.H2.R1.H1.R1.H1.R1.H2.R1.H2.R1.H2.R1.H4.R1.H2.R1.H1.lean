import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s35652 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 747678904554389524) (lf 90117)) (node (lf 26940786647049) (lf 7822257235954015617040) (lf 7674728343549600366652) (lf 26940786647049)) (node (lf 51132727140365) (lf 1135002771931398190) (lf 51132727140365) (lf 51132727140365)) (node (lf 7315742763) (lf 129755190755376) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 837759150552727568) (lf 9002947938064399990804) (lf 11476787339)) (node (lf 1089973376620322978) (lf 963870381587218456) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 133605361361107) (lf 981901273039798348) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443547861) (lf 1062960575552520266) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161240211) (lf 92369916100648) (lf 801731996492890150) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 954863182198259740) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794709) (lf 134153237331976) (lf 794709) (lf 794709)) (node (lf 1056891) (lf 828753594659684360) (lf 1056891) (lf 1056891))) (node (node (lf 1319055) (lf 1008922875703066708) (lf 1098992666072973360) (lf 1319055)) (node (lf 1613893) (lf 7896071247040891846696) (lf 1613893) (lf 1613893)) (node (lf 1827035) (lf 93464864047140) (lf 1827035) (lf 1827035)) (node (lf 3522845) (lf 1099008059235991560) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597579) (lf 3375457) (lf 6789167512429386874900) (lf 1597579)) (node (lf 15772115115) (lf 1134986279256686608) (lf 8707755023276515573828) (lf 15772115115)) (node (lf 131405666967751) (lf 8265123229802647207990) (lf 131405666967751) (lf 131405666967751)) (node (lf 13429734148749317144652) (lf 1099000916571226162) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 79174300680324) (lf 107212048302096) (lf 103358119936036) (lf 79174300680324)) (node (lf 7852236857) (lf 1008911876090232856) (lf 7852236857) (lf 7852236857)) (node (lf 64327672045651) (lf 954876378217087054) (lf 64327672045651) (lf 64327672045651)) (node (lf 2105589) (lf 1062970465587028060) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 1135002774548742190) (lf 846770192460939306) (lf 1237015)) (node (lf 9224227824150619963546) (lf 117653516156956) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 882782499154460684) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056431) (lf 120952453464072) (lf 2056431) (lf 2056431))) (node (node (lf 4362346525) (lf 783705503086870544) (lf 7453367409167124955186) (lf 4362346525)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 942187) (lf 111063492804644) (lf 942187) (lf 942187)) (node (lf 3506473) (lf 909804095509135372) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 8707664924895688933396) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 100059182235672) (lf 7674755370644922777670) (lf 91277957943850287122169870)) (node (lf 6510223439) (lf 954868679756578880) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 990895278490615868) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7600842263877932630150) (lf 117660831105048) (lf 1062947375842476068) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1135023662652096536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 9298167937122211463254) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250171) (lf 990868890009567240) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 927848738104918074) (lf 828760191729549360) (lf 1946378259)) (node (lf 16980123837) (lf 1008926169741606940) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605909) (lf 1099000914021089292) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050849) (lf 936849882931986440) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 927820693310242832) (lf 9002956961756329164850) (lf 1368227)) (node (lf 663561) (lf 819750797209681966) (lf 663561) (lf 663561)) (node (lf 8929278100447367282850) (lf 860288695038050342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506487) (lf 8117369110137863028748) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1677795333) (lf 3473789) (lf 8707709960891962720276) (lf 1677795333)) (node (lf 35737416572945) (lf 963862685005709336) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085573265) (lf 8043744292016778559552) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880275) (lf 1062972120760156228) (lf 16577880275) (lf 16577880275))) (node (node (lf 114358941237388) (lf 10939367452) (lf 909834881834975268) (lf 114358941237388)) (node (lf 3825655849) (lf 954855485616750620) (lf 3825655849) (lf 3825655849)) (node (lf 5839151175) (lf 101161445556232) (lf 5839151175) (lf 5839151175)) (node (lf 141304224719085) (lf 1098959680723648520) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569869) (lf 113262784528460) (lf 909830483788398640) (lf 51131384569869)) (node (lf 96718788228421268019740704) (lf 819747496258879528) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 105180088500219139439820828) (lf 882810540257738772) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244301) (lf 1062957271447273480) (lf 3244301) (lf 3244301))) (node (node (lf 127005875314855) (lf 6715398548333900709904) (lf 9002893914660080746552) (lf 127005875314855)) (node (lf 1053962173196812426) (lf 981880382318805038) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 6912794663) (lf 101161445556272) (lf 6912794663) (lf 6912794663)) (node (lf 3227973) (lf 7748515293456293724172) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 846758097832935444) (lf 77978150488493595035746308)) (node (lf 10920724719606218145800) (lf 7822284257551779889168) (lf 7674737350748855124028) (lf 10920724719606218145800)) (node (lf 59928551661581) (lf 8265006136212335362102) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 828760194346844210) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 107212048007184) (lf 9003001981259928535060) (lf 13624500363)) (node (lf 4094107699) (lf 864793387331960856) (lf 4094107699) (lf 4094107699)) (node (lf 133605092909203) (lf 981902372551442508) (lf 133605092909203) (lf 133605092909203)) (node (lf 2023667) (lf 1099000918181838922) (lf 2023667) (lf 2023667))) (node (node (lf 1677893651) (lf 92369916395560) (lf 936839987327270950) (lf 1677893651)) (node (lf 103916399648939) (lf 954865381221548060) (lf 103916399648939) (lf 103916399648939)) (node (lf 1549291054145634328) (lf 105012755988492) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1007735) (lf 936839987327189000) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 1098999263142838320) (lf 1269903)) (node (lf 125358554259650) (lf 9298023796645367906344) (lf 125358554259650) (lf 125358554259650)) (node (lf 106390194929471084095471648) (lf 122607492284452) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490079) (lf 6789068428839538032652) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1089541) (lf 3514795) (lf 882786895388868628) (lf 1089541)) (node (lf 15906349227) (lf 7896161305839299887120) (lf 8117477227315245695044) (lf 15906349227)) (node (lf 131405532717199) (lf 7822284280641524072506) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554371817700) (lf 909832140437930040) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 95668450738200) (lf 114354578391076) (lf 3154255887)) (node (lf 4093943829) (lf 116553870311448) (lf 4093943829) (lf 4093943829)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753999134904) (lf 1099000919389798492) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 12282159251) (lf 107214598144054) (lf 6936777505910978658346) (lf 12282159251)) (node (lf 35738222026781) (lf 138546787221532) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855771) (lf 909832137485139980) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 846774590507466760) (lf 2023647) (lf 2023647))) (node (node (lf 6509830169) (lf 79169937670160) (lf 8707746006181656166450) (lf 6509830169)) (node (lf 1035941177349128326) (lf 9298113868637915480104) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990885) (lf 115461539381284) (lf 1990885) (lf 1990885)) (node (lf 3309867) (lf 1098955282677268492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 7305739396888977145876) (lf 1543577607)) (node (lf 131403384971407) (lf 116553869918232) (lf 9003002008747719229510) (lf 131403384971407)) (node (lf 53331750412305) (lf 105560633081920) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991998988336) (lf 891820484734795844) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175837705) (lf 10939662360) (lf 891813885987192868) (lf 26939175837705)) (node (lf 135802102669491) (lf 1008926169741606936) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 105012755791880) (lf 134704470319253) (lf 134704470319253)) (node (lf 68727329366109) (lf 747678904554258440) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627475) (lf 1135014320964337722) (lf 990889780730806320) (lf 12550627475)) (node (lf 516151) (lf 1135030259721961500) (lf 516151) (lf 516151)) (node (lf 68725718605853) (lf 860278798225293332) (lf 68725718605853) (lf 68725718605853)) (node (lf 17248821441) (lf 882808885621522440) (lf 17248821441) (lf 17248821441))) (node (node (lf 1368103) (lf 1134986279256293392) (lf 7305757431078695960632) (lf 1368103)) (node (lf 50032947060747) (lf 8264979110216524578862) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315693605) (lf 93464864096298) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 7453313345080875483148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2751668233) (lf 3383707) (lf 7674728321559367811092) (lf 2751668233)) (node (lf 11215908654132681310224) (lf 1134999473395925016) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 123159329751184) (lf 8265123235300205346880) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 990900776048754758) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 113262784528412) (lf 1098986069003108388) (lf 1204243)) (node (lf 4362543129) (lf 92366493253660) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 107758515421192) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 97859890610184) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280076) (lf 10939662412) (lf 1098981670956531760) (lf 85837127663781805736280076)) (node (lf 1153027620231151800) (lf 819747498674798632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103322218709) (lf 1004411578487455764) (lf 139103322218709) (lf 139103322218709)) (node (lf 3408145) (lf 1062958370958917640) (lf 3408145) (lf 3408145))) (node (node (lf 8486322024707362447522) (lf 7822203192758487072784) (lf 8117477220718175928376) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 7822347324439237607470) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892519) (lf 107764957872176) (lf 1892519) (lf 1892519)) (node (lf 3162439) (lf 7674737324360576057356) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 936830091722522644) (lf 1335429)) (node (lf 10994520702000933650442) (lf 864770300809052176) (lf 8117477222917199183932) (lf 10994520702000933650442)) (node (lf 1695823) (lf 963870381587398710) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 1004410480989077554) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 954870333050617872) (lf 882796790993436708) (lf 15944059559941)) (node (lf 4094058533) (lf 1008908577555300376) (lf 4094058533) (lf 4094058533)) (node (lf 8929206032956583854226) (lf 1008926169741606988) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 1004423677142073424) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704458261) (lf 864786796906020910) (lf 7231925408891845099558) (lf 5704458261)) (node (lf 138001394393243) (lf 105558217064476) (lf 138001394393243) (lf 138001394393243)) (node (lf 51133398212635) (lf 105012756086796) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 1098971775351734280) (lf 909407) (lf 909407))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 7305739413381651562546) (lf 1564823)) (node (lf 1026937276495052932) (lf 981877083783921704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564941984) (lf 105015977410596) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 7674512144379207122956) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3260771) (lf 1062930883168043028) (lf 4630585349)) (node (lf 15839232170) (lf 8043744265628499492880) (lf 8707800059272789360708) (lf 15839232170)) (node (lf 8781650092566125297806) (lf 9298023806540972556346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449731119) (lf 1098983324787834936) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 105564055535640) (lf 134148203610148) (lf 9731956871)) (node (lf 11363464596172407341076) (lf 7516815384) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 7852433477) (lf 963886876006727764) (lf 7852433477) (lf 7852433477)) (node (lf 8255135803) (lf 666609712007053320) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 1008906383028650038) (lf 7231970447087142141994) (lf 14429905047)) (node (lf 68723570860061) (lf 981901273039798300) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029609626) (lf 1004417075508805644) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 945853783786012680) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329809) (lf 981863889643962384) (lf 9002902918560800620594) (lf 12953329809)) (node (lf 581701) (lf 981877085260431400) (lf 581701) (lf 581701)) (node (lf 1990887) (lf 120952655151140) (lf 1990887) (lf 1990887)) (node (lf 3506479) (lf 909804095509233676) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3309941) (lf 8117396136133673811988) (lf 11208351879)) (node (lf 1071961176664227982) (lf 7516422168) (lf 8707854105766852788298) (lf 1071961176664227982)) (node (lf 5436448785) (lf 8043708263219759530048) (lf 5436448785) (lf 5436448785)) (node (lf 7852679251) (lf 1004413780731969604) (lf 7852679251) (lf 7852679251))) (node (node (lf 82209907356971112272592904) (lf 107213658325020) (lf 990893079265738788) (lf 82209907356971112272592904)) (node (lf 135801968418983) (lf 1135030259721961496) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470204565) (lf 122605478772744) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672121417788) (lf 828743699054886920) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 954870336271843392) (lf 882806686598234160) (lf 14698373275)) (node (lf 1564855) (lf 7084333443002902364200) (lf 1564855) (lf 1564855)) (node (lf 68725987057741) (lf 81370236190740) (lf 68725987057741) (lf 68725987057741)) (node (lf 3285391) (lf 990895278289027080) (lf 3285391) (lf 3285391))) (node (node (lf 56628540153895) (lf 7084306408210998558736) (lf 8707709980683172020280) (lf 56628540153895)) (node (lf 99740291233316286277107722) (lf 7822284274044454305838) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941733) (lf 936842187357421610) (lf 1941733) (lf 1941733)) (node (lf 3375425) (lf 9002839847275296391180) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885787659) (lf 107212047581200) (lf 9002893894868871446548) (lf 2885787659)) (node (lf 3691405331) (lf 954858784151683096) (lf 3691405331) (lf 3691405331)) (node (lf 102158438020456222141603906) (lf 9298167925027583557696) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8389566549) (lf 1099000917913403462) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570453523) (lf 123158389325852) (lf 1062960569982205988) (lf 5570453523)) (node (lf 12953526455) (lf 95662612267036) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 122608834625544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139104664395965) (lf 108856349065224) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270351) (lf 963883583041880142) (lf 945863679390810160) (lf 270351)) (node (lf 565315) (lf 7600896320263237877800) (lf 565315) (lf 565315)) (node (lf 138553297944788) (lf 990873288258060308) (lf 138553297944788) (lf 138553297944788)) (node (lf 3522833) (lf 1062960569982205960) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 783705507516235792) (lf 8707800052675719594040) (lf 1384489)) (node (lf 42336231399437) (lf 8265096203806836424750) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 111057050353712) (lf 16577781927) (lf 16577781927)) (node (lf 3260747) (lf 9002920912068589207564) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 747678905225494548) (lf 1335431)) (node (lf 12550791339) (lf 963849490866470928) (lf 8707854098070271393852) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 1135007169977614390) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 990889780932476978) (lf 1941613) (lf 1941613))) (node (node (lf 9887797112474035109892) (lf 981891930814890000) (lf 801734195516096548) (lf 9887797112474035109892)) (node (lf 7852154917) (lf 927847081589604376) (lf 7852154917) (lf 7852154917)) (node (lf 5704933445) (lf 1135030259721961548) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 990907373118521426) (lf 16577650871) (lf 16577650871))) (node (node (lf 14228299922) (lf 981880387217866798) (lf 7453376409769309945894) (lf 14228299922)) (node (lf 138001260044443) (lf 105560632983580) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 860288693293219852) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105583) (lf 107756703318024) (lf 2105583) (lf 2105583))) (node (node (lf 8191210140627507527822) (lf 123156241973344) (lf 7231970451485188653106) (lf 8191210140627507527822)) (node (lf 5302181895) (lf 8043708250025619996712) (lf 5302181895) (lf 5302181895)) (node (lf 876645) (lf 107758515421220) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 76969035464716) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 7231925398996240449556) (lf 2483200005)) (node (lf 1433647) (lf 1008885488885170192) (lf 9002956971651933814852) (lf 1433647)) (node (lf 5436465229) (lf 8265096210403906191418) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 909830485197799484) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 113262784528408) (lf 891810587452260388) (lf 13892706443)) (node (lf 30239992635415) (lf 113257214492696) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995510293) (lf 9298167936022699835476) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 846753699786227720) (lf 16980598971) (lf 16980598971))) (node (node (lf 3825410069) (lf 878307492936286266) (lf 9002893906963499352106) (lf 3825410069)) (node (lf 8389107741) (lf 981902372551442460) (lf 8389107741) (lf 8389107741)) (node (lf 53332555817037) (lf 1062954524816015372) (lf 53332555817037) (lf 53332555817037)) (node (lf 8657969249) (lf 846777889042399240) (lf 8657969249) (lf 8657969249))) (node (node (lf 303139) (lf 756683904920027152) (lf 9002920932959310135346) (lf 303139)) (node (lf 581641) (lf 1134999473396514856) (lf 581641) (lf 581641)) (node (lf 1925315) (lf 134153237332004) (lf 1925315) (lf 1925315)) (node (lf 3424565) (lf 1062926485121531916) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 7305757411287486660628) (lf 13356032135)) (node (lf 62125695688745) (lf 837761893560287256) (lf 9003002014245277368400) (lf 62125695688745)) (node (lf 7584096337) (lf 8043735284817523802176) (lf 7584096337) (lf 7584096337)) (node (lf 16577896691) (lf 990899676537126980) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849055752) (lf 102265520603164) (lf 936852081955274788) (lf 82209907429036952849055752)) (node (lf 9076653869361651826838) (lf 837761893560287260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 12818186248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 139105067245757) (lf 909808493555515400) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129505521677) (lf 1008913531800387648) (lf 1062950674377408560) (lf 51129505521677)) (node (lf 96716463925156082222497824) (lf 783718701655769128) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 51132995575837) (lf 860288693830090772) (lf 51132995575837) (lf 51132995575837)) (node (lf 3178761) (lf 909834881834975240) (lf 3178761) (lf 3178761))) (node (node (lf 100617059377319) (lf 8043537100045640073232) (lf 7674728341350577111096) (lf 100617059377319)) (node (lf 129206509461643) (lf 864786793483468846) (lf 129206509461643) (lf 129206509461643)) (node (lf 15906676933) (lf 1098971775352168490) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 8707709956493916209164) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9597722763) (lf 783715955024183312) (lf 8707773011286746021908) (lf 9597722763)) (node (lf 133603213631667) (lf 1135002771930857496) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 981897974504865868) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16443662549) (lf 945866978798223434) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161191059) (lf 783718705078321192) (lf 1062970465587003428) (lf 14161191059)) (node (lf 1531963) (lf 1008901980485435420) (lf 1531963) (lf 1531963)) (node (lf 5839167513) (lf 120952655151112) (lf 5839167513) (lf 5839167513)) (node (lf 9445872513900345000124) (lf 129749620129800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 778255) (lf 113260637323342) (lf 936857579513495600) (lf 778255)) (node (lf 1614019) (lf 837761897184313384) (lf 1614019) (lf 1614019)) (node (lf 778331) (lf 1099000914557960212) (lf 778331) (lf 778331)) (node (lf 3391773) (lf 1098992666072973320) (lf 3391773) (lf 3391773))) (node (node (lf 31339370061863) (lf 7822239221555506102288) (lf 9003002001051137835064) (lf 31339370061863)) (node (lf 51132727140421) (lf 8265123225404600696878) (lf 51132727140421) (lf 51132727140421)) (node (lf 15436906664) (lf 122609640030256) (lf 15436906664) (lf 15436906664)) (node (lf 3359055) (lf 9002956940865608237068) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 81367081975828) (lf 155653)) (node (lf 31338833158153) (lf 837748703044780048) (lf 8117450201319434911804) (lf 31338833158153)) (node (lf 59928820162573) (lf 837769591349788726) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 134153237332016) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 8117513229723985657876) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1008906378532012056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 120410819158163) (lf 1008922871206674508) (lf 120410819158163) (lf 120410819158163)) (node (lf 1135041812513980628) (lf 1062960569982378058) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14161436819) (lf 92364077555752) (lf 828753594659766310) (lf 14161436819)) (node (lf 94905178124558541550665770) (lf 1135007169977434140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510256153) (lf 134148203995144) (lf 6510256153) (lf 6510256153)) (node (lf 1056887) (lf 846767993437601800) (lf 1056887) (lf 1056887))) (node (node (lf 1564833) (lf 116559172206676) (lf 990907372917112880) (lf 1564833)) (node (lf 5704884293) (lf 8043645199630836695080) (lf 5704884293) (lf 5704884293)) (node (lf 1827031) (lf 12818186276) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 666609713080860684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3408225) (lf 801722100888240148) (lf 1335443)) (node (lf 102816082649227) (lf 7822347307946563190800) (lf 9002902928456405270596) (lf 102816082649227)) (node (lf 114912858267791) (lf 1008906379606097974) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429788191944845590604) (lf 1004406083345154104) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1171471) (lf 1135014318145765392) (lf 107756703318052) (lf 1171471)) (node (lf 3825508373) (lf 105560632983576) (lf 3825508373) (lf 3825508373)) (node (lf 51132995624981) (lf 9298113889528636407886) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985273) (lf 1062972122370768988) (lf 17248985273) (lf 17248985273))) (node (node (lf 3691192343) (lf 878304194132918326) (lf 936842186350526506) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 119852807847964) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139035) (lf 1004410478438940684) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056415) (lf 129749620228104) (lf 2056415) (lf 2056415))) (node (node (lf 6509830173) (lf 819734300642705424) (lf 7674728338052042227762) (lf 6509830173)) (node (lf 118211393151111) (lf 8043735271623384268840) (lf 118211393151111) (lf 118211393151111)) (node (lf 106994141370981130044981282) (lf 111057050353700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 936825693676011532) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3375473) (lf 9002812830075578630164) (lf 13221666949)) (node (lf 91277957943850287122137102) (lf 102258473926680) (lf 8707773038774536716358) (lf 91277957943850287122137102)) (node (lf 7583965263) (lf 963875879145537600) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242064) (lf 1098981670956818492) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1187857) (lf 119859854393368) (lf 1098976173398310948) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1008923970718318616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 1008926170815397978) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846119099) (lf 1062926485121237000) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 963877535123947578) (lf 846774590507466800) (lf 3959660571)) (node (lf 138551351550138) (lf 119854284357660) (lf 138551351550138) (lf 138551351550138)) (node (lf 51133398294557) (lf 105013292859412) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249050817) (lf 990893079265738760) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 954842291477118992) (lf 9003001997752602951730) (lf 1400995)) (node (lf 1663051) (lf 7084387489496965791790) (lf 1663051) (lf 1663051)) (node (lf 1876069) (lf 1004423674323501094) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 9002812825677532119052) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 9002857866071852417044) (lf 22541666230281)) (node (lf 62126769446953) (lf 981877083783626776) (lf 62126769446953) (lf 62126769446953)) (node (lf 15034097870) (lf 8265105220901695832128) (lf 15034097870) (lf 15034097870)) (node (lf 16577880243) (lf 1098986074036666436) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 5100822556) (lf 936856480001851428) (lf 936836693155233932)) (node (lf 3825655833) (lf 963862685005709340) (lf 3825655833) (lf 3825655833)) (node (lf 5839151127) (lf 122607894986760) (lf 5839151127) (lf 5839151127)) (node (lf 141304224719069) (lf 91262015537160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85835946946058649289785356) (lf 117660831105100) (lf 936852081955274800) (lf 85835946946058649289785356)) (node (lf 106115557171361) (lf 7822239234749645635624) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890978005) (lf 882786897200971796) (lf 123709890978005) (lf 123709890978005)) (node (lf 3293453) (lf 1098986069003108360) (lf 3293453) (lf 3293453))) (node (node (lf 100617059360903) (lf 6862972500923845558288) (lf 8117459206319666413624) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1008901980485681198) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1958119) (lf 122607894986800) (lf 1958119) (lf 1958119)) (node (lf 3260741) (lf 8117450174931155845132) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1106053) (lf 3342675) (lf 882786895388770324) (lf 1106053)) (node (lf 12416524455) (lf 7896071233846752313360) (lf 8707755018878469062716) (lf 12416524455)) (node (lf 59929625468941) (lf 864791191529979958) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726059) (lf 1004403883919212594) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 927831143100301328) (lf 9003074038853966594068) (lf 7453250302387237781643)) (node (lf 3825623077) (lf 102259682131992) (lf 3825623077) (lf 3825623077)) (node (lf 8929206034056162730178) (lf 1008923970718318668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023655) (lf 945870277333106768) (lf 2023655) (lf 2023655))) (node (node (lf 1946329107) (lf 1134999476013858856) (lf 990883183661023270) (lf 1946329107)) (node (lf 103916399648923) (lf 1008908577555300380) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 76972189581324) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 990883183660941320) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 117658683834454) (lf 1099008059235991600) (lf 1564827)) (node (lf 116561454579844) (lf 927833887450169384) (lf 116561454579844) (lf 116561454579844)) (node (lf 141302345474257) (lf 101159298072612) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522847) (lf 6936642381429482881036) (lf 3522847) (lf 3522847)))) (node (node (node (lf 872488965) (lf 3539297) (lf 909808493555744788) (lf 872488965)) (node (lf 15906201741) (lf 8265096187314162008080) (lf 8707773037675025088580) (lf 15906201741)) (node (lf 131405532684431) (lf 8043645209526441345082) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 1004413779926663224) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 107214061027352) (lf 115454224236580) (lf 5301739535)) (node (lf 7852236837) (lf 117653516156952) (lf 7852236837) (lf 7852236837)) (node (lf 6241820741) (lf 981897975981359182) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 1099008064269221996) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 927841589735833654) (lf 7231925411090868355114) (lf 14429642899)) (node (lf 68723839311931) (lf 954876376337989660) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029675210) (lf 909804096918732812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 882803388063301640) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 927820693310210064) (lf 9002893911361545863218) (lf 4362346513)) (node (lf 1035945575395639430) (lf 8265105207707556298792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876163) (lf 115455096930340) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 828739301008605196) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 7453313349478921994260) (lf 2617319431)) (node (lf 855780147877691534) (lf 117653515763736) (lf 8117504252211544850506) (lf 855780147877691534)) (node (lf 62127843434513) (lf 1135012667535753280) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323012656) (lf 1004411581708681284) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44531361882121) (lf 13087146008) (lf 909828284765110308) (lf 44531361882121)) (node (lf 101717107859607) (lf 119854284357656) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 76972189384712) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366077) (lf 765693303332175880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111123) (lf 105564055633984) (lf 1062947375842476080) (lf 14698111123)) (node (lf 516143) (lf 138546787516444) (lf 516143) (lf 516143)) (node (lf 53332555767885) (lf 1004393986301149204) (lf 53332555767885) (lf 53332555767885)) (node (lf 3162371) (lf 891816085010481160) (lf 3162371) (lf 3162371))) (node (node (lf 30239724216359) (lf 6420223621556246741008) (lf 7453331383668640809016) (lf 30239724216359)) (node (lf 99740291233317385855918146) (lf 837765195719196718) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852564549) (lf 882810541734133802) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 7674674273965792755724) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 7748515297854340235284) (lf 79790579942186610048679940)) (node (lf 11216124826914795094032) (lf 837765192095219736) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123159329751184) (lf 981890279399964736) (lf 123159329751184) (lf 123159329751184)) (node (lf 9224480056519836713138) (lf 1004423676470984774) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 117660831105052) (lf 936857579513495588) (lf 1543675923)) (node (lf 3825541145) (lf 1134999473395925020) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568553951430) (lf 122608700391432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224522429) (lf 101158828146696) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85837127663780156267462668) (lf 13087146060) (lf 891820483057057840) (lf 85837127663780156267462668)) (node (lf 9445602264933595545760) (lf 9297978760649094119464) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123160135155924) (lf 909808494965243924) (lf 123160135155924) (lf 123160135155924)) (node (lf 3440913) (lf 1098987168514752520) (lf 3440913) (lf 3440913))) (node (node (lf 8486285992611741450374) (lf 7895990169053459496976) (lf 8707773031077955321912) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 927837188266770478) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911047) (lf 107758515421232) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 7674755338759085572108) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 990873288056274964) (lf 1597573)) (node (lf 10994736881380318601250) (lf 9298023783451228373008) (lf 8707773033276978577468) (lf 10994736881380318601250)) (node (lf 61028197556295) (lf 981884780365316150) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250155) (lf 909832140035276850) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 963859940119330832) (lf 936839987327189028) (lf 42333143965709)) (node (lf 4094058517) (lf 102262098051096) (lf 4094058517) (lf 4094058517)) (node (lf 8929206034056095482002) (lf 119854284357708) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1062963868517261392) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704491029) (lf 878307492130979886) (lf 9002812839971183280166) (lf 5704491029)) (node (lf 102816351084699) (lf 954868679756480540) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072694859) (lf 76972189679628) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138689183988937637950) (lf 97859890708488) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1826967) (lf 1008926176385433690) (lf 7674674294856513683506) (lf 1826967)) (node (lf 1630279) (lf 1008898681950797864) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005126304) (lf 103360468844580) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260709) (lf 8117234002149041668108) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1098959680723877908) (lf 1409392645)) (node (lf 15839084684) (lf 963849492611383312) (lf 9002947964452679057476) (lf 15839084684)) (node (lf 8781650092566125265038) (lf 1008908577555447866) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 1099000916973879352) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745239183) (lf 107215269134360) (lf 828760191729549348) (lf 11745239183)) (node (lf 11363716799950966112276) (lf 138546787221528) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 5704818709) (lf 8265123246295321624660) (lf 5704818709) (lf 5704818709)) (node (lf 16980599027) (lf 76968229961736) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 100066497790006) (lf 8117414162626811232298) (lf 963870385950048390)) (node (lf 4362575901) (lf 1008922871206674460) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 945832893937762316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067569) (lf 990889780730806280) (lf 8658067569) (lf 8658067569))) (node (node (lf 15100813457) (lf 1008885487810838544) (lf 7674755359649806499890) (lf 15100813457)) (node (lf 4765294601) (lf 9298140890235679752232) (lf 4765294601) (lf 4765294601)) (node (lf 1892547) (lf 122610311200804) (lf 1892547) (lf 1892547)) (node (lf 3244337) (lf 936825693676109836) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 8707691946493453205524) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 138546786828312) (lf 9003002010946742485066) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 8265069192104676802624) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 936856481008582724) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907429028706310520840) (lf 95668450738204) (lf 1062950674377408548) (lf 82209907429028706310520840)) (node (lf 7010591510958326464662) (lf 138546787516440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 12818087944) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852675792886373586534460) (lf 846758097832804360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 981886983751221386) (lf 963877535526600768) (lf 891813885987192880) (lf 981886983751221386)) (node (lf 1564847) (lf 783718699239850024) (lf 1564847) (lf 1564847)) (node (lf 53332555702301) (lf 860285395295158292) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293443) (lf 1062952873400696840) (lf 3293443) (lf 3293443))) (node (node (lf 56627600613383) (lf 756683907336044560) (lf 9002857885863061717048) (lf 56627600613383)) (node (lf 99740291233317385788735498) (lf 7896071250339426730030) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 990896932791222314) (lf 2007269) (lf 2007269)) (node (lf 3408193) (lf 7231970430594467725324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033271307) (lf 89619861569552) (lf 8117459186528457113620) (lf 5033271307)) (node (lf 7717969971) (lf 963865983540641816) (lf 7717969971) (lf 7717969971)) (node (lf 102157552558725185994768402) (lf 1135012667536048192) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852564565) (lf 936859785985917002) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 10939662364) (lf 990906273405468708) (lf 10134659219)) (node (lf 12416639145) (lf 954858784151683100) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 111057050353672) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104127525053) (lf 111055640756232) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 981897979403911246) (lf 990899676335603760) (lf 778273)) (node (lf 581699) (lf 7822257249148155150376) (lf 581699) (lf 581699)) (node (lf 138553499295956) (lf 1004423673115541524) (lf 138553499295956) (lf 138553499295956)) (node (lf 3424537) (lf 1098989367538040840) (lf 3424537) (lf 3424537))) (node (node (lf 26940786663461) (lf 9297942718657935556624) (lf 9002947957855609290808) (lf 26940786663461)) (node (lf 59929625469003) (lf 954858786031042606) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503777959) (lf 122609103093808) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 8117504218126684389388) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 6567788569145960087572) (lf 1597575)) (node (lf 11745452171) (lf 981863889644388368) (lf 9003002003250161090620) (lf 11745452171)) (node (lf 114912858300615) (lf 7896161326730020814902) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930667) (lf 1004423675128807474) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887797112474236461060) (lf 1008895936393117712) (lf 909820588183601188) (lf 9887797112474236461060)) (node (lf 7852154901) (lf 954868679756480536) (lf 7852154901) (lf 7852154901)) (node (lf 7852433491) (lf 138546787516492) (lf 7852433491) (lf 7852433491)) (node (lf 2023669) (lf 1004423677276291154) (lf 2023669) (lf 2023669))) (node (node (lf 116558232961156) (lf 1008901984982138926) (lf 7674755353052736733222) (lf 116558232961156)) (node (lf 7010609527555859234970) (lf 1135012667535654940) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 1004403881369075724) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105567) (lf 108856349163528) (lf 2105567) (lf 2105567))) (node (node (lf 1318945) (lf 123158389456992) (lf 8117414167024857743410) (lf 1318945)) (node (lf 56630151012359) (lf 8265069178910537269288) (lf 56630151012359) (lf 56630151012359)) (node (lf 942181) (lf 122608700391460) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 801717702841630732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630683653) (lf 3260781) (lf 7305712375291212873748) (lf 4630683653)) (node (lf 26941189349415) (lf 1134986279256981520) (lf 8707854102468317904964) (lf 26941189349415)) (node (lf 53331750412365) (lf 954865383100809274) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 1004413780195098684) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 116553870237720) (lf 909824986230177828) (lf 11745222791)) (node (lf 65424633258023) (lf 981901273039798296) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045589) (lf 1135023662652325972) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 882782497342062600) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825410057) (lf 102265520750650) (lf 7674737340853250474026) (lf 3825410057)) (node (lf 12953559227) (lf 1008923970718318620) (lf 12953559227) (lf 12953559227)) (node (lf 68725987057755) (lf 1062972117002059788) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969217) (lf 882806686598234120) (lf 8657969217) (lf 8657969217))) (node (node (lf 319523) (lf 783705503086903312) (lf 7748569357542543196210) (lf 319523)) (node (lf 663621) (lf 7084369475098456277038) (lf 663621) (lf 663621)) (node (lf 1925283) (lf 134148203995172) (lf 1925283) (lf 1925283)) (node (lf 3359031) (lf 1098955282677366796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 891803995751956615) (lf 3375485) (lf 7453331363877431509012) (lf 891803995751956615)) (node (lf 35737416622097) (lf 864783491727163416) (lf 9003074071839315427408) (lf 35737416622097)) (node (lf 6510223377) (lf 8265096213702441074752) (lf 6510223377) (lf 6510223377)) (node (lf 16846332147) (lf 1004423676336767044) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059469) (lf 105564055535644) (lf 990895278289027108) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 864783491727163420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 6375735304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139105067180253) (lf 936830091722391560) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 105564055928896) (lf 1098979471933243440) (lf 33537050976269)) (node (lf 96718788228421268288241712) (lf 9297942731852075089960) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 68725718556701) (lf 828743701672427540) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211529) (lf 936856480001851400) (lf 3211529) (lf 3211529))) (node (node (lf 96218610196615) (lf 8264898028930557345808) (lf 7748515317645549535288) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 9298023799943902789678) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443547845) (lf 1099000916034355242) (lf 16443547845) (lf 16443547845)) (node (lf 3522881) (lf 7305793435686459179020) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10403029131) (lf 878297594512916496) (lf 9002920916466635718676) (lf 10403029131)) (node (lf 133602945163411) (lf 864791188308672536) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410953392339) (lf 1008919572671742028) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 990902981514461258) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 837761900606865448) (lf 1098999263142838308) (lf 12013723795)) (node (lf 33539064487979) (lf 95665028186140) (lf 33539064487979) (lf 33539064487979)) (node (lf 794711) (lf 122610311200776) (lf 794711) (lf 794711)) (node (lf 9445872513899808129212) (lf 134148203511816) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614215221262) (lf 113262784806990) (lf 990902974870536240) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 9297996775047603634216) (lf 1630403) (lf 1630403)) (node (lf 778327) (lf 105014500835364) (lf 778327) (lf 778327)) (node (lf 3440925) (lf 1098993765584617480) (lf 3440925) (lf 3440925))) (node (node (lf 26940786663433) (lf 819734304535265296) (lf 9003074058645175894072) (lf 26940786663433)) (node (lf 59928820162629) (lf 981880383795314734) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 120959097602096) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 8707854071681992327180) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 801722100888141844) (lf 90119)) (node (lf 31339370061833) (lf 864770298393133072) (lf 8707746011679214305340) (lf 31339370061833)) (node (lf 59929625468997) (lf 864791189114060854) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 134148203995184) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 864780748316999696) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 1089973376418857106) (lf 100063074762776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 133605361377491) (lf 116555749425228) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 1062972121162809418) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 107213658619944) (lf 846767993437683750) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 864793387331960860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 696345) (lf 134155384815624) (lf 696345) (lf 696345)) (node (lf 1056879) (lf 882796790993436680) (lf 1056879) (lf 1056879))) (node (node (lf 1826977) (lf 981902379597906006) (lf 1098993765584617520) (lf 1826977)) (node (lf 5167947781) (lf 8265006128515753967656) (lf 5167947781) (lf 5167947781)) (node (lf 1827023) (lf 6375735332) (lf 1827023) (lf 1827023)) (node (lf 3408159) (lf 666609713886167052) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3473761) (lf 828743699055116308) (lf 1597587)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 7674755369545411149892) (lf 8633913991695749628042)) (node (lf 131405666967695) (lf 864793388137316410) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484331) (lf 882806688410271800) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973579) (lf 13086457880) (lf 108856349163556) (lf 1140973579)) (node (lf 7852204069) (lf 1135012667535654936) (lf 7852204069) (lf 7852204069)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007225) (lf 1098999268176199772) (lf 2007225) (lf 2007225))) (node (node (lf 5838675991) (lf 864791194952532022) (lf 990885382684278826) (lf 5838675991)) (node (lf 1548349) (lf 123151745384476) (lf 1548349) (lf 1548349)) (node (lf 138003407855819) (lf 891789698409218060) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 134148203610120) (lf 2056383) (lf 2056383))) (node (node (lf 2214797329) (lf 837748699420622864) (lf 7748515314347014651954) (lf 2214797329)) (node (lf 1035945575865442498) (lf 8265096200508301541416) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892581) (lf 122609103093796) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 990868890009763852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 107762072780933) (lf 3408241) (lf 6936804515414115024916) (lf 107762072780933)) (node (lf 96218744414351) (lf 105557411463192) (lf 8117504250012521594950) (lf 96218744414351)) (node (lf 5436465169) (lf 981890277923455040) (lf 5436465169) (lf 5436465169)) (node (lf 13577380161132323242032) (lf 1099000917242314812) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 26939175854093) (lf 123156241842200) (lf 846777889042399268) (lf 26939175854093)) (node (lf 101717107957927) (lf 117655261069336) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 9298167939321234718810) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298289549712696230074) (lf 1098955282677071880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 1008908582051905594) (lf 882803388063301680) (lf 6107144219)) (node (lf 532543) (lf 1135026961187029020) (lf 532543) (lf 532543)) (node (lf 68725718605901) (lf 81370236092436) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105569) (lf 1062950674377408520) (lf 2105569) (lf 2105569))) (node (node (lf 1466531) (lf 1008885487810871312) (lf 9003074055346641010738) (lf 1466531)) (node (lf 50033081294923) (lf 837765193303277614) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852630117) (lf 1098983323579875366) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 6936804511016068513804) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677860873) (lf 3539325) (lf 7305793440084505690132) (lf 1677860873)) (node (lf 62125695639569) (lf 1008898681950502936) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159329751184) (lf 963875880890449984) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 1098986069003329604) (lf 16846315731) (lf 16846315731))) (node (node (lf 114359947894926) (lf 13086851100) (lf 990899676335603748) (lf 114359947894926)) (node (lf 35737953558553) (lf 981877083783626780) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 105015977410568) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719037) (lf 93461307228168) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127537679366701088780) (lf 123156241842252) (lf 990895278289027120) (lf 85837127537679366701088780)) (node (lf 141300197728441) (lf 8043600163634562908200) (lf 141300197728441) (lf 141300197728441)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 3326221) (lf 936857579513495560) (lf 3326221) (lf 3326221))) (node (node (lf 127005875364007) (lf 7084333429808762830864) (lf 9002902921859335503928) (lf 127005875364007)) (node (lf 44535388921925) (lf 95665028431918) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023655) (lf 105015977410608) (lf 2023655) (lf 2023655)) (node (lf 3293509) (lf 8707745985290935238668) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 891794094777729044) (lf 1138821)) (node (lf 12349415590) (lf 8043645186436697161744) (lf 9002902924058358759484) (lf 12349415590)) (node (lf 100344827939109294114947140) (lf 9298023804341949300790) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1004406082942500914) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 927848735286345744) (lf 91262686642212) (lf 1155085)) (node (lf 3825623061) (lf 954865381221548056) (lf 3825623061) (lf 3825623061)) (node (lf 8043744303020015894674) (lf 117655261069388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 990906280049344592) (lf 2023639) (lf 2023639))) (node (node (lf 1946361877) (lf 819750800632234030) (lf 1098969576328527910) (lf 1946361877)) (node (lf 138001394393267) (lf 102262098051100) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398278219) (lf 747674510333100044) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 1098969576328445960) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 117660831318102) (lf 6936804531906789441586) (lf 1826971)) (node (lf 125357547602052) (lf 954855485617045544) (lf 125357547602052) (lf 125357547602052)) (node (lf 123709890896033) (lf 105015708942372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178789) (lf 7231790286609372577804) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 936830091722620948) (lf 1409359877)) (node (lf 15906349197) (lf 954842293356625936) (lf 9002920942854914785348) (lf 15906349197)) (node (lf 8781650092566125297862) (lf 8265006138411358617658) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584211023) (lf 990896933730746424) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 107214597963800) (lf 120952453464100) (lf 5301985295)) (node (lf 7852236821) (lf 119852807847960) (lf 7852236821) (lf 7852236821)) (node (lf 7852499029) (lf 1008919573745631310) (lf 7852499029) (lf 7852499029)) (node (lf 8389615707) (lf 1099008059235991647) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 927848737836482614) (lf 9002812842170206535722) (lf 12282159239)) (node (lf 4094124061) (lf 1008919572671741980) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 1004413776973873164) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 891810587452260360) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 954842291477086224) (lf 7748524321546269409330) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298122875837170237480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876131) (lf 122609640030244) (lf 1876131) (lf 1876131)) (node (lf 3359023) (lf 846753699786522636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3539313) (lf 7674674278363839266836) (lf 4764803079)) (node (lf 1071961176664260774) (lf 119852807454744) (lf 8707800062571324244042) (lf 1071961176664260774)) (node (lf 6510223437) (lf 7822347334334842257472) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132188794928) (lf 909834889686761540) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 44533509398541) (lf 138551552344088) (lf 936849882931986468) (lf 44533509398541)) (node (lf 135802102669479) (lf 1135026961187029016) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 105013292728328) (lf 121510330671253) (lf 121510330671253)) (node (lf 114852675792889672658419804) (lf 81367081844744) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 107215269232704) (lf 1098976173398310960) (lf 12550627467)) (node (lf 1581247) (lf 6715398561528040243240) (lf 1581247) (lf 1581247)) (node (lf 68725987057749) (lf 765693306889125908) (lf 68725987057749) (lf 68725987057749)) (node (lf 3187075) (lf 909830483788398600) (lf 3187075) (lf 3187075))) (node (node (lf 56628003282983) (lf 6715371526736136437776) (lf 7674692312553558081592) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 9297996778346138517550) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852564517) (lf 882798991828877354) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 8117396131735627300876) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 95668450910254) (lf 8117450179329202356244) (lf 1138699)) (node (lf 1466419) (lf 864786790262095896) (lf 1466419) (lf 1466419)) (node (lf 15034097808) (lf 9298140903429819285568) (lf 15034097808) (lf 15034097808)) (node (lf 2007157) (lf 1062958370959122502) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 119859854393372) (lf 1098987168514752548) (lf 3422724115)) (node (lf 35737953443865) (lf 837765192095219740) (lf 35737953443865) (lf 35737953443865)) (node (lf 999917328870719638) (lf 108864469516296) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527069) (lf 103358119837704) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736230924) (lf 138549404860492) (lf 909834881834975280) (lf 85837127663781805736230924)) (node (lf 1153027620231151776) (lf 7084387486198430908456) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1135030266232520916) (lf 936830092729516052) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3457297) (lf 936859778536783880) (lf 3457297) (lf 3457297))) (node (node (lf 8486322021408760414342) (lf 8043564121643404345360) (lf 9002920936257845018680) (lf 8486322021408760414342)) (node (lf 51132458688581) (lf 7896161322331974303790) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911015) (lf 108858027065392) (lf 16040911015) (lf 16040911015)) (node (lf 3162443) (lf 8117477196528920117260) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1062930883167944724) (lf 1138823)) (node (lf 10994736874783047434250) (lf 927820693310636048) (lf 8707800054874742849596) (lf 10994736874783047434250)) (node (lf 100949364644900102929465414) (lf 1008906378532192310) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 936846585403932722) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887797105876965343236) (lf 963877532305375248) (lf 990883183660941348) (lf 9887797105876965343236)) (node (lf 7852236851) (lf 1135009369000722456) (lf 7852236851) (lf 7852236851)) (node (lf 1744981) (lf 1135026961187029068) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1062972121565462608) (lf 16577781975) (lf 16577781975))) (node (node (lf 10000416900) (lf 95668450983982) (lf 7674728331454972461094) (lf 10000416900)) (node (lf 138001260109995) (lf 981890277923356700) (lf 138001260109995) (lf 138001260109995)) (node (lf 104576584825608357357961242) (lf 860285394758287372) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105595) (lf 101158828245000) (lf 2105595) (lf 2105595))) (node (node (lf 1564815) (lf 119857707090010) (lf 8117396152626348228658) (lf 1564815)) (node (lf 5839118407) (lf 92366493548584) (lf 5839118407) (lf 5839118407)) (node (lf 1153045214564843680) (lf 122608163455012) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309861) (lf 8707529812508821061644) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 6789203541226405904404) (lf 2483134469)) (node (lf 129754989936780) (lf 9298122862643030704144) (lf 8117513256112264724548) (lf 129754989936780)) (node (lf 8781650092016033906830) (lf 102262098198586) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 882810542942093372) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892722831) (lf 10939367448) (lf 846774590507466788) (lf 13892722831)) (node (lf 1499191) (lf 954876376337989656) (lf 1499191) (lf 1499191)) (node (lf 7852433429) (lf 9298140914424935563348) (lf 7852433429) (lf 7852433429)) (node (lf 16980599019) (lf 801717702841434120) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910025) (lf 1135014320695902262) (lf 9002857878166480322602) (lf 1677910025)) (node (lf 8389140541) (lf 116555749425180) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 990896930777956364) (lf 1810525) (lf 1810525)) (node (lf 8658067553) (lf 1062947375842476040) (lf 8658067553) (lf 8658067553))) (node (node (lf 15101075617) (lf 79172353589264) (lf 7748542335944778924082) (lf 15101075617)) (node (lf 663623) (lf 1008898683024703528) (lf 663623) (lf 663623)) (node (lf 1892515) (lf 129755190755364) (lf 1892515) (lf 1892515)) (node (lf 3162419) (lf 945832893065068556) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 35737416622121) (lf 783718697226534936) (lf 9003074068540780544074) (lf 35737416622121)) (node (lf 53331750395921) (lf 927847083871420480) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986896979) (lf 1004417079266902084) (lf 7986896979) (lf 7986896979))) (node (node (lf 82209907429036952849072140) (lf 100066497314844) (lf 1098979471933243428) (lf 82209907429036952849072140)) (node (lf 9076653869361651925158) (lf 783718697226534940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990909030104334484) (lf 6375637000) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139105067245805) (lf 882786895388639240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069845) (lf 981891934036115520) (lf 936849882931986480) (lf 51129237069845)) (node (lf 1581121) (lf 7822203205952626606120) (lf 1581121) (lf 1581121)) (node (lf 68725987057693) (lf 801722103908155412) (lf 68725987057693) (lf 68725987057693)) (node (lf 3318163) (lf 1098981670956531720) (lf 3318163) (lf 3318163))) (node (node (lf 88858040197222780681601030) (lf 7822176171160722800656) (lf 7305793459875714990136) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 8043645202929371578414) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876165) (lf 990885382885965866) (lf 1876165) (lf 1876165)) (node (lf 3440961) (lf 7453331359479384997900) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2885804043) (lf 107212047613968) (lf 9002902902068126203924) (lf 2885804043)) (node (lf 92487031319406406267060242) (lf 1008901980485435416) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102158438002440724053245970) (lf 954876376337989708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936101522781798484) (lf 936859779543466058) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10403094675) (lf 13087146012) (lf 1062963868517138468) (lf 10403094675)) (node (lf 12953526441) (lf 963865983540641820) (lf 12953526441) (lf 12953526441)) (node (lf 6510272597) (lf 114355585286152) (lf 6510272597) (lf 6510272597)) (node (lf 9445872513900345131228) (lf 114354578292744) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221199) (lf 1008919577168183374) (lf 1062957271447273520) (lf 221199)) (node (lf 614467) (lf 8043618178033072422952) (lf 614467) (lf 614467)) (node (lf 1826911) (lf 1062930883168428052) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 990906273405468680) (lf 3490073) (lf 3490073))) (node (node (lf 31338833174565) (lf 7084369458605781860368) (lf 9002956965054864048184) (lf 31338833174565)) (node (lf 51132458688525) (lf 9298113871936450363438) (lf 51132458688525) (lf 51132458688525)) (node (lf 1892521) (lf 114355585286192) (lf 1892521) (lf 1892521)) (node (lf 3342667) (lf 8707800028486463782924) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3277149) (lf 6936723450620822208532) (lf 1204363)) (node (lf 15772016811) (lf 1008885487811264528) (lf 7453376426261984362564) (lf 15772016811)) (node (lf 131405666967755) (lf 8265096208204882935862) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 1062954527366152242) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731940491) (lf 1008913528579162128) (lf 97859890708516) (lf 9731940491)) (node (lf 4094107685) (lf 963875879145439256) (lf 4094107685) (lf 4094107685)) (node (lf 5704933397) (lf 7896161339924160348238) (lf 5704933397) (lf 5704933397)) (node (lf 16577896633) (lf 1098993765584724050) (lf 16577896633) (lf 16577896633))) (node (node (lf 116558232961156) (lf 95668451278894) (lf 8707773021182350671910) (lf 116558232961156)) (node (lf 9224227824150620029098) (lf 113254932774940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 860290892316508172) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105535) (lf 111055640854536) (lf 2105535) (lf 2105535))) (node (node (lf 2214830105) (lf 79166716444688) (lf 9002857882564526833714) (lf 2214830105)) (node (lf 56630687883271) (lf 927833889731887144) (lf 56630687883271) (lf 56630687883271)) (node (lf 876647) (lf 108864469516324) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 828739301008506892) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 7453286327881157722132) (lf 4630814725)) (node (lf 26941189349391) (lf 92361661317144) (lf 9003002007648207601732) (lf 26941189349391)) (node (lf 62127843434573) (lf 1008908578629353530) (lf 62127843434573) (lf 62127843434573)) (node (lf 1076488969238724782) (lf 936852082962071612) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 13892706439) (lf 116561319460888) (lf 936846584397053988) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 1008922871206674456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 8265123247394833252438) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 909804095508938760) (lf 16846315707) (lf 16846315707))) (node (node (lf 84626873552489231146975240) (lf 107214866579514) (lf 9002920928561263624234) (lf 84626873552489231146975240)) (node (lf 139101174472891) (lf 117655261069340) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555816989) (lf 1098983321835044876) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657838145) (lf 891813885987192840) (lf 8657838145) (lf 8657838145))) (node (node (lf 352291) (lf 864770297587531792) (lf 8117504239017405317170) (lf 352291)) (node (lf 5436383241) (lf 819750794793762862) (lf 5436383241) (lf 5436383241)) (node (lf 1990851) (lf 134155384815652) (lf 1990851) (lf 1990851)) (node (lf 3408183) (lf 6789203536828359393292) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13745036271623) (lf 3391869) (lf 7674692292762348781588) (lf 13745036271623)) (node (lf 62126769446959) (lf 92364077334552) (lf 9003002015344788996178) (lf 62126769446959)) (node (lf 7583965201) (lf 954868681635692608) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 1062957277017636932) (lf 16443662547) (lf 16443662547))) (node (node (lf 114909770817677) (lf 107215269134364) (lf 1098981670956531748) (lf 114909770817677)) (node (lf 1515577) (lf 92364077334556) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 105015306240008) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139105067180221) (lf 990873288056143880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 107215269527616) (lf 882808885621522480) (lf 51129237020685)) (node (lf 96718788228421268288241696) (lf 6863008542915004121128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725718491165) (lf 1004403881905946644) (lf 68725718491165) (lf 68725718491165)) (node (lf 3293449) (lf 945863679390810120) (lf 3293449) (lf 3293449))) (node (node (lf 127005338443943) (lf 756683909751963664) (lf 8117450199120411656248) (lf 127005338443943)) (node (lf 981897982089117834) (lf 927837185985052718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1892455) (lf 105015306240048) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11476770955) (lf 819744752043212816) (lf 8117504222524730900500) (lf 11476770955)) (node (lf 133603213598867) (lf 100060658843672) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605092925651) (lf 113257214492748) (lf 133605092925651) (lf 133605092925651)) (node (lf 16980549861) (lf 990902975072010314) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 1099008059235991588) (lf 14161207443)) (node (lf 32439015923739) (lf 1135002771930857500) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272537) (lf 129749620613128) (lf 6510272537) (lf 6510272537)) (node (lf 9335178535360133824700) (lf 91262686642184) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1319067) (lf 1135020368882270286) (lf 1062960569982206000) (lf 1319067)) (node (lf 1663171) (lf 864783492532666408) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 122606686879780) (lf 778319) (lf 778319)) (node (lf 3473693) (lf 1062970465587003400) (lf 3473693) (lf 3473693))) (node (node (lf 31338833174537) (lf 7084387473004291375120) (lf 7305793462074738245692) (lf 31338833174537)) (node (lf 44535388872717) (lf 1008901981559586862) (lf 44535388872717) (lf 44535388872717)) (node (lf 8255283307) (lf 120952655151152) (lf 8255283307) (lf 8255283307)) (node (lf 3490127) (lf 9003001976861882023948) (lf 3490127) (lf 3490127)))))) (node (node (node (node (node (lf 155659) (lf 3277139) (lf 828743699055018004) (lf 155659)) (node (lf 10920724719606218145828) (lf 7600923328666862616592) (lf 9002893916859104002108) (lf 10920724719606218145828)) (node (lf 51132458639373) (lf 7822284278442500816950) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 860288695843356722) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 878307490117713936) (lf 8707854076080038838292) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1135007169977434136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 120410953375891) (lf 1135023662652096588) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986667575) (lf 1098989367538212938) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1008898686447255592) (lf 882796790993518630) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 102259682131996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794649) (lf 666609717040283660) (lf 794649) (lf 794649)) (node (lf 1056863) (lf 909818389160312840) (lf 1056863) (lf 1056863))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 1062970465587003440) (lf 1269911)) (node (lf 97926681115943859833552900) (lf 864783494948585512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 105015306240036) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 6567707499954620760076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 846758097833033748) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 927820695592353808) (lf 7748542345840383574084) (lf 12684976269)) (node (lf 131405532717255) (lf 7600923351756606799930) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 1004410481391730744) (lf 16980484325) (lf 16980484325))) (node (node (lf 1140973575) (lf 92369915805720) (lf 111055640854564) (lf 1140973575)) (node (lf 7852204053) (lf 113254932774936) (lf 7852204053) (lf 7852204053)) (node (lf 46734814781461) (lf 8265105228598277226574) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105529) (lf 1098999263142862940) (lf 2105529) (lf 2105529))) (node (node (lf 5838921751) (lf 100066497495094) (lf 1098971775351783466) (lf 5838921751)) (node (lf 4362575931) (lf 7516815388) (lf 4362575931) (lf 4362575931)) (node (lf 120410684874907) (lf 909804095509356556) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 828760191729549320) (lf 2023663) (lf 2023663))) (node (node (lf 4362346521) (lf 864770297587499024) (lf 8117450195821876772914) (lf 4362346521)) (node (lf 963883583311200390) (lf 954855487496159272) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1925349) (lf 114355585286180) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 1062926485121433612) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3457393) (lf 7231952420594004721684) (lf 1105927)) (node (lf 131403384971431) (lf 5100503064) (lf 9002947965552190685254) (lf 131403384971431)) (node (lf 62128917192783) (lf 1008911876090331200) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510795824) (lf 891820491177246788) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26939175854089) (lf 123158389325848) (lf 882806686598234148) (lf 26939175854089)) (node (lf 101717107957911) (lf 1135024762163740696) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 1135030259722092640) (lf 117112149942421) (lf 117112149942421)) (node (lf 2072701) (lf 81366276538376) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 102265521045562) (lf 936846584397054000) (lf 6107389979)) (node (lf 516155) (lf 123152819290140) (lf 516155) (lf 516155)) (node (lf 51133398229021) (lf 122605478903828) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105537) (lf 1098979471933243400) (lf 2105537) (lf 2105537))) (node (node (lf 10773348921001831055364) (lf 79172353622032) (lf 7231970454783723536440) (lf 10773348921001831055364)) (node (lf 58829979623499) (lf 7822257252446690033710) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693637) (lf 105014769352746) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 7231952416195958210572) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2751602697) (lf 3359103) (lf 7453367392674450538516) (lf 2751602697)) (node (lf 62126769446929) (lf 92366493253656) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027440272) (lf 9298122889031309770816) (lf 14027440272) (lf 14027440272)) (node (lf 16846315699) (lf 1099000917779185732) (lf 16846315699) (lf 16846315699))) (node (node (lf 114359947894924) (lf 113260637044764) (lf 1062957271447273508) (lf 114359947894924)) (node (lf 4362543145) (lf 1008898681950502940) (lf 4362543145) (lf 4362543145)) (node (lf 118211661586583) (lf 107764957872136) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653533) (lf 3221520392) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736280084) (lf 123158389325900) (lf 1062952873400696880) (lf 85837127663781805736280084)) (node (lf 869299194305118368) (lf 8264961092519480180776) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103053766869) (lf 891794096455729172) (lf 139103053766869) (lf 139103053766869)) (node (lf 3375377) (lf 990900775847247880) (lf 3375377) (lf 3375377))) (node (node (lf 6715398561535624495238) (lf 783705505100316688) (lf 7674755362948341383224) (lf 6715398561535624495238)) (node (lf 51132727140427) (lf 1135002771931103278) (lf 51132727140427) (lf 51132727140427)) (node (lf 1892551) (lf 103360468844592) (lf 1892551) (lf 1892551)) (node (lf 3342661) (lf 9002893890470824935436) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 909808493555646484) (lf 1204357)) (node (lf 1400875) (lf 8265006115321614434320) (lf 7674755365147364638780) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 954863182198439990) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 882810542271004722) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 954852740864573456) (lf 828753594659684388) (lf 15944059559947)) (node (lf 7852204083) (lf 981886979388424216) (lf 7852204083) (lf 7852204083)) (node (lf 8929188018558074372242) (lf 1135024762163740748) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023607) (lf 990906273606893648) (lf 2023607) (lf 2023607))) (node (node (lf 46731190542357) (lf 837765199141748782) (lf 6936777503711955402790) (lf 46731190542357)) (node (lf 138001394393259) (lf 1135009369000722460) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 765688908842614796) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 936842186350477320) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 7231952437086679138354) (lf 1237135)) (node (lf 1026937276495052932) (lf 963862685006004264) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1153045214564942032) (lf 122607894986788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 7453151215494289850380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3228003) (lf 990873288056373268) (lf 2483101701)) (node (lf 12617859212) (lf 9298113855443775946768) (lf 8117504248913009967172) (lf 12617859212)) (node (lf 8191291231262545068174) (lf 864793390553235514) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584210991) (lf 1062972119954849848) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 107214866432024) (lf 129749620228132) (lf 9731956875)) (node (lf 7852040213) (lf 123151745384472) (lf 7852040213) (lf 7852040213)) (node (lf 6241820693) (lf 8265105231896812109908) (lf 6241820693) (lf 6241820693)) (node (lf 8389615675) (lf 1099008066416705644) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 963877534855512118) (lf 9002839863767970807850) (lf 14429642887)) (node (lf 8389107771) (lf 963886874261880860) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956933029675162) (lf 936825694683004940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 936846584397053960) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 963849490866044944) (lf 8117459203021131530290) (lf 6510092321)) (node (lf 5436399685) (lf 8265123222106065813544) (lf 5436399685) (lf 5436399685)) (node (lf 1925351) (lf 120959097602084) (lf 1925351) (lf 1925351)) (node (lf 3457327) (lf 882782497342357516) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 7748461254658811691028) (lf 4765048839)) (node (lf 1071961176664260750) (lf 123151744991256) (lf 8707809069770579001418) (lf 1071961176664260750)) (node (lf 7583965261) (lf 7896134310629814681664) (lf 7583965261) (lf 7583965261)) (node (lf 1990771) (lf 909834883244310596) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398537) (lf 92369915805724) (lf 945857082320945188) (lf 44533509398537)) (node (lf 100617327796375) (lf 123152819290136) (lf 100617327796375) (lf 100617327796375)) (node (lf 134705007206549) (lf 81370235961352) (lf 134705007206549) (lf 134705007206549)) (node (lf 114852675792889672658288700) (lf 801722100888010760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 927848738507571264) (lf 846777889042399280) (lf 14698111115)) (node (lf 1564859) (lf 6862972514117985091624) (lf 1564859) (lf 1564859)) (node (lf 53332555767837) (lf 105013292957716) (lf 53332555767837) (lf 53332555767837)) (node (lf 3227907) (lf 936852081955274760) (lf 3227907) (lf 3227907))) (node (node (lf 30239321546759) (lf 6862945479326081286160) (lf 8117414170323392626744) (lf 30239321546759)) (node (lf 99740291179273090748661770) (lf 864786791067549742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 6778560549) (lf 1004413778987139114) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 8707691942095406694412) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006739467) (lf 89619861536784) (lf 8707745989688981749780) (lf 1006739467)) (node (lf 3959873587) (lf 95662612267032) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1008911877164236864) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 1098987168514957382) (lf 8389566579) (lf 8389566579))) (node (node (lf 5570207763) (lf 123156241842204) (lf 990902974870536228) (lf 5570207763)) (node (lf 106115288719529) (lf 864786790262095900) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 108858027065352) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104664527037) (lf 107756703219720) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 270363) (lf 138551552344140) (lf 936856480001851440) (lf 270363)) (node (lf 1153027620231119008) (lf 837761894768394280) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 138553499295962) (lf 945837291984273428) (lf 138553499295962) (lf 138553499295962)) (node (lf 3490065) (lf 990902974870536200) (lf 3490065) (lf 3490065))) (node (node (lf 8486322024707295297670) (lf 8264925050528321617936) (lf 8117504242315940200504) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 8043735274921919152174) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 111063492804656) (lf 16577781959) (lf 16577781959)) (node (lf 3244363) (lf 8707773006888699510796) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1098959680723779604) (lf 1204359)) (node (lf 10994736881380117200906) (lf 954842291477512208) (lf 9002947960054632546364) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 100063074943030) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 990896933328093234) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797112474236461066) (lf 981874338628845584) (lf 93461709930532) (lf 9887797112474236461066)) (node (lf 3422855189) (lf 105558217064472) (lf 3422855189) (lf 3422855189)) (node (lf 6241820755) (lf 123152819290188) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 1098992666073096272) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 963877534318641198) (lf 8707745999584586399782) (lf 116558232961156)) (node (lf 138001260109979) (lf 1008911876090232860) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357895706) (lf 1004400582834143244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105591) (lf 103358119936008) (lf 2105591) (lf 2105591))) (node (node (lf 1826959) (lf 119859854573658) (lf 9002839868166017318962) (lf 1826959)) (node (lf 6912860231) (lf 1134999473396219944) (lf 6912860231) (lf 6912860231)) (node (lf 843877) (lf 107764957872164) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 9002677717688710758412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 6936777493816350752788) (lf 4630618117)) (node (lf 15839232140) (lf 981863891120898064) (lf 8707809066472044118084) (lf 15839232140)) (node (lf 1712209) (lf 1135009369000869946) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 909832140706365500) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 13086851096) (lf 882803388063301668) (lf 11745222795)) (node (lf 31339772796967) (lf 1008919572671741976) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045637) (lf 1008922872280514644) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 828739301008310280) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 864793393975787578) (lf 7674728333653995716650) (lf 1677893641)) (node (lf 68723839311901) (lf 1135023662652096540) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555817045) (lf 1004423672578670604) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067521) (lf 1098976173398310920) (lf 8658067521) (lf 8658067521))) (node (node (lf 123158188531856) (lf 1134986279256260624) (lf 8117477217419641045042) (lf 123158188531856)) (node (lf 5436399625) (lf 9298167911833444024360) (lf 5436399625) (lf 5436399625)) (node (lf 1990891) (lf 129749620613156) (lf 1990891) (lf 1990891)) (node (lf 3391797) (lf 990868890009862156) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 7231970434992514236436) (lf 13355901063)) (node (lf 26941189333009) (lf 819747494782369816) (lf 8707854109065387671632) (lf 26941189333009)) (node (lf 62127843418129) (lf 7896161332227578953792) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 945863680263340100) (lf 7718199347) (lf 7718199347))) (node (node (lf 82209907429036952849072136) (lf 107214597963804) (lf 882808885621522468) (lf 82209907429036952849072136)) (node (lf 9076653869361651925142) (lf 819747494782369820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653364884) (lf 14965571592) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139105067245789) (lf 891794094777597960) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51129505521685) (lf 1008911880586788928) (lf 990893079265738800) (lf 51129505521685)) (node (lf 35738222010417) (lf 8264925063722461151272) (lf 35738222010417) (lf 35738222010417)) (node (lf 68725718556749) (lf 1004400583371014164) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326211) (lf 891820483057057800) (lf 3326211) (lf 3326211))) (node (node (lf 88859811084653856798556166) (lf 7895963147455695224848) (lf 7453367412465659838520) (lf 88859811084653856798556166)) (node (lf 120410416439435) (lf 8265006131814288850990) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443613413) (lf 1004423674591936554) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 7674692288364302270476) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5033517067) (lf 756694357259911184) (lf 8117477200926966628372) (lf 5033517067)) (node (lf 102816619585683) (lf 95665028186136) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 963883575726948428) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980549875) (lf 1004417079669555274) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 138551552344092) (lf 1098992666072973348) (lf 12013707411)) (node (lf 105565532897448) (lf 981880382318559260) (lf 105565532897448) (lf 105565532897448)) (node (lf 712789) (lf 115455096930312) (lf 712789) (lf 712789)) (node (lf 9445872513900345131196) (lf 120952453365768) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 188431) (lf 1008919579315667022) (lf 1098986069003108400) (lf 188431)) (node (lf 680003) (lf 8264979106917989695528) (lf 680003) (lf 680003)) (node (lf 794719) (lf 1098983322371915796) (lf 794719) (lf 794719)) (node (lf 3375389) (lf 1062963868517138440) (lf 3375389) (lf 3375389))) (node (node (lf 22542605918217) (lf 819734302119346192) (lf 8707854095871248138296) (lf 22542605918217)) (node (lf 59928551710733) (lf 963865985285799982) (lf 59928551710733) (lf 59928551710733)) (node (lf 1876137) (lf 115455096930352) (lf 1876137) (lf 1876137)) (node (lf 3490125) (lf 9002947933666353479692) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 765693303735009300) (lf 1335435)) (node (lf 12550758539) (lf 79172354015248) (lf 7674737355146901635140) (lf 12550758539)) (node (lf 114912858300559) (lf 954863184077553718) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429788193594314408036) (lf 1098983324385181746) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731940485) (lf 89619862257680) (lf 101158828245028) (lf 9731940485)) (node (lf 4094107669) (lf 981890277923356696) (lf 4094107669) (lf 4094107669)) (node (lf 51132995625029) (lf 8265096221399022469198) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023609) (lf 1062970471157170268) (lf 2023609) (lf 2023609))) (node (node (lf 14228299908) (lf 107214061568046) (lf 8707800042780114944038) (lf 14228299908)) (node (lf 9224227824150620029082) (lf 116553870311452) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 882810539720867852) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056439) (lf 114354578391048) (lf 2056439) (lf 2056439))) (node (node (lf 2214830097) (lf 756683904919994384) (lf 7305793456577180106802) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 9298086847040151207976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942183) (lf 122608834625572) (lf 942183) (lf 942183)) (node (lf 3424553) (lf 882782497342259212) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10000375941) (lf 3342701) (lf 7674647256766074994708) (lf 10000375941)) (node (lf 25841409253391) (lf 95660598853656) (lf 9003074065242245660740) (lf 25841409253391)) (node (lf 44535523155985) (lf 927847081589702720) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946225) (lf 1004418178241675324) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892968591) (lf 117658683621400) (lf 990889780730806308) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 116555749425176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 1008923971792142422) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846250203) (lf 936825693675814920) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 927843788759089210) (lf 9003001993354556440618) (lf 1269787)) (node (lf 16980091067) (lf 1135024762163740700) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 1098955282677751820) (lf 51133398294605) (lf 51133398294605)) (node (lf 2105597) (lf 909828284765110280) (lf 2105597) (lf 2105597))) (node (node (lf 417827) (lf 79169937702928) (lf 9002947954557074407474) (lf 417827)) (node (lf 565257) (lf 7822239238048180518958) (lf 565257) (lf 565257)) (node (lf 1990819) (lf 860285396503117862) (lf 1990819) (lf 1990819)) (node (lf 3424567) (lf 7231925394598193938444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1677795335) (lf 3416479) (lf 8117414150532183326740) (lf 1677795335)) (node (lf 62125695688721) (lf 954855485616750616) (lf 9003074072938827055186) (lf 62125695688721)) (node (lf 62128917192721) (lf 9298113881832055013440) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 1062957271447494724) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170764) (lf 5100560412) (lf 891820483057057828) (lf 87970662170764)) (node (lf 4362543159) (lf 927833887449874460) (lf 4362543159) (lf 4362543159)) (node (lf 1761367) (lf 105015708942344) (lf 1761367) (lf 1761367)) (node (lf 139105067049149) (lf 1062930883167813640) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569877) (lf 1135014321366990912) (lf 891816085010481200) (lf 51131384569877)) (node (lf 96718788228421268288176160) (lf 7084369471799921393704) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 105181121531399715726983244) (lf 1004406080929234964) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3178765) (lf 990899676335603720) (lf 3178765) (lf 3178765))) (node (node (lf 100616656707719) (lf 9297915697060171284496) (lf 8707746009480191049784) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 954858784151928878) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798631) (lf 105015708942384) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 7674728317161321299980) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13624254603) (lf 878301992559493136) (lf 8707800032884510294036) (lf 13624254603)) (node (lf 837769598262853778) (lf 954863182198259736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 118211795902611) (lf 963886874261880908) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980549845) (lf 1004423676739420234) (lf 16980549845) (lf 16980549845))) (node (node (lf 12013756563) (lf 92364077334563) (lf 765703199339659302) (lf 12013756563)) (node (lf 67623924949035) (lf 100060658843676) (lf 67623924949035) (lf 67623924949035)) (node (lf 712729) (lf 134148203733000) (lf 712729) (lf 712729)) (node (lf 9445872510601273245884) (lf 801731996492808200) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319063) (lf 963886881576763476) (lf 1062963868517138480) (lf 1319063)) (node (lf 1728707) (lf 7822284270745919422504) (lf 1728707) (lf 1728707)) (node (lf 1843423) (lf 105014769303588) (lf 1843423) (lf 1843423)) (node (lf 3490077) (lf 1098999263142838280) (lf 3490077) (lf 3490077))) (node (node (lf 31339370061861) (lf 837748700628860944) (lf 7453367414664683094076) (lf 31339370061861)) (node (lf 59929625501773) (lf 9298167915131978907694) (lf 59929625501773) (lf 59929625501773)) (node (lf 7315742795) (lf 122610311200816) (lf 7315742795) (lf 7315742795)) (node (lf 3539279) (lf 9003074034455920082956) (lf 3539279) (lf 3539279)))))))
set_option maxRecDepth 524288 in
private def p35652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1642299c5810a6514be2c0852e8a5b160429645318b0214c22c7c57f0b1d164e2bf8592a7230dec9c852b58b064ad2967c1c5259d4aee1a892baa72f010494a52a983824aa21c7c043071d1dce42a8772a72b03e408e47858f0a05ea3cfc8550f3d1efe42a87bea727053c08f539180b217cc1d6538f817602dc013538d8ad216429c5d02f22ca056c7db5275829a49d29c4c49b096a12c4835448f86fe123a9c3c1a106524e160a18166a70712a491a5381834620ac0b387818fba1e029bfc6b906394df69be937f02be0584758537f9dba056c760537d9da63ae40ae8f509fe30fbc2048ff0a6f741c424e9238a6f3422491e84a724b94dde38b871f0de9123e334848ea6eb0dfc1bc84d8a30b45dc81984a72309123e081848ea6e70df430a85c0863f0d3c18f47ab8f9e1eaa9b8c0f9092117c62f885ed0e614dbe10c831ca6db0dfc07c848ea6d71ae418f536986fe123a3aec81f0eb94d9e0e085e903d14d96054824286430d3c1905363869e1ae4190425186a609429b0c24d26bf18e431a85c0a6bb06f40388216a6b704ec09b8f8886df1d241b75359a6b24d6c7f183ef1ff54d6e9ac935b07da3f929adc3f326b33fbc7f684051fb94d5e20083fd07d648a2961c601037a01c496182170f461d7a9aad3551e2a032c7d55355819a033c75b5353a04a04dc78a53518e661b3a9a7c34f0cb6197c191529986ea180c94c9346a69b0fd41f8923aa69700dc9a25349869e196c32f831ca68f06f403b8216a68b171c1c347e5903e1f929a1c405080e3b0a9a0c5a70b521b12941c5f325054cfe0898166a67b17442f49304a6770d343a481b506d54ce622f87390c5e4cde41293359092211c32553338e9206d41b653318c5e0d2c12f80a904814cbe42e885f10894cb63a1836ca6571cdc1ae53298aee1ce422f8588a64f06c41b652c380e24b0a992d3050e7e1cc2991c1b3260116563a48594a64304ec09b9046a63f1a7c3538730a63b01dc10a47b5843608741f040e790ae1ed2070c0e70302038298dc25904c627922cac57f036a165298cd3190b9a172491f5319a1ce17148745091840207ec8485107a14607dc8835317a62e48c42e5925aa62f17142e39232a62b170433b8628a627040c24942c186920b02988c4f509fa2aa213dc027251209ec16b530f80fe0f723d6c8690f594c3609b930ba00607dc80c530990464c1e42f8778a60b1ad435985c0a60706c4980c0b301c94bfe854910903ee3c7a97ec60d0c7907ae0e081eaa5f701fc1ef528383824a0a977c34d0e8e0bc41b74ff59fea48c497792249feb4bec1f883ef1fe94bee92684091fd54be60fb90f4a5ef3d6c7bb83ef1ed94bd61a6836ea5e705d406a52f1828a145a977c3f707de3f7a976c62f04b2192a218c585017e10c2975c07f07c14ba635d84810a5d4b9e7ad8f7708123afa972d2e52462101c7fa52e5880a102c7ef52e39fe6495c204922ea5c302cc07052db8aee06bc96d858925bf1f64413c829104d4b761a086f6a5b706bc1b052d98692072c317824302ee0b0a96bc03f2546009a96ac6b1028e0c12969c581069e1b0c398438d80860e32968c67f0df14b3e334810305054b3605992cb8362037a3c7c6590d1617023adc78f10b21d6a964c0f7258f00fc08a52c58d92102c31152c38056100c0658094a58317fc31052bf8c02188295ec7e11073214c41c52bb8d3204c416b47ed8fda215c3ef52b9804200341c652b78b9600ec25e8386a56b1a6409884eea5671fb442b875ea5631a6c3508730a55f01041c652ad830205fc128872705b1047e35b852e8233047c0078118a55715fc2ca52a586fa4a92954c5e904160b2c02a81eca54f4a8c08a52a58c2a02241ef52a381ea03cc0cc52a186f217641c644318c7610c294fc37908360e342d383de849f0d4c12746ff8b0a18ec21a46fd8dfa1c5437f527d838a49f294ec58508611fae40f87ea8fd3215c3f6474d8e9a1fa21c7c379071d426e30085ff21351e8e42b87a2a537180494d480787e645ca3a8c751100d4a6e41b8622a5330f3c3aa87a8a52f188c3f68857106d1e6e42c879a871f176c1c7529586f217541c6438f89a20e3a125c35304951fce1bc838c8eab1d543f952938f3621643d2479990ae1e623d3c8530f4d4a460d4857708aa018c2c4928f81b24a36412876d90921db2945c12b025e009a944c12d0252009a943c581016a02c401384830a5e14b430883de86db0d341b652858152096c06b528380b207b2940c7c310d2216a1afc34506bd49fe2028f74a4fb03dc32f8282a4f749ec8ee83f123d149ee1fa840723ad49e693c91eb0812475a93cc3f707e2477a93bc40923fd071e0dc81c6a31b07042d8827903dd247e938918d123e4374145919ca4eb1c7438a821f064149c693882a105120a74861526da4da0a8414e90b0923f0a3c15290b490f721ec4ae888704be244a43dc87b123e096c4505273a1420a648a1518da31a49c69388295055642ca938d0d50522465a937c25d04ce278a936d09f0556456a8c6d0c5231a0a648e94a25944a49ae2278459088631ea512ca25192e116c50f4a25889a114421c8a2490f70974133887aa4d3014402a8198a4cf01041c85265807e0472931c4990956420a7c1d26324ca00ac0178f82a4cb498c76380351d61498e016803300723aca930c1af06b9) (ReplayFast.packedGroup 6 0x19c9b254378e2e1c7c37d54359f6e3ebc1f68fb0a8670864117543187e245d2a17c6910e6150b61e28631082d50ae35e831f2853198c39842418c620902a13d427080e0fd48b65427a2e60fc48bd54258d820c82998c62f104220943d688412662192410786190469508e35b85650df55086054862f2629507e10c93db03124d8aa0ec3370e6e0d7aa0dc5550e6a0f3aa0cc2190e2a1c64190818927b5505e412884125d94ce612f9338a82b4f6c3908320a827050ca08c6af060d503e2ed8390a81b1cdca05c35f28131b4441a87d2a80f019406b464d814605d4326533d8e724cf4994540580820e2a9ecc73b27b1500e0ba93e4a8031e5c3f353ff8f5a1d9a9fec5650b214fee35883c50a2d4fe610e8616a7ef027c07053f5a5120b629f9c0ad08314fc63618532a7df05040b353ed813e027401353eb8a6614c423d8572a7d3117c13393b2a76318b49d853e7807e02829f2c35f277203529f0c6bd27c14f8e05880e4a7c3052413e8322a7bf18bc12e93d8a7bb02cc9edc219049d4f669de884d0c914f1630e87330aba051435683c50da24f1428b4785a60e1e12432c6d10f031e0443253d7816a03929eac1470d620c1a9a5c169269603529e9c1470a2d4f4699e83cea5e74bcc0b453cf8bd207aa9e6c5d907114f2e21b8594a79317cc1d553c7828a15243568516a78b1f3c43153c382a21b0c29853c1821e059a326c307041e093a323c64d0e0a191a9dfc1a3079d4ef60d093bb8e760d7a9dcc76f0fb14ede059824ea76b1cf41af53b38e7a0d7c96fd2df079d4ec60558416a7471cf49d153af87f63eba9d6c16926120f3a9d5c6b70a6121363ed884ca75306cc2c853a783664aaa9d2c7750fb14e8e17687dca743072416d539f879e209c425538d8ff21d9a9bdc63b049d090e3188242a30b4e248c2536f8baa0e229b2c0d726c31dc4325534d82d203649a5c76d0ef94d163a887e2a67b1b44995c83510450dbe1a6836e8f171eac3c5531d8ea61e22947c45f251e4ca298dc17b0e254c5606a86490ee31dc442652f18d5a20a2972d0a30b9642c2971c0b704951f363e6882aa5b7040c3348284a5b3002c00b811ca5a31b3c2e286d0a50f02bc943427b86a209ea962c5d726294ab61a99360a533096496c5107a7124dea848d091220d4a162e292c4a4c30d1496d486ba5ca4b8a434c57f2719219e1fb934c90bf10249a5485d80ee4a6242cc34b26c9215e1a9936e90ab099498d485383824cf2427c345265521261b89344908f180c98e47b586fa1ed2414c57925e1207e0c192ac902f1cfc9684361868a0d82120c34b0481084e0de8212842f06f410b4215837a08521e9c37507a516260d59284879f15dc2c442c386920b0a0ebc1bb03ad07560dd81d484870d2c121430386ea0f3a15fc349057d0af61a482bc84eb0d1c1814211837a08420dfc1bf04e91f761a2926086bb0d141ae435b868a0d6a1acc34506b10e1e1b8838688eb0ddc23a439f86e60e7a238c37708e111e61bb847888e70ddc23945178af2145a20bc57d082d1e1e3ee87868fb71f743ed47cd8fba1f323b8c7dd0ee105ee414817a8eff20a43bf47f790521fda3fec8290ff91f3e41488168edf20a43b7477590521dd2004c7cf00111e5e3e787968ecb1f3c3b24753903e1d4a3b1c81f0ec5202640f88089083212442347fb90921fea3d7c8490f5d1ee642a87b8906b217c42e481390be204a3e2c85f0f891ede42f87b6906321a4418475790d21d5a408c86910211fe643487f88f8721a43e147bb90d21eea419c841109d2076420881c901f2104407481b90a6206a3f7c8530fdd1ece42987b28ec3214c3b0480d90b22032416c85710591d2e42b874a9003215c400471390d61c4a418c8670e25168e41885a2905f20bc2d1482d905a168a3c5c8350b451e2641985a282f71e240bd47878f1605ea3c1c78702f51d5e3c1817a80131d5c00447538ea600223a7c74f00111d2e3a580088ef3068c2bb85891046217c3bc814302ce217435786cf10424e7643487c327370a6c1825399808613341c84301868e0c02182c34706090c1e1a383068a2b15e428a44158afa105220cc57d08310f361ba83cc87a30dd41e843cb86ea0f2a23bc37708ed498e2599262a72716049c9537f869e4dfa08fc581023d0dbe0da836ea4cf0de4933537383864dca9b5c34f26d54dc61bf9370a65306b499453478c064d1a987c37d261d4c4e3349312a5d70df497552b786e24ada96ac34725a94bee1be92fa871b0de41c652af86f24aba974c58125d109361a9824c84a70d4c12944358b0a10d2295c5810a550e2e1bc838a87230de41c8438986f20e221f1c37d07c50f761be83dc87b70df41ed442f8b0a10ba216c585085910ce2c2843285ab0d4416a42d986a20b6216dc35105b5122e1bf848a86470d3c191431d869e0c7218dc34f063507b60e081ec83d307040f441ef838207ba13fc1c504fd0a0e0e2828289270dfc249448d86fe12320f3c1c103cd0eae1bd83aa89e7160c27944f18b0613c2277c58309dd0b4e1a882d285af0d4416b4287838a0a1a140c1c505010a160e28284844b070c11243ad86f60eb21d4c37b07510e961bd83a4874f0dec1d343df86fa0f7a1f0c37d07c112461bf849089d7160c27544ed8b0613b21b4c34d06d10dae1a6836a86cf0d341b345918afe)) (q (ReplayFast.packedGroup 6 0x17dc4198d9d0b8104766848725069e1c741a695631a8600fc07c8343023a08b426484c30de9558e68492bd2ac635fcab2c29b1b7135fe41e834f069a08b41138db51afe171c30083430d8e1bc431184051b5d558e01d834f069a1f9414d8db90686543637886ef1b5e36d42028848a57b12646d48495069e0d342558daf06861bc46dc84bd1a864ade07c9264999b333495e92b7069e0d341a152bda57a361a95bcd87256e4af61448d90a56f361c2558daf0de20a3c6dc4ccd9b0e342467682b7069e0d441a9834d05120a3c6c88db90686089c6bf8d83047619fc5df4851999a4af44288d089b3b33b40dd85fb0b5e168c1d585e11b392146a86834f06a20d3413f9471050203a432785b70cbe558c1a18db91b52365c6a186c7094e08b46da92b710a219d295bc4a710121f9423b92b70a160fbc9758da0aac736e46a182ad1b2155863cc81d6a57b333495e85cb1b2d4af6666834f06a2541c6dc4e63801e00740504d61870e4af43104ccd9ac2557c66682af2a660efc6804ccd877e33326b0d55f04da35841578e62aabf0d3c1a89470aabb18049424cc98a1a0f42018ccc9006200ac68f4cc999ce00dc664552d8ebe1fa4181552584be1882723c25f04ce29b26a4c65d26d11346268811a99db3524a968ced2a4a391aaadc5b70449391e72383b919cd33b6a9283bf076233b2aacc237045e182c11255578de654223c5c6030f164d1aaaac7a3042d554e2d78628aaa3099c12f8bd0aa9f182497d554d8a32122aaa5c8330ce95526140827f0b62551e00b81ee9cc70d3c1a88e632a0e383aaa2c07d0449550e0388094aa830fbc960553f8c2a0224112552d8baa54b2a9ec603060554ee133825f179d54e650289e704ba287aa9bc5af07bd54d600587f2aa5b3524a9687f2aa670d3c1a89506aa6303bc32884748eb71d6c0e3552f8afa02b40bd552d86a20d4c005952b8bd207baa94c4110186119aa93c8090f2954961a883532a4717cc02c81eeaa431824975551f8baa0e32a8ec0150141546e3c687950f221fa43b18839060602542258620aa33510c0b355178baa4e62a8ac41b2549544e28c92eaaa2301dc30183d0aa1f176c2659266aa1b0d3c1a8950b820619a414355098c1218a26bdd505012935266a48d7aaa0f197c1404dc580e202626e0c01d023536fe300935c9a9335246df828b053237043528dc4aa0b1d843c854f7869e0d34a7b8118aa0712549b755018de60d0aa7fc5e7075553f638e872b0d5135261a78351050251c432f8d49055e3712a7dc6c7068553e632e9370a9ef19fc1a147bb8f761f429f2c73b0356099c9f25401a802071aa79c5b1075253caa7ac1c303820932a79c48909e550a63339428a9e31abc36854efa09a47cc15790cca8b7009c9c7945aa9db176c95754eb849e094410e81dd0b8153a6317845d04be192aa73d2ab03024a72a72c23729c7182c31454e1830e14caa6fc1510d8614baa6ec73f29b719fc35454d98e8a1aa2a6bd3b906c153560a186af0609534e19f9362a9a31a5c16d54cf8a720f1421d924aa99b1d14a65c4672555532634381270585531e0d894c585ea524aa61c55d10c9530630e8a5ca6574cac36954938e8e4bd2a09c1430662504a432c33110c9504ea499412a97f4a2c27854bd90821df296bc07d03864b5aa5dc5490a8632e2a4ac1a32929526e0a183310d5e526aa5cc13109e552de29d8a52a4a31ab49e85229a6b2219c914840924a152d608080fd033152ce2a885530a722d12a58c47b09d552bea5785510aaa291aa57cab30aa6294aa56c43508c552ae2a885530a962cdaa54c1a7066a1cdca53c2e906b9529639b86ad0a8a502aa1dd18d2875528e31d80bf0865519e0939466a94351c448f549f860e52763e287d2a76b06bc9da549b8f860c1aa4cc6b127a5525e0a28543267d52560a186b10a7a0c1ca49d45d02d150860cf873301265082979c19f0ede1dfc97954918126067c22a941b291f4a3406a47b58c764dec05f82510f6a076c0ee83ab08694c5639c81ad26295236093868702f61f04160548b8176078c12840c788f613ba062c143068e067c0638163018a03243c1c7830ee604f2063c77b0eee1dcc3ab80c7027951dea3b814b04fd51a631d9468a9134dec23354878496063c16d5477a59e51dc14054858e921642a41c10d033a059aa40c1a308a6506aa3fc6ad0da11c3e38782c0a8fb51740b3547b85323c92a3cc33b266551de333852ea8eb1fec412547384de4b52998c25f266151c607b827ea8df04c427853d18e6a4f42a36d38f04a151ae1bf837d0a5951a605f8250a8cf1a1c1605465802e04523ffc7870ffd518e0a58198a71b4e3406b546185de4bd438b871928ad517e3c08168a8bb1dfc3e5486582861abc43281688ef315543bc545b8436093aa2cc3070a2e1f3c3e5545583b20934125872728a9515e0ec825128ab063c16c545388f64ad2a0cc33b2831514610c937b817e4dea9f7c7650fcd042e08593eea8570d3ca15544f83120392a26c5ef0755138e3e781450d5a05ec2718514a89713441c853b3835e4ecaa24c10f02c9511e4098822a88b0d7c0b494438efe1f62a20c0ab01a94c5631680ab2629508630e9420a833506410c836d02fa0604a0a543f8e424f6aa1ec1e304ee009aa08c14306625042996c1b1265950ee1678282a873) (q (ReplayFast.packedGroup 6 0x20143a887ab0fde144c77c85c50bfe53dc1cd81bb037a3b8c77282c52afe09fa1cdc41100120e6c2d1451384523b940de9347108e3b9c17c823b04fe0b14771439980863b1c0778651092a0e621cdc5dd073656021ccc4750f4e13842f38ef081e3030415780f0872f013c0eb40f18182010c2d080c1008603c41528ed081e3010c07880c10b9a19449b784950052003c0058397038e1e34400847509be1384a7f8ed6872f07c41cc9567072d0e662d88283058a0e5e1cc8ec881e303040218029001603c40778ecf072e1e342e682a51da2071c0f88ecd03e63b241e8c5e92acd0e5e006804303a603bc0788ecf018217340dc865126de003c00583770f461fa440082ab1da60f4476f95690b62144c1f08ed90bfe53dc416841107520e5c76b45138ca21254021800b0a1611c426f83ab2af50f46077804301824dbc0e982ab1da611bc1ce86f309ad0e762ea862883a703040218029001e17ec2db81d301e203bc7678ec7073a1e343d182ab050a3b4c17c830926ba3b2a1cec5cd0b6e0a941418ed1058a3b240e3839983e63b320e9d36f01820f442db85fb0ca212540218029001e002c1bb83991d8e3b640dc85cd00e60e743c685a105560a9414282831da63b4417c8309058a3b2c764935d038e1e2c3d481d30ea50e762d785fb06ee2004416874b08ea137c1ce957c87334dbc060829b055e144c32a83d10b5e17ec328802900160ddc77c8ef300e61e9c4058803100a002440687ef055a3bb44178ef70b361bcc302860719a6335c24a83990a1620c409c931f1dd520c628485870add0e662d785fb07a610441d483991de120be03983f519911e9e24a800b0b3611d232ac1b9037a3be43058ee48a27144c15685b7001e0abc7728ee92ada3bb2289c071037a00a42e285b70bf6194424a800f00160abc77486550a250f46005800f0052010c24a83d08b37137c270859a8cab16bc2fd83770f521e9c4048753105e11d426f839d0b350f461e885a18b420a6414d8ec68b433b3c1578ee887a3185430485b70b5e19441bb828505060be41a783d11d8e3be477280ef054e06f40388dbf1dd61ea416288090ea63b8c23a804f09be166e1d58ef087a3184430682af054a334498f8ed0818317540218029001e3b8477d8d051a020f447c085c905523d54060878d038e0a5c15181f11e6e19547a340c180863b840778efb26de12541e88f8105523d540608f73001e00343d18801052e3cdc2cd83e10a1611dc32795828b3716dc30a82851e220be46df43d181823dcc77d80431dc203bc9b78495001e003430483e10a160f443d1880108ee195c2d0864f1e6e0aa47aa82291e22144e9ae82f905090f469b7800d01823dcc30483e10a163bec0218ee101de340468284950baa00a4007878d052e0aa41518f371eaa3d1c114883f1e2216642cd847710161eac9ae82f904fe0bcc32a40c18a263e0477d80431dc2340468285d505520a8c7aa8f4701820fd47bf86f3060718a43038605263d03060068efb00863b8414b8f3705523d541518f470a263e0403981b901de4dbc24a85d50052003c00580c1107e16642cd830307a21d7a181c00b001e00a42ea936f00863b8477d85131f02003414b8f3705523d540dc82a31e8e030441f859b0b3201cc077849506ee025418187f50fe200243a8883108ea137c270950c8607030c03983030822119cabb8f7887a30ddc3f488010e960c0c23a8831082213841d48f6a818301cc6808d050f1a1e543d187e90ec6026404a815d01863dfc37982291e22180c9ae884706060f4417c82390822142c13f834302a6030416383630331144e0218ee11df61754014800f0b920aa42898cff07ee1e34a8d87e92a523de267fc5c9107f0aa41518f47052e3cdc7aa8d011a0a071c0f88654906317a42f38f0d009e3daa32ac5f90b62178c142830d263d144e1fb85ff0b9201cc0dc8cff1a060ddc3af87650ec61fa441f879529ee0f443108623038e143428987330c5a4d440f885f910b6177441886550f11546e03985ff2a35560e14282f90612560aac2c5e70751560e6df8f10ab030ea4778557f86120a6c774557d87563b5aabdc4e11dad55e635b852aaaef033479255758b6207b2ab9c60907bd55c630a83e0aa5353dca94956f80e60fdc04a556d86120a12ab5d2b5050553de03985ff29ed55a614282f9061236fc7655567858a07b2ab2c6b90ded558e23083a8aa1b0eac7b554f787ee0c0aa5cc2c505054c7634c94b8a57b169c2d2841b07524a5e00a83de9c0f01cc2ff83f7252e0c0a6dcc035005e3aea6d4cd1505161a9468c4d9d8b9e00f40e34d9183e6071a6bfc34f069a35fa6a9c51926e1074615b8d18823b04744288d52839f06ec0e781d12639361e1f78d389ab30684a224d539b0e35646a982af1c3d361e6ac8299052e35da6accd871ab2354a32bc0f10cad356614586a51ab1361e14b82a30d4a381a6bfc6f10685195e32b847699cb0efc6724d4385223452666c3ef0bfe188a419c8510ceb0a44707411d90a2365c666811d1b1a361c6c882950d4a36e208ec8511b2e361c6668d8d023a342495e834f069a19d46a1834300763424ab28d7f0fca543233ac22d257a0d3c1a6803f068653dc3638db50b8e361c6d486570e4a1cac3358db906e206441a8872b069a13bc17b8115004a008c00b86750bea) (ReplayFast.packedGroup 6 0x155c1c1840ea5bf1cf40d3855125be52a2984c10d261158b609882daa6130ce4984562b821a044459a5381a7020f3ab14c53502d55666acc90f720220a6c85e55ef82de57bab13c17d0a5d58961f68fdeac4715a426e562182561242acbc5532b2d587e39e9597a5be1f72876d59721d958762b28530ac3713f46585619807a0e1ab0bc4ff197d58562218c52ac2711849d3561181fe0662b07d2791f9e3f1c1f78fc89ecb0ec47b2560d87de2122b05c15102921242b04c13105b15586ab0878ca51b4a3406843978bc20e5aaf6c0ff2bd9213e0d08337109d57ae06f95eb01c1204e40987d2ac0f52d42485605806a5414aa15603806a0004a82d505038d48860a2945f28fd3da69108f6907623d82910c3bf07724882b00c10d027905be2d08ee1052e3cda0b5c16b02de05b2affc039038d4c262aa941b261205b23bcc7350ef157f61d480bb049557eeaf980590c765682aeac0b32ba957e602a81eca1e3174c3544ee3840a07e477150eda1da403414d90b8a1cf4b6c16d4fa7a1ce3e9c1f890f0ab7b56f487383fd1f4d57deafb83c107763bbaafbd0e3077e3bd2afacbb50a0e299a87cc1510645025e04b90f121ce0fb487c55f380b207aaaf8cc55088231baaecc0b72bb157be2d08efaabb73bd4aed90e2aba71c8438c95d2abdb0c2c14255eb8366118aaf4cfa301923bd2af3d0f7051e42f2949d5af0231075e94981d6abcb18ec23355e38ad2118aaf0d5e11dde0ec477855e187720efc86f55df87ee105aaeec42100b20ea2aedc3b321d5576603e824aa5c7107495292e2abaf063c06f55d5816a18f2ae9c5690de957460d892f4ab9f52d424955cd83b20b62ae5c41d2549026e3b1956e812f025c87283f321c1025e1f7840521dd000604d8001012d1e2e01b878b10bd57260649542ab8f02cc12555c5904a570e4208642ab83091c31e4fd59faa0fbc7e955bfab7e43841fb8f9eab7f10241f78fa0ab7b0fec2018f9eab770fc47ec55b982fa062406f5255a47e49541f88ffea5c718f497183deab6f107497d55b58b5216941629567002e0a1a943c189250d1d6e017875aab131174ac4545ba9ea516aa75d35f29d552362bd948ca87b0714a1e55b38c1a0f8213dc5bd04f536a64288da886cb0fbc1b252518a764942a1dc05528754c562259314a843115ca1053df8e764f7a3bcc32f0ef1568e2f195a2a91f06b4a47557b8a7a55eaad8c035038d3c4601b8f10949b00dc5264ccd8b8e3332a97c34b2a5d52ee29e94baa85b02b4a1653fb828e4fea9f4c1ad27d1566e096959aa73315649cc4db9807a36e2a6ac33129a950760d0941ca837068ca0d55af8e8221a242fc37110bd211e0de88468fbb1cf43ee54f9899253e2ad6c0710c020852ad5c51907c151be34c946eab53178c2f28730873708641cd548180fa01e41275475879e51d420c532b8e7218749959480ab4f0a8c1538efaab4b015c1d354f3802e04aca7955a38c0a17442e055a18bd60ea2acfc05303315676ace845b08b2113450f559dab3a28e42278a1cab3b11742288c96ab37077c16c5599ab320a5c15791beab33420414c903eab2f565c14c829720e9565e81d82af236156569118299233d1d6e0fb875b00d5564e67681f703e63362ac8d429050923062c280b5033122fe45f88c10b81563e0d081ab034e2672908c81b1009480e901840507de4842901d20307e647faac6d58d0226043454d558d948a0444589558b84de0acaac4c62d0ca9496683e90f3055e4962ac3c3412659560e31985c0a91f097c054845f291e4ca2930c73d24c15606055844b0c5a1062a42c1b5290955fe043852107c155f638c87210de9518e2c09462aaf70514abbc1a302d1376e7448f0d1bb555b6157829b1b1110a62148b32aad3176c2658390aa6b0864a694b9b887a2e6a9f7c5830b0a4fbaa8dc00b07212e765da844117395436a86828b053a3832a86ce230522382aa5bc2c5050151162ec92aea51f06b49475435803a0452a13c08d0465502e07b81149cab118c72a54038de615baa00c4631ced3bce2bf8581099e3bca9f7cd7d2722367a9e4c5830b0a54d41d347ff8ffe105a288c5110a1e4c6a6e1cdc3272239aa9ccc57f0b02150c2a78c90a6bb197c9a3c0f705094cde32f956ca6271bb42b74f738bb24e62788c3f1070d3c362c08585011218541f14ef38de215b2772c65f05093b2e21d8447156135865538453157120be133882e99ff160c2c085a2999300f4a008386949b101c1c340f181e2293456485551599293629e854915a109060568240907f4cdc1e74831a55e037a417c73b0c5a06ac225882d8caa0d823d3c73908be4cdc994478ba7de55ba1adc73b06b5195699a87d68bbb08ec0eb45a386fe4c4a2cdc5810b0a144e30483da88ef157422b8093033e1ccc19b826728065112214cb370a762cc21cdc6c302a20c821ccc7370d5a502a1b2c5ff0b8e3582108d4272869074e02c93c881e32934a5b8a4e818303c40218ec701824dbc0e982a71dd60ab477685a101de334c66b8651092a003c006800b08de135c1cc8ef307be0f8428585210a3e159c23b880b0f560d9417c83091dca01c41088ee726f608ec77182c5231a0a0a1b2c27f06860b24163836306ca066421487308733010c76382a71dd60ab477685a101de1944014800f00160ddc03983991016)))) (q (q (ReplayFast.packedGroup 6 0x2952426c84d2e5d5cee27c8baaab8b1ce4ae283ceab835cec5c352f98bda570288fd11f25f23dda5c5cb93088e2e2abacc5eb084218f2b96d3bb109b2134b96553d80ee54f29c9d3932ae55d5e6428c83088e31d2baac1c304615d4e5aa8b7f04ba2e9aba8c25904c62442ba7d04720aa12948274efd84063bf28c5c5cd23155d3697b83e507f63dc288ec3e522394b9697285cd0b9e45da254c4a9097a129c8fa44a9a3c212a48ed574ba2ee12d4814574989864e52ba3d74507820eec78c57459e3e0efc8b757438bc65d062e885f8ae7f0964536573d98de09645eb573b96f20ca45745739976a09745ab475b80961d6ab53c3292d4d5cdeb9b844d08b225a2b9bc965089e266297ec739107d497e21392fc9ef712642588f7aa46f497c91f849b246d497e24c84b124bd5b9e33496e6ae6b1734b0245c78b8e4c628a9d15122a60ecc78a57258c1e18f2b49d7252d255caeb95844f08b2311a32ac73b0caa4ef2b99c53d19015a9e0a18d58ad275a9cb49448da96a1232b98c7270bd658fcb505083a1061294836572f8e760d82b96c73b0c915cae624844d18dd5ca609b9044ae4f21349dd5725ad4e069c0d08a4eae47040c26c57218d5e050c368571f84320cfc1184781811a08ba28ac6ad028a152428a46d18f021b42b8ec37f00260de4012971b822a13523e6d41b0f9a5042b8cc0c70add122624484eeae2f12042b9571587e2479aa2ec32d25aa5174a4b57138f72562ab88cf4701923f42b7dc551079d5b7e306841d07b55af6397872d0c1e0894b5e808103314eb6b7d82672dbd4d662b386f4a45306b49d64867a6b248a4433840b080e48aa9d6c0930aa64eb2b87c1232ca15c367e580c91e815c2e0e1822eae130ce45095707aa7e08ca9e0c55b27815c1630e94f0acdf59bca08570382fe16425ddc5690df127865dd89e0a3a30cb41978b1aa397471c8e883ef239558560869614acdb59b4625570180fa08c20b6c19d021a0ce42ae816d29515bfe1549080adf3097c5f85551aaa25be462e56fd834e06744de56fbadbe096c60056f984b62fcab7bc19d2deb0434b6456f3941228b412e89e8ade3181431456ef97b60cbc5e156d9adb2284a5e0c6270b812eee5dd826717815b5eb6b8a10ab2f1cf4acb528da51a0f3ab76c64110c95bae73192c6add309744dd56e782061242b72c5650de95b8e7a383b323c1491e919924707663de25ddcbbb18155b8612f8aeeadbf31cc12f8bda93f7117c22a8c4893c327d44f089fa9777097c5dd49c9866a0ccc4e456dd913e09744424bc184b62f024f0c25d13c14b76390871925b95b6e5f2825b18915b664f9825d14755b565e7861d17b52fde5fb96d913d55b4eb6a96d297ef2fdc12f825b18c95b5e2298a04adab5b5413396d697ef2f4c1338bf6ada75b4c51c56d99416097451956d598de096c5fe4e47adaa391c4d3825d13415b5e12f8bd6adab2a8c4da825b14ed5b4e4f7825d141d5b4607c84d2ad9f004400f80a0ad9b4bd40bf82d8aa3b002ca8e56cb9cc60a12b1cc7210e4e58e2b64c26f28f95b1e37993a8ad8b561c31456c38bae18a2b60c72f0e5a03ecb0840e3836602d423080e2ad7f1cec1ae56bd810a5a92b5dc5b50b7618f2b5cc53d18895ade09182bcad6b09745f856b387e241ba928c61d24a15ac630e93d0a02b405414d90c0ad5f197c141442f816a10ba586cb0d185e0cb458c56ad85324102058c0b100b55aae3908227063e5a92b54c459089e2f8c12e8c469687154c29c8b42ad4f06bc0d181a914895a963078224ad175a2c58b56a3a752118ab50c5eb0749575e0bf95d6ad3f02c4096805aad1b1694b4640198032005400581df2512016a566ca87152a51cc566569d948a0ce4552569b959e2a8412e8a7484f7566c13d54bfa8c252fab4cc94f08722532b4bc32706660cd4587565382fe594ab4ac10d28f95a4e550819d162d59ce32f9672ad23070c119568f8c7a183c1195615866659840b6d44302d957c6af89615088e114c61f568bad162d1ab46c5a70c795a2e12e8af8ad1315742a48c90ad0f068419996612886058a586c333064e2c32b42c333066a2bf22f8c72f0e421cb438c85f0ad0718341ef5681816a118ab3fc07b00f20662b3ec0ff061609fab3dc053075159e613794668be317c40f756778226293aa27c17d289d59d607c8114ace7207c26c567183120c8ab37d28129e159b62a48c44960304340888b00acd715a4a42566985ba0832a43c1c303820714a4356678666525a849c6ef0d053c267848201212557762f595dcaccb178c2fc5663ab3257bc1db90ecacc30684199835cacbf0704106565d8b6216dc31e565b8afa048c0625659828654bab2bc56725d1595616b82d5025a07aab29c18f01c9594619680c4ac9f11f4277564d82fa0db2b19c55b2c654cfe0a1832d267d592e0e081c505a9592616d9647a5b64ad2a3ed4d50662050ca3e55838c6e560aaddd2132b764812b22c1b52989590e0ec82f32c11590623e963f89de13ac09783a8a8c30dfc1bd84ea903f07141bf86690b810bbe177946103b2207ab1ec6b1028e1452b1dc1c30382571a807d00b201e0fbc80a5597835e0cccacb562189e2588427556398a66061c279563782222b82b1ac6ad028a58ce36787818f02059ab18c12316bd1b4e2ab86710da558be3df82c0881f) (q (ReplayFast.packedGroup 6 0xd40dc81c71c361e3472d874b01da547c6b944659a6e00d40dc81970afe06142c28dff01be080406493c91cd60dcc2e98dd71cfe01cc70d8e5b0ebe02541f584651d211d7e6e1875f0e9603b46b980432895375e2c085851e1a3a6c6eb96050b92144c75153c9a792606670d8e5aa793176c9e44dc38b061614025804d1b853a6e2c085850b360f6c1ee8ea30b4e003420487f31cb5386e2c185850766601473540ed81de03b470d8cff1d35605e22997ccb02b1764a84459d808202820ebc0710b3a16642cb81d7042916760e395610f1a16743d18214aac355840e3581394ce0434574571384de535408997130f8d6046af980bf24d1603e0bf92f4b01b1a34275580b8d0219e42e0580986a618e439858079d6a3b1414c8eb2b00b179c1d254e1899628da0a7c14f29c1600e2db8682a8bf517c367436783620d9abf9d7f90b820f5429857e78af62c82bf2c57329bd5f7e0a886c3063d58561749614a68b276c22b8bb4946f176c1c4458f86fa175cbf243a3874610dcbef8a370b1e158c9a257df8e8a0e8aa70c14b004d50d625697e687af0034a1a43a387460ed41e08cee8747179c1d197df07ae0ea21d1d7f3074628dc23d9345afbe0e249a243d780161fcc9a243a3afe628dc21b980307461c9c390842729c213ba1d1c43730065ff451b818f253a0f5c09583a306f65cdc013843727ee5672c01c4ed09d6063c3938432b0031a34277817f2f095026a04835cafff510c1ae57fd8d1a13babd4c7412f515fc60bf96f2946f5fc43a297f1086e15e49d397fd146e113c50d57fd88a2117464957fb8e8a4e9abf8c5770af25fc29f8c15127e15fe635d86bf0b815fde05a8432afeb010c1c857f38af615dc645844f197d5fc6648844f198537060068dc0afdf179434885c0afdb010403f80a0afd712b472c57e98e8a163abf3c4b51ae15f9630485c0aa4f549cbed57e38afa15e403b860307a55f8611c9522afbf17549a257dd8e82163a40cc3cb10325f62703c6711c0d0f362be857907994dc626193709aa7130c6a957d98af215dcbec57db8af215ec3288470a42315e42bd865109425f6c9088470afb715e42bb86c90942157a9a2c3bb078233a2424c2af1b3112962bc857b094a19449a28848afb31b242af5345a68a11c21e5c57d0af217fc1e543cd80e60f32bebc15d0ac111ce2bc857b01de11cabeac3cd10331fa440c57d38bb20e32be8c74306d136462e78d90af9f155419b93e8af9b1ce41e7561f835e587abe5c6770cfa560abe4c3510d1e1cc2161c6850e4e0b0c0e48250af8b098439d8b58aae30224ab8526980b25f223bed26903dd1db6be282af053240e2068c1a5021a024c0b5877b0efa1dcc3b6813d02ee03427e0cfa505323f02be4c5f307515f1e34a84f0af835f04af757c5a0160a6c85b57c3a8520a0278dc3b11e355f061dc90ecaf7f3cb41d88f2aaf7b421c83783ed20f15eee33286610e615ee605b824eaf6f12fc9e657b58bd207b2a2ec26f28b95ece0ce819f1351196632d86590e615ec61a09332af5f1ae41914243815a090a3b8c68b0d1217022c4c45d0e7616243b894e8978318945e057ad8d1a5372a6bc1ab29ad439e34c90e6af5706cc3a492f4ac931a3c0989648af5315a42c757a7aade4acca7b54d7a9ae035abd2c2672e5d5e8e3a395d0af432dbc1318c34a033072c80c579f8d6e5e7639f86f489cf139c02b83aaade71a342784b598c5e02a4a1c49cb93962d644ee825b170d5546aa896f2adc717bc3984b51adc647924e5cb5104ce09744e54b5196a2097c4e8579b83a6094431d96a0af331d142c857978382094a029c053074d5e560d5835eaf2706ac39d958906bd5e4632e848aaf1f16c4b3d575faebe45cc8c484bd205d5e3622593e4af17010c1c557898c220f6abc3c2630c5a110c3255647ac8e4aea873c13128de4ad4af990e6af0b1d1495557838bce17e2bc0c2012ef120fe39c81a3107d5dfe1e2862d0e6618742a286ad0c86212c3e787fd0a2e05d420b577d95aa2ba412e8adaaef703bc07691a4ae7305740b09026adfb1ce439a8c72a73f4e7cb9c543b81f650eaa10c25f28414be630792f88b8f18642e3564f834a5bf2b21c6912c9d587635b961ca7e71a3cb2146318c624fcaa79c69129e55de62e495b0ac131a64b0455f38be657caadbc60d2b6d14462bc851089c715e427147ff8afa1ffa181c5d1060550e622e9438abf717b4afd577788425682915c26304ba2d4a8acd15922a210247d54ff59fea48ac1fd840307d23f72bbad7752eee0fec2018fc6aeef3f2c20491d8aeeb47c48ef83fd1f9d5dce1f491d6aee3101c1fc8fcaaedf178c2ea85f8aedb14740a9574bae9612c42599032aecf08243cf87d4a4d718341ed522ba4d60fac1fe922aa4d73f941f28fee88835db49359767088231f29c4c5e30c79441e883938909661264842561bac3632dabb6d26b2ece325abb5c44f17695da612a8be4aecf49ac226843919594e969d28358aecb061c297576390361f82bb0c3ed1fd52e762a3855319652e6e043852702a52e2e5ce8b8b08a62e6abafd75f206612dc814575f897612e48bb575d84aa098c5f94beb84aa2faab9ec0b301bd07a62f681e8ac37586c55f8ac589ea2b12b0dc5032c354e7eb9e825504c62ff2324c739273e1922b9cd73917095d6e5338a5b04ba) (ReplayFast.packedGroup 6 0x46dc20e8411235a467c02785e106e606ec2389039006600c4708840b234e4514a4f823b0f521e943f587530f360e7c074977b072e137c28c81f90926463c35397baa36f10242018009234646b48cf83f723424a948958071009e0dcc0dd8471207200cc0188e110816469c8a2949f04761ea43d287530f365dec1cb851903f25b7cbc4931f231d46b600484090806468c0188e110816469c1fb91a10836561400a805707ba14840cc858d235946d6041841f07b946ce1dc8f2aa35f527c8a2447188e204628d6c4090806002423191a2a177107423150b98a3e5e2284cc1ed26ce014412744718812002479584090012102c8d384c3234a133c8d58651092a100c8d183f723420ee48cf95150836179c895958524d20e9400a911109be0f742858471101645143d5949e9e630ee48cf4009801242641dc8f30a133547c7674f318012100c1fb840b1e6242646eb91bd2a2e40fa84cd03b2a2e46ba798d1b72a2e40f26ebd2bd08361fcc005800d2a6e0ea2004c009001a4a52026c3b91e6d00269b7840307ee102c6eb85af1e62002425f91b7237a42e4bb440099bae16bc1fb804d001246d484c91ad217346cc94f509987723cc2004cf311bae169c2d7936f07ee102c00487f300160ee484c83a9083646dc26591b8a13346bc26591b080133cc40778dd726de125401983f70ca20abcbc690bb2172185484c81bd00e20022bc6c5a70b5e1fcc85d91b380163cce20d83a8809b4dbc201840b237a132c8df82af217900261bb804d09c2002440584749e634dbc2058dd70b4e3ccc25f84cb1e6203043f94dd7a6de102c6eb91b31e6612fc79851b39bae4dbcbc684bf08160fdc20191b3236a0f7c20d83b923595e3620583f70806375c8d991b707be106cbb44dd788060fdc2058dd7236e46f41ef841b1e665da61dc91ae9baf4dbc2658107080656649b784cb0baa1fcc06083b907ee5da415791b91bae46c2bb4d0bb1bae42e28ddc00f071546ce8de91b32b5646eaba7c29905560abc81b519dae9e0a5c154919cae9f418c1489042ae73153c93053b9a772034ab8ac32927795c16172825d109958460a1833102d148862a49220ab03169cc0154f1a9e2277c1338b88a9e3098c1328a12a93f08ecad64b05ad2e4744582549d8ba218a2526c4b71499511e28c94f8a85f0d041b6538da93a0c0299fc583285d4cc624a81192ebd4b462ac933ea4a316a4314510384ce112cb964171878a1ac40a393fb0a2e20540b887fb082d09d610782748907050c18040d98296120c29640d381a605c406c47878692048c3c34ffb88a64942765c4af095a40ca6b0cd61159e2abc21e8ab69ac33b2c6b04d5999da334c0fd8d8291771cdc0a285491ab1201e055978c8cdf02ac9c695808a2f0f3ca2385168c370fbc403420786524ef40a1949e82172afc3a38a49220626b40cf88bb1ff62af40da93cb26622a340a194c514be0994999836f25de0c941a082dd14fe2b0413787330d5e53543e387cb0f861e7c3bf885b0b2214d49798167021653c496886cf011e024430d82af0cde073c10356078e120c12998cffb28f22af27fdca49220626b40cf845f0e725c147fd96112f9a02349988a7128322a345249103135a117c19697050e72581ab82ca4906820cec56087791519584688189ad08be29240cf8ffb2f9a523c4118a71260e50645468143065a55da914c4552451581e524814326662af488189ad08be48a4554544b86825f42a13d26928dd496e14d90b0a207496c3a381b11492440c19c932706764bbc5468a7f02861abc13783050f86216c5548abf27ff1cccb8253c983624bba92dd587158148ae3a3836ca20729242ae8aa8a1eb16942d886829fff02fcbdd96069ff729242a98aa89ff302a4317885927fe035a7f2c1f503ee3c5277ecefd22053aa6254974e9d233a447ff8fe707f63fda751c94d1296009a45bc8b7116a009a74dc40107fe3f92748ce9107fa102492d4e91a47e100c9194e7f8c120f82739ca9705c63012735c5f50bee17026d4cda91a1139761fe83f11ce5396e72d8fc71f960f947e44e5b9cb647641f591d69cb70ff4b8a4e4d9c9a2df45e78259189139369159769172936ce1fd8db29c6b372cb484e1b8eda46ac14b90709c1f0ff420490f49bff12642588ff89bd355c411a4dcb8b7616b43144dc38b7216ac3144d9783865e5a68fd2b52505339ea3795f32c1120ce1a881292c22075e34782d6806337a46768ce703f6012c41988511c1e00c472e81d71b9618046e18d970b9200bc0e3878d0f461e64109826f03a920ce0eb8031284d19d6064809483af37a40eb8d1f0cea032467346758cea37a467681f31b2d19d60eb8d1f06a60d3ca9f8e4d006239746cb9779006a026e04d879483af023411388511c6a19d46cb40319b2e00c41a7835303ae372c3058225003a19d41a7835104fd075e6cb8325041e08bc0468832806337a46768e350452372c6e18ce7009607ec1168d1f0062075c6cb4dd788360f7a6e1cced0476372a6d9c38110d60ff41fc8ffa9ae72f0437b4d378c02188a67dd7391f0a057c7d6475f963e321c2aa8c8281db03b46d9446585c627820dcc5830b0a6012076c1b91cb64e5c07641b99c3633ea076ccfb01da39fcc0c85810b0a0f6c1ee85a7257103b62328ea90b9a34dc07682011bfd03b603983751b86))) (q (ReplayFast.packedGroup 6 0xad4143878712fa25242be88f68f0f048c0cf85350f0e0ce408682e3104e05ac049893c904f1dec3b9806502791e1609183490f0a520a3c3c19f0a6a5bd2342c4f330d21a1405588b88d0b50642798685115a1c4e2de8025050a618a342d8690e2650643428143115d1c4e2be88b88d0b50641a4819f119a22bc342817b0f9609bca6a46858b7a16ac2dc85b306f60dfc090812709da22fa209c0210026028443288e50e860d041b6817d28325ec4279853530d20de41bd837d06fe11a4342890501263fd47eb8fe91fd6186436d853308260cb44a04413833e0f1420989972b8a264a342c19f004a006c010801306f60dfc4b5896112ce24f445b857d01564ca40a184fd1056258c3c3931d125113ce279889d26660c944509869111a50641a088751106228c0a18d270e661a144488953033a21c2342c56311124f1444c44f3914221d40d19869111a14d43168739088e0f3c4118827260e1d1cc34888d0afa0dec1bf9419110621c41a381431a4e1c4c34290bf30ca0db443f817f0d0e13cc44a50bf864a520a693c37d06fe1aac35786b1114622643a183412c9a14ca472c86511ca349a7e0d0fb052e470a693d485113a21c4281971d1121266e1f7924a91cb21940108013014223924bdc76f01ad25be87d90bf051e4342476cfc11ff923964b7986906f20df44728dc312ee0d049998469120a23b40498feb2c4a3fca4bbc37d06fe55e2482c455087e25da472c96f1b8623944bd8905004a006c0108013068222dc08a806326f925bec34837906fa219c4b088e512d6112ca0c9475127a25bc3bc948512cd25ee693897b1b86266a946c1812989266e1bc837d10ce25aa4bdd86906fa1d0c1a0942f266605f4a35899b132e25ecc33896a9a4f0de41be8d27251a219c4b79475868208da946cfef1b8523de13788f7004a004c466811502460434171965120453fbe17a944a91db0df447488e511e2533c4764d278d8e61a41bc837d2832370c433893d12c2239422596450ef2259a4a9c1130ce258ca432c95d30d2253c432895908d21ce444381ad129a18b422580ab00420de400988dd0142154c049928d28ea0ecc7ef4865929a221c4a7895d0042004c1be837f30da219446e80a112a6255435b85650a55254e44380930c5a112c055837b06fa0dfc1e281451a4e1ffc4598121024a13b44a94865929a253c4ae895f1b861ccc30e894d110e0084009837d06fe2374050855d012621947f78939078a61aac37c95909f651844a9586d834a22ca947c093251d61a631d9868b0d74fc44aa586986f60df405f8434a8c31a34a3046ff817e1bfac33c469299d61961788368b0c70bc434782d702fe4bbac30c68f30bf0b542f49654b0bb1994245585b88a6187432455bfa50651a27d3d5bf1f4d61662ad8b24b0af47cc87b829d242d61562948152b0a743a48f082a320e160b6c168b94b0a3099c5c2584f9726141c52e429385260aac8ce42938526405c14a900485270a4c15690c2ab4351a4ad08250b09b1cc42929846b0971b9c36d8730ae335c642b9566f866259bac24c41b2ae5611ebdd8490b06760cc5da5845834614f49c0454b8a72154c2a58b30b087141c5375841b07608ca740c40907e23a029e8c55503464f42c1fcbb716ee2b9cb4ac26f033a1574b4a583d8a0e4e7ac1dc613061e0892c1cc40707e239eac1bc52509b517863b685e0b06b242447c825d11f92d7e17482e316bd60ce4ed825f16ad60c630286070e6160be52a825f133d46968d2836caaa71694aa9582da35a099c4e95803b006099413189a6b05728ec1308c72b053098c504582784c231bac12d62b02262942c0cd81914cd608e34794dcb0430fec1f490e0aed351a4b419768b03f098c1308a1ea35b28148d68b7c938f271c12d8afab03b040c95a51e787de479abb4d2a50499302e60582e32ed1606e2818cbeb03326d41308aa2b007267c52d826714cd5f4623f979782565ff2bc6c65d09210f6605c83d8af1319dc33e85c0aeff0cec9ae577b88be1de2bb4c2df15455b6e51696db174d5d76bae90570962418abaec4b3096a481ab80d46925495b6e1308c5cac5b09941338b7e98630ce46185565825613baa9bc7432ac94cbe8ed849b23c1302e54282e918154a7e83884ad20d946f625984b1211546deb6d8a1e88cb119472351b58d1e0b6a8d9d75d17a2096462e51af8a3213628d0c4cf0231467e039809481d316dc074485590aa46848cf51ad84ca31228d2c18104a1468612b82551421467e4f8826117b144ae05a80af07bd444632e858e9c375c0411b4a9b82162a6a1ecc3d92539384637696c29a3f02cc12847eb834614f41e747a588a6154c324479b887a5dfa3a9c7452c251b36366932f0c891a6634c962c8e9b453414b90328bc3386c87444718a325b9a1cfc22106ef1b0419140e9843a4ab2027cd1f272100262048009009e44441fb91a10806468c0fc80e886e7184428f83e083f3106c93441bbaae24dec1ee40e9a366467a027c009081211c481c80330806468c20591a707ee46840dd80e90106107c8da83df254a14642d7912b2ef64694b3d807106ee467c02787530f5246ba074c409001246b48cf804f236e03a489583f72342102c8d38615011256ac8d284110bc2451485b81f32ef21e343a684e1073d03a60388409080600248d183f72342) (q (ReplayFast.packedGroup 6 0x24444a7873b11522544046969092b3114c4aac5532765254e46981c503864dfc4878143123a253c0e789110e7608bc04688a912a3073c48881a1021a058c98387d3294d253e0e78911038a070c192937f064e243a4a6c1c311f25b3c117494985e207140e082d505a61c5cc0748f98386561c436cdcb0461073e0e788d28793154c48a43c7ac0e0b020e7c023002222a408a81cf121e07140e083c705e20bd448688f904de0434802901b03e6408a1e3c1c50382205448682e304de043481a41cf91a6073c139c10d115109c60e2919d21b9073e0e281c306764dfc18d817d0312063418e871506d609c449089490382061c38f82db121a234c19c88eb123215240e74271869a004495341cf90da071400f81c10022417c8319037201240741b9956904e609c448a905b05ea415c1e383c911f200f42e781ce9293234c19c81c5004600444548115021a5d3c80448eb82a223aa4a1c1b32b5d25064a08499093a411a4a0d04f0966476a49ec63b2d0524e6316882c926b01fc9f349179d9640ba489c91712260eec7b2492f866a2ca2496c96d12ca23844a5855524c124a693991689247248c1dc83c12489248e7ba83b51ecd245e4898f57076a3d6a489c3b907820efc90f49058962126c91a48f7895a12ac24b923891eb150c2ad854f198923c667d938a91d707140e186c3064523a6b67970a90ab21544e548e58a6614b435b857291bb0cd41998b3691af3ec48b6840922f92336b6d962d30522752465d1ad303e60b2416c73b1059230ec019818917f115c21e89aa917b004c33c868129d522e603294d6916f3f9477e48af8e421be2456c68f05b122ae93d8fcc914b461c30d917a913b49547f8922d07ee3f9a44ad203242648141f6921882e314e421d8170911b063c21a487188b24bb23abc26528711c4e19893848027518400944e1ac5e1f1a1bfc743285d0de6931906d093a48d2012c26324c1006e31691028027006c012837900260dfcb8d84e1117916f624b906a89c3006cb8e84e08b7313642b845b3a65e12c424c91f48b57118c236837d816a10d21a3c73729ad006e1be8347003622b21bec4fb068d0dee11b823306760892010c73b04ba192a00dc3470e8a13842b485631b86006c27f88cb114a2334461861d06f60f1445c98692c2622aca1088708037009400d8021002613fc45b4347a8c222f41a38713131e0c941be89890e8a158c4758963112a26121bec3470e26263c19285bd0b5616e42d988bf0eae4dd433688eb03521cd429a837d06fe0434b1a898527e2250c4b181430d5e1de4b90840328bd1c4e1bc837f0de222ba1a3c8eb0a6a22741a3888d0e26263a446c5bd0b5616e42d98337117e0434a5494431119234619b9483288652a244ec89d26662622463d3f10add22f64bf85bd0b5616e42d98505117d1926317864889c313fc27b88bc86f70dec1be837f249e13849214895912a25c49e2898c912b61a4b098917112a50844c648b39bfe3f8424d8fe6915f1d5c26c48ad89fe231a451c62f04ba114c32448a1aa325e52271c34509c61f64a0e489d8b7a16ac2dc85b30a0e22fa389c02506f2004c1bf867f0e25226634786a8912307dc0f98f12911b0df41bf9387110e250c9f88984911308040f98efe910f06840a2816691071ab439b86ce90ff173c788487b80e60fc401a85cf0c060e1caaa87de90eb1a3ca6c4865831a1cc240ac68f05a91fee2e78cc88f0f1d1c9934757804a004c08a4713822a1362279c74706d110be38f87150d51104e38f86f6868f61bc217895f0eae0d1c010801301410d1e4438787085e257c20989590e2625541a3887b06fa0dfc2798fb10a1a3ed2279c41312b213cc1a3887b1f6d13ce217895f0e2625541a3887b12ba244c44380a90a6a15a44a688dd12a2115c0cf814501aa1da498384f28827257444383471226104c29a948f110e1e1e4a6809311b9104e4ae842f12be0de41bf89770826255430c87870a6e254433f84d28f0f0d1c489862f110e21ec0d6845f0c9110be46e895d085e25640d1894d0aba0d1c489862f0c3a114cae2442f929a0d1c489837b06fa0dfc3c3833112724fc43fd894f12ba508421788868ff725544a6855d068e244c20883c525e220543fd969928591e1e4a6895d068e244c1bd837d2842221c3c3894f085f11842174787868e244c30e862f0e6615741be837f278a10f44aa93f112724ffcae18860868f0d1c3c3886506fe0df443a93f112aa23744af833930d2253c012801b0042004c4ae93c51d4521d61a3878710ca23744af833906861e1c1a3886512be0de41bd894d1b86257430e920b07624812432c1b1245606c400d85b3298a4bbc0f695c7044e4b32413c227276d1e1e1a3958730de0d1c3abc741036616442b489510a0a22ca389c56512ed13cea2488b288270de41be886712990d1e43288e5068e13cc2094685ae9e4672279c4f311ea61a4474844b0b7a0ad401282830e26234413282e10d0a0dbc23591548d0b234400980250d091c4e17a836f11e2141c4524685914a045403186a52bdd104e1a388650b7a0094a0c828530c6235a1a3c86511ca13cc29a98690b7a00941bd837f033e104ca0c86850f0e0a144138713125a248c2be80ab065e04341a3814302ce1ddc3ab8121024a13b44974827b0c624d23c3c685283213ccc3480250b7a) (ReplayFast.packedGroup 6 0x228e1d18e9291370e8c73a489787463a2a449c3a31d2d223e0098239003e4e3a445c3312e4122260d19380910316c4b3948738a9258d2434c3812e991e960ce93c08f03069cb0a427b8d2609ea2d6c5b12c8114460ce930888930d24a4643c98ab22e7217ec32723a10bee0d0966683fb22dc846909f03fa3b9a15dc01f0576096c12f895a85775b7400f42b9a35200247df41f5816a4a7208bc8e9057607d43a081c32e1608c49d38271011a06cc3a0857f003e08e401181c10022118494a96bb041a1a7c43493a9022e0474c2542718b5a16d42fc423f803e095417d423d8e82508a0fac94d03ea07140e182bb26fe08f446d832d126d08f60fa81c503860aec9bf823d064e236211ec33303eb08f40fa823f11aa2534492801f126609744ac8926847f07d40e281c305764dfc11f88d904e2253449b4271838a070c15d937f003e251c12e8959127508fe137844883eb08f40fa81c503860aec9bf801f069607044a288ef1262050c22488e9046223e430c895713324f7c0d0873b0c5e09741d19105047e0ae211ec1c3003e252411e895711de266412e873b0f0225940e281c305764dfc4a296a70a6a15642a3898104e2264211ec949047a07d41e482fd08910f260e281c305764dfc288423d83ea007c0e083c9047a08fc882451190e623621e4c51112920f242bb8949038a070400f834b2eaa18643d28255035e4ed43ec817b024246d23d2c01f11b6256c4a581a30c5e09643d243c9803e08e447e9835079121e635586fa83eb0aec0fa932d11d10f26467890912b224020fac889003e08e40e182310c3207d446d88fd12ae256c4a581a32ea218bc3d241f5838608c430c970b011a222443c801f0382222c44081af065223cc47083c9119e18bc229909721fe07d4426488b911221e400f8239038623bc9cf83292241222643c801f038622244ab88ef0652448412e8998911321e40e1970b0462023444488db12b6252c0a181a30aa6605c4119307065a05a2444c619011a007c0e081af11020ca447988e10c5e097422996691099220615d801f0b5a070c008912104ba23cc4b494950aa6265489986ed0ace44d44c18391096244c243cc1c503860aec9bf88d9128a07140e182bb26fe21ce49b81a3038a070c15d937f003e08c430c893b128e154c451486d87f248123eec7d906b11a1e2a494828a2307140e082f31029112600f81c50382070c89491430476443a20cc3a31c790f2600f8255119d0bfe01b8dc485f709644ad42bb838621b2093c2f509e5007e00f81c10386571c093801f10f20f242344127803e0bfc093963b1116239c224889e824f0bfc444801f024e07140e081c32c7653d412588770e4e1c8405181890302063ca438323298a2214440887d121e06bc1a4887305be09bc0a1961f291a153c29e8893111e031c44b4127824e0bfc444801f038a07040e194f504961c64390818903020c8c15d88fb11fa0db41a088cf0ef2242a15dc01f05fe049c15d850711610aee0e181c1251a092a093c2ff0aee007c43c81c10386226c09382fb11a653d412587270c56028ca4382bb12550bee00f82ff1136049c13381c50386451c17d9122824f239c093832911e5049e05581ad0382070ca7a824b0e4e18ac3908189031e521c499812705ca2322093c73d068a1f74b0f87d90a6a1ff420c841707260f0c27885311316265434381270a21226e00f82ff113607140e081c329ea092c3909671128d239e43c8978913721e4133889b2766234c49f88eb12e614f447348d384ce5e4a44dc87903860c94469893f2e1608c4046861926290bfe1e4801f10f225d44448907133218b42be81c50382070cb1d94f50496226c44587270e42028c0c48181290e0c8c4988945057653144ab42bb869207140e081c304ce1cec0d591472246442417e82b985fe0ae415d931a9113007c43c963b12322224445889f089225e2444c1c5003e53d439081c30382092c0c483230e4e521cb1d92ff122a0994440887d04de222485e4915838a227c4a38933122a232248cc01f2c760f240e089991136099444592fe922b09bc0318f2e91170f2400f8879122a222c44d49158792007c43c845f089625d2488d0bd219a0a34808490f910a220419488729117111c445490d8aaa4eca469c1c503860c6c18e81890e42365a454c6af0a8a0f149e9401b8356006a43cc0bf0c76365a1e4c01f2c7653d40e094690386092c0c08719299509ce98387d306b1007e00f88d284e31adc40b401f84e609c40e7801f121d073e0e281c3067e4dfa00fc1cf12220ccc0d0891d0e7624341ae87d90efe4e1c1e4891b039e244419981a1123a1cec486835d0fb21dfc9c381432d0e023401185ad003e16ec00889150126101c1fa887901c60f7c3f9811520cd220e35b86f884e3220c0e789111242234c19b89530fb21f443bf87c311522464475890f068653544a78107053609c2454c1cf122205142a488d11151253e0e78911066e06840a18163011a5c2a486c1cf12220ba44544883923a253c490866d039e24442df81c50b5a0704341833512a2246c3a288d312a61f443e987c3106a220c48c88eb0ac6243c2c894d504de05fc8da890c9107152444149518cda25444694953839e2444a5488a892a3073c4888921066a15549958914929f24744698953067e1bbc4878143039e))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa2144c2dd030a03b493e8ef32a1a36241448d949a2f345c6918d5d053a357a691c2a30552388a68bcd8f1a8e0a7c6ca4cff8b0616141d34ceb846e08cc110834298130b8c6044447888e39141488e20924b0ee41d88cea8e5b17a42fc459ba7de335c1d98d9a888f0a641558e0c832f350414c8d16830b14d42cd8185032e37d43918583102e38520cbc325030a166c29a872d0e46065c38d85811a4624946fa83410cfe38f437a81af0c3208a4223824f19fe14f45938af10c5a0974b964cff99262c8c9ef8be08aeb097464b41858b3615fc0c28c470aea160464885350e5a1c8c0cb871b0b0a24946fa8cff0cfe1bd41148c97049e2f8c12e85131a5a14346fc4d2d9be633fc2bf859b030a311c2ba858119221bbc1168229192e3a246968da51b9e098c133973499ff15fc2cd8185188e33fc61983270aea160464885350e461c6c2c28e3f0df614342898e3a99ff15fc2cd8185188e15d42c08c91031a37d4592833f29a60ccc7868e3f0a1a38ea2bac57f0b3615d462381858e3606141b683411be919160d38aae8aeb33fc2cd857f1ca230cc29a87230e36160c2c085751932191437c88172f2119162bf859b19fe39446198dad0aea3264193858518f614d43968723032e1c6c4928b250cfe068437a86190452325c127862d0e765afc5f187d704ba21043224575864e0d142bf85811922051c358858518f6160c645872d0aea2abc09281a729521f643e8817b2a5e1f0c3268be29ca31c8c0c6831f067e37d26d6c59b032615fc39482dd05ae0b7c60a4da59b4a14346d64e3dad722c4229dcc450a76312a70ad3111556140c63f4df58b3615fc2c08dc5193232442a48b249b8b365c594853b1645365e29e8555192934ee69d8d791a8e0a646ab4d3baada388414b8dbc888f111c593853d192524962cd8581124a34c6698854f2e6534c65918537163d348e2cd857f0b02161463c8c7b0a7a2c722cdc59b0afe16146cb83e707da3954691859b1b2e15fc2c2846307ea0f9c6984d239a76166e2c085850b36348c1ed4d978afe16146cb8e5107f250026cbc57f0b0a118c6cb8e77288a10046964d31a88a34c269dcd3b272e371474283ed1cc1371620283f31ca1365e6cb83ff07e639da6cbce8507ce3a5269dcd971a760fd47424d9788160fcc6964d238b4e16042c2930f07ba4ae46cb8e610816348a6cbc405080e34ea492c57f0b0224945998b250a7e2d02492c57f0b024e641e48c829193154493048c58c7616141a98ffe9163147cc1b48a78a021414557489fa02a0abcb5644a78e6e1574049878088eb57cca3740ef81de129c23a45b58b6a04ac2764885881645d243ec4550aa24eca43bc2af206921be34686a88d0f051434342bb914e227c6e8801f038a07044378877102a21f41718e151bea0aea43bc8a710de227c6e8801f00460704008888510ee096449281152619221616e88a710de007c44f862f1ba20bd415d8885034e20b41e08924914f371415d8dd1003e070449288c500ca232445388b10c5e08340d582dd08ba20b2462c063118924960e28d90918b07c400f88c9116218bc0d58d9705ce0bdc4168925086e117c0bf9785118937166e282709c2b07146ffd15b213e0a648a04df584b2371443b4dd19b8609c26e2c2f52cbd370e0e08db38d4a08326d3c74529cd365e0e088b705ce427a6c8cee728f63c4a6b6c25d1ad935cea8887e9253535b69da87d7108200826acd03320460a648014d2f876657ba693c62f105933ee2eb909299eb174c3414cc980ae567a5e0c739277d2e7604992f2949b054436194df091e0c7a4e5c73f1131266686e829b2169265e2299596932b1bc432e960b26d5264ea6e867f263e2574abe4691abe610c49344517828a068c28b44278c1217642f387f3001600341d483ab07c2109c4b3896b0e621cfcc0a409b819200bc04d97808b6b13aca3786910505016e2da85e90bce016c013499186220d0a4c7c6b70ded2636399861d28fd262e261936c9313158c2c8817f018d26162a8985a8237010c07c84c70235260e2f481c10ba61a8495886591303184c2e0497f8bd65b8a4bec2e72b2d004e009978892f3004c5e04977802651b2074c01301d125d60098e6a92e7004cc054971802635ca4b6c0132fe525ae00997f892cf004cbf7414f8026053a3b8c0130ee1258e00993f492c3004cbe54019802600624afc0132b05257600995a292b7004ca2d4959802653aa4abc01325ad254e009935e92a3004ca1e494f80264fb24a6c0132559214e00988529297004c992494980264b123c7c0130f1d251e0099304928b004c944493f80264a1a49dc0132515009e00980268b83004c2e043c78faa1f443df87c3078d24de95281bb24d65ee2332c6650a36124a499c0132562184cc054931848e08ca495d25b2139249e08f834290cb062c4324925838a07048da48818b522202482c4ad120900863178020847f08fcc1a4921867e507a149c325052522ee19b88ba923b10dc6d9491b83e63f9248cc6b726b1245601e8d908b7f06acbe2407d80fa5aaa13dc5bf04f516b634885ac921f1d1cc32490bab263562484c5cb149924060d597a491fb1cf4b7e43d98c660f6247dc3a31ad923e61d18df491e70e8c72948e9874633d2473c3a31d1d236e1d18e1491b30e8c6e848d58746369a469c3a31a5d) (ReplayFast.packedGroup 6 0x1aa289ec6bd0d8225d289cd81d257544d6abe8730a267179cbe341918e5606442785131a2623d841dd8f76a2630efc1e09230a2531af41915123877e0f048ec4fed87ca3fb254ec4fb15394486567810d168d43e649d81988d871b0c87c510f8292066407d83229eaf00547ab5109a576074a882c183032a037a881d62b304a2afa87fc4a103cd437685e8cff02a542feaa382829fc31b7c7f050bd81ba036c0cc50b58e3e0c3416b5093849a093c02897b4a10b01440f6508394ba043456e50799c2a320a839d0d521660a6c803506b8e7e338a827c4fd15c540fe12282daa06f2b743e68b6ea06b068c0cf89daa03b0b3438d45b5a59e16d225cc4b9093d406e24f84bd26f130266048aa0a02b4cfc34a85c089eb13d462b8c5b1fff13f454d44f589ea140c27c8c629fe31b042e04feba6b604e47584fe593464da27f0c6eb0e353ed69ad8eb69f2b5acc83c4f8f9f1a3e541f78f8e9f6312cc25a84af24793dd64bf83a88d2f41cc83683b31db91a4e34b86930b813dbe308871a9ecf135ca02469d8d3a1a8c38d4f658c1617027abc01d02653c36b15982502153bfe36e86e90e353bf6b3d82509d2f04ec74b44e99e72471c1d991c880af015c2744ef39e720efc8e34eaf830606540724ea3a54a3fd274bc1391da53a56b948f389d2707246768199128a1df2747d139227a0fb489f4e8b8e7e1bda744ce2b202129360a892e914993a168e982af208939de1a982470bd239c213ec27d0b8137d66fa92169ceb528c5c54e718ee21cc2735c7432349399e39f86a89cc31b8432c4e55854e4372495c0f7004d1d363a6892a9ca7394c08881131339394e4d6810d1385394639f89470de9392e31686549c8b0a8c15390b09c7f0a8c8544e3b8442185a719c96b0a5538be2ff95249c570a8c15390f68e9b0abc3a64e27819a166471340cd819a00d4a828e209c4f0334039952d1c41388e49d84ec9c4300d48cf4e0d8d1a58fa705c97307a137e6131825917b537d6157905c9be733441414de389fe3302294c52910c9376ebb383608a6325ac2984dcf863208926e2c2a9055640ca6decdbd05460a2c81f4dbda09a0a5c8c94dad829a05240134da580565722274c4e92899367e2e895089b37131451b4d95a88a03826c7c2f328a902e605c80af08d5266634289992011088e111814d282936262e897829afb0c2496d4d798e824ff26b4c4e50a3614746b2c71b01da5dda6afc5cf2c31128602a80510331127e6af849f210a12dc835449f893e12848384d5fa10642226aec0850331355e0d082e92c01352e055862d0ead351e429949c9993091cb524981869a618c6718cd1130103b60768cc8930703b44c1497f81da25fa4c9c0ed1325109e0768426926703b44994d4181da5f0a69dc0ed306134b6076984c9a4703b4c234d1b81da612a68bc0ed301120ce0768832891b03b42464d0581da564267fc0ed2cfd33c607697ba8cb303b432c477d81da1df2671c0ed2f91335e07695a8860703b41814cd181da50a24abc0ed12ad268e07694b4929703b4a15492581da4c7a398c0ed12951ca607692b08e4703b4951471b81da1cc20ccc0ed0331166e0d083292ffe4e1a139c1a1066609cc17d45859ede3d642038ebc8b0303b4bdd95ce89eb2a8427a8a9c888f111c2c08ba509fa2e822c0c5032e75111e52f8a6109ea29921e8c7710d510a2607692a6812b03b466483a88007001c0018094837352cc6e24197866e587a0c6c5b10b5217e20c2c145308903b614480ed0372367a076c0ed051206e40c68d69055e39c2076c289030a03b408c84cd032d0a2666b818501da24941dc936f099a063468282af19a1065e0dc8cf1077e392a0c6c6a50319064e10583d0831b0a240c68e330326388c1558d8e832716140c982330512363c0cb8e0b031a38cc15792c91ab9064e1448d8f1e1a38ac6f182270452346c717809b19c50636144818501da06342658e27077e338a0c6c289032e382c0c685d30cbe061407686830de2345a0c6c5d30512065c705865f038a06140768723032606343948ef324fa4d7426782d906421a0c2f482210025065e1448197052a0a446de86a51b1d065e0cb82970512363c0cb810704da16020cbc26d0512111c0cb8d5d0b031a9469d4197830a03b40cb8119099a366c6a0857f801651920cbc18501da3bcc136829902321334733857f032e4b1c00b8cff076239c22bfc18501da3bcc2668e670b9e12542bf85810ade1b1c3798eaf0812217c3f08839199a34dc6ed4585830a03b42bf85812805111e2c284471b29161614486a51c45160e4d182df134d0a2614482dd0e361ca435442899a46061407682dd03261ca414482d70cbe160c08382a31a2e1bc467a84cb0b35160e2c1858505ba1ca40c9828905b24e4416b865f030a03b46968cf5099e132c6b483b11ac934b60c280ed0de2468468b42899a46160c2c282891a5a4e446a38d69077233426a3cd2305464fbc66bc3b919ad34b66a582a31af9348e16e818501da064c39481c905b2348c68b8d2d0de2351c151828b1aae174c32f86830506132c00b8d6519fe0ec46b44d4785ba1ca40c981c905b2348c68b818501da34b43788d47051a362432f8283002e33d42658d9b1a8333fc1d88d9e9a5b34b46de82a71a8d34b615182a51af1348e16e87290326072416c82890e36)) (q (ReplayFast.packedGroup 6 0xbdaa32d4e3045d518667197b4a8bf08641a1545b8d3e08cc19d96a5280551363988eff022d493e92790a0a89303dcb91529f8e8e1a3c94f5443a36a1362a1ed391050950e69c88ee4a8630b9c1758a9aa85f26a4558845f155d35661a8868f1a751d363a68d58a85b49ec7e3542b96da09745a75429a8125272a06c70b2819509e39f86f8a847060421a5415a82a50c47dc541587de5052877d5bf2945438687790e104c65df2a10d369220d507eb4183730e3550561fb8fae86270c4caad8286a81316bc2d385f8a63b4b5c98e8aae958b50245628acea81313e4c0d54038e36347cc1d4ecb84ca3b2a8d9d1b32ea55006231843527fb55c4bef953ea1df43bc58c53f58dfe118a9f6d3ed17114fbe2aa8a48a7db09745ad423fa75e08fa9f1cc9704c6311a765c263141d2d36305949c965f2ccc59784fd1491245e7658917096a462251dc25f1699095e12b825904ca27ca12bca3b04ae30029e9c95304a14f0635c9558a77f095c1328be4a4a3522c4ad50efaefa095457d50e1aefa096457750798b6e49427d0c4dd09b2158c2494e15a0f2385464584f9155d3e7e7d090e121ca0fd47cf50e187da0fc47d24fa19f42438420390eea53f0bc4b664e2787d6389a066c3eb0199145e29e8516917b4ebc45e431186224a7a943c1a7250d492e338924a87cf10dc1f34d478c0e351a9dac5c91a6d365e2a98d96932b13044ca498d8a8a26324bbd4f512ed03a62d380e8a12b1cecbc348818b6e22024acd3af12b125369d7894c8447199c84a40b7816e088a9d8c44b27614ebeb1d82ba9143067c45044e38a92138a3c2c19d0f091b3639986cca53f0404c2a52878c5e5c12925c3312e252d661328b58a4732df41748a5c99734bc465c8b32a3e308a49bd505585520aac82a51e7a3e20fec8f351f1a3d60f948f8427d829209f2876c4ab21d93ec67d8929ea2ff542c110881ea1db12c48765177a2ee428c1579028a2df451414c90a29c5738aca774d399a722e4a48dc65f1235447e4b58570a237050ca415117a22e2a841758b84a22f0ba41738a649fe7320c2838aa89fd70b5cb25894485a73fac0e082d29fdb0f9c9258ff307e248ba1f3c3e71fd912e611993910449128e25184b924713c1e88d8f07222e07ec943511ba5ee447c0fd911a9f6745bc7dc93af1f6545be9da916f081245fa9dac40307fa45d29cccf4104024332783d82107d208040f98f06a72308cc1848236a54b4a94119538f98be0ce4589498b8ae615bc28e84d88a6314cc4c5853092c7592c4b151d587724752924c26f02860f1a8f1d1dd23c60ecc7a14f7fa47a49241d98f7ea6bf4a6c9af84011f8d4e2e67884eea70b087c1914c0998122a0e17482df15054e0e65c8b490aae2cca9c0c33f04494df6862914f04023ce28f4c3ef23d109f608b827d064140de07f819899cb33940184d39a06e2e5a69acd35080a101c69c4d359d3e102469a5379889a565a9bacf3b08123d129afd29b23b92c2e5858333065a30b2585cb17064e2c2a65cc5590aba32e29adc149129d4d6617a8342a65f069c19a932ea6af09fca798280a67f0fd42c2532f8e6e5022995c6fd131e15aa994cf25264b0efc8bb52b1a562244a631caa109fe318a98fca4f09fe2cea98ec4ff19154c6e4b5866a914f229c6414c3189fe32ba13ec22104fa0c7a17ec2fd18614c5649d84eea623027c04e893b217a02c42768101129d4c360d48a969d87263c0a94ebd9ee23af41f78ec29ee310241f88f70a2173bdc790910b03ee42b280dd37920364e0c24f52f18b0e52ac97853098ae6146c26c53059346348a978c75f0a9a153c59452a38aa2154c58d4feda5464d5c7f652d789f6141c55552c58a0e52ba958d3e32b0945e6a139608a02b405438d474d820e1d32847d6c104fd3c0645b909f1dd607ec847491b8cba041245bc8b7123608040ff8f00a12b0c3414043b5876a45e2043c08707b93c2e1f48f589def425478581f31ded4ab60d08360a4131c8437d4fd7a42a3f5c20492009fa70fec2018fd2a23b48241e0911ca4133d3c1dc9208a1bf0edc86f52a7ab4a57cca6883a488eb11d434c52a3a45e4d5c7f14fdd8a72154c5724d318aa24a8a1fcc321029237cc18e43e788020f9c1fc8fdc8397072c12145438a96324464185431649152e2a58d30975f2ebc2a38ae6a5471574573529baee247bc1fe8fcca2f345e41d8916ea51b428c8bb829922894a2e1a78198a513424478c43b587760ed48b54b45822e004c37b45378a6e2d1293bc72313461362875d27721d60ee477a511d876a3d2a88bd11d222d4a1e4348f60a23744541f7911aa4ef0f041da8ef0a4d70f7c7fa525ba2ba0efc78b4fd59faa0fdc93b5255a84e1a62927d027055e45a2921cee7077a428a852cee7214a0ecc85152358d1a04ca01dc03b2005462e2e4918a9d1304e409d8ecc9c573a2471582a5210127160d289c4a4570efc1dc9594a42f17841df95ee9fd71a4c16b4fb59fd63ed2905c18f25520942530ca6509f62982901d5ef077e4e5c2f051f593061aa28edc69305b5474e272871aa3a3467c1065095840207ec84a51c7928a0bda8dad7170add3fc60888113147d171e2e585cf0b8e43f235ec3230d7a3fc28d6c4d9220e042a876cfb1211134be8768d2f0bc1467e2f4877ca33b1d149d45147848e083289fc7270e32) (q (ReplayFast.packedGroup 6 0x5aee4bc89470cd55ae60f782f303d5125e24b9170ad6718bc3168bdcad5b223c1274f31877e3cc2b55c2c70592559c4328198ad2f0d341a782fc960b362448942fd960a5a5c17e4a4ba63e141c27d8a4a865f2ca41978b06ad4f0ce41968c36ad4734ecbac871a80a30144219562f96220cb46124fdd92be119a457c719115d2ebe7ee8baea7275a8c2334513a726144a9b8d57f2c5d3ee67dc84eea3a70aa4155907097f34dc428d91d317f15a66871911503ee3d6ab3fc1170c4e251c37c5199a1ae466414c9206aacf066418b923a80372cd458989c300362caa943c94505b5497635b985c9df709fc6a0828109461094b2e4c21802e559a5fcccf126d92416482855b0ab22e5a482caeb0aae2b7247bc8f71209150e42994268793152c1e48542920b241491e849924b92b266108cc315924a1c5fc4cb98c5e213229fc5430a7e15645a04541969215045a0475f99721d7a5cdc10117353ba677d82951dd159ce04980d2a1ef0a04b2e8d409f731c7c393872b20293a6e7dc82829beb3a6c6fa5011a59e441a74dce9b21ee0ab4808431581120c541125343a6863d842058ebaace325ac29951ff87f60fa48ff566995b6024c4e85667942615544de5651a5e2616464c564d81925e9ab20d14f1e7203247e25099802e53fa4a5c94b2bf24262b1dc9470ded437e40994989abb02046ae5099929642621d7c3af21be3bba1d7c3af077a3bc2b1ac0f71a094a5e1d283a70b5e4a5ab19cb6705c62992b17c41f033155965c28335176d02f694e88dd017a0eaa90acf6f25d5483e900920f07de48528fbc3af1ed53d7e2048f5ea3d73e14065902c93932724b8489bca3d327444dc833713bd477e9ba8eb68107020c1f04fcfac5e3f3c203840923ed3f3e7e784051f99475e8ef91d7080a47a28efd1df23ee0fb48f54c63833e26ca54ec1ad03462672541cc630a0e2a72540ca830a0e13ec16f8a80850f0a1ca859564a3bb2e4c5be8add172214f493051d7a3ba0fcc8eb4cff99fe0282b17d1df23ba102c7e3562d902a29eaae4d5c9133d58964568a7aa71744cc2e089672715586e7a382af1da15866678848aac2b5854152828f1dd1585679b828b1df5582e8c790c705324782b03c227063d57e611085c0ab9f2dbc56e8b970ef22e4a8eac1fd14c13cf679e91d51e75572652d825b14a9570e0ff82051de956fe361856e88fb11f426c4b5f831e5ff253dca7b16bd479e8f391df2ee64762acfc0172b3d56967a081372099523e2ec948eaaf3176ca479484a71f133c9c78728a6a72ac4936c9a908962a9a744ce8926a545f61f6917c8bdf49a42f7519389460a0a876d579232524ce0e18932a14349b487690a122d124ce49995689e0310bcbce4ee3af6a07f245bc71b19ae18f20fec1fd1e0222dc7715355a6aa5c348aa46938d260b622f7d609074a56942f782d8a84b18eca1255bd885e338aa12c0bf04a54266a1285c0975717a484c4a6194c2141c27f8baaab53003c3f955a3802a005cbb680ecab3f00540a984a0ab2759549b355918c1e184c39455838e46499293dc1a72e5d473615591cc96bf2d7c93d5579a3e60a64866556da50657e4b7955698d421a6c398865919e920fe22c883eaa5b11649d9548f89960e229c7c65b0dae33d29afc0691e293cf61df83b11e794a6e2e9872ca4c71754bc150c5851e4272742ce852189428615290a0a477128c14250eda4da453a7f6c283259e5e5a7f1d35f2536476246ec95f085915365998c5b065230e229bc8f50a9a14da1fec3fd240916f646e938e86f3498c1bc84af0b793ec68768fb09d370aacb7f4df59bea436248ed2db052521ae435891d1d3648ec2018fe287cf0f9c7f6952d291d556e69d949caaab048c60d4fe79f7e0a647f351a7a47e0a648d450e5a34e43921e4c3c91665551e21e8c9ea34f48f414c91a687d73e2c1f5905aa1d3044c0888a46a16f0b1c1858198933326641558291235526668748295216d0a4e1498998925f24bc6258339162124be199892e9c1f56f4707552d880e5d82a92d4b5089a5daaa8cd83d0975147626e851d09b152364b5852ea287409c8b4829b228540dea469002a0372bc412c8b2689775d6ca8c8a7704aa2a8a251c0fb206d127e80d849f0976128aa8cc2632e7d50b63d982689f2b3e54532527b94ae0b7c52d4fc9821a22227cacf95147922ae93d88ab285a0fb47e44f9594b21de45344b5f85d62d7a7c7cf8f1f2a0fdc2049066aa232d845cb8add24962dba562cac52c355436119945f046d50560d3882c8a5314a498248d1828a2342945d6af0cbe3ee607f80fb25160a02722ce45213e4094157915a8a3b14742494faf9ede0f82442cfb91f5e22148b94fb9a82a10142038fb8a82b461c2048fb691af505446b4a7b85d60b9c1708a7aaa0b12ac259902e8c23183430889249c1f438c7078fa2a9eb394c1328f0ca9e70abc81654efb05e299aa75c65f0d0543c6393871921e25992a73c2eb05ce2a5a8a0d09f204a0a5c8a051afa35e1372a68c67f2d85533e2ca8440a997597432c4f6f8c1a3dbaa5acb9508b22e4aa55d4ab2ebd52ce24397fca95714648c25495821a40baa47cfdf07ea48929a2d34508aa114c4ee4e459c8a400c1529032a91b0ab485854878dde5b0a71fce3f205951fe8c2848f0e9951ee1999026a8db5604b61546ba0d6) (ReplayFast.packedGroup 6 0x3b6a0d4c1a915394366141828101fe4d8a441c7410aca220a14ac2952139418e0ec9608a0ab254c1274e8584be27f272ace8520c6415472a9008a0ab0a8414f90169d0b3a1482a90d5055a401a866d0cd30ae0a8415290d8a39b154c94750cdb0ae473486654f18ebe3f02936c469144a38aa819d03324d9418e151829d054a418aa44c09315dd45a638b970297f3130c5fc5033a91240cc14f9168a9130a841539026a4db453c8ad82ad2049486e251827e998b5a24662520dacda2c427bfd20d1efe2c6a45fc8bf24d93f0682f90db055e486a040cfc12e2e0202a32cecd27570abc7734fc1810208a451382bb00b61764312873f067e1bcc36e83890ee23f04ad797a909ae060ca4496a325b65f027e0d59d08da016c2ec838901021bcc19f8a2709ae4b6cacc4ec59442312c1338c9a9d67449442e917a9d633acc75882af1d89231e7e090888a87231c1a1408180b60204a2296f5073902069d5805b0bb21cfc457944528ca1fcc00680812fd2150cb6e5465944e11b4a3253e1848e4f3a9d5c05b0bb24f84314860b27554f8602d85d927c215a41c453e1a7c2289ca32d59d1be94f8602d944500b61764a32873f0db64dbc5dd846ca783099cb7053aba88a08ba93aca2d0886288a906c5470aba31b2903d275004d439696d84d69eff151458a4eafa9e260ac5dc4ce5a79a016a66cc26716212c169f083429593076c4ad4a27afa6016a2c2c5850e9923b64a6824b031244a23daca970a0e311a3c9c44f0872114451346f9a0ae0abc9034685869e09fa0a7c14f2ce1193e10d888e8b0b0cec1404489aa4208ba040d3c10df1016e040805b19b20c0a040c05b1e36016cba380812e35016e3da805b01c2513cb298eaf045608b408b8b050d4a1a9c34f82f30bea244caad897926c61614a7f8489129d161600b857f04fe480a02dc7b500b608b4882830301031ed42e892d90452571c11695b92bae441421b861905ba18941a086ef0de61b74374833f19ae24942fc97590c7a4ea417995e12de610749d5808109ba0f2434b8533855e3dfa040d471263a2a0c52595971592151c87288ed07e20efc2c2405b8f6a016c3c38303069e0bf4672405b8f6a174496c80810456571c06e958700b612ecc1e95af0a0a46ca02dc7b50ba24b6411595c72e36578408b80dd01b6016c04f869f0d4e1a9417985f50a660234b5d453385123bec3424081ae361a7c35387b50ba24b6488285332e86346c49293930d720202299d71b0f6a575cb7985d1220a1a94312811703e20bcc2fa89752e1608bc738864f2b965754af08db9022e251cadc95870d8e037caf581b30c765c849b5881f0a6615ac24a8a8314960ccc90685cd0f26071ab90d559001a007408a971d84fe34bab8dc69f0d4e1a9408b85d125b21ed42f389472e36023411595c72d465aee08e8851258e03e4b5d571b8d3e1a9c882822f124a5a8c31d82492bd55b063a093a8ad2f0974ac645758aea311aaa5d37b2bd54b96017806aa2d757f4a9147b5a2d65d1c8b58b050f6a08a417a89132bfa391cb8b8229122657f437997e92d8145ae3da86a70d3e45ac1a683412ab545ae34f86a72d2e4b9466c955a9e3745ac1df8f1aa5cb1ed435292e50d3e1a9c11494890ba208b415d86c70de61b7423693310b22060c77f8cd70bf25a8c4ae81f12bc2193c6dc81c726521e4eaa58792ad2f1a7c35387b50452522472396972e2f1a9cb8d56978de61b74236859102fe060cb5196f326af13fc5fb516b9e320ee48b552d984161cb2953d7f10b21095e12b8b5b1772097c4ef50118d324a9a3dac5d10f6a1a9c34f96970c511ed63da8b0504164b6499986a505e65d1cbd49785122604640c09011049651a410c9356a5b31ed496c82f52e8e5b6672396c18a0e5b4a96cc20b2b3a18943da82bb28d21a944ba8913017656142d692d91be91ed63da94290f6a1a7c23687450ba217e439697431b124cccb8b84672dba215466c8cd71a361ae42c88181086a54840404cd980620efc66c47b588da1ed43a2869f293a5a5e69d969719c94d5ec02958526ae15fc149525b89a65b44249520da40e48341d98f548f6b11b499987b50d4a0bccb858569023240448bb925b26520efc1558ee6a02355448089216a75b4eb4b6c55fda6f657f205dd79b017602fc1d347b586a60aec31386250e82119ca34863b017e07744ac89471cc21be480a85650f6957f6b6092690b4a57f2b8dc69f2852556c1a79358a21b3d8c14c8f2a83ef42c488681f71e495c5e3a08d790d6e060c66b571383021642662cc990a8e3312b86c1fb03e63bd2a56c1192e95073e06d94ac8163130c335405b867e073c1a786250ba208ac04e809f26c6571c0c38189289e05244a7805b01625d6473856d1ada21372b85c6a50d4e17d4b3f4081a8d208bcaac80812e035c04a9f4081810210d2b84d83f16cd5a9e0c39670911f223c125432fad4e0cba51dca3b16d15c16245910697f333c45fc56ff957e26b41338a9aadfb099c62056f58c1608bab71c1b32e795b76a348d1f08cd5b6e9bd95710dfd57060e181dd048e39c2a15d2c70a975bac07980f5217914fe0e992b52a450f262a5853f0791095687083292856570412a8bcaa857098ca1556cf864e2f1a56cc32715b15b36614832d162515d62ba8be29f5303247d456c1a6f649a44a6978f0495)))) (q (q (ReplayFast.packedGroup 6 0x455c8ad84b70ff5346668c84071c593cce54b8efb89fe310a761d231244a0fcc917499b880a266a735c719241137d61a08e6a9acb17447384a4d8bce3cca4c4c56308f626242c8871f2c4d0146a91805103dd289e1d084f092973dfc9064165833e024c0b24911a50643fc0c396f28f3b51a431d901c8d2f57cc808430f861e289c18785f7071a1a5c07092c7023215fcbe896808d2f0c3c34b942b046d1a5e187857f02320f5ca1586a70d3e082c11994030e425ddc3ce86972f3a159c19f93f52d491e76187942b2bae15fc34f83d70d4e082c11994032eee5bccb48860f12ea17d497195b90bee0e349ac879d2722038c8da886726390c562b486fc861f0c3c08b820b05ba531c2fa85f70d3e1a9c18a86192ab634ec761873112ea14d431594b300b610dca00939726de41dc23195d70ace590c0cd946912222a0c930882d263e4484a3d491192222a0c1998a4a92232a0cb0f968b12221cecb0b8ace9223587cb3087d90fae1dfc42086432242221c6614315861e045c35385f70bea58ec17994c70416386c11b8231272e244418a944f12963bec8bf910709b216f42b994f0929751a42208df4862b4e5c353869f022e118ca34831508422494042894a862b118c06e80db022e4c4418a895f2d4a510c52684dd0372123488385bd1f81244617985f70bea0c3c10581b30ea65fec06d8d650d4e1a7c4888efb2e4a021277dc6a7022e01f4492894b9296184caa24d659a3e086484782928f3b08cc9c8821f04320e7c31e94028a67177411d942d0f390c3e187853301c20cfc6b285d100b6189437486dd252a335c005800f002239c4179977704fe5f026b2c30f067e14cc070820b2d2208cc34b846328d217d42fb82f30d3e1cc4b528421001a007494a971c8d2f08cc19f95d703665b8c34b80de861f531c1874697a4565af4492430f8a660c0c119834327220c3c10c822101c22494bac97c08a674e5c10582272b8e435ca6382f30d3e1a9c77d833f2e1a15cc299965324064b3c88384ef0ebe496456296a92e8d14ceb86857301ba480cb3e92cf04465f946b281b90d2e14ccaf0570d89ba136496795be9df71a9c34f82f3272e082c77d965324064b3c13f84ef002e5a0277dc2272b8e037477d9202a1af082c11395c703661d4c17986a72ff6036c4889202890f121c2b846f98df2435ab85c5eb278552ce6ca805aa4bf176402d45eb8bd6497aa00c1b300b6511495093cd2e7a08bc006860b044a0e7471ec6b917752c161138b04862b036c38d9401062a073a413c721104d2d0ea598b431c795c0e6f981371f1d3ad675a80091e694c6698c8cb6adeb502413885d12e8650a43b88d1aa7eb3ebc9fa56e18e321c8437b56d78612486a784d70d1e1110ee650843b196d5aee35c87410ded5ad667a86d70e515a8e4a9869c92ff25fc1d5568d9f4e08046f9522b815e61027aec26316213af624d8f5c9b7b57849158dbc9be73af46f94dcf8d723a2a042c08510ca184c6e75319ad6a316a87ec5e12b320fec44fc89f238a43f414b908a8b8f171c98c566583820164013486d87fe21b2a13d68d2cc94f6631693d89d87045c4a394268a9f153c444433d867a3b0a488c4a312215a8605d96da9dd33ba414882ab1e6d5a06a7f8912ab7753fc78d54b5a96a573a8c9c4050ff53bc67bc8ef505323cba66ec031077e33726ded5e1221a0ec47784911a3265974342483f9b7a2442290c62f107d021e2908086a7570bf47ea4d0180b608ca66eccdd1a020a64669425383a6094ca1296a09fab3f54add5289831606249445077a0ee0382944c4a32d5d249ea6f8926a33343847268553273d3cb679a8ef905323e02778cf2d1de13dae2cd8b769e5b3cb414c8f6aa1230d34adc92cd21fd41deb4080de9fb3253caeb4fd3844e575a189c19909460c4a71ec54719852c562c38e3d0aa62c527b0cbb5172618745db4c63833a318a5a7cb79169e097c4e74f59844208c2785d5a307590ff67e983fc9e0b3c2c7b04eefa512424477781f31e090ff61fe8fd89d7710141f790769be73d847ac83f71d7511fe00e847f262916d6a3785b493333b349d58f248a7726648cc45398a76154429c46858d0a37ca8c4d14905364622b44d2d32ae1563eac78a44ab7f56fc1a155c3a3c20a648c74ca78aee15ec2be8ca6a733570c9cc566d8aba222aaedd34f068557563778080ab2f3de47fb80c92301345e00987711a2d4dae0c3936a981b0b8c6064d31952e2ac4662c267135114e629d853918d92d06698959715d506e666281b9164a2d242a28b40a887510c2b955978aa62edaa9bc0c91f214c6e76880c91f1146d62b791b5263554863128e70a9672d0c5a34b15962e14e458a520784ee481a08fcdc1272a047c73f54a1956a2afc22589aca7a739549a3891e968b062c5a243af875e576a6cbd4a11ca933166cb8cc4862702141894bbb8e822eea9b1d3af27a521c639c8870862b185418a433d867a54da9a5c12b296503a69d780e8925707144954f6583863d92984c6b7261114c64b58530a1bb037486e4e77838239da4c0c74713014cbe0cf934a9d2707047494b4582fa0a22271c1a109c525c608b89708a830ba499745378e7e2d12214c4290a6e1502947ce552816247a940d28129a9057e7e2816102be3e227e2d045239e05747e249fb93f65b5a54ec1390276) (q (ReplayFast.packedGroup 6 0x4cbce53b58cfe5e729d2c1b32703158cbcc53698d6e5b92988c23725672d3411751c982ea48a28e2c0ab028a0f140b287770ff2204420b870b1051470e2ae96c8887710ec2299546a34b06740cf81a1134d463618782f6969b2d3411580e0969b182c5a6949c9f9b339489f4b4d84562d347e686270c16070cba191638e7e1dc47fe86a89f9b189c115860b0386441439f8e710ee2335c2f38d1b0d6e4e4cab8837c9f8b40dc5c4833315d507868c685c103c20a0a0afc15f1f8a3f340ad9050969b182c0e18b4d0daa1b84115910519ae004a68bc0b326c5164e305822b0386174473b94690b26458c38c87210492345caf58081227d458e3058353038617d46b245938ba2182c73b821906a608a4ba196f50e7e4694b6e82511a3e232c2cf91630302164cace4207a6f6083c10351c18c0a18f2845c0b312b1420619d86c4a0f70f5c4955075834e0ccc9d28d56a0e3511402d5017a02e1cec39b8c9aa02f31243998c4a9faf1254a104f9789ba1d7a7c1c237270208ca31bc6370bce10b27b2d4690be6528a071c0e3238641c2770c64126d135dea9e92b31fad038e2ea87f300164e5c7c18f971dc2038c6bb83b9078241d48409585149a3d94208907b2f4e422a4b6d2e912d935de06180cb08da4202071c5d50fe6002c9cb8ee11aee422c8e285e707565614071868d010253626bbc5d50fe600340059017272e3e5c1c48d77239241d42f383ab2b0a17e420881f10d1a1d14bbc89890f1a3ebc3f491c0a3930ee477051c5877241d28e1c3bf1dc14706a7b907aa1130a2c00350858836553a7b2c5d11eca016c96c90849ecb17446bb83b9077e41d483885e7252a4f340058011210a44fca7f95210d1a3d94a6c916b28a604c40dc9719211142162ec8d7707721fcc83a800b0022179ca7f97771b121a34398830304190e861d0980c891355c42444253831e0b5c842405383a650940298252a37f1b249da517d880a45f28dcd6f9196d125e2558496a36f18d49884a3b947627328dad4371cd61cc28d8cb19278226f28d5cf39077247228cbd5392a7646da66ec08d272e214466f8cdc9d570a646ee4e319c62016c7554cdf8d4a465c1c78031077e337c1a8834d14f52a065408a82a32f1a948a6cced039208320a3c14728b116d694382db013e575a247c5b5091d44b651593b31411444e05d94a281eb03d408a50c39e8e0a64793504399a246d27ebc0352a8535ee01a8d7b2ef13f0e08696369e6f0674b2c4e2f8aae4ffa1fec3fd1fad22663a382f1113128e67658a389c3f50fc42b475980d2069c39d976719cd177639f932a8b3f58bc1998327160d0146a5180508b2f17a40fe44798416419a1cbc13122d501363038728800f3cdc8df914d232e444c86181f30b2e4714003878d122a5de48d593971f85001e2ee91b9009a430c2cb91c50b92465c88981f30f461e6440083972362375ca8a841b235644b401e86012b5a08547e18005000e4c3cab0850b252e167c26f8479238214648e184ab232517762ee8fc3272e4f448d545dd8b2e47148619197222607cc01a97790f1a1e543f487632a5101368618597238a17248cb911303e617747e180092ef21e543c88763107201348dc8e2f1c4101368cb9113047644b4a8a804d2361177679b9397235617741d991b08bbb430c8cb9113272e46ac48a879110721e543f2803d047644b411c8597238a1724a8a91b92a820fbcb06825f0eb6177406e80db092a387cac18111208517762369539044e4cca2cbd1972226165c2ee823b045644b22eed1972226430c2ee91ab122a1e343cc81f3072e46c46c4805b04191776a2285979f864fd49e891ab2fa6465c8898f370096430c0f99043026e1d6c972859705261d643cc85dd045244b29fac0c91e6d465e86193d1235617541c6904305464b648cb51bf878246fa9e8c3bf1e6d493e28c9570a06f0ce419a8ada9b8b493c6e2903689431284bda53b98d5e0cc49e84d239f5e00746915369819e287a98fc26727722402988c6b527f14c364a996a4a60b045c39f85f50bee58ea209c7170825474eb1097048df3474c37c52ff80ca274a833c5d50e593aeebde8ebb20da0fcc833503da07a0fbc81c4c898af615e464452598dea48e635a86b312e948d6bb183869ffb44141874fa59f9a3ff41528fa4a45f12549b488f6a4570d348488288a43b0544361943b03314836afe85b4a413163426e51b5ad563a6a610c5a90b4a3084a5c5101a59e537ca3b4891a13a22448804f099e124bfa8bfcce324690646275819122ae1c6a7edcf691be60ee41df921d07ee3f6a8abc51b260943fe1e287670ff24ec286bc68f28ad339e13182ed06c12d161788ce6909b21343ec876f0ffa577c06a493f81b62d1485e49239246016c84881b1069a0a2405a893f28564ac249fc34d03620a241eb80b328120dea491d587023242440d8834d099a52143c3833b051241dc08a8023016a15fc266942b071a52d449f85a5175e0ea4491509183621d1c1b694c7007e0bc484890d7069a4b34006945aa1af010c02d501dac960b5432f85c0916f3dbc45b4e81a9ce48e210bc601042d008612e9727004119167408645188d3a060d7930c9b0f0b7c53e4d299d02361c6944f65a0f23d92808c5cd0b9e478210fc2331c36087c1a14fc1802644fa7bfd1510ff6427a716d151213e) (ReplayFast.packedGroup 6 0x214642889150ae92546acd8951129e01140134951801e09dc7f549158a0e2a5a428d1970ea6465c54b8f3310a2250c4854851a32e1a3441e8c3f015a15f454b8e4d202e2144485c5051881223e018874510de532c67a487385e645e2428cc4b0e8a4ea429a8a97274a24bc5888c45021a06740a288730f0a19b460282f329b120f65e7919714de069c5f2873b05d220f41ae87d90efe141c2ba874514de14149d48bdf0a6a158c5f08af1021a221a41ec33315e120c69da867f0d6e1acc92d472f88364a5a395c8850062235c9b88fb28e4b12c425980e2809b00c42e98e110dda013238ec725249a0fb492b45938b260ee41d88f488b2747f41df8f4a8ab706349b1885487d7074cbe89664806b156c82b93971f163b4c80483eb20c200d4bc09026806b00d41e0905c806b156c82b87950ec61e343f483eb20c2402401a83b920b2375ca94905a8ab70efc769443b8e664cd2213ced308761754957931087d7156ca2283eb084e4174988846c884f409c2ad94451f160fac21b80e1144a1044213905b0c6e5d040f88592884f00c47698117084e0edc82c45939c4e40221f5c55b288a1764813933307d64c4411794e30b26465a2adc43b1da5122630487532256553caf543eb87d63b4a200d6df083a159423143eb88761764a22822f29c610ec2ec838907d6417c33f840087d710eca22822f262217641c485670ad255c423683ea880310eca2293111f1610041fa905d20b611b4441848888770efc82b404dade201320cac10d03290d4e05982190496254404f95b886430864127824b03b61c84a19935b06410d3e222845d19410c6e19f96ba85ff28bc516861d142d0ade10c831b0312387a0e8c0310e321c9caad82fe829b1c8415b8321029a05242f18117004e0d348e081d0869b076c44742ff85fa0c940e842b7843208849c441d18bc608c47ac82190c7906561749044830710ecbab411d822628f2018c11d069a0744018834f030617549cb8237032a56bc1a1411d856e047467681c9041a1a9417f4351a34a593cac742ff823a33b40e480810419047615b8353069a215408e42b780624e5c88241d1a6de00c20cac11d006206540c18353069a20c4b6c411d823a377c0e886a51c0507466c181d1055e353a0e8ccdf1c06360caaf8eaa823b047416e94fc823b360c018838f0546353a066c32d13f900c615b81d1220a04740668031069e1cac1a9822f046e1cbca9f860b30723974708871c856f074415b88511a86342215bc1d1019a0474018834f06a634741f88e372a7e08ba08ec11d107a07460468d36823b03346f2834f069a167a066c0cd03a20adc08e808d10790ade0e880cd023a0234882803107e233b41a88353069a0bfc2e8872f0ab6278415b8d192aae38a2397c08d00b60bfa2adc11d011a441417f803107e2101c395855b1cba384ca99871da9b211b22adc5d10ab6555c70b455b8ba21cbc38e83510d0a007473f955722010bfe018834f06a65c1c69441d1819a353c0e895331c060abc6c141d19bba0a5c6c140cd99ba033468881d11c020bfc018840707e237ec6f786f31b3d0bfe06681d11c02360c485955f1bba0d3c1a68343122a0a2c02d86ef1c59074601880cd1b06173c4858cdd1a2200dc0e387911072041c1a78353069a07446e3953f1bde53ec66641d18b9e00dc0e387950fca217c204879110721d8c3c687a32c0a156c17f40cd819a14d466e91052abe00c41a88353069a278466984071a6a016c0e84cd399ba20f6882834d06a6465a0e8cced03a23452066c0cd19ba4414aaf803119da0d441a9834d13c2334c41e84091a7a0adc71882991b5e24546da4d3daabe387448a8e1699a7345468482991a7920f6066955f107a24546d78ea50532385a48ac34f069a540241ec031121633741a78353069a0d0c11986c72a7e24546da8da1199a01cc41e87630cea334a48ac7fb092a0462066c90b006233b41a7872f06a635fc6d480371b1a36bc48a85cf0f1a1e543d187e90ec6453474f949f1ba654fc73d80cd2a523a328a6c34f069a1bbc1a14d8d806236a44858407257e1fec3528351069a36348a68a7aa57f12ac0184da99b5234de66e811c8ab7067c20492bf2b5a36fc17f8d370ab61ccc38994bd29d152ce2f49592a55b1cec9564ffda60a3ff402d548f861e02027fed305272e3ff4040547b80ce01a44d4547788364beaa2dd5970196033c7dd5459824a5552a1fc1371e2d348e28c96df1a450fae1f5905c8ceb00ac33a4fc98e72050c7e454378e360634a0486c4a1ef09fcb3e90f701f62302a16c1430b36102cb435299a5321c0c97654259d9a1754801930b0406409435280e30fe6002c14c819320454e3e6a7948f1c8a371437983028a97152c9325369af2e55aa371c58b0dc615ca294c4bf2809062e0c58528a61b3374ac141478d62051a268c04309a1443e0e1930c99cf069c673499b869e443a392c3fb133511fe007847e8ccf1c943334d7f9afe4e3a4abccdd12ad289e3a093688d2b1a545135385829a4e12944c17d2511318e0d18c62a0ab07b42d881c10b4a41540f340bd92be02f2971c5d32ad1183630692e2a8430d4cae0533f8a6a4cfa12ac35504a90fe61a783f88a5305f4294498183862602333c6672acd500e66e942aa80359fc37e53f9822e58ea499c5d312654fd61fb9498a7a3))) (q (ReplayFast.packedGroup 6 0x3ed43b18da490af125433881a3275e3b44071946d20a63b8482680312bca4b8a429d269122521466058e7305d23312327c01d0c9d19163228c84907b0d0ca4e82368c8b5bf450b44f188ba110c50a41d1959225da0cbc555032d013e0e8804f119511be27f8b8e809f0744027846f14422e5c1328c9a88df074402781a313a6506412c8265164e30d4bd9885083a300c40d180b303a24c0c3a397a303624b349e493970d3e1a941b6882728561c6ca0c8227211e092c9418d2e83a3068c02793af202e22bc4298cdf011a027c04e8a1d0a6a191499181b30ea61d1442b8a97033a11bcb088c2527ba074454b810d02d511be0188777102213fc621868d12764c54278846f1ad220f242bc8570f02297242bc03103420cdc0d180b3275e098c55882ed109e1f643bf84ff02d2323409f90f88c8b287429a8cdf011a013c42981a3016622bc80b864510ae33745f08d09276e4f6c10794132f4128760278853034622bc80b8ced233a215c5f08d09009e068c8ce8bbd115e214c676833719be4edc50e822721b608047a84d098c7611025f0c1a1283620ac3ed8be099db467466ec8af152e06746248cdf011a013c429901710ae2ef46768c252dda3372676ca9703464f7431d95f10a21337e018804f10a6068c05988af202e0384b7184370c8a215c5de83cf10561f6c5f08cdd27ba086439387190496556c4984cdd8ef230925f0c3371d020d72429c85318952ef642b88af016e155442948af977a2b7242bd3e31725214e64d8263172d02de9628c46809f068c4298cdd19be2df45888a97033a043405b859f184a013c29a88572dc6575c9f1850309fa2c546208c4310f31a340634857828602cc39f93af011a058c3bb87c310f2093c31c885690f3083c5a6822710f20c1a027c03110a6337466f8b11034602dc61281430b3e2a5c6248b7d275e013ca419307104633b477b85e910ae4edc4c18b4d044e1bf242bc7210c6a4f44009822d115d02de9d793dd04320cfc35c86390c6a534c42b80b7002656e41a9809f05ee4a3a027ccdd19be214c54b8b1118922df42cf8c250286520c3bb93070f8620444118be1188a58f4237804f19db068c07096e3086e2f049f1404f99ba337c4298a97034602cc9d7809f013a33b49bd824b009e388c77d4be18aca159c5f093e299db2c4454b810d041e089c9ea8427188a159c08c4cdf99ba068c66f8b950e7633b44908b6f1a1214d456e8e812106166a684c03119ba214c0d18ced1242167c68f85e9276e08744c18b4d19be2e5439d8add0e7e4ebca0093d1044e1adc84180e12dc62e4421b8185172533b64298cdf172a1cec66e8add034602cc9d786390c7618d40098e812106598419987d90efe5d0caf5957d011a58a266fc85319ba068c059873f275e098c5588cdf0e4218e431d8635002633b40c697432bd65c7c4b88507044e4f8c12595fd0366250c98694b72f8133b60d18635275e18e47e04cdf8062214c1318ab105da33740d193af276e347c4908983043a17a42cf8e710b5201a466f8f4726fa3bac1578fd31da215fc9a381d72f69337e018826310a6068c9d78d1f0bd233749db821d1ce22ef44908c350286167c1078ab1124a56d435583070f861f4427f93a3191a4f8c3a992552ad93376ac388539196068ca2586a510a618e4ba092dc90a700c41a0890f289624946fa88532f6a5474a3a4bbd9eba2c9a50ecb97034602cc56e8b930aaa2e5439993b727b6083c5b78d390c8259ba4e9c9d30346232c5ca941914ba2b745b7977b17260dbc178948516c214d4b7b485190a214d42aa9485192d2146558810d2d9251f42ba8c1684b328844d489bf13fe5ecc08682592d9251f44fb857584da618a12cc5350aaa521450e41a38aea21440d18a1f277e2e5412c8c9b2c8a325c593819f0aaa531409382f5156205fc19d810d186a51f4b7b826d03ae305a12cc1a310a2287c9df8b951fde15d20d1c8510aea068c4f3826516a609647f78be684b3068c42889e704ca2d4c2ba8af104b22f14368c33b024d0966bbd964517c5068e428857504be09644e989bf177a0c9419d834113fe288417a873302861abc1b78a1d03461de42aa86410da204344d44bbd90a2097c12c89d3024e15d2428c575298e33742ba8ced19be561c4288d09177a34445c985550f0e4f2419d8b612dee2dba688c2591a212ef65f185550f0e4f2419d8bbd2dee2f12688cc970aaa1e1c9e4833b182e5bdc61a4d099a122f9a428cced0aea5eac42887530e9251e4ac393a500621a7ca1394369a13326c12c8b9699db531c2ba485190a215d4a638cdda0362b72428c57510a233743c34cdf956229bc12c8a5c99bb15d419d8cd319ba2f7c6428259298e2e3266ec1190aea06c466e80e3298a5e8c9e482dd0ce2544464d825917cd33762ba86a52f45334e08690e915512146ac38574890f11fc24384ee907b14546224575907a214412e8ab10aea25a627f8c8c8aeb25a44289197107a097455881a71c9a33346428111164e04641998503084e15d419f81b30ea621cc61a8d79182e51746494ccd8e7e19fc48a4969a32e20f4428825d1562326ca5487d90ffa333464689690aea141c558496992d206ccbfd8753086e31f43188393301a5bcc07e818f025e253c06f4ccd90a220f412e84ff15612f862818c40922b00c4346830f0d51) (q (ReplayFast.packedGroup 6 0x303c9db8719029213fc60842bf816e0d1453e40b7832a049419780b1202e013c0d180b7148e2a5c559830105be598415f87d50fb22a2c3dc87bf0efe08649ee95c70e320724a648aab0292334c5548671292e0acc4658aac829302cc45e8914816f0cbc0a480b1056a0654092804f03464ebc05b93dd0e3218e431a890b042700c405988bd231a0dda05bcc4b162230941a196f70586252c9d280b6829300c415a8195024a0cbc0589017034602cc02781a705ca0d743ea87bf0292084c1a182c3117a46346cb42c399a604642134275821a00d20a4d3af04324f74ae387210392076cb5b826d064605244a795b8832b0494197804f03460c94190859e8163065419781a3009e04943e286c70162084e2cf81a3148e2c9c5888b07034e0ba409196bf04de1f543e887bf0f865adc16081c90e1209d4ae34195868a068c02781250f8a300c3db8afe824b0cbc10981250d8e02c2092c1a3024a013c10580e905860cbc0ca883d0686398caec827f27ce1a941494195865e084c0d18219049a1c840ca42c3824a0bcc027419581620ce4363832f024a34c40ca810d05860c741a180350c8b5bac11b431d865e1b1c0928195068a068c10c937b0466398cb7580e30ce2191423395fd2cc64b3c14185a9255e1362161c6a502490656018925f01025bc434e40b181620cbc0ca82c3125e30dc76281a304320cbc62582df03424f74ae38c9b202e2acc39081c92d7e04343ea87bf2d6e09b4191813f2b720234b4342c3868a0cbc02781a30e7e0c743de82c30f8b0cfc19042c38062068c059859f184a30d454581a105be5afc09187d50f7e0b0c8c686a88f7b19f433b908a863b068c1a2832f024a1ef418e8c2504ce30d218ec219067e248435c9535063a18e431a9289010214da3dec32f024a34c408689ff140a0cfc1998976832b0d14197804f0346300c60c833f064206544fb40b190ae02c41a287b794fa0d14197804f032a27dc6028c170e7604340ee859b0a6a5b0460a850309fa303c6668c108603068454b40b184de0cb40a1832f009e07c4058812501860afc0ce810d02460b8c1e3830128ce0b04381835d18863334485430184de0cb40a187c10f7a1dfc3db87c502c6562c158973506010afe137832d0286068c54b8ab103420b7cb5f87d50fa21efc3e18301060a083c38495c703920afa058c031056a0cbc05889d3231a34c24e9c32f009e068c33e8677211634c2058c03105ba09bc15a832d02860be419781a3275e043409183c712ee02c44e986d90cfa19dcb5149d380620b748c6819d13a6019466780c493a72814b5f8a1e8163013c08c94710cfe02c4018948e816300c402781190cfe0f5c39f81a3275e24640dd91b70bea17dc4ba869f226a251c0584977809e00d408c867f1ff9215e1968143065e312c1a28c1905be09bc5598123078e405cb304345809e068c179825902490cbe02794c7009e0bd4092432181664ebc1904259a8aa07648a38d1e83bb0ba47394125824a512c0d1941906de09640ee8ab115662a2c523977b155d0776092836f03ba141c59241dd824a512c0d1941904b20dbc02782ef03ba305c6018c152ef630620eec1252896068ca0c8259065e0dbc02782ef0246141c619810d05c609bc0628e0928e2356a0cacc0504ce305a092c195024a0cfc0d183450c6a18e438c804f275e0774428c11906ef17dc705412590a20ddc092485183460d1438c8727009e0764a2a82d52b9a08640948ee50d510d1602781a310ae0d144288195064a34c41098343021a04944bb8267182e30d4091814304de03141e387072cc125de018810d180a3094091826f018a356c704873f2c690496109835110a206541928d31143e281409289f713fe4924b5f434590a206541928d31034608649ed937b049a0d4410980a303920ddc50f8a05024a27dc50a83452d7e15f43ea87d902f61efc0a296b71436232e13686c2832b0ddc0ca48af83b2515410d8962824b013c0d18123024a27dc8318a18832b34c450282e9143e1cec10983332cc206543e896eb0f8608bc02781a3041e08644ff8143060209bc4fb885783b208321bbc2131a620ddc174833310ae0654b75964090af084c1bb83331a620ba4133810d06a2013c0d18857043230d4106814303b2305c091826f018a0f1c383835c90af084c1bb83331a620ba41338345021a0d4402781a326f6515463e8c170afa02ac09180c5186a0cfc80b81dd2cc25bac08c87d926aa05ec234814519261b0c2b1910086ef013c0d183772dd6215c1bb96eb115e0c946988213021a013c0d18219184a08340ec8851180a51c4091826f1c120312457c04f034622bc10c859f2c8239cc347914728ad22be02781a310af4deca2a885108ce4d521bbcd310426043402781a303ba0ddc01a859f04320adca2a90d90cbe39521bbc1dd1a62084c086804f03460c9419f8c2506ee089c10681d910a24c6a1bbcd31021a013c0d1937b28aa30fc428965b180907766988213021a013c0ee820c84272c9c66c89be83bb013c0d181d910a207740e4892f1d8a0d446988ed1006a0d0c10c937b2042215c3228377143e28144fb96bf04261f543df96b704da119c934966286ef3b44698804f03e203247c49007272e1fec99042138346086417c804f03ba07649d78239117a25cc0c485fb06ee084cb5787a91cc6) (ReplayFast.packedGroup 6 0x5b4538850702d50d96095894e82d705ac5f8419587864f0a0b5c16b06aa190c0b691b3032a29c41768bf324f61f5c42087452c2642545f4416d82da190c0ca816b003e0d9431d875328d24dec0e4888f084e0bb44be8cb71583098c3ac497d8166109c176821d169a4f6c4be853507921adc2f493d092fb0d54930961f04c62c32447c63b26f610dc21890ef2ae21adc835436582da06540b58365086e4c8c220436582320d942318427111e098c6b2488fa05a04dc78f4427957a29244be8aa886cb02ccaf5808d26460d94131842714922ad41998e4a884f1cec67387d7108235fc3c083858a6a5b021b2d4050166046455f8b352c563214176806906663b4476a842700b60e141138edf049e0d94adb8ed882db06540b5888f26461d4cb718437011a2b0455f8b35197605b46424ac186aa16f41318ca315822aa430e8d3c99471cec67387d7108235fc6b490951946157463a4d7fa12a2caa6b4c73b0f01223e0b583550b7a223c0ca4d5d957a0434599488f9ad2357413193bb0fae210444785071afd223e55e888f2a5935fe17682630eb242540e49469193d0656321816b16aa2e9c52f873b15c2360c5d296e3171a02340ca8ba90aba1e020cad3232dc606540468d7f15c22e9c39d8a5f1f86109c1749687067e050c5b94d83971a35fc5708a5f034e2e9c39d84530aa65f3441587db294d35fe1998ae09ad32afc6b2c507196d35760d781a7157934f652493d915692c1617482df14fd190e3218d3d016605ac1aa801f0bee082c4ac85b71aba2c149888d65068644fc9ed4d65816639dcaa54b059aba02cc2fb89590d12082c0ed894f1cce04645828e549abb02cc2fb89590b6e076c3de864f1aba253c58296c304613576adc95db2621356e433804e9a7b190c0b583551a7a0bcc6a7c6a51a51350e6698b1e9a83253cb714d3d8166347c8a3824a911f4fbc560464394e2223c5f686431a77141c5f8464382d629c41748bf30e761d4c5f48af302322f7c3168333021a5984822843d0fae210419f8643285a2f1a447c88f17db1a94187488f94e2141c5f88753111e13fc5f6419184de408a0b5c16b03221d1c0d892ef06da2efc0b58af302d62a6c086819d0322561c19d8bf5178e470c5ef416b832206c454d80b3298e1d1cbd192ef26020db416e80df064a5064ac3822d044e33749bd95c720aa4a0c02a816b1e1a3f0c580810d166e2c7c584861d04de452c79a820121811dee39994c282d7023423196f3280a5164bcc85351a7606740b5877b0ee604f403484ff174134ee59a8b37163e18747b44191803e2f4454d81910a0e316a69cc32d223534d62838a9a83235fec6208745036602cc54d846109fe4e4c62b868d26de0464ac68d37032234d431a8e111f9934de05992692bfa347cad0821918325cc269ac68d2de66034095812f0062253c7c74d318bd254ac2e089530c2d21de839887701c634b614b800690ef0a6443b430582860c121a7c34f24e9348e96a830502862cc2018c0311a4534a6018918c9a3b00c487b4d1b806246d268cc03122ad24fe018893e894300c425048b7806222da68ac03124390c3e018830e9a2300c46b2497f806225fa684c0312085341601890b6922300c4488479d80621e7267fc0312de933c601896d699db00c4b5a4cdf8062474266ec031243533660188f0a862700c41894cd780625482668c03119fd2fe60188bf8998b00c4b1a4cb580624e2a64dc0312c31312e0189214986f00c49714c35806248ea618c0312b3d306601895a2926700c44994c1180625642607c0311f5d300e0189276894700c42514611806218425f0c0311fc92ef60188f6e971f00c4a264ac98062507a561c0311dfd28860189014943b00c47f04a15806243724ffc031233d27de01890bc93a700c47ba469d80621a724d1c0311cc1264e0188d68930700c473845818062160204ac031012903b601880ec92ef00c44c149258062264a490c0311a8124560188d3a920300c469648f58062346a246c0310919232e0188d04918300c46784659806219623bec0310ef921ce01888c090af00c4a31484f8062335a181c031060521360188cd0907b00c44d147c580622492398c0310e611ca60188728851300c4144472380621c8a38dc0310e350666018819889ef13dc2828c3089ef2b0c27b8abc8f6f031c23d97648f4b2f5c2a5c50714d909f62838a5a80fb174c93380310a96174c0e195910d4217d44ba86590cb6197432f91472a8a4e2403e822704fa5f7c0be8187041a531493282d32a4607bc00587092c2633fa384c56d06f216f42c9464f8062091c4c1454b8ba643d42fc4429885252ec47a8cb50aaa32ca1a2c2a320710cbe15280e2864300c46ae8224863b0694a0342bfa1b24dfa159c75310e5084e0d582670c5a02ac4268900834737e49f641958062152a0a4c0310e8a47d2092d6db08c502de006864e81630864118404f865e02c405b834515fe301460c8125109e1f443e1804e824b0d1415f832f03b9013e15f80b7068a2bfc0ce80b118320cbc6028195024a013c0d187d50fb21ee43bf831d180608649ee87190c7218d4174810d042605246078671292e0acc4658c12842702dc1a2832f057e049402781a3275e304427c8213181d0c763bf80b1016e0d1460c812515fe0afc0ca81a3009e050ca0887a5041e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x187459e4a318afa15e42bd85771946322465e8ca508c228c40498b389947375cc064c519982187465f4bf5883660325e8cc8708f6323a310c6211905202e2be8577194e11ec64f4751912636645e3849b0bfe393c36e87511cae102c72c808d249e03041194751afb6202c4018797101a5de42bd85770a1201a467445ff8936224c5e383f70bfe1b72310c5790af615dc645847b192117fe2be94f70fe21d44bed87e9106e1fd43cb876507ee17fc2e2871102e605e43838bd117ea3884bbc87570c412fd66d58bf3897e4dba5e8c3f70afa53dc3f8881d2fb21d44bed8e991b620abc08d8d708937224c24a8bd1093612c4a1a978b1cb1126e24a8bc71126126c2588bf32a2e2fd47278d530b6e3704ad54bf58afa17147034bf3892a12c425a936f1ac5126ea8184b109352fc620484a497df013c6fb4be98af615dc6454bdf87ee10247274bd1895a224a244c0730afa15e41fa97d509112f1e0608bc71cbe03042ea8893071a36dc1578d74898f131cbfa4bc781822e661df8cfc96c7102cbec4909ac9a37aa441c57d0af215ec63b8c7908f631d236ec04f1bd512de46988f30b9612c44b344898af215dc1fa97d686cf013c6a840c191260d9c25b86dd16c603043048dd725420034ab9841d1cfe00449e685d90af615dc244890908da158ca849485110647c45fb44898c122d3424496c5276e54248b1939e81831b7444983672fa603046838599855e342a060c6dd11265f4c06082ad9ad60abc6d140c18dba224c25b93cd2542013c1fa82ad018233dc25f8cf8855b013c1fa97d3279a12541568599097e35c41578db08b3335bc1578daa855b01cc2be85792fb6202c40287970fde5f8c1e98599055a351410095b0855b0ab41578d93045236025b1c5d9071a261e47d82af11a9259e1f883cd0fda3c42374c3b11cd11b7636e85d100b618a42bd85770e7e21bc3548771022e0aecb6389868dbb12dc374805b1126182430589671c4a393c6e697e30fea1e5c36e8d9892cf12dc02786090dd20fc447cc3bf19e51ba61b38d210dd2182430594091a56343c0f888f88dd30d9c25b85d10dd2016c4b385e7227e3444314496786ce34841d88d249213259ca5848f9afc61fd43cb8d9d1a151ba60e181c1003e343c11d8d0c8937126c72b46dd8b9a157e0ff95b0896f1b741b384b7112511c623888da896f344c6c284b70dd237f4203855e8dd32d8c6f58d13096e0fc46f888f908ce106c1d88dec896f12dc6fe8b630dd112de25b855f9bd617641c682af1aa112de2bc8577121212dc3f1881d054a157c6f086c706051b761b38893169a030c6898dc9256636145cc8df10dba1ba602d82a51bc11b76304912b0bb26054adc86e90de61b7494a884f26de003400895eb12da39fa5ccc57d1aee0fc41fa8deb1bfa2d8e7b982af271d0d9e1b38d85112608b41558de686cf08b411583a30af60d9ca22805b219a511402d822d08da119c999937b17ee2d563a2886e86cf08b4115857d0af215dc9cb805b06ce2d8c5aa8c511956098c07f8b9896ab15dc1158b5516c608b4231888301fe50a25b1c22d272e016c1b3937b0ea603fc9cf4b55845a224c46a82ab0831224e5b18ead16aa34fc1158dd91b76224c5b18ead16aa34fc70294451cca340c10083b31b3a39bc3c690850fd25f8c7434b5596aa3a1c6818bd11cca2f1c5b18ead1126612420d80152b092f465aa8e871126375c73783b91a052d565b18ead17be3994be993cd01c612546dd8b5507ea3a9cbdb8e9d08e60aa44028e430fde08a45e84bdf87e22d525e8d7e31bb12d8e5b18dba978f0ecc7374b6396c639941df8d0287970fbc1e54bbf8402071a5b1cb63272e34fa5b1cd0316c60ee47374b639a06224c6eb8e87013638125aac04f1c09199e38f866705ad2bce2bb8c470af6310c2bc8c45152e242e3a28989121529c60eb8a7a93ff4dec10e8e7728d10fe67a28f4108063ada13dd0c70812434a092c5670249073eb9e89fe81ff511402d820d045a027404f83671a8e03fc5a6916b0bd2045c2e8848d276e335c0f7950900aa09eca2781cf0b261d141fc82fc84f751144fb891281ff17a408b805b169a17446c7827b128a077c347895d0b8225e40eb8027122a1ca4304940b240e4b6c07f94490e8a14fcb388708891b44fc30280132de100664198019129d10962468c9b084a119a44ec89d07ee102424d922693d33f6c466c04f1e35033606689bc82db46cc466823902d925f650089f9145e28ac2aa96c88ed304345b9970f16c50d661ac816b13d255444be8a712c8a1da422d8bf094e30d640b5955115e625f45fa8339023229c4086803506762f1c4f48b5500c650c46678ed1018a0bc40918bbe92fb05ac1ac955113d2512c17a8b5504ca2fca1acca7106b225f41748bd092fb25f41ac8a7105d63fbc5aa497d86b22fa43b4943116a91da65798bf50ed259145f8476994e21554a0d8823024e4c1c19d8d39178d0d664be8bdf02d627a41ac8bd108a229c40328bf30ed2328c5fa4769a90a14d40da8a7102d627a46bc8af317de0434b3981450ed24c1c0b24ca382d627a42288a7100ca1874579888face61dbc425864686b305ac4f48a71034a223c1ac87d90ede01945f480d317be024c5794be982d627a42288bde92fb34ec538488f86662bca321c05b046d109e076958482d7) (ReplayFast.packedGroup 6 0xe74646411f80e60e1c1f884071cf9021e08c8087023e122420c80c10af215dc26484730a4a162c20d84eb09da1c7c0c3852f1921162e20c8087023e122406084c908e614942fd452787461c440b9882c8a4b15f42bc8513083631e404ac9890e2e0252289c4eb22d213b2239c57b17d2323464494df073b52142bd8c43009e0e8c38897e70b3e195208fc11f01821824a68411f8182106430485130bae021c239865d26da53e41ce85250a4e045c510841d2d065bc4006811e88e7030430484730a27175c370862888e701cc20c80c1010e144c20e84730c4218242eb858b0dde1b5408b8a208b17163c06045138c12175c289862888e7182420c80c10bae1184b6182bb0e821b543c7871a810f030420c8087083a1b2c2c58659099e11ca365c0c1099e01cc3108419010e106c06094473019021e06084cf288e021cc0686ca810f021c2318418810f106404390b90b1a162c07689d28d9701cc2be857b193a0e0c63b46218af615dc6458383195d17ee2be857718f5122603983870812101c750447399ea1004676441980e60efc474439d8992197467d43679b6212246d14073818201cc2ed8367073a0e246cd84cb252a003400886a10d3619e45de8c0f0b82537c2f4970104650e762ed860929a20e221b3c0c100e6176c1c38367083237c42398e830dde0e74b78811a88e703041c78d6b29c239f40ae840b19e6032400087630f2a5e046d1441981820e3c20c8d5129c214246b84419818215f4a708419092a13142448e9908e620143f794f72fc63a841148dd486cf030403985db071e0e1ca708389092a17ec310848907ea0d9a310cd6b1c720aa46d145fb9b6235c41548e4088e3174c30495090d42252436a884e80e703042e980731cb223cc1c385fb0dba102c2388e5e8bf70e1c0398deb1cb2393c284c3f5009d025638a87b680e70e1c060857d0af2025472f85d70dda1884727807320f2384402d85fb1c4a0f4c3f8880f0d0603042bd8577092a133c28481391ac5188606085ff8dda163e2eb9508812b0e1c2c78ce911e617fc72780872172118c2c6858b0772213c04a8e488bff15f401589088b1f23cc1c380c10afa163c24a84cf0982358c72b8473100a1fbca7b8e4f083639242ccc3b919d1163e1c3858f0b32393c5ef8d990afa53dc3f488370fea1e5c3b2871102e605e438385c92ef238843ab92c08b3323cc060841d0a3e1ca22c7c0c10ae21bc41c386190af2163c6f48bde8b1f32042828aac899b2234b7944b78816013a238c6092a12384436a86ef0dc2045c42791110b1e144c20e89a2870f03042388d07070e0e3c690447188e212dc24a80c10af615dc2628d3308e6200c4068ccb026e142225bc41908e30e1c6904419946e0302156c5d72de2527408dc6070e51030608d82ad0182341c2cc88928183547c06042ada72e0306449841901820ab4bf540c181820ab61df84708183224c0608e5f0832396425b8e4f023634841568935099a224a238c47119d113364248d62896f0fcc40c4471912612c420c8cf9018233f444984cd007a3352156c419055a33a406084b6855b11c4156811b077e34846b180dd01b6172e01f8288899b172c26644b799b612dc02744cd880a48d4bec4471820e106415680c10aee3ec426e8471026e46746418ce9096f33e42028cfc88e315f42bb8abd08c22ad220cc41908e212dc6b19403055912de2388849112512b60b58239263112961df83b119de106c2f38087012911c61568471077e33cc1d88cef0937106c526808708c616340764471877e030467e83ef009e336a20cc11b083234821e5c3cb0fda583220cc11b070f0efc66542ad9126046c46988d5055e23ec14c92c911b5046e15688930182228c08d88e711aa0e1c44b84ad16c6207441d82ab2aba0a6420c88d91afa236a08dc2ad1126030445188d50236023425b889b070e225c15788fb0532130c238411b91aa0e1c44b82af023623ea1c3c38711e6126c47384a5099a261a252c8d5055e046447d449b881648421c3c03717e10ab64498bc7055a00dc20484a517de126c1568893178e10242ff83870c4217144b388f88c4315e428c88831902106c26183b11acd0e1e01b85c508120e1c3f1881d16c61f7c3d18db105560a647208e1925b635f417c8dbf1ba917fe4498bc709360ab401b85c508120e1c3f1881d16c60abc6d88893178e126c15685ff0d96171420489670c42013c6f846218e2215e40b981790e0e15dc28c8883192216342308b231926286c3ab8b91009e0e8c3888655298a2bca2ffc0370b8a10241c382af0fc620745b185790aee17fc6d88519190232542b48c908bff171415789671b450ab640d875109362f1c4498bf302360ab46a28d7116c6207441d82ab2aba0a6401a8d4d1afa3552156c8930bfe1d4440d8bf302360ab43108dd71cd20ee467c462189362f1c06088930af615dc364840b16c6207441d82af2aba3604ab88bd1144e188240dc7510bfe126c5e38893143239e4bed880510362d8c73e9517055928663a88bc70af615dc6eb8a3126de2864c068c8b146a547c26b4a358af615dc2b38c509433375c50c94b10e2e262250cc0c1144e126c5e3808d11264a942bd84611672286451a861d14652ce6388817302f21c1c2bd8b39191e31fc64686c90ac61d5c74c8db12a4e5de259cc093167e)) (q (ReplayFast.packedGroup 6 0x178c2e9848d0af64c34ae887270afa003c00e8ac9107a053c2b887bd0de205342c5cf1b080e164cac68b0d04ba3fc4b67457b8bc615ea2bec94f0af75cf4b474365ade6575c09783648af31c641d483a52e62005c26089932f191586bb78bed0ac115de2f1871906ee4dba2b0d79929c244fa295c8d70c1a3eca292d80d0cba588228cc4d31182496a257d505095e40a2289c895009d00de01b8ae089db2ef4a3b44e38e3e1a344bf44d588f615ba055c0ab09c513369c8834289573cc4bdf4407880e0efc1dc9064894b40f48204491a04a0a2c81143b7a466488c1db8f62819f47ac067953689133ea48584473909a50f2238d5711ab50cbe151832e88331c7476144079daa0ec476b43cd88121fea1e5cfcf009e3dfa1dad24321510e8eb73899487434f04b7441fb840207ec80040cd864a0e3c1bc8b0d04ca098c066438f816221521bcc37915b60cb45b6437986662b6213bc01d04ee0892164c2c905a208320e2c65f2bda1bc437286ef0db207149da867d0742338c4af895307460f2c95a9731067e0d049ae8285001e03ec1c8837904660e3c4fb93a902d62b1427a825d07690f2e08192db091e5c2c24843a38cbe0c2499b801d221d0e8619f9506871f0cfc1c7439d85e608321c7c65f2d950e1e2e9884f0bf10d9e21083a485ff219c70a401f8472007c4a942ad8d1a1cc201bc0370ed105ee01b878482f300dc3c140c5806e03120b9c03702f500ee37286d90e3500e601c803b214500e601e8039205105864b0869c82bb40a481583ef2061056e4958fea823f1cfc92c410fa6f624da060c74d058a3912039d1f921a20a648ca404d8ba619642e04037806e056c0264037806e01cc08782a319c101ce1df804d809a366406080370d4a0a8c7124037806e0304039811f29da358a08fc07301820e3c4799403006d01ce039811f006e030426492b6821f1a940604073823e0efc0ad807302ba043a039c037007e01cc06088e919de174c06e80db0bce1c8c2fc86a5041a577429f94812cc9043e01e8073006e030415d88e919de179c0b08a4d2eee33cc1e58cfd021e41e40434161802a4f9a0aec49919ed056e1df8cd48237046c377810f022e257208dcdcb2aa6021a087c6d50e51021e4ae85d302361702039c04d07621662026c0c10bb64abc01bc03708320134087858d094a01ca026c08700e6013408fc3bf199d01361c38073023e10240878419009a11840ad404d809a021c03983810afa31d444184d482b70e1c039811f0812043c0268037083215e4233841d08360574289815b19021d14346934b120105761c38073023e1024087948515e6013c2bd8c8d0a4a2c820add48515e6013c1d1857902f21c1ca378095155a304c50d82e51171047e01b810f00e603045cc8609293a11c4b6082ba809b021c08f8072806f021c0398037009a047e25984ab1ae101361c38037023e01341e687e90fbe021c0398d5f06ce3512026c037023e021c03983870af215dc73e8d6b02c205742b0881d0fc6357c6d14037821e01342b285630a6a021c039838702b60fc402780370966354201bc38700e60fc40278037018219b4388870d0796321c3668c8482b7043c02685650ac6021c20c853500e60e1c060866d07461c342be817302f21c1c6b58161055a3a0c204804f163e31d4643815b08c21b3c17f8863077e25ea156c10f009a159415680c0809b0e1c039804d021e106403983a30e2215f42bc817302f21c1c0278c7908c2324c50d83bf26c905860438073096635aa087c0730af215dc08784730af215dc0878cb30af215dc0878073070e324420383a1073a05821d0c4190af215dc2be810f1952106c2bd8cbd00e6030437484c130190e7608780c10af215dc6489313023d05862bc85770afa043c2768ca8821f15f42bb839d18f615ec6458161021e14d420c80c10cda1c3438383a10912108426693f1256a30cc60a85190ace326419886cf10b61f0c293c26f060914660608419021e15ec2bb839d191612242be8c7b084213341d085730dc6239435b868d10c91336260851b09ca1b8c38d44898afa15dc1ce8c7b12ca043c20c80c10912130428d85730dc625842bb857b19161a3438d4489874215f42bb839d18f615ec645963909990e862bb839d0afa31ec2bd8c8b021e106428c8bf4873b1064231838700e61024087841901820e841ea841b1c220e721d0c38700e6013620483f1018201347414161821e106403980c10afa15ec2bb8b2516762cb4477838316661304340980d2ffa0e8420d96a6821f03042bb810f164a23bc08f84710911043e0878087070e0584293804f1bfa05746a8452780e60e1c0608407023e122472083d5290d043e0438073070e15f42bb8b2d18f62adc2938407021e35c20b0c087070e056c0b08d708a4f021c03983810afa15dc40584d5193d14961c383a30e22056c32a44ed883201cc1c385790aee32441f884091d06106c1cec3b11cd9021e276839d010e149408f80c1070e01cc1f884091d061bb42b94525873a15dc45384ed89da0e7404380c10af615dc26784c9023e14ac296871f030e031c64544ed873a021c06085790aee13b4267811f192113b62bc8577073a32cc0398473870632421cec087018215e408c84cf0992521408f8af3009e0e745568c8919264ad429382e518250e762bd93c3012a) (q (ReplayFast.packedGroup 6 0x4b6c6be92cf05f244bc1dc91e51bae17bc8f6841107ea217225bd36f097e3d1c25b91fb19fe08341dc8e5523ca08a4afe853e896f3d1c9cb8fd121aa456c04d83b923da375c8f2441f87da414c8039025083e411c76893970afa3e221f6c41f208e0fb42e5904d0bb23b443f997b700160ee4824977719fe179ca7f820d0d1a4ad429f8b8f22d60874a4e441f877e3b421f6d02507da3e2482885cb209a12dc82985d10b164a84027800d00220fd482586092ae660541f0841d083e512c68886b70b6217a44279363041a1d048cc458b8b163b4225bd02507da3e2425b90508b13046c33d907887db4e5c82390510b9641342c48ed1204a013c1f6904b210a0ecc8244589a0a24e5c8239053080a16222e5c3c11da1166605b97688b1f207c169458b877e411a2c4c04f204915f604d83b9209641246eb804f080641322bdc67101c515de30e804e8ae349ac02743b7aeee3c6a14ac2ab05290db634d8bbd009904f61db836d036a11b41b681b5076e04f4ace9398827b0db40da83b7027a07c417890ef0ae10db61db813d03e24bbc1b690ef0b2a15c69b3959d1e110db63a392f506da0d04181833b0d4a4bbc02783b7027a07c4236818d0b220a042bb87c52ede1074b4696eb0ae115de0f8818d28121b142b1852329ea04642508578876f04f40f88747016a4f24bd181b10ea6039406f86a506da00649cb9409031a1f14a01882726ce3bbc392833b06821b149848f9722150bfe17f832f2c350bfe77595a71d8d0b867fa804e827b04f40f882ff05e250241db857f07ae5ed4170837b27ce06c4848922b01b644ac02792951e0d0b8617881f10af615dc1708a251e1115ee2b087868af307ec76381f31d9115de0da93330ac253321dbc2ff0d4a07c40c682f1076e1e1c19d82810ae3485c93197c08ac306c4981973d0032089c84943b785fe0b842ca8a251e1249a423c891285c31d1c170846b06c653321a3cea3009d0bfe3a395d106de029c17f42e1a6660db40d8846a827b04f43a382e12ba20dbc17fca2527310b8602d925f288a03842ca8a2525b23c2209ec46302130dbcbd88302814f57441b7846a814b0edc1de91f6813324cc11940338066141c5234033964a291c59382e1006602644df8b2716221cec17681a7009e16fc3ac8d4b15e20724a348b1c81330b84588873b148e339c3eb8841212a1d4c58e4033964a2c9c56e803301320b7452382e11622013c0d397fb0ea610dc49c8b1c81331d14470809916421a3443797fb0ea64ea42fa85f705fe383438d87310982447a04cc4ff148d00ce56e8b27164a26fc52380330132141427f8b1f2f5a2c8204cc033148e019422e82e11622069c39d874511c2013c16e927b105e535c3ea8b1d02ee02a43b98af10a0a13fc09e863b163e2c8408395af0cfe5ea4346817f24121c6c34a85d5128d00ce523806508ba0b8458881a711be238c0278b290ac20b7493d8347263e1f540bb80a5014e1dcc09e803302121d3c3b080988ac32ca4523806508ba0b845888745009e1584578857115fe0b941a3850509fe028c58f8b21117a21ba2b8d3f309fe2c822b0ca4700ca0b842c48b1085c306d41708b292b5e2c7c2828a46876301a476642e1a6660c94b228add0e66013c19d8b07290a16543578535086e0ec49a8866d0ce2226458f8aff0ac60b841378b2328e61f1c3e487bf1082291c091870f0c950ec6b228add0b2a10dc19d8b070d5e1d24399804f10c6216c430876f0f862104976864b15e218ac3168b1d0c9a584c523831d137d0c4e8ba861b22d907a65a693b6829f03243ad4019829a1584231863b029e00640f493c92a3100661b380dd013e0534231863b013a036c2f1814f1d2607042109403069a0bfc15f830f003234bc0c3967d062608c20a7c2ff0e321c9c0a7814d06ce15842318421009e178c1a6809d013e56dc15f82710e4e52fc5308eef1ed257841d883ef03e644622b0c14d08c6108415f8f1a8a5f4be41194429ab1a2c1412e8ff086cf0bfc15f814d0bc644fc187974108c6107421089e885ff053417f863308c50bfe3908719070e370c0a685e312e6004c08c85730bc61c8438c83871b86174c2e0865d029a0afc35282ff2b6e38cc009897300fa197cae8842906ce4d2417e803523360a348e743678e421c641c38dc30bc6004c2e985c10cba053415f86a505fe56dc71989730852197cae88727041a0d0c9c295dd12a2101c8f1958d1812140458242ff8b82197432f801312e61c64ae887212b72575c2978fb906ce1c241a19385269e08a4ad982fe857f0534bb782bf0d4a370cbb784630c6615da15fd76f0e321c9c0a7414d836615840d984610e32053415f9269091a509c69b8590891b0c3c106434d81fe5d0215fc14d227e0afc06d8461029a06cc1878271031a509c1b282390b9606cc1a6816b18063e821a6c49517c2441a15fc14d0366118438c87272e7a509c0a7c30f0d5105360d984610bc61c8438c87270ba61a941c395d12cbe16442468579029a537470584cf19d6597c06d80192516101c25582972bc105362f1846103661c642c885790d4a174c39083872cbe12342bd80db029a027c00b814f228e0d320a7c6a50e421c641c3965f0bc611840d985910af2174c246857b01b6006498695d10c7a597430795810de20afc2c5414d8d4a1c8438c83872cbe) (ReplayFast.packedGroup 6 0x17a40f7800f000207040df8953281e19644a086a10e525bcc4b58c9a837f06fc000800f123605f466841bf802e5ed42f481ef037e174c05982cf04f62502167c65d12b109ee24a91ba837f125420f800f0716040e254810310ed05ce2e985f882b308cc0a3c04f0267583cbba95151e7903cea7f8f3c80ab0e5c0e9402b9d6e0efc7e340039dd60efc863400180020154954818f02fe061c2f48003059e128c967828304fe337c099866304324decb1f4003828e174c000817f031e000c06f92a9030e17a40ac94c501e645040b9802b031e05fc0c3800f003a0e4445e8e9282e74aa40a381591e7903ce95480f309a23cf20acc0550bd253fc27392b50cb1051e00092a90bd221dc079806f02b20ee486484e724d214fc31d814682b34aa4000806f0bd2056443b8173077247920b9c0f309ce49a429f863b077e074402195c282b34aa4000806f10ee0a641dc9191077e570c2ea84c70086056402b88af0a7d0566954800100de05fc0c38cdf227e21dc079814783a2010c1df960a825301bcb8880c91f7a0a647ce406fa1863baa001d2a900de21dc079800280df4aa4037800f0bd205fc0c78187003a3a4c09585d303a612dc9338f3c81cf394cac68267220501be000817f0bd2531402a92a9030e07044a792c7228200ae0158e470efa04c49ab402b8ba601540c781d912b204cc32c865d3019000e963887680034aa400085e9093a01540f682cf279e063c25b8876800317a424e858900aa07b41678129056a4f3c954818f0242138c84f8eeb123e4b1c7ce867b049e494410782290086434c064802b21aa42cc32992711b161254863827b10be1f7c3f387e101ce20043b28839000255bc0018675037e01bc0ac8073028e130c32b90ce82b3056494285fd02e519ee2f497411261127608c85890bd201540f682cf025204c4954817f083e21dc84f8d490cf6433c38c92f5093a05b233dc5e9038230da2c4c5890bd201540f682cf255219ec340841f22820a5c79382011f8628f40898a5e8d0317a402a81ed02524f3c932864f2e8208ca33dc5e90b1201540f682cf2552046443b45898bd201540f682cf02524f3c95484e310ee1624ae18043227e49422c4c1190bd201540f682cf2552138c1df90c289c701549e7818f096f174c327867907eb007c127437d996e11546424303a2c245741f79166812b158c04a42bfa8f64bfc52e40a5814a491a0e7c2ad06fa0dbc15685d5039e1cb40fe83f4839f0df43a285d507120ab43f98011272e17d470585b7057e12dc18181b3275256e40e794e12b790c0e2ea87f300220ab41be8745071217d470585b7057e12dc0058467060610bc354867119c6138c9b986ff03dd0c0e2ea87f300220ab41be8745071217d470585b7057e0c0c04cd39701310afe2ea87f300220afc7ee44b7855a083221ac09327c90fd615685d507120df43a287f300220034bb7926328121cb43b894d929ba53846cd979927263f140be817f03021a4c21a8a7b07c2249c8d5437d855a17543f98011001a11b4231801907ea498ca04872d06fa1dc425b83e089ab1cfc48c44b7871252c48ea43f588da118c00c82ad060617541c487f30022002c9cb85f5298e575cadc823312660fd44b6811f2ae216aca7f964319d617021fac46d04664c44aeb8463298e0e243f98011001612fcbfe842f07560df49b986150d1219ac4c184cc87db2b1c27d8ad0855b0fb435282ad060617543f9800d071a4e5c11b823307ea1f14bb782f5099a5f021fac72130764b64b6e43ed8d4e0c0c2ea87f30022003400593972eee53fc3e28237046660ec309920b19690ab62ea87f30022002c1f685e72eee0ab4a7f43ed8d4a0c0c2ea87f3001a0e241fa873f0f8a0fb448c86b507c10fd618185d507120afcae9846c87db16ac4a195af2846119a181c3ed0d3a0c0a1f6c5d50fe6004433d83890b120fb4217873f109e25e21f6c3f50baa0e341f683890b12038c3f980110cf6257400798150b5653643478283096e40341dc8ec6896f0a6481d83b91d9d0fb62ea83890b120e341fa80e30fe6004433d895d00164e5c2f394ff0b821a3430389150e621f143a283ed08da575c06384ef09aa06e4152901287eb17543f980110cf625741c4858900160e349cb83f50d020c0cc0a86cb29fe1a34a6c846d2bae031c27784d5037212dc15390fa8d9716aca6c868f001e0a0cbe0469d8baa1fcc008867b12ba00349cb873f0d3e1f14561873111ea1ae435b85e727265b6caac46958bca25e21fac5d5071216241c6868106060abc19783f48d0317543f980110cf625741c48589001a4e5c4bc85e90bca5b7456193112ab238f4236467b8baa0e242c487f3002216c42db868920f21acc4c182bf08da5364aea8bba8ce311b423394d926f61a3ca954659aa46193c8b5464d809e4772155c71b061a232a154c2a90556038a31ec2a5211118ceb4f862182523f622d9cbf90b65186e02080a1288a386a306d353117e2ae421f89b48bf7115c21e89c08bdf074c10645db809e3c520b9c14302e61f2c18345d7986207b22e5ca692982299a275c4ef09d604bcac2458ba8de4ad44c996e708ea231492a457da5de2902284c3371219135e7c89069081241fa25bd0d11f3a432c284909e87eb3d1c86a8e55083e12dc8fc84d7272e3f441fa8d2c89af12dc26b936e87eb)))) (q (q (ReplayFast.packedGroup 6 0x193c0948d968053003c13f80e5001608342f481ef047207c4021803f005200340ac820f04664decafe834908d60d9caf483af019213221d7cf5b1b3a1e343d188472ae63db21b3c46b075e0d9c797828b1e810d9e1b384c99fbe0ecc7f4436786ce17342e780f324650d9e0e383670f1a55cc3d1884724490d9eb0283b307e255cc920415981ca002c10685e903de010c01f815904664decafe834908d644dc78783b322750d26070836703d1056607285f7001608342f481ef0bfa00fca7281298bee004410e8771041a17f48a385e906861d1c1a440e5807e003c005810702b203941b78ee3289618a411b8233064a0cec107827f02321d1cbd192f502fe56747ca86330ca626e42d2812909925ff2329c20f0ca6048c28389db018a2dda329cb6716d61f345ae46339f2a58cc1718b6b16ba1f3456b4629801605640728ee306de13ccbd194930452060482a824b29de141cc1940e58086016c07245a5a09e2b9a072c159007e08dc19d8233001a0394c1d96a50f89039600597b502b200fc11b823306c64244021946901ca002cbda94692999056617b8a7b0086169401f81588b4b002cbda85a510aa18a4ba1824c8c53169442a804300b607f410c822906f236242c945a58b4a0bdc53d80430c524a0c79e46298166010c00595a11e79169617b8a7b008600fc0ac80431e7a12ec08c803f01c2002c283939f2ac606cc2d285af2b5e18a22d0c5a1023117f610e94208bbf119c1a345a1801608342f481ef008617dc33f873f13fe21bc23396808b131a3c2fb87308ac319645aa453f8e3e42d466282d68a671d1c487986319c60c3466245218e8a17dc39483d089e346f483784b5247d138e049931e890718f487644458bea30da081ccd3006901ce081807288775b849ee4083aafe303c0418f5703310ec6435804e869324cc35442c18c6622b215ec67912be1ca20d8c4f118fa111450f4179892a503c48b40e588d20d1a030c95701bd017e02f84370362039405a94ce80bf138c0d8843b298e0bc43c38747067615f402f80612b0e5c24ae7405fa98e1d4c29f82f10e8e06c43c3833b0afa0c9402f8521087605e409e82698d4a1d320bcc17916c2013c841819116dd05e6282817915be2b843cd93a515c905e60ce810d02f22dc45b993c5274a2dd20bcc7330c3a59b2030c13d00d2158202fc43b09c6561c3c3833b0e8e06c4178857d298e017c5818aeb161e09bc09e80691e25017e3a381b105e215f419294c701860b741aa810d0762248c5db8b6b16f61d4c1378b9f2046401402f86a5000d017e0a1826f02460d24086819d02f2018402f85cd038e1e443d982691e6e1f043e582bd0582120c2ef85328afb34740598cdc82f316840bc80a319b90ec609e806907624244a0585618d4a3642290c43b09c6561c2908cc716960434a63853f07622ee2290c43b298e0bc43c3833b0a4214fc2b0813d00d20ec47739465052e3c94a838f128ac32da45748b792d2a2e521d8c13d076114fea6381b121220f5c91580f5031e02ccbfd89f7290a502467f837a8a431e1c19d82f1298e138c8908c3d176a308c09e806904de3b347899091281510ee271958708762b3c5698ab128f2294454986af26660c9416e82f10ea62a1455c924b0a4e042c3e593a50f9e22a4565443b89c6561c16e8355298e0bc43c383250676139c09e843b15a2294c5598521159a4e9408c8a9b02260e0ca1290288a43531cac38a870f0e1f1c3e487bf0f5e210494c856114f110ee09e852114fa2abc0198a8b04de1d4ca6a8aa70f9218b421d4521827a18743238843108a1f0c41a898d0c3a1ccc0d886d3021614fc9ff85210aba15f229fca91274a2a3a290c6af27fe149c29a9799149d139e52e8a6914ae28f452c855d04de4a049ff44e38f0e0cecac381b109c6141c2c38a5115a62a4c3bc843727ae3582271c78706761d1c17894c70b0e561c0d884590a0e3e5409e85010216138c2b084591a3a14843bc84e7150d148654a8a6b0aaa1482273c5870ef209bc1f689111121138e09e87870676531c5208a4b148609bcbe8827f112215849b344d1880a3c8a263c4372ff6110225bc04f094512a632f81c50d05128e1cb84a31c7e4552251c4a30d4a4602251d0a9072e53ca24ec05903250e5ea8f974487234a745af80bc87172a74ad242cf83fe080c78b40a5875e0a9405242a18232563420f429f8dce1b6c42785d10de6045c376827ba27e335a135c34d01c106fe00c846c82373e3c0274105abae075a081c2dd0c7a25ba080c2a1053e038a079c11b0cee41e200ec103157e097454d40038202000c00b801d001e070434d8659297e03ca080c0010006174c00b97b50bd207bc00781c107221a8434d86790c9e13144b984b7122a2ef44a981890c2e041489e95068007003c94a8003002e5ed40f88101037e107c15791e123e61fec5a8916b03f247b41f883ef1fa208ac8fd41bf9c8a040400b97b503e217a40f7800f252a08e420f81bf1dd63cec80895ff0ff61e4422787b308a209aa0dfc4372245040e0b596fe8203005cbda85f7020617a400b81ef037e1254bda841f001e00041c884a9020209ec0c0895884f7066405f967b1e79040e0df8495083e003c2d48391020506fe00b85e903de003c0df85d3092a17a40e083910c9e2504119865d010d06fe00b85d3092a) (q (ReplayFast.packedGroup 6 0x2a9c3fa87ab042a16fc97689a9086e07d20b0c3e7152e2ac4027803306664ef40b089a90e765624553819114de0b0e9bd946904b317dc2fe41918fae210439d94e882c305840c88aaf0a022aa4666931c82c30f9c54b8ab1009e05840198333002209645378367155e250c1598aa905860464669947f20060714248436788b235b217dc36700b5058621988b505e606440b085690cfe020491c93b482c30f9c54b82dd156226a44178aa7009e00cc95687d90efe22d45548ce505f62ab435b8161144d064601983e7152e0ccc53e8741009e250c0d982c30232334c19f8a8b0afa0642219cab1155e1164019804f09462abc1f38a9705ba013cb9c8aa908da333496b43e78682013c9969333285e0ede23684a285870b0c01943af94fa2a5c558804f037e59e43dd835a8207046408143978c5e50521cad6510ebd0e46669841e81570e549224011809e073c94a951f26de002c00897e92f521654bfd9785097e132c2b180330302600489f94ff086606c41c58a97156626a45568aab01562a9a008d3972a3e073c00886a11c560384ace4011a52a00449b7951f039e17541cb8d9b0cf20ebc41f844112be0e441b685e72fee56721c8c95f0c6e0e421d7d36926390e5e437931c86cf073c1b3437b809e23c401943679b2a013c25185d92b3a06c41c497a92de260546d343498c3a1dea18fc497230612648b942e19d7a3d8a165c62f26c108860d581a5154507e6624845d140907766078866837f39cc0ee8d86830f11ac0df41299e420efc8b940438252010c02d8187007e08cc10c8221025208dc014800b2a1a4d64178909106c65ed4a348467299a06fe51284a2830f04a400586a7007e08dc119800d3076213cb5c81ef06f61f1434f800f030e07e40148043002204646c881bf098619ac4ba82f70b6a14ac15f41bf8052010c00582cb037e5d1a165c3b72fd108860fc803f0016010c014873f001e5d1c99483b708e636441df916e83f31a94094c2cb0442083401f81f9001e00349c8827f287a076409442cb844208342f4803f03f208cc00882cb0e32183c42842cb8442083401f81f9046600a44bb810484f7442440a4221a1e200fc0fc82330052010c007800b031a50f408286a12b763c6c43785e7126507e60fc80430052362478d41f9841a17a42e8801101e609ec10685d10052010ca7181f922d63c6a0fcc5d12de25424a71907901e600a4021803f00161a3ca6c81f901c2575c2d5846303ae53fc20893470232514cb8c82f90372084475941f98ba20834a7180f30052002c338959d072d07be30786130f890786448829903ed04166ff863d218a42c2072c9cf16da099c5bc40a5831e40fa043c25105960662014c08700520bcc08280a528d200fc021808700b634040148011001e00340c6868f287a16d42ef40a5807e0394021808700b60414a868d010c8602940148011001e0b340ec8931007628746ad81f903c216a4a37922f106205b20f0c1e5043a260a082c087008600fc02d80e500520044007800d0016061c08293cf010e00a40068011007e0394021805b001e061c1058105820a1a3c2da4187a87a04a62db84b8820b0bcc42a40a58086021c02d80a481cb021c1788028814b00fc04380290086003400582f1046608dc052939104320394b40820b0d31039623a9680814b02941d88343044a0d1c36f86eb0f39021e0728087005200fc00592ef02fe14cc393974305b224c49e740e581ca0464014868f007e08dc04398232a1a1334c2f40e5810e00a400885d10e5a362445682c1031e156a052c61505c1021e10685e90052004407280870e8a04646ac8376810f00fc005800d001e0044014820d01ca17442f48129045e02942db86050c4a18242998343010e15bc2b9815128a614c2043c0e5014a189401f800b001a003c0088029041a17442f48129045e1814299834305f2013c2db80870c12010c9e181b9023212547cf88ab1f4a0a94747925310f648f2052c03f0016003400780110052083407285d1025208bc0218975020a061c77280a50a66512cb7840a5841a17a40ec83430b121bcc02781bf1fc60f9c2f580a4830f00a410680e50ba217a4005800d001e004401f812912ea041411780432576618c0eb811903a60d0c00089730b1206fc052410583b20044007800b03c20414894412983b208a43059559227a078418f8105830e075a072c0e5007e08cc11b820d0bd200a400885f7020a183c11089810b120d0a082c0290d1e00fc11b820d03b20034119983b0bd200441bd8f83097225d408281d70232391cb69800112e60ba4094863d0cd6599c261896e81cb00fc11b8029041a07640068233307617a400887450bee0464671860f1c1500a60f7802901ca010c00886a50bee17d434f805b02320d24ae98730869304640f78043007e0394680864300b61a7c35280292c8a00449ac84cd19d644f44ba866b0986120423841ef80521d140729645008600fc008800f001608342f485f703de350408c85a12a1a382c2db821d010e45ac338891282b332dc1338c5a805300a40ac80e5008600fc00682f50416016cb6c80e928d211ac2b8415997da0392094c63d2c2a0324244828f1f3500a6072800b041a17a40f78043007e00a4a28821924d208cc1a4846b122500a6072800b041a17a40f7803f005210dc0708a2526f6) (ReplayFast.packedGroup 6 0x1c0c27084d484d71c04385864a845b04f40b64229845a15bc02d955320f2372c11485d10bf225746cf826b08da16acaeb85ef10f215ca135c05b2aa609acace838b0946391cafe89128a1b005428a850d07310fb61f685071bc502064dc89db0aaa277a02dc05b0d4a020202dc05b20e2073c07045bf89ba3ec40b54275867209d22dacc6303522712067c4a31332033c065945b055e3e622bac1191ca6107a221cc850886285c22e857518821cec027807700ca00cc2da82dd29ae05dc23a45b580ee15d462082e904e5110e64285b5088631d43a98ff28b6b16d42ba8c41066600ca2dac575188201dc0d3816b004232122bac5750b6a591464145b58a0e01da2d2c34126751686be780328aeb2e342ba806900ed15d60278d4302323b322b6c56d00d2019c4d6456d93aa019452f404d8d420132257c6a51f610f463a383d0885754142579172875b03b421583ac862722948be8312832306442d041e38c6a44fc31c8972832357d40f1856d0aea06442d245758ad215d457445a595d215b45ca89dd01263b04b7598131db915d65dc8b950ada27742ba8b87094e299a2bad33314ce0d04086833b16f22ee40da856d13ba067cbcc85352dee51f42ba8b688adb15b42d0cba70a0a299a2b6c4bf170e57d43a28a6712864e949d48ae917722ec429a88d083c70e145ca40158ada5072005c00b002a078c4b1459b8b4e16dc30488dc874346c41d089c684b749bc5e5825b140515f62518419009d15c62db82790449116e2b8845b08ba2b3a2b8c9b508b226ca2adc6bb0d7e25d225dc4bb021a43822a2c5630ea60f72269ce971d2904767e1811c89072a8c0868b1887cf0ce42ad43afa1da120caf3428f90ee0ebc152828e872b4bc49c1839482170dbc0da94c522064ccc19d83250e925ec4955843703ea394c1f3810b026e3f0c132810d166e18746728f2287cf044c0888a4314a628f4717861d04ca0f9c4304349833e024c1a444819fe20d621f2d20f23fe484c1f2920487cf2104323438589020b945a0838515d615141f38ae4870b1204172855d0a8e0e145d9448185ca2414570855d17510e161728b41070a0f9e51e850b09fe15f21c2c2e516821574534850b09fe15c2172c5350b360f9c2ac82e5175e2e942698b85066629945c2838513b6024c81a8bb5268a4f9413393bd02ea1f643bf848089a70f9c2cd82e50a6a2ebc2ac8ba50d6e0d0440b4481821a058a1c2c6b7120e12e43138625102e1dc411695b92cae2492172c3850a6a52141f3855905ca2754049845116fe2e9c52f806505d24c7a172c3e70a6a15642a382e505761adc33f84b9102e134c2d084810d290b965d189d908a2024c4ec8bb105ca59ac5c142e594c6019498f82dd05ca608c5b243e787ce28f42828ae087cf166c57385352f3205fcb358adb128626e4bf484370cfe28f4467806509fe2b8c5aa868d2de6590c16e9133039e24944a392bd15d20f9c98f459b8aa6166a2d0d7431585166e2838a3c8afb2b8c04a8ae48ae32ecc04a8bac8adb204c9e3455b8e6a4724a4845578dae15b2295d37b18a5149e9a1852685c33dec17045279d823d7c7be44d38ad25ea40e784d2852b0a5493944d5865a149a264c6c11c75130e19c8686874713041d14213887a084a244c43f091111ce38a847283170bb456041898312062a25fc05f2f4512e633f84d488ff00bc5df4301833a0c02011c02308fd126624a91d2867b1d0c19e4497809e24b2248d17f0e3512262a391c488eb0ba483a44738e423462238c2dd2c5907ee0fd930a8867189c66b43e7811a4cfa01fc03f127d0b4634282d105550a3e14782a720090ebe0718007051a21da1c8c61d0aae0d9ea06972c86b7051491443058aa25ac217dc7352df5081e2bf804320f50646533806513b9029e00c846680ef2ac40538aaf009e01dca578191152e2acc01983372a5906461038033014e2abc03b8ab303221de419d8a8a840f029c5578459156106463c38191014e2abc4d4942f00ee2acc558941914de4ce4a0d803283232a2c03b8ab3014e2abca1787790065040e081803282c30b3c77640a7814e26a417d8a9702c22ac403b8ab30e66013c019941d066e5624553819114de19543858ab1009e51441038a8a83230bec54b8077156600cc027941d014e26a40c88ab085f700cc1b781b5014e26a40b08ab100ee2acc399804f2f66128c23394c514ba2d6453782ad28d20bc49418f1a814f0c1423082fb152e1d2402f80a685f700cc17d8ab1060a1184553862d02c2013c32a430582c212da17dc077066a2aca0fac74900be57420b0c43715621174bfd89a880ef05841f388b50e7e3a0403b86270c4a0bec139877129b501de1f381611d021cfc54b81f500660ccc139867f10de01dc555833f1516608c1d74273806604641c841f58d4a0f9c0b08e8115622a5c39d804f00ee0c9419f835b00662a2c3eb884103ea18acabe864b0a6a11642cd8aaf0ad2334a0fac3e7152e2ac452e804f1d020c941ad87d71082425455387d10f860c0417b868f0e7e1cec6718a1d0d561adc1828aad04da09cc55481f50a7a2abcbf484612b5e0afc0bf93a11bb507d68c4859a80ef0f9c0b08e8114ba2ac439f8a970e76013c74586fd2dc2263c35c8535155a2a2c193835b0fb21f443eb87cf0f862104a4c93d5212a0f0c03b953d0c06))) (q (ReplayFast.packedGroup 6 0x8643614589a862297c1748b7e8a9b1c9491984b520d113de39285e089575a442f48931095512be11981ef046e0cfca3a804f095e54fc42a8f8301c212ec1eb81cf1f1d12be027869f0d4a08dc1199691043612bc27b92e1039e219c29fc019143913deb4886a50d3e08cc10d84af09ee18ec23382332d221a9434f821b095e13dc027976f1fe913de34f86a5046e0cfc50e8d5b2a3e4dbc93182ad21ca598a257c599127a17a4255c1250e61122e279805f80be0bc425584af091613dc9678537a20e136403144f789560a4c257c6a509e512ae279878700b61912245c4f300b61d1c993861b046d11ae251838b1c8d0d5e1ab969c888f1084b9843778bea1a8435281c318220dda214c1112ced106639085d3057a4992209c6b50e51101e8019031205e464c81443fd973a1f721f2c04305110e3602793ad0aba0e821beca2525f6106219ec3e5261e0ff2166d27f1eed054e2ed80f302a509662e9978282b3141403b41539e8a05640e78f3b080a0fbc7a181531e7d05667a08f4507f20ffc1fd8f432a1e3cea0a9c5ff039e3c5402793751d6e56dc03f83730e51051e2148119080d049601f85d104b1029e91788f701f23ec201fc1470ba24dec01f8463033100fe043803f024a051c2e8873f26f60b340cc80a7049e2874b894147810e04941668239007e091c50e803f010e082c61083410baa17440a985bf028d054e08c8043022a5f444184147841612bc26e816d0ada3642092c03f010e082c1a082f6810f00fc2ea85d10b4e054c092837d03b2051c11395fd22a6013c9bd92fb23ce021c00c93b6828f00fc092837d03e2054c2ea85d10466091c0a3915922a638b47228f7f0dd616ca0a3c5d1046617540a98146824b054c01f85d10e7e0df4092822702b21b7c89f81ed99c62eaa0acd37b0e7e0004abe979d276e2eac0ac846b144a14fc71541258e7e174409281c1a6ee1aa2092c1c1007e0df411c873f02a617542d486df067a07b40708019024a2874671816b02321a340018fd6867b4a0cafd8ce283db07042e8846d033107061be81530baa17442d48a2716aa5b8c0ac85690916046417f8ea90ad9054e4e5803f068217dc53d4087aa3a119c9bd952a807f17dc25584130ba208dc37e82310b4e0e34aa282450472386cb7085e903824aa422381ed007e13dc73180870b1a11b2043d6e1010e0cf40a986b728d513de2e882370baa03744a7883d1806441c0b5403f807e5baa255c5d10331111ea45951d265a34a2209c5d10826399a1c6c5d1067e17a435c85a70a6d0df62d485e90e7e17dc9e7936730c2005c14286b9067e25c212cc2590332073c1be820b2be64f3c61095e1095615fc14b840686fb1cfc12c85f70d521a3c9b34259838217a40cc81cf0bf24b6439f9305067e44fc43785891242074c79e863d2bc106662f481c1033217548339305272e0cfc11985fd071a09642c492b919910966a9195492cc506660cc891306fa0964afe437d9226074c0cc820b2a464c1419f964683331cfc48981d3250657ccc0880592bf61a44346813128c21ae41be8341143a5fa42238131036e06645cd97fc888f209c970437da8121bf41be97fd2a26190a1bec73f10dd0b5e97b88691e09058e00082d682b34ddca6c410b856628ac031810b18722ccc2a6815909c2316cb8a87d90efe050c51581ab02c6043455e436b92c200ea085c2b300c6316c515815902160d64054845d0e762af417488b8821728ac031815928a2061a031c03706fa2cbc01b8355153616d4085837d09ee046408682b306aa2a6c1b582f509fa018c5d0436b883e0daca18844686d7107c1aa8a9b06d60d6417785cc86d7107c1aa8a9b0b161ec41b585cd89fa0b8c60d458b8152097c22f876f0276035a1b5c89904be18bc3a38859039222b440a817f06d617dc254437d8232042c01b8355153616d4159837d166604342c5841f28620b8c5d28c1d2c120bbc0e483592372019422e8ff88b17043417a806317490df61aa8d34821700dc1aa8a9b0b6a28ac4e1810b145e0464729837d006a162c514833b12fa0bc4b23458b86aa3ffa085c10b0232394c7f7941913aa0d6411694310aea0bc44fc93672031042e50089c30232394c1968341006900de01b810b088500de1b7803726650df619c89c2806f0bd408c97b1056600dc51789d5045a0df201bc2f105ea0b7408c97b106aa2a6c159806317520df419d803686fb016c818861d0885018e116806285670df40c882b3145a08b455f91030232018e0318ecc86fb162c62e837d166a3fbcb228127197632dc19d87791875162e2c585cd1976145455f8b3505e604648818c1f06660f1c01a833f1875173655f8b35056628b4253844286fb4f2c159837d1459162e1748abe86c30a0c36142b386c22afc25f8c5d034e177c2e68cbb02d652a43ea87d90ee61ff428384ff196e32c4bfd8753056610dc6508c1f166a18c409183b92c010d8622185cd1976177c25f8c5d02da17ac65b81b303222afc0d3873706c213fc65887d10f5a05ac3a297fb0ea632849d481cb0b16307a2f5c44d1191177e55f82e928623174a6381908b9b2afcac38c5d05d2561c62e8b35088604648818333006a4de465b8741157e13fc9d493a719621a340a68a1c8a2b0464881841e89c3024c22143c782860ba40d08333024609bc1e3835d0e02) (q (ReplayFast.packedGroup 6 0x1e8c10a884700ea105a13bc73b04c62b9c1728f6a84b3009c03084bf0e7e4cac19f80ff0232073c12c903118b60acc61c8b330e7650b2139c53500ee00cc139810d110e159c6484271ae96110a12cd33101fe15aca55815c8423046420f80ff88523572045c2e9132d011679084d11e31009e12c94c704b2016cb2f80f30ba200641088b4d039e018407f843f262217d4adc84330686542489e83230116512410382d1008a220438b80272b360a0a12cc5d100b609c46c4872d097e09641608a7a84b336240e7805b1e79084612c85f501e600640f4805b2cbe1744bd18619039e018421b834d0866542483b8573033604641ca85bf1f62110c15982110c5e571498c425980b65e8c5a6861900c210dc231937b02325a4c12c841f0a2a0a8424084bb1971096603091170a02162210fc63b27b9068e0d1855521c107d65288ad3032e2a8a0f1c3370b99062e0c58d27039251a45f141d58c3a01da05cd3fd1fa9022e05c808a83670184231414d83c64eda0a3d5d7046e13340eb40fdabae08cc68b91db01bf09dca1e40af80ee04340194087813a02bc965821e810b1a342924061810e021403081b303ea1184af595b9015e05340e784270e8a07540e597991e36037c2a290b919c6051c60540df8366018407e808708c256e421381cf0e8a021406f89e91ab2337a0eac1cf1199037e4f480df293903f607e81f514f611840d98061010e073c12c8745029a338cbcc8cff217227a207ec08700c203f40e5c1cf005503f6043808503ea118421b804f00ee03f49af8b7c81fb03f40c88be518fa13fc64681cb0f621ff4318839300223cf20e5c04f0486072c0e49609182d03f60d3804f24f61f5c42080fd072e2d4a07ec04f1a4e42545ee40df853e5b02043cbed010a06cc0fa8461010e05343e282f721ce51bc34b8317084d021e0d99799010a07d4043814d0d4a1f1434f851b0cca168c00b80fd279e0b6c6944087810e4e942309409039e60141ed805b05ba021403081f508c210dc7ed807700660c044b496b3009e20b477d408783665e6402d806108c2021c221814d039e1f14c0290b91fb5021e0d98061010e02bc06f408780b6018423086a52812073c1ef81591166227491b4085adc601860308287013a07d411f81d500b6036c0d98461029a1a943539409031a073c2c887c50d3e021c1b282a513ee148c2c080850462500c50e85b8854b07d403081d5050e027404f823f238d0a1e23081b303aa016c0a686a70f8a1a7c04e8087039e3c6a042c319010a1b1468f803f1ced021e213980524d213acb6e8311010d0a1630e836683ab07540308461039e096478d41d580c211840e7825903aa3cf212cd80504b22d520eac061029a027c04e81f5047e1d1406d81b303aa25143338ce283ab01840fa8a7a80c32fb40304087810a08c2030c20d01fe17a42309269029a4e5cb2f80db036607d41428087046201842d381d505fa164a030c5e9013e02740269545047207440ed8c0300c205aa043c5e903660d0c1138d792d821b7c98786f10c2e021c4c1428581b606cc10680ff0bd211840a6965f013e02740fa93dd1d26054498784c9009a0c6c14289910a410a16b2f8231063214820eac74527f2104c009414f9066253a035c06b000a19d207cd51f008d02ee0238f0903e2419a025c5712bf20a12023c4a31226012c7ad814f0472179cafe80bb043217e42e185a90ba648cc871820108fe1e343cc868d01f249a41d49115008e075415a8287054903e602584a312263d6c2f3814f0bf2438c10081910ba248c42e980f921de51a444c803f0aee3aba11dc0431255012e11d91d90416053c48985e728d259ec12895fd043244547ad804b047207c4251805b0d4a4c5c871847f0f1a1e640ea82b524665cc4a8582a58532468a11dc14f04764dec48990e30bce03e415d863b043a01342f0423b92260b74934820c829f128c07c8913029e0b7411d885521c60aec106952303be0a94151829d051648cc8349201234603cc9ae80f727220c343508ce30832561211dc14f21c60a94151829d051648cc83492012efe468a0a7d1d90d4a48cc871848d029e476407c84a300860bd4723850509fe1a7caa88bf7004604520a7d1d921c6053c7ad813720d2010c35292330532502c8d1414f922657cc88a90e309463d6c02d86a5262e053c7ef84a3122657ccb4c911501f22954ae4823b226e089c24540f98bbe2fb4070809d0bbe17ac0bf93f7041a17f42f7966501f244e432c40f99c5603e4bfe45fd9eb60ee490f45ebaca6513c43992b08bbf177c8ec90e32ca612fc53d88ad0e5a174c2f0c2a52465177e87180e10d4a48cc14c91a3259212361579068887f36cc24642d5887e51020b1c16305a90cd619a8a688b9b15741b34531821a2c5a1f8c4d9220e110c159816b1f1e5a5c46b41c3809e5d2a030c1c3004e018441e910686f7219c1bd43ed98963e4a12dc25b17863a1412d8c2e826704cc119422984520fb41f883bf1e7d08a62e6829f1b3d00ae114802a87db0efc75b42298b9a08a4bba927909363cf2114c5cd053e38d483c949d0c0e367c72d95530ba2177c3a3874508da56e42b793eb0a620fb45258a8304520cdc77945df9e7a33fc079886f0bdd17367f188ab0b9a16cc23345cd91563f3c304912b1fc657ac2d9c41b1e7915ee088857a8b17) (ReplayFast.packedGroup 6 0x27c4a289f706163fac308805681db12fc012834300c215bcadf81511a2a3a6c076969e823b03fc11384bf004a0d0c06d80dd07ca073c030811d0ade15ccadf815111d627dc09688811d35047607f8227097e00941a18027039e018421b814f25d6047416e815d00ae125c1898bed047d057625f8d4e80af009425f80ff0686036c06e83e5013a027c4a28d0513ee4a1c6d681df0d4a12fc0e784dd1f6205b402b414f82a223ac36189f7025a440208ed2eb00eb036c06e83e5004e073c08e831300e9047601381cf009e3aec04b82a323ad03fe06d80dd07ca009425f8027039e018408e80ff029e24bc0ae856f25d60c4c75d86a523ae04e41ab415d897e009417e80dd01b605740a897df13ee0b1c945414f81b603741f28035029e013ca1f8076829f047401381cf029e3c5c8ae830325f6106c1d9915e829f03fc352811d004e073c0d98161029e070444a414f81b603741f2811d01fe06cc03081cf004e00940c58117013a027c21b85730982134c98a81cb27e23e5404e809f01ba036c25f80611502053c4b141cb839e070697d841b0b2506ce0e78ef281ff047406d80dd07ca03fc72a4161840a05820c5c56f03724bac289916482bb12fc01282fd02a20e6cbef89f7287608340fe8fc481ff045c06d80dd07ca027404f8025097e009c0e78061061e34a44a289f701fe24bc17e81510ade4bac1898ebb09760d4c15b40ff813e045c04e84bf1a5225144fb82dd01b603741f28025004e073c0308437006a03fc0ae85350372136c0a892db1736144c8a1415d81b603741f28035013e045c04e84bf1a5225144fb813f061e0b740309693011a009401381cf086e0574241818b11fa0f3c41193072aee00cc58d861d131648620c5c5311541057606d80dd07ca00d425f80612d2602340128027086e587c05791212d7e1f643bf816916922b9c30e826322cd03fe1ca80fe823b16dc06d80dd07ca009c08e8f59186a0a4a0a7c1df029d04762d780270462183c4994057804e073c21583130885009601286a500ad03fe07f961f2b19041e25f81190a2a0a840b6841f04c6047202bc057097e0184b498025086e19f433f86770232041c315801f02ba107c28a82a1097620b20aec0250cee19f4083801f0e4e015c25f802714f60574b2581c512c204b411892f92c49057653d87272caa17b42384107804a1a6c012867f02321cfc01381cf00c200ec38d82310d6a1adc35c8557020e25dc68f4107aa8a54fc1bd4057804a597c33f80190889009601282dd020e608c02b4107804a12fc16e873f10de02d60308a8080af009c05a80570dbe009425f8061003241ac50e868d1501015e39f802505ba009c0e04025897e009c0e78061086e015c012811903160c9419f815d1a521a3c39f853f2f3a1adc1e4961f020e5634843906d1d7610241f6418b804a009c05ac0610bb900960138259004a12fc02b8027086e062c03b80330b3e02d429a979f1629062e0128057097e009c0e7818b039606cc7c083bf247d072e01284bf00ae009c0c58507097e0184b498027086e2a8c5228a8909721ce4c0b832d02862a7c41186b1260e145c1fb9576836712fc0309693004e10dc2838aa3148a2a2425c8739302e0cb40a18a9f10422224358939c831712e458a402580ae06cc0c58027064a1bf429a8025086e498419286fd0ace1cfc12c930510de5a8412a4025804e0c9437e853500ae12fc21b830f04b200920c5c057039e10dcb0f853509ba5b44021811482bb0a84b0f85351e0100961bc80251619041e25f843700ee00cc05ac04f24c231247e48c2480eb3a2403b405780ea015c25f8061004e013c03b8c47192e00cc057927b0666107c3ec83d70afe1dfc13986fd26ee0cfc61983c7182a010c0ad4075861e015c25f80612d2610dc0278077188e325c5c9818b08c5015e25f802700c201d40ae81070396015c12c8b0b003202d2096c12d0c4102d625f830f28d61cfc69481cf016a1b7c26e40b580c2118c05a85ab0d1e009c0e781171faa037404f809d1a120fac9434057839601d425f8027039e01848eb960f003216ac02b91cb04b22c2a02bc0dd01b6159c0e7833f143a015c6018a1483bb018425f81372d35072e0ae810700ea073c8d7815d020e01d425f8027039e55c4b6f81cb061e51ac26e86df0461072e0e781cb0b664c3a0aec075004e073c0ae841f07ae500cb078fcf0ace16cc1ee415d80ea12fc01381cf00c234a4347873f0972084412c8b0b04ee077467196df02ba500c46b415d804e073c0ae41dd89721cfc36f84dd28060f5c0ee4277804e073c37e8e8b006a500c1eb83731fa9096619f8dce8423009c03a84bf09720c3c030939f04220cfc21d4211897e01849cf8b0b04222a846168b1718d2050c2a394830eee1f0c40893d527f6083c295421184ee2d1c61e8b4319864e1c3bb87c310224f549fd820f26f632b203ac4bf004e073c030811904b212b4278806104b2009c108873f26560c3c03a8227095d01d625f806101fe084418780270e7e4cac192833f04b212b408c80e30ce601d458b9693185a4b443bb87f918de18fc9cf8d29039e10dcae3937b058a314c14383ef0ed90a1e20a839328de13d203ac4bf00c24e7c11c86c7086e09dc5678b47187a1564a168d3902861c0438287770f861fe4183820f0c024dec30f8cad106e))))) (q (q (q (ReplayFast.packedGroup 6 0x46e1c0848b0032016c115846708da03cc9bd8b5510aa17bc2c941019dda173c1c0810700323ae411b86431e72157c3ca87e50201041e0838f4907763d3a083cf4f272e041c7a980e10139041e7a793971d72100c0278f1682033ae47a482bb0b26179cba080f30bee44fc7aa84330962542443f8f4c81ff07dc4cc82af03f503f6178836e81d756741db40dd803211b200ac1a11176005419b83f70731036e21b85632fd103665828a9b05c6301a012c02500325d1a063c13700ed012602480eb0e9502e605c83bf1d7d030e1df80b981f23e4405c8ff7055e3e8a05cc0f91f223e8c35282a31f9502d604982d4816738ac1d790cd01ee0b4204fc1d30be601548b5858f09dd027621b809d2b3a5ea49e6409d8bb24a84b7894e300ea003cace944500b608bca14820d0e8a0b42044c0172fa20eaa03ad51f00b603cc147404d85063fb484c40258032038403a8025016600649d7808d013a027c027844f089a0224a34863b1eca4dec21894a32226087c02c81e912b6083c10e8227037624ec3c388572646066cb958b47187a0ca40a1939710da01340b481990eee526c6634089898e009203ac01900ea0382043c02902b501d625f8075004a013c2278191089a027c04e8019010e594c3a9972b159e4484174808905e622b4347841f03be056a044c025010e1d4cb95804f089e113456782e922425cdcb4580750322308c1e38c3d17da0064a27841f0bee17d489e82072c0e1af2043c019004a013c2278075032210fc9cb885280eb07c4012804f089a10e422784bf273e1d4c5f58c5480df043419680c480c31c947b184b51da9015e8838495091e13da012c01901c200649cb8047077e0092013c3bf008d0096012802700324e5c0234027803212dc00c802500ae21a404e82cd06e6009c25180611e9e089c8d08edb0d4a3d046e885d3153a12cc00e869b029a0af403a406180323bd4013829d0d4a3d0202bc0f3004f006407080191ef23bd41578edb25923bc2012c01901c1008eb0583bf00dd006601284bf039e018421b801900461a6c013808d28065a4c26c9107056605ac2de802118b62c4c54d851118bd009e00c869b0d1a179401184bf004e073c02b83ab074a106c2bf83f080af006434f81cf1e7a0064347868d097e02d2011c0190d3e00643938023013e036c06e883d00ae0744346866117c20f940e7868d0d1e337c34d851c80af006401180dd01b61a3c96783e5097e0bdc53d841f00ae12ec34d874c80af008c06d80dd107a027404f80190e4e009425f81cf27ba347c1a182fd2cca13a2011c025097e009ca86801900c21a3c346869f00464d9c8ea402380321a3c967869f004e5a44adc8661004a12fc0e78975073e0d0c17e8235017206fc7794019803200940e780610046015c2b990bb0ade147c39491ae80af008c0448087039e015c013811a8113021c011806100ae009c0e780c701124484061802700ae575c01284bf086e07d45288ad305ba302c3bc81d727222a4a063c4bf00ae018400c95d7004a5c6454140c3ae06013a044c0870186022401180572bae009c0e7825d01b2031c0278df32e06077427d8a7281b3009400c80610add030e0138057004a12fca864089803200940308572810f018401280572bae006401381cf11ae5c6498e40758d4222da011c01900865d241038119099e0f5c03a83730cd60184012856f004e015cb4895d7097e118c1ea802305ba25d453840238086046408a802300ea1cbc0e78f3d07ae006403a806121760dcc3e240758032010cba484bf00c2009c02b8025039e01d42b78543009e4fc49d540758086006408c84952e92015c01284bf004e073c03080c311ae24bc2a1915d22ce3eb43c591608033015c0128027039e018406180191ab601d40218119022a125406c81b922f645cc8c3878b1f6d01d60e7802710ce00cc01280771ab6018408e93c301fd01ce7d8816c803301cc03a85f700ae575c01284bf004e073c030931104665434043983b099a55c400c87c514e252cc09981fd1c5a29843db810680eb174c039c07500ae009425f812d0b62053c03986830202022407e8a7b092a009c0e78597079503f60128057097e009c0a340898b6255c4044802700ae5a4425f86a305ee03f42f681e525a60892080c5b1004a0ddc3414073825a17d409685e9004e12fc096814f011255c40398d290b6201d402b969101f901ce2d88057004a12fc01381cf00c204048808a7b1f9e057468b8597032238b49cf81a300e5057601384bf004a54340f3857f051d040603a80572bae12fc16982d9040e079411283092066438425d815f020200d20a7c057004e08ca096c075004e015cb4895b9004a12fc2e0812d0cba5234ab895db046904b603a802700ae5a442e095b9004a12fc0e7812d25d255c411a83430d7a207c10384da825b015c01284bf004e073c08c9311099a0a3c1878fb102da1d3208ec025097e009c0e7834306f503fe0dc949481db2214221407580ae009425f802719d5015e096811d0b6e037406d80571d36009403084bf01fe0d0c11385a707ea16ec360899b129e03b40a781b900e604b425f802501fe0d0c11380db01ba04742db85a707ea16ec360899b129e03b403a86a1177904b60ae8057804a12fc07f8343044e036c06e811d0b6e169c1fa85bb0d82266c4a780ed013a) (ReplayFast.packedGroup 6 0x116c023400d803200bc0069397074a089c167834300ae1b0cadf81b90d86013c02d86a500f2124c26d849f0616010487e40798d86013c2db83e1012e3aec15788c680af4e5c01683a5059e015c35282f328860a0a02bc343272e00b41d28227059e016c352805705e60a0a02bc04f04f219a402b84db093e4dec18540578882053c1be857d0b6e0d849874019a72e00b41d28227011a0d0c00c820b068601f42fb920d11d9006610586a505e617dc2fa801905b20ebc2bd9203061622047f640198d1a4dec4a6801911da58fc24296e6805f4e5c01683a5044e028403c807f005e0cec02b820b009e016c12582d907420ebc352857b021a0c2c80780e308fa0a6425282f31fd901f616c83a1075e0b54168851080af00bc19d80a100f2089c02b824b00db0c0c27f82d880af082c01640498b1a244a017d359005b4e5c03686a5005a00bc1d2807d0682244c02b80490ad205b203ec06d005a089c03e8913009e016c7b48159027a06449bd861d04ad01f6113802d00da01f4489406d8d4a00b41d2806c80f7441c96d84f680db089c183939729fe57f40c68313168a013490b4049844e0d041898041a6f6053a016d3971e3600b402083a500720b3c18380490d4a01b41578f2480db016c352918b038e1e34400932929fe137c35283bf00da1394ba382970d4e5ddc155914480db45c48c2953080834e5c063402d808200b435290b0805b01041d29003044e425c0178307025201b49cb802c80db3b9c294807a805b428c1b8866d1dce01b4846805b215e171430081bd200642ac328802d0f521e240e68847214e166426c8358805b428c773802d10121f94077960d09be42941da872f214d04a60c9829b2139010618383a5008101b60fd8eef097a07da024cecd077e40a2017c3a5044e0c1c192822d005e04a418c846700da010402d90af215a3b9c84b9003214e426c0de802d06ea0fcc019815702aa1a9485885c50d9235cc311850f106e1e8c3f48049042e0854a9e952f0f964e6a094c041018f3b9c03dc3bf2145010635280ff03261d32017c22d074a00bc094805b0856101c1c29082805f08b41d2822700b60c64233804100f605e41b5838500662e3401784c50a5a2e442a4867f172d00be0178ee7018e400a017c999231600bc0e387911072031c81880e3237e407a1b5c3a5045a119c0368227059e016c81790ad224a461c2e482972bfe45243c687a3042e0be477292db1ecd08b69cb86a5009e0e9426e8fb1045a13747d8836b15c2080c5d4816d290a0cec5d28b7308aa1de21b5c34102d901f60ac937b0625006600c807c81d70064075409d80320272070c0e106d5012e070804a88db00642c1446b803214da12dc01904b511a600c846a88cf00642ce438d80320e32232c0e10b3500de00c803688c300642da43d181c20f420fcc01903f1116e00c879282170064085437d80320df2040c0190101113600c857480c70064031444581c2156a21fc01908b5061e00c81868877038422240e58032039215ec0e1057910e600c861a886700642fd442580325282073c01901cd0db6070836c819b0064066438f80320e3a20cc0e11a61105e00c8424869f00641a744158032183208fc0e1023d104e00c856c87eb0384243435180320d420d8c01903610fc600c8a3a874300641d043ed80323aba1f5c01922590f7e0708d1a87bb006451c43db803211921eac0e11ca10f2e00c8c62879300645a743bb803227ea1dbc0e108650ece00c926c8037006400d43af80324eb21d5c01929dd095e00c825687530064c1943a580325baa0d4c01903510e7e0708cb487330064b3440bd81c202f21cbc01923d10e5600c89c8857f006415f437b80323b2a1b9c0e126290d96070898286af00647294353803224d21a6c01927cd0ca600c88c2864703844ba431b81c225ca18cc0192fd90c5e07089608627006442a431180322782187c0192c9d0c2e00c9550860f0064a8e430380322fda16cc0191c8d0b5600c96d285a703844af42d180325672167c0191cc50b3600c94cc858f038439840a1803202820dbc019036d0b1600c89ac858300644da42bb8032278a15bc01913ad0ad600c89cc854b00644dc42a18032274214fc01913f90a1e00c89a484ef03842e04273803227b212ec0191375095600c89f2847f00644f3423580322792117c01913dd08ae00c89aa844b0064503421f803226da108c0191445081600c89c2840700644ea41f5803227e20f9c019141107a600c8a0083cf006451941e5803228420eec01913b5074600c899e839700644f541c1803226820ddc019136506ce00c89ae834700644ef419b803227d20c5c019137905ae00c899c82d300644f841618032269a0afc0191415057600c8a0e82b30064233414f803211a20a6c0191409051e00c8a12825b00644ec411d803226c208dc0191419038600c82ba804b454485182031e31006600c8025272e038208bd0e90885041eb6a8bd8820343cc151907c80fb16b4a6681810bee256201ec1590885004e0838013039e3d22009cf17020e040408d823102020e0408b803d1eaa1a942e986a11822164c2f380131c1601f201ec1070202046c7a98eed070200f479c86a70d3e164c27684b11e9a0a641f78f290ff612740f98f02807b00f41c08107059e36743ca87e50b2612c4a8a960d1e99)) (q (ReplayFast.packedGroup 6 0x19f415982d300c603bc1028b131656110c10982e9149103d699c83ce81df0c9433f80630cee19f400f830b05660d641698073066607cc626844b01ea03bc08540f583e608f42218c5921fe02d2077d3391781010607787c30fa21ae436c867f00c604641a88041056603d439d803501ce0d7a077c6b70d721b64355867f00c6046402080f5006a03ec0778d23051a042408c803501ce453c1798413002504265808a7e8083046402040fb951a043458440f5864e0ccc58440ef89aa51cc59840e985e6435a072c37b01dd00562a38014816b067c05a40cd8d4a054a063c5d3024902f609583f48177114c18240b7833a5802059c68d029102962e982bc81471a841b640a1a586449a043c3590c623132040c1d9073901f630e8aa280eb116c0d8407380b203cc039805b29b22d5434597410bde01d46de407b82b2128a011c63d004501ce039807b0506198cb57805b29b2016203dc07b00e603dc02d8059001e4a8408492cf01e6000ca24910701b101ee02c8073259e01f400792a101f6005c02d807b1e7901f6084807300b6083453d407baffa53fa039c05900b61a3c07994d880bf0cbcc2982a72015016606e805b0092083416880eb009217d402d80f3227e0edc2e8949d2a1241e4a71805f08ca0f6421880bd00b245ac3468899010e11a202fc05b01e60b44934805f1c5501be31d85f080db11b417482e30335017e220814f01f20e044894049801a03aa01fce1b047500e61678ee4801b00341898747027a06441d58039021a067401f944b06d20dbc12b833b07521ccc1e48555111619043bc403f8d4a0034189813d075600fc02493330a0e0ea2024c00d0626046401481152fa204f41d582f107e2048c16e8039033a0d8c19d83e50792028c137806f0286112415b403f801a0c4c09e83ab05e20fc4091805b05ba00e401f83410676095c1e4806f2dee14d4a428080807f0034189813d075600e40868275006a095c1968259079100e60068313027a064456a825f0549003601f86a50019006632d86c104ed003601f805f00b608cc006801928be01b200cc03f0d3e01b401c800d0032012402f805b143a18ec119805b067e01241a395e300f605b2036c05f0072190c01f405f801a00fc02d80cd007e1a940068019007200fc02d802d2eba05b426c838f1239012626e8072803302cc006803f00b61a9434f801928d24dec10d834d00bd006601f869f0d4a00a40068039003205fc0db84ef022a04642bf96d1074e012200cc03f0d3e003400c405f8956543200cc02900b60bdca058289014a01b2006c039007e1a9434f805f06c601f42f1863b001a11ac01483d701ea0a241b983ad0031003603e863b0bc600fc02f83630d4a506401c80b3001a028405b80631f623064ac240b788f6336426e400d801a02ce0149674801b01f431d8635007e017c1b185e305e250642eb80b707c60d04192813d032200e402d804f09ce0034b8140a180fa18ec00c407d807e017c1b1869f0d4a0bc43a3941900721f1403e80a128d21bfc2f480c70942175c23588b10311028601f82f100fa006601c801880fb4a0c2f394691df900e601f807d05e2016c01c80a102da02cca86800d087102ce15697a88143028401f807d05e20ca4347805b092a044408c85790d4a17542bd926709560fb2050c0a1007e01f4178805b2a1a00b421c40a1832200fc03e82f10652016c16e971f019a0d4404b80e5009e050c1729483260e1f4cb5f82a100de115c09a80d0807300fc03e82f100720644077803f00fa0bc428383288073498c01f807d05e200e4194946f014101f601f838124c60ab4a5180e900fa110405d407d81d200fc15686a50d4e498c1c0805b01660bdca0c805f06c603e403e802d046501f603e959881d300fc156859505ed028627e80a0816710dc73a407f84fe0a0400b9574807f00fc03f874725ea06041288721070e44fa03fc03f01d201fc39385e30166174c80e831b14f60464073841e816744fc03fc329007e0934128820f0432063c456962503fa06441bc80e5012e01fc03782672c6101f666e8249124100fe01f874700fa091c327836f027a549406e80b2818f14cc2bf97b480fb00fc1b7813d2832512c9bd8b8b1f2a031c014857f07ae01f2063cb8b029e0e2a01fd29b0bd25d0401f8233025200a40ab807d002e031a03ec5e900fa5ed411d815482af44fca404129807e4dec09483b2807f055c2f49741043a089c0ad8277007e54320adc157044e091c10e85e92e8216a41b2950c82af17a4ba0848b071e386c118864f00174f4c72a891f1b2e1a24014800b12550556347825282531d14080c42f227e07b412640efb0a20772063d13f2d590286050815f04c6079a050c26104ca319204bc2a504ce2b6a03fc2a505420ad40a1873b03420d74137938c80fb092c12790550e4e056a03cc10123dd01b6119802d0461015e352802d0ad20b3c932874104b25b84465829280835634b66803480730f741bd9826805b4e5c1d28041005a0c1c02d86a51e3607c42e38039018e071c3ca87e52e965d1c5269177077e3c8cb068f1c8083003419f802d074a0b3c02082f304fd0106352920280330564489400d801a0bd4016400da72e013c1d28227059e0c1c00c800d00821a941c1968102b24dec185920311023e82020c04f005e4dec036402f82b2) (q (ReplayFast.packedGroup 6 0x3cec04e8f45086e0ffc1f483f91e863cfca8783531e8e107c1578eea807b00f40398f44807b00f403d83531e7e0fbc2ed403d870200f203dc0cd05fd00f630c91df0bb500ee1a0801e8043140c01040319e66053402780310076009c9f98077202e2f3c62481f901520b2c18e403b829a00cc18081f916fa019c624804f006251bc1c9866f187e009c80b8b59179e02fc31d807704a2072401d831d02ee3a0410487a10eea02da01dc76b0f3e0bac1044031807a053401387b5012a00cc6228145129605340188bcf015200ea018c7b50e8a01ec0fc8c45009e128c018815880f701dc48587b480773014497817b00ed00c63da814d004e18ec346871b0a165144a34937b26824b6405940278062010402d803b003e01dc0168451010a01ec06e8026810b00ec00f8041005a006c03b8451039e547c05c809314a2291413380ce80630d44020805b0076006c39f8a2700625ea4ad795d30ad205fc37a86b30d6a011619182f7010a073c28c4031a6de046400f801b006201dc0168451017215340498a488063046402d801b144e0b7400f873f008a3ec488386df00ae163420b80770d1a0e0c3e28031005e10847ed4045886e007c1928a4915360074022807680f70374973404587fa15642a38aba808300ec00f801b0e7e01cc217886f0dea01040228569087e037452580770126030c11383a5033211a41068100808b006c39f86a90d121a3c039842f0dea44fc437811906a214d401d801f064a01dc9b78451008a292454d80d9003a0ff2022c01b0e7e441c7eb854d2a9a326c0a5961d01b9010600d873f0d521a3c01d8041023201dc9b7845100c2292454d80d909c60aca020c01b0e7e1aa43478073085e1bd44378569087e03745408f408077007c00d873f00ca141c01d804100e6021c022842f0d521bd4347807b0ad203741688c091e8101ee08c936f1f6a01842704045807601cc032801b0e7e03ac03d97dd0b2255f4bce817f0d661ad40e78323008a0bdc04280a71062110a042c01f067e1cfc1cf80c72c9101ee01d804101d60b7429a856900f610dc032801f064a1414068844280f701ec2828442808300ec032801f010a0104043c02d074a3a22020c0dd006601cc02081190ad2073c2934041803e0cfc03980dd0036289c019830f003e0c940e797032c4601849a183c300822c2486f8b30810b00cc03dc4510076128a020c2b327762c4a01dc03b0a0e007c192801b067e010412d82d5021a01ec5aa84ff060501ee00682dd05e603140918310808300ec032801b008201ec220814f021a3b6c1038ef080f701cc00d8a2700f6003201dc00d0a0e019400d803b074201cc513804100f717d42fb83d50ad20564027936f126e0b5a020c2c3001900ee58b8267168d008625c8442803f007c00d80732609007e006801b00e6007c18a80ea803f006c00681191b89006e39f867f0cfa006c01080f3003e39ac37d83df08761adc2f3800d010a497418f9405046d007e02086770cfa1a6c01d801f0042006c33f8389023201ea020c69b01c21a941b78041030d01ee215850505b1008601086d702b20c5c39440218dae1ca401086ed0de219dc33e867f05a6046401a807b0aca040c1c4833c80f7006c280842880833fbc00640218cee19f4020801f05a618ac393801b010e0d4403d833302260cb405a856501aa13e407a8021046a046c112815f053e0d2c0a283c5015a0e8c277812103ca10f43ff40218036044c199867d0cee010416987270de2008407d83a301de313a07ac0410e4e1bc433b859f01ea310a07dc01b02260ccc33e867700820b4c39386f10912008463080f5874603be277936926d5035654c816100ee122454f40b580f60ccc04383510cee19f4020801f05a614d4af880d5016a2a8a06ac505003502d6550816114da1ce407a407b8036021c03d850514a101ee01986770cfa010400f83a105a610cc03d40878de2122a020c6d70e5100861968c2b0912309a00dc0410e5219fc03186770cfa1cfc169801f05660c2c06a85350042006c0f98b13189a2a6c22580b50ece1fe4043839309fe4a9c62b40b580c607cc05a8442803719fc03180d50a6a00841a8867d0cee0b4c03980410e7e1bec0e28325003e0c2c15983590e4e1cec1af87d10f5a006c1028211058a090c12081c9041e16440be817f2f5e0b6c0f483c703e9006e33f80d50a6a19f433b807300821cfc37d83250566007c1ac80a90036110c22b8434803719f433b82d300e6010439f80d50a6a1bec192867f0566018c595801b100e102c22140218cfa19dc169807300821cfc06a85350df60c9433f8063003e0acc1ac96930306008433f8d350215035633f80630cee19f400f830b05660b4c31580ef01aa060c08587a707d5035607d80ef0cfe018c33b867d003e0c2c159835905a604240f98c4d033e02a4225811101aa4cbc3b38143028a1fe46148c59276215940ca41118cfe018c08481f309c203ea084c0fb01de19fc03186770cfa007c18582b306b20b4c0d093bd0fb21f443bf87ad02120844120820f02320d5c01a8167270e071409f97af03d1042607d80ef0cfe19dc33e82b300c6007c18593bd0fb21cec16984e125e61e0421240fb81de19fc03186770cfa007c18582b305a608145898b2b003606ac39d835f100e1f643fe93b107ee110a077c67f0cee) (ReplayFast.packedGroup 6 0x1fe9488aa480db00c40a381e5001a010402c808480c70034020803502ba31bc036802700ce31c4031803080db010458b4053a91208d2020c041006a019c0534041808200c42278053001a00741c1806d00fe018c4479673154a317c20283ef0ece1dbc408884b04d620a46368095017101fe00e81470062010430e800d00e350a4059406d8316014c020800d003a50a4018844f0702007458d861d0c8e3da4898884b02b21dbc20d8f7101a5018e227861d111d014e029800d000a00c2029c00d1e31010602980410565014e0298c6b012a319427f8aa280a7079401a80670442003458c8145003a31cc2a481e5189211440498339269901062828aa2806b00d452d827d170a13fc2828b81012a2dfa01acb8316fa00d45c28adb0542296c0d28191070a605c4119307001a05148e6813702c900d6150819116fa296c0d2801d17122b6c1cc87330c3a40dc910402f854600d200ac015043e0b0403181bb0e72016403b802f023a0104029807f086208ac31681712e3e0a1a029c07100da014a038c0150076087a029c2c100ee018c0dd845302d60f2c02981c105b21922036c015043e05ac03183cb00ee014c16081bb302e208c983882110220164017811d003e006c12c8325050e4fd4abd404180c6037200ac2c100ee018c0dd845302d60f2c029802f023a187400a8ffb27720c941439419015a0102031c01d043e00dc00ac07705821874029802f023a05ac0b08337002a4f1416c80af0455014e017811d02d614f42a481bb003a087a020c1a90582018c97e402f8582014c036816b0082087c19c82c10e6600bc03882c5006e058416c8077283a18743e988350da501c606d805280db021c0dd405382d6010410f833900a606ec160802f038200dc0b081d527bd014e1608041043e00bc0e0816b28362094420805310e20742029c16b0082087c01780530ef21b44143405382d6058416c8508808300ec160801d037601dc229802f02d6058416c804112a900be03b802f043e01b4143816b003a0f2c0dd82c10aa6605c0298823058a4c1c968406d82a254d2029c01d00b212e2017c16b05821b1c03681bb016a01dc30e855d005e0a1c2c5941904320e54039816106a20d9c194937b040e363c0ac907f2202158c1ab402f82d601dc2ae82c10c3a02d403681bb0e6608e4285966f041e00bc04a85630366014c9bd822b02b202aa017c16b0662157416093ff10c61fdc399861d2cde083c1628383081e103404680710c06211c3d4875507a6104401793cd046502d60b582c100ee105430e855d015f18ec05f82c10e6605ac9bd93db041e59bc143406d8582021c0b5806d0a1202bc0b0406d82d602bc0b0832900da065a057c16b28321de414340ad8c5e0702036c08100d9021e2298076810711dc03b4063824e0032022c0dd09450106192801e806f06d43a492f505ea00340228041006e001435294ac8083011400680050b2a06d49c082cd2f32011402d80fd001a1d2400e818d28121a7c245802d00821cac04180bd083a04bc840849080af0ce49104045801a06d415f9799059a16540578ecd07ca545c2118f1a803b02b4031858d25260072020c00511ad007600d8041003a1d043544041803a010403180ad039e159402287410e3e1c9c394910716aa326a00ec69f00c6159402280ad039e01043529107003a01cc2c68741010e015c0e14087839e1bdcb7086b308e6062424c8423084d0106056806300e6007402284430082073c00f869f00af00b450e84011f1d010600e8045083e169406c801b10e9007602283572206018c2b280ad0b1a10dc3a08159003a2314240862f04be010416e97b106a220b4ac64041808a021a00ec04506ae018c039801d00ae010200ec045003a021e1ab80418b4a010200ec04506ae018c06280ad039e01cc2c68535086e0b743529107003a5c0c24d837f01ce3c6a00ed1ad003a2a6c52483510169018e00f8073019a018c0228119005a0304352800d010d0306031847901810336031820b0183018c3a0801b2f3a4ddcabe86b50d6652142c8817f03020c8c12882f7005a030416d4063815a073c06780d1008a1d0400d8b55023e0334031858881a301142268341004d033e08c8045803601cc2b487410dea1acc35a86fd068255f49bb8919015a16440bf804529b1033637a925d093d02b605697a926dd02b6bd48073003602b40668307003e00b45aa9680819b04640668e9109e2153425884b508063e32056c01b2f52046405640cd80c60acc08c8027089e0d5c26b40cb8226153a062c569022d030e0028fb28183037c11940b989fe319a008c005002102de1e0803c810b1874059407faae2043a002c07f016e545c0e784a308064e5c7c28f99054602143528004816f073c251840307fe4e5c7db4005855e0012050d177077e266203fc0730165001679293251c8a016c05981cf094600149cb8fba800b391402d90b1231637143a68f2501c6032c201800503e203fc060807f05f20c240504005aef235ecb018795000a04343ae92e4816b0ccc1fe407d80fa2a92003c29512520a4400340b39e460efc8ba83c1039e128a056c04f04e1029e150806902c102767748012810f3ec40764085810a013c7d54085810a00f40e783c1017102167e38229026501ee157841e807b01ec7a0803d039e3cea03dc5db007a)))) (q (q (ReplayFast.packedGroup 6 0x3400f8005015200d40d393bb0fb21dbc22e831c804306441c284571739007e0088035003600540d18397054a06440d3800d27761f643bf84c30a0a04b4101809509fe0ada00dd525002200d40d380150322613c1c2801b1ec22edcab280e506cd006e01a82e924c24b7c1f640158022007402c9525007600d41748015172600843264015806a0ba40c8873b070a00543c0808b0126077200ac03503222b9c04b92608023006c0c880150022299422f803b14d228f4a0d877914b2506499c80048037009c192801f0035009e1948035032200540088a6508be4ecc1c2807680230044999801d00370ca401a83350035004600e8325002200d4194801b802a06ac53481910b9601dc1c2845706cd004600e8a69002a064419d8a3d14b20d2403b4005800a0044a3c80488023006c0088a6c8037009c0088031000a00740838bd917b61ccc11a81a50a0a0d642b18aef00a6006a013c01114da009c27f8bd2804f004411a800514da06943a28031003a041c5ec8bdb0e665fa42c8815915de014c0bf83492de6014420d93c30037015c5ea400580221e9401380050082049c00d80110a95009e19d804880370014020801117ae1b4402440118022161c02c802700360194033806d00e201bc57e40718022161c02c802700360194033806d2f9e154c5f3406784aa155412e40658022161c02c8027003601b422c81af2f9a20ac3ed806504aa52a400a4065802201b42c38059004e006cb4293e88037006c12c402780da004422c858700b21cec1aa805100ce007c39f801b004e0c9412e814301960d6448c8273030a1fac29e88212c3e1f0c14692d4802301c4019806d00f2099c0d5835500ea5a149dd87d90ede1f543b9845d00ca0044036406580ca0c740bb8d5680f308fc038c07106aa01d403c822f00fa0e3400a806d0c3a14142a0835909fe1ab40e5809504e501f6036844f04ba18740d081e280f301b413380eb00da01c41aa807500f20d64008806d08ee099c0d5861d2d0a529457b84ff012a2bd203cc07100da115c13381ab06aa01d4b42839080e30d5403a806d00e209541d78be703564eec22e87d914f21dbc032967315f901d600e8027045d01c6192801f2d0901be2a885a080db05a40368c01003a01645fe873d00de0d6400f84b915f60c945fd835b17c901be53b806d180200742818bfc80db2bec53b8169094e2f92033c0670a0e29e2033c0510d5e01240338169046a06a419580bb047d019e02481ad00ce2f645f2845505f620ac3ed94a914ed019e0d680510d5e161c02480670f6a5bbc05d40678656099c43e984280ab0bccb23404980a2012401d8a7914ee005401b8a752ef628fa024c0490a0e001402080371fde2ffa024c051006e012435780050082118402a8af9024e0c9405d803280ab014401b804900aa08bc1a48be280ab0cc435780bb0ef2117c11f404982d22ff457d80490ef101460288037003a2f345768bc317960aec23b8bc480a32f242838a6a8093115422f8be4800b07c4002803700910016024801d00a200d4020800d00aa3004a14800480ab00d402881ab08ba0104033800d0092007402a8be7006650743ec876f01ae05dc23a801080ab0104028845d00ce012400e8035001a50a4059861d15fa024c02a931e802329e40418a3e800b02cc5f2800515f6507419b80930aba1f64979843707f6030c8ae802d002101561768a7880a3003411f816901d600740288254808301045ab801d16b606440068b5300a3187403840418b0e0122008c0b307f60092007c051001e1a94008400f80aa0e0403681cf001e010405b843f05d25caa007c06d227e10bca8f828f0e8a4a54671800f0d0901b634f86a700b6547c9cb81cf00de0bcc03a939100d901d6af783c12b3101be0e7951f24c65f0487582a900de4472036c5d500d901be2ea976f2b520aaa036d5a904fd0156028951f00aa1a9417a929f091600340c6858480ab01442ea8055041a01b202ac051041a55e40244011841a0034008405180a2074c23c951f00de0a3c72a80752ffa4ad40bf818f19e2015203ac06f2a3e11e414780510cd201342ea847900de01440e9886f0e8e2d5439681d901d60b6428382d480df01440e992690baa1cb423c865904f64ad432f84c505a65b9c222872880a3073c2ea872d08f217a4a8f805100de01f439480a3088a10b403a84a30716175439681d9003611e4a8f82d906de13ccc31843f01e212a4265807880fb01bc2ea872d03b20144079951f08f201f4875807f0e421a6c00d85d5014a53ac0b1986305160a8c16c813b1d9d01f623c801080df014403e80850e42175403780a52a350216079807fa72e14ba03ec05101e617a404c405188f244fca8f828f0baa1cb4028889901d20b2423494d905a1014623c913f0bd201f4028807480fb11e41c0804080db50241e8406980ce01a400a40639f023b7c1578ef8808303e47154035806a018c03681ad008223f40068031077614e41e78825108201fc551807d0c8d01fe2838062806b0034020806300da00d41dd803111fa4b1404283e7012601fa042c1ad11fa4a8c1e78b1916361874a0b898515de1c2c99e832507360bf2036c06d0083018c0208059003e009c0c5833f053e050c042811b0776079439c801f064a06140868014810b079439c801f064a12e41dd80cb03e5) (q (ReplayFast.packedGroup 5 0x1aa00ac003228a0a2c8a840138012003c00a83bf0026000c1a2918e8013000c004800f0d4a14ec1df809c801300b402d800f0d4a000c0048f2d077e000c8d34009801207c400786a5003e00a40018021221a601c1e68495272a0b82010c05b001e0024352801f0046013c1df800300420ae404d840305320ee407c922d0936488a011c00f00b60024352801f0762356c00183bf077256542bf8a4c8043000c7f3401f8006006e6c883bf25190026016801f00b6000c352801b113e038c14c80091f0d007e0018268802f000c01140158026000c01e82a31d9d004e1458297083d000e00780030d4a000c00b801301ee4b1c3214003803e005c03980031c3608c410c802b0017002c8504003802e01cc00f820d03b60764010927d2d5e00540014021807e395200fc01f004203dc02d8017258e08da010c01f002e1a94009c2a90df20efc009401f802e007c006802b2141007e00b84f3002e01cc10685e9003e197c85f82c92b3600fc00a802f0041007e00b80731caa386c1a68236802f081c00f86a5003e005c0158025067600e2015c0110b2e05ca012c01f0cbe0714039820d0ba633d4191869b0d420ddc5de802528aa076c1118418804b007c0e2865f06461a8434d8bbd19ea125410685e903e201cc85f81df00421fec01291d705463aea012c65f038a33d4260834326d2150c18696810b1a0294166402180560b6481482a322a1005e00f8073004a00840089439272208cc0fe8597002e541c9f085d313010086010801e804b007c010803500220b9c012802f877e00f2010c073038a197c67a83770465007e00f802d05fe0efc010402ba64200f409c8ed4803f00ac00f805b014200340f883bf00c2018c1e68eb08057007c8bb800d05ea45dc006820b00b608cc6be84d9220e0c2ca34834f008e118c00e84cc804b0094013c20103fe00f2010c32f00f6614a00fce45009e0cbc01540098012013a00dc2af1a59005614e802e8023004401b800d2a4a0112008c01f001a004401a81a7002a064401893bb0fb2006c5758021172d006e0c8801f08ba00d400881a7001a007c018803b0066240c47f819127761f643bf87d50f72009c39d804900364bcc04780910082017408688a1110e1c4c0a08b9116de1d2c10c86c30f1a3a0413697790561010601a8011034e003400f803b03224eec3ec876f0e76035c0ba90831141006e01a8011034e003400f8031007600cc00d8015120a152422180411721012601a8011034e003400f8031007600cc0c893bb0fb21f3c00d80150a1a0d9c5c889050886010604a846e807706441c28457050900c600a8fc4804f00547e281910022) (ReplayFast.packedGroup 4 0xc40118227000606fa00cc02f003a01cc00c802518160084059861d037d00662fb85f50d1e566c01885ef2b0a09ec5aa805509520064052402f841a00c401797e08063003c00a402f8bde09ec098802f1afa5ff2017c27b041a077cac285ef0d1e01cc2fb8233259200bc254809f00aa1b04052402f801e017c17f83bd01ba38aa016c5610bdd008601082e91819008655282df150d004e01e83bf0025000602780010042572cb449700800b02c4002400b80160012015c081000900a611c804a804f193c002402584720f6a011d5fd000900060008e0e804300047d3401f85de001200bc0012bed005600095e080270004863401184360012003c0011dcd000e00080dd1c1d000603980010022001c0008003004e07f494d8104800f00040088007009e000c10080130d4a0e947969807001e10248864007802e000c00986a5074a001c00a823303de4aa400f836306760c8412283e4803f17a41d280010d3e007c2bf81ea803f17a411982472a1a031c16340178002004200ac00303c1004e35280030e9a08040b7400980d20042000c01303e20024106800f002e03cc1d2800f000600041458015077e3c4c75a804e802b36e400180151e5646a47df82b92ef2007c3ca4001801e000c0008f3d03ae196200fc7630eba463c7df813b0192))) (q (ReplayFast.packedGroup 2 0x5c00a9217009a4b3c223884c8007000c00780128007000c002801f0e8e083401885ef0cb221ba002c003024e0cec10680310bde591cbf040038006006403982310022001400580270419006600180730462386c2fb85f5041a00c42f797e104f644e40144003803200ac001820d005a00c2001c073001e) (q (ReplayFast.packedGroup 1 0x2400340018006001402186a5001e082c2fa801500160004a05801a80174b1c044811880031a9c34f800f00b60004680400580060bcc00786a70d4a) (ReplayFast.packedGroup 0 0x1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35652 : (runProg 6 (evenMask 217) (s35652,get4 s35652 0) p35652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h68 h76 h78 h82 h86 h88 h90 h100 h102 h108 h116 h120 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35652 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7037 u82 82),(R u1 Z4 1)⟩,⟨Z982,Z4842,Z7690,Z982⟩,⟨Z1939,(R Z5507 u120 120),Z1939,Z1939⟩,⟨(R u49 Z2707 49),(R Z6394 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4002,Z7157,(R u65 Z232 65)⟩,⟨(R Z1283 u90 90),(R Z4985 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2115,(R Z5797 u102 102),Z2115,Z2115⟩,⟨(R u124 Z3005 124),Z6622,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4218 u102 102),(R Z7307 u88 88),(R u65 Z450 65)⟩,⟨Z1468,(R Z5120 u78 78),Z1468,Z1468⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z6026 u68 68),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u63 Z3232 63),(R Z6767 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4658,(R Z7551 u88 88),(R u79 Z744 79)⟩,⟨Z1712,Z5262,Z1712,Z1712⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6175 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3458,(R Z6883 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,Z7070,(R u65 Z30 65)⟩,⟨(R u86 Z1058 86),(R Z4875 u102 102),Z7739,(R u86 Z1058 86)⟩,⟨Z2009,Z5643,Z2009,Z2009⟩,⟨(R Z2776 u22 22),Z6448,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4040 u120 120),(R (R Z7204 u82 82) u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨(R u26 Z1301 26),(R Z5008 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2142,(R Z5820 u120 120),Z2142,Z2142⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6695,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨Z512,Z4366,(R Z7400 u88 88),Z512⟩,⟨Z1497,(R (R Z5159 u78 78) u102 102),Z1497,Z1497⟩,⟨Z2330,Z6063,Z2330,Z2330⟩,⟨(R u127 Z3254 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u76 76),Z7589,(R u15 Z761 15)⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨(R u49 Z2518 49),(R Z6202 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3514,(R Z6909 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z7105,(R u65 Z68 65)⟩,⟨Z1153,(R (R Z4908 u76 76) u78 78),Z7769,Z1153⟩,⟨(R u36 Z2035 36),(R Z5718 u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,Z6519,Z2875,Z2875⟩⟩,⟨⟨Z349,(R Z4100 u76 76),(R Z7225 u82 82),Z349⟩,⟨Z1364,(R Z5041 u76 76),Z1364,Z1364⟩,⟨Z2168,Z5859,Z2168,Z2168⟩,⟨(R u127 Z3165 127),(R Z6727 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4484,(R Z7489 u88 88),(R u15 Z619 15)⟩,⟨(R u86 Z1541 86),(R Z5183 u78 78),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2354,Z6100,Z2354,Z2354⟩,⟨(R u127 Z3293 127),(R Z6822 u68 68),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4760 u78 78),Z7622,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z5440 u120 120),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2540 113),Z6246,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3578,Z6967,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3877,Z7126,(R u36 Z156 36)⟩,⟨Z1199,(R Z4931 u76 76),Z1199,Z1199⟩,⟨Z2065,Z5738,Z2065,Z2065⟩,⟨(R u113 Z2952 113),Z6564,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4154 u78 78) u102 102),(R Z7249 u82 82),(R (R Z402 u68 68) u88 88)⟩,⟨(R u26 Z1396 26),(R Z5066 u78 78),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u44 Z2191 44),(R Z5983 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3214,(R Z6747 u68 68),Z3214,Z3214⟩⟩,⟨⟨Z691,(R Z4592 u102 102),(R Z7514 u88 88),Z691⟩,⟨Z1631,(R Z5238 u102 102),Z1631,Z1631⟩,⟨Z2370,Z6130,Z2370,Z2370⟩,⟨Z3375,(R Z6846 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z952,Z4800,Z7651,Z952⟩,⟨(R Z1922 u102 102),(R Z5476 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2610 49),(R Z6355 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3635,Z6995,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R Z7042 u82 82),(R u1 Z18 1)⟩,⟨(R Z995 u52 52),Z4852,Z7698,(R Z995 u52 52)⟩,⟨Z1943,Z5604,Z1943,Z1943⟩,⟨(R u113 Z2732 113),Z6403,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4016 u102 102),Z7169,(R u65 Z239 65)⟩,⟨(R u26 Z1289 26),(R Z4991 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2125,(R Z5802 u102 102),Z2125,Z2125⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6628,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4242 u120 120),(R Z7313 u88 88),(R u26 Z462 26)⟩,⟨Z1478,(R Z5131 u78 78),Z1478,Z1478⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6034 u82 82),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u63 Z3237 63),(R Z6772 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R Z7563 u88 88),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5267,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2478,(R Z6184 u82 82),Z2478,Z2478⟩,⟨Z3465,Z6889,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z35,Z3763,(R Z7085 u88 88),Z35⟩,⟨(R u86 Z1111 86),Z4883,Z7744,(R u86 Z1111 86)⟩,⟨Z2019,Z5656,Z2019,Z2019⟩,⟨(R (R Z2800 u102 102) u120 120),Z6462,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4062 u76 76),(R (R Z7208 u82 82) u88 88),(R u15 Z308 15)⟩,⟨(R u26 Z1305 26),(R (R Z5022 u76 76) u102 102),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u124 (R Z3120 u108 108) 124),Z6700,(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4436 u102 102),Z7412,(R u79 Z550 79)⟩,⟨Z1503,(R (R Z5164 u78 78) u102 102),Z1503,Z1503⟩,⟨Z2340,Z6070,Z2340,Z2340⟩,⟨(R u127 Z3258 127),(R Z6807 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4742 u76 76) u102 102),Z7595,(R u15 Z765 15)⟩,⟨(R Z1814 u100 100),Z5297,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2527 113),(R Z6210 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3524,(R Z6916 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,Z7109,(R u1 Z90 1)⟩,⟨Z1171,(R (R Z4914 u76 76) u78 78),Z7793,Z1171⟩,⟨Z2039,(R (R Z5722 u102 102) u120 120),Z2039,Z2039⟩,⟨Z2883,Z6535,Z2883,Z2883⟩⟩,⟨⟨Z365,(R (R Z4110 u76 76) u120 120),(R Z7229 u82 82),Z365⟩,⟨Z1371,(R Z5047 u76 76),Z1371,Z1371⟩,⟨Z2172,(R Z5954 u68 68),Z2172,Z2172⟩,⟨Z3194,(R Z6732 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z656 79),Z4512,(R Z7497 u88 88),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5189 u78 78),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2358,Z6106,Z2358,Z2358⟩,⟨(R u127 Z3300 127),(R Z6829 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z917,(R Z4767 u78 78),Z7634,Z917⟩,⟨Z1880,Z5450,Z1880,Z1880⟩,⟨(R u49 Z2548 49),(R Z6295 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3594,Z6974,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3881,Z7130,(R u36 Z161 36)⟩,⟨(R Z1203 u22 22),(R Z4936 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R Z2080 u102 102) u120 120),Z5743,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2958 113),Z6587,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z4160 u78 78),(R Z7256 u82 82),Z406⟩,⟨(R u26 Z1406 26),(R (R Z5070 u78 78) u120 120),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2235,(R Z5991 u68 68),Z2235,Z2235⟩,⟨Z3218,(R (R Z6751 u68 68) u82 82),Z3218,Z3218⟩⟩,⟨⟨Z695,(R (R Z4610 u102 102) u120 120),(R Z7521 u88 88),Z695⟩,⟨(R Z1654 u88 88),(R Z5244 u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2386,Z6136,Z2386,Z2386⟩,⟨Z3393,(R Z6854 u68 68),Z3393,Z3393⟩⟩,⟨⟨Z965,Z4806,Z7663,Z965⟩,⟨Z1927,Z5481,Z1927,Z1927⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6362 u88 88),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3642,Z7002,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7046 u82 82),(R u65 Z22 65)⟩,⟨(R Z1044 u22 22),(R Z4856 u120 120),Z7708,(R Z1044 u22 22)⟩,⟨Z1977,(R Z5619 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2743 113),Z6412,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z4024,(R Z7178 u82 82),Z258⟩,⟨(R u26 Z1293 26),(R Z4998 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2134,(R Z5807 u102 102),Z2134,Z2134⟩,⟨(R u127 Z3056 127),Z6640,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4326,Z7322,(R u26 Z475 26)⟩,⟨Z1483,(R (R Z5139 u78 78) u102 102),Z1483,Z1483⟩,⟨Z2304,(R Z6046 u88 88),Z2304,Z2304⟩,⟨(R u63 Z3244 63),(R Z6792 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4694,Z7569,(R u79 Z752 79)⟩,⟨(R Z1763 u102 102),(R Z5280 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2503 u108 108),(R Z6190 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,Z6894,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3771,(R Z7093 u88 88),(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4889,Z7752,(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨Z2027,Z5662,Z2027,Z2027⟩,⟨(R u63 Z2826 63),Z6490,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4078 u76 76),(R (R Z7214 u82 82) u88 88),(R u79 Z331 79)⟩,⟨(R u26 Z1309 26),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u44 Z2150 44),(R Z5840 u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3140 63),(R Z6713 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4454,Z7434,(R u79 Z557 79)⟩,⟨Z1510,(R Z5173 u78 78),Z1510,Z1510⟩,⟨Z2345,Z6076,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z6812 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4746 u76 76),Z7604,(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5304 u120 120),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u113 Z2531 113),(R Z6219 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3542,(R Z6951 u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,Z7114,(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R (R (R Z4918 u76 76) u78 78) u120 120),Z7813,(R Z1180 u88 88)⟩,⟨(R u36 Z2043 36),Z5727,(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u49 Z2920 49),Z6540,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z375,(R Z4124 u78 78),(R Z7234 u82 82),Z375⟩,⟨Z1382,(R Z5053 u76 76),Z1382,Z1382⟩,⟨Z2182,(R Z5960 u68 68),Z2182,Z2182⟩,⟨Z3201,(R Z6736 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),Z4528,(R Z7502 u88 88),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5211,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2362,(R Z6115 u88 88),Z2362,Z2362⟩,⟨Z3324,(R Z6835 u68 68),Z3324,Z3324⟩⟩,⟨⟨Z926,Z4773,Z7641,Z926⟩,⟨Z1896,Z5457,Z1896,Z1896⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6323,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3614,Z6981,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3976 u76 76),Z7136,(R u1 Z200 1)⟩,⟨(R u26 Z1238 26),(R Z4959 u76 76),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2104,Z5749,Z2104,Z2104⟩,⟨(R u26 Z2984 26),Z6600,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u78 78),(R Z7270 u82 82),(R u1 Z426 1)⟩,⟨(R u124 Z1427 124),(R (R Z5093 u78 78) u102 102),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2240 u108 108),(R Z5996 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3222,(R (R Z6755 u68 68) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z728 15),Z4628,(R Z7525 u88 88),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5250,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2399 u78 78) u102 102),Z6155,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3399,(R Z6861 u68 68),Z3399,Z3399⟩⟩,⟨⟨Z970,(R Z4810 u120 120),Z7671,Z970⟩,⟨Z1931,Z5490,Z1931,Z1931⟩,⟨(R u113 Z2635 113),(R Z6371 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3666,Z7015,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R Z7054 u88 88),(R u65 Z26 65)⟩,⟨(R u86 Z1051 86),(R Z4870 u102 102),Z7728,(R u86 Z1051 86)⟩,⟨Z2002,(R Z5624 u102 102),Z2002,Z2002⟩,⟨Z2753,Z6435,Z2753,Z2753⟩⟩,⟨⟨(R Z272 u22 22),Z4032,(R Z7189 u82 82),(R Z272 u22 22)⟩,⟨(R u26 Z1297 26),(R Z5004 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u44 Z2138 44),(R Z5813 u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3063 127),Z6659,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4350,Z7362,(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1493,(R (R Z5145 u78 78) u120 120),Z1493,Z1493⟩,⟨Z2326,Z6054,Z2326,Z2326⟩,⟨(R u127 Z3250 127),(R (R Z6796 u68 68) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4710 u120 120),Z7578,(R u79 Z757 79)⟩,⟨(R u36 Z1772 36),Z5287,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2510 49),(R Z6195 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,(R (R Z6903 u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,Z7097,(R u1 Z43 1)⟩,⟨Z1129,(R Z4898 u120 120),Z7758,Z1129⟩,⟨(R u36 Z2031 36),Z5689,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u127 Z2850 127),Z6503,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4092 u76 76),(R Z7218 u82 82),(R u79 Z341 79)⟩,⟨Z1355,(R (R Z5033 u76 76) u120 120),Z1355,Z1355⟩,⟨Z2154,Z5849,Z2154,Z2154⟩,⟨(R u127 Z3154 127),(R Z6720 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4472,Z7452,(R u44 Z581 44)⟩,⟨(R u26 Z1519 26),(R Z5178 u78 78),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2350,Z6094,Z2350,Z2350⟩,⟨(R u63 Z3272 63),(R Z6818 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4751 u78 78),Z7611,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5311 u120 120),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2535 113),(R Z6230 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3566,(R Z6957 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,Z7119,(R u65 Z130 65)⟩,⟨Z1189,(R Z4925 u76 76),Z7829,Z1189⟩,⟨(R u36 Z2047 36),Z5733,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u113 Z2940 113),Z6555,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z379,(R Z4142 u78 78),(R Z7241 u82 82),Z379⟩,⟨Z1392,(R Z5061 u78 78),Z1392,Z1392⟩,⟨(R Z2186 u108 108),(R (R Z5974 u68 68) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3210,(R Z6740 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z686,Z4540,(R Z7510 u88 88),Z686⟩,⟨Z1627,(R Z5219 u120 120),Z1627,Z1627⟩,⟨Z2366,Z6122,Z2366,Z2366⟩,⟨Z3351,(R Z6840 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z948,Z4779,Z7645,Z948⟩,⟨Z1913,(R Z5461 u120 120),Z1913,Z1913⟩,⟨(R u113 Z2573 113),Z6347,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3618,Z6990,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3990,Z7150,(R u65 Z221 65)⟩,⟨Z1274,(R Z4965 u76 76),Z1274,Z1274⟩,⟨Z2109,(R Z5791 u102 102),Z2109,Z2109⟩,⟨(R u124 Z2994 124),Z6607,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4194,(R Z7288 u82 82),(R u65 Z441 65)⟩,⟨Z1447,(R Z5098 u78 78),Z1447,Z1447⟩,⟨(R u44 Z2246 44),(R Z6015 u68 68),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3226,(R (R Z6762 u68 68) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z739 15),(R Z4638 u120 120),(R Z7532 u88 88),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5255 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6168,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3452,(R Z6868 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z975,Z4831,Z7684,Z975⟩,⟨Z1935,Z5499,Z1935,Z1935⟩,⟨(R (R u116 (R Z2696 u100 100) 116) u120 120),(R Z6380 u88 88),(R (R u116 (R Z2696 u100 100) 116) u120 120),(R (R u116 (R Z2696 u100 100) 116) u120 120)⟩,⟨Z3680,Z7026,Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R (R Z7039 u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z984,(R Z4846 u120 120),Z7693,Z984⟩,⟨Z1940,(R Z5589 u102 102),Z1940,Z1940⟩,⟨(R u49 Z2719 49),(R Z6398 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,Z7159,(R u65 Z233 65)⟩,⟨(R Z1285 u90 90),(R Z4987 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2116,(R Z5798 u102 102),Z2116,Z2116⟩,⟨(R Z3016 u90 90),Z6623,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4219 u102 102),(R Z7308 u88 88),(R u65 Z452 65)⟩,⟨Z1469,(R Z5126 u78 78),Z1469,Z1469⟩,⟨(R u44 Z2255 44),(R Z6027 u68 68),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3233 63),(R Z6768 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4662 u120 120),(R Z7553 u88 88),(R u79 Z745 79)⟩,⟨(R u36 Z1723 36),Z5263,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6178 u82 82) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z6884 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7082 u88 88),(R u65 Z31 65)⟩,⟨Z1063,Z4876,Z7740,Z1063⟩,⟨Z2010,(R Z5647 u120 120),Z2010,Z2010⟩,⟨(R Z2778 u22 22),Z6452,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z300,Z4048,(R (R Z7205 u82 82) u88 88),Z300⟩,⟨(R u26 Z1302 26),(R (R Z5009 u76 76) u120 120),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2143,Z5822,Z2143,Z2143⟩,⟨(R u124 Z3110 124),Z6696,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4424,(R Z7404 u88 88),(R u15 Z518 15)⟩,⟨Z1499,(R (R Z5160 u78 78) u102 102),Z1499,Z1499⟩,⟨Z2331,Z6064,Z2331,Z2331⟩,⟨(R u127 Z3255 127),(R (R Z6804 u68 68) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u76 76),Z7590,(R u15 Z762 15)⟩,⟨Z1809,Z5293,Z1809,Z1809⟩,⟨(R u49 Z2524 49),(R Z6203 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3517,(R Z6910 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3826,Z7106,(R u65 Z70 65)⟩,⟨Z1154,(R (R Z4909 u76 76) u78 78),Z7774,Z1154⟩,⟨(R u36 Z2036 36),(R Z5719 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2880 u52 52),Z6531,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z353,(R Z4104 u76 76),(R Z7226 u82 82),Z353⟩,⟨Z1366,(R Z5043 u76 76),Z1366,Z1366⟩,⟨Z2169,(R Z5863 u120 120),Z2169,Z2169⟩,⟨(R u127 Z3166 127),(R Z6729 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4492,(R Z7490 u88 88),(R u15 Z621 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R (R Z5184 u78 78) u120 120),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨Z2355,(R Z6102 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3294 127),(R Z6825 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4761 u78 78),Z7629,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨Z2541,Z6280,Z2541,Z2541⟩,⟨Z3589,Z6970,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z158,Z3878,Z7127,Z158⟩,⟨Z1200,(R Z4932 u76 76),Z1200,Z1200⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),Z5739,(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6566,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4155 u78 78) u102 102),(R Z7250 u82 82),(R Z403 u88 88)⟩,⟨(R u26 Z1397 26),(R Z5067 u78 78),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u44 Z2193 44),(R Z5984 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3215,(R (R Z6748 u68 68) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z692,(R Z4600 u102 102),(R Z7515 u88 88),Z692⟩,⟨Z1644,Z5240,Z1644,Z1644⟩,⟨Z2375,Z6131,Z2375,Z2375⟩,⟨Z3378,(R Z6847 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z960,Z4801,Z7656,Z960⟩,⟨Z1923,(R Z5477 u102 102),Z1923,Z1923⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6356 u88 88),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3637,Z6997,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3706,(R Z7043 u82 82),(R u65 Z19 65)⟩,⟨(R u116 Z1005 116),Z4853,Z7703,(R u116 Z1005 116)⟩,⟨Z1944,(R Z5605 u120 120),Z1944,Z1944⟩,⟨(R u113 Z2733 113),Z6404,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z244,Z4018,Z7172,Z244⟩,⟨(R u26 Z1290 26),(R (R Z4993 u76 76) u102 102),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2130,(R Z5803 u102 102),Z2130,Z2130⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6631,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4250,(R Z7316 u88 88),(R u26 Z465 26)⟩,⟨Z1479,(R Z5134 u78 78),Z1479,Z1479⟩,⟨Z2295,(R Z6035 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3238 63),(R Z6775 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4682 u120 120),(R Z7566 u88 88),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5277 u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2494,(R Z6185 u82 82),Z2494,Z2494⟩,⟨Z3467,Z6890,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R Z7087 u88 88),(R u1 Z36 1)⟩,⟨(R u86 Z1112 86),Z4885,Z7746,(R u86 Z1112 86)⟩,⟨Z2022,Z5658,Z2022,Z2022⟩,⟨Z2806,Z6464,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),(R Z4064 u76 76),(R (R Z7209 u82 82) u88 88),(R u15 Z309 15)⟩,⟨(R u26 Z1306 26),(R (R Z5023 u76 76) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u44 Z2147 44),(R Z5829 u120 120),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3124,Z6710,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4438,Z7413,(R u79 Z551 79)⟩,⟨Z1504,(R Z5165 u78 78),Z1504,Z1504⟩,⟨Z2342,Z6071,Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R Z6808 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4743 u76 76),Z7596,(R u15 Z766 15)⟩,⟨(R Z1815 u100 100),Z5299,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2528 113),(R Z6211 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R Z6947 u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,Z7110,(R u1 Z91 1)⟩,⟨(R Z1176 u88 88),(R (R Z4915 u76 76) u78 78),Z7799,(R Z1176 u88 88)⟩,⟨Z2040,(R Z5724 u102 102),Z2040,Z2040⟩,⟨(R Z2884 u52 52),Z6536,(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z366,(R (R Z4112 u76 76) u120 120),(R Z7230 u82 82),Z366⟩,⟨Z1375,(R (R Z5048 u76 76) u120 120),Z1375,Z1375⟩,⟨Z2179,(R Z5955 u68 68),Z2179,Z2179⟩,⟨Z3195,(R Z6733 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z657 79),(R Z4518 u102 102),(R Z7499 u88 88),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5191 u78 78) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2359,Z6108,Z2359,Z2359⟩,⟨Z3317,(R Z6830 u68 68),Z3317,Z3317⟩⟩,⟨⟨Z922,Z4769,Z7635,Z922⟩,⟨Z1892,(R Z5451 u120 120),Z1892,Z1892⟩,⟨(R u49 Z2549 49),Z6310,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,Z6975,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z162,Z3885,Z7131,Z162⟩,⟨(R Z1205 u22 22),(R Z4954 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5744 u120 120),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z2961,Z6588,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R Z4168 u78 78),(R Z7258 u82 82),(R u1 Z408 1)⟩,⟨(R u26 Z1408 26),(R Z5072 u78 78),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2236 u108 108),(R Z5992 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3219,(R (R Z6752 u68 68) u82 82),Z3219,Z3219⟩⟩,⟨⟨Z696,(R (R Z4612 u102 102) u120 120),(R Z7522 u88 88),Z696⟩,⟨Z1655,Z5246,Z1655,Z1655⟩,⟨(R (R Z2396 u78 78) u102 102),Z6139,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3394,(R Z6855 u68 68),Z3394,Z3394⟩⟩,⟨⟨Z966,Z4807,Z7665,Z966⟩,⟨Z1928,(R Z5485 u120 120),Z1928,Z1928⟩,⟨(R u113 Z2632 113),(R Z6363 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,Z7009,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7049 u82 82),(R u65 Z23 65)⟩,⟨(R Z1045 u22 22),Z4858,Z7710,(R Z1045 u22 22)⟩,⟨Z1989,(R Z5620 u102 102),Z1989,Z1989⟩,⟨(R u113 Z2744 113),Z6418,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z4026,(R Z7181 u82 82),Z262⟩,⟨(R u26 Z1294 26),(R (R Z4999 u76 76) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2135,(R (R Z5808 u102 102) u120 120),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6647,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4328,Z7331,(R u26 Z478 26)⟩,⟨Z1490,(R Z5141 u78 78),Z1490,Z1490⟩,⟨Z2312,(R Z6047 u88 88),Z2312,Z2312⟩,⟨(R u63 Z3247 63),(R (R Z6793 u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4696,Z7571,(R u79 Z753 79)⟩,⟨Z1765,(R Z5281 u102 102),Z1765,Z1765⟩,⟨Z2504,(R Z6191 u82 82),Z2504,Z2504⟩,⟨Z3493,Z6897,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R Z7094 u88 88),(R u1 Z40 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4891 u120 120),Z7753,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2028,(R Z5676 u102 102),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z6492,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4080 u76 76),(R Z7215 u82 82),(R u79 Z334 79)⟩,⟨(R u26 Z1311 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u44 Z2151 44),Z5843,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3151 127),(R (R Z6714 u68 68) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4458 u120 120),Z7440,(R Z562 u76 76)⟩,⟨(R u26 Z1512 26),(R Z5174 u78 78),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2347,Z6079,Z2347,Z2347⟩,⟨(R u63 Z3266 63),(R Z6814 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4747 u76 76),Z7605,(R u79 Z793 79)⟩,⟨(R u36 Z1822 36),Z5306,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2532 113),(R Z6220 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3547,(R Z6952 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7116,(R u65 Z127 65)⟩,⟨Z1181,(R (R Z4920 u76 76) u78 78),Z7814,Z1181⟩,⟨Z2044,Z5728,Z2044,Z2044⟩,⟨(R u49 Z2921 49),Z6543,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z376,(R Z4130 u78 78),(R Z7236 u82 82),Z376⟩,⟨Z1388,(R (R Z5055 u76 76) u120 120),Z1388,Z1388⟩,⟨(R Z2183 u108 108),(R (R Z5962 u68 68) u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3203,(R Z6737 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R Z669 u78 78),Z4532,(R Z7503 u88 88),(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5213 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2363,Z6118,Z2363,Z2363⟩,⟨Z3325,(R Z6837 u68 68),Z3325,Z3325⟩⟩,⟨⟨Z927,(R Z4775 u102 102),Z7642,Z927⟩,⟨Z1897,Z5458,Z1897,Z1897⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6334,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3615,Z6982,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z3978 u78 78),Z7141,(R u1 Z201 1)⟩,⟨(R u26 Z1239 26),(R Z4960 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2105,(R Z5751 u120 120),Z2105,Z2105⟩,⟨(R u26 Z2985 26),Z6602,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4178 u78 78) u120 120),(R Z7274 u82 82),(R u65 Z434 65)⟩,⟨(R u124 Z1429 124),(R Z5095 u78 78),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2241,(R Z5999 u68 68),Z2241,Z2241⟩,⟨Z3223,(R (R Z6756 u68 68) u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),Z4630,(R Z7527 u88 88),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5251,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2400 u78 78) u102 102),Z6156,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3434,(R Z6862 u68 68),Z3434,Z3434⟩⟩,⟨⟨Z971,Z4812,Z7672,Z971⟩,⟨Z1932,(R Z5491 u120 120),Z1932,Z1932⟩,⟨(R u113 Z2636 113),(R Z6372 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3668,Z7018,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,Z7055,(R u65 Z27 65)⟩,⟨(R u86 Z1052 86),(R Z4871 u102 102),Z7729,(R u86 Z1052 86)⟩,⟨Z2004,Z5632,Z2004,Z2004⟩,⟨Z2755,Z6436,Z2755,Z2755⟩⟩,⟨⟨(R Z273 u22 22),Z4034,(R Z7194 u82 82),(R Z273 u22 22)⟩,⟨(R u26 Z1298 26),(R Z5005 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u44 Z2139 44),(R (R Z5815 u102 102) u120 120),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u124 (R u116 Z3099 116) 124),Z6660,(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4354,Z7370,(R (R Z509 u76 76) u90 90)⟩,⟨Z1494,(R Z5147 u78 78),Z1494,Z1494⟩,⟨Z2327,Z6056,Z2327,Z2327⟩,⟨(R u127 Z3251 127),(R (R Z6797 u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z758,(R Z4712 u120 120),Z7584,Z758⟩,⟨Z1784,Z5288,Z1784,Z1784⟩,⟨(R u49 Z2511 49),(R Z6196 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,(R Z6904 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3814,Z7098,(R u1 Z44 1)⟩,⟨Z1130,(R Z4902 u120 120),Z7764,Z1130⟩,⟨Z2032,(R Z5690 u120 120),Z2032,Z2032⟩,⟨(R u127 Z2852 127),Z6504,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4095 u76 76),(R Z7219 u82 82),(R u79 Z343 79)⟩,⟨Z1356,(R Z5037 u76 76),Z1356,Z1356⟩,⟨Z2155,(R Z5851 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3162 127),(R Z6721 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4478 u102 102),Z7454,(R u44 Z585 44)⟩,⟨(R u86 Z1528 86),(R Z5179 u78 78),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2351,Z6096,Z2351,Z2351⟩,⟨(R u63 Z3273 63),(R Z6819 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4753 u78 78),Z7612,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5432,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u113 Z2536 113),(R Z6231 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3572,(R Z6958 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3873,Z7120,(R Z139 u68 68)⟩,⟨Z1190,(R Z4926 u76 76),Z7832,Z1190⟩,⟨(R u36 Z2048 36),Z5734,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2943 113),Z6556,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z383,(R Z4146 u78 78),(R Z7244 u82 82),Z383⟩,⟨Z1393,(R Z5062 u78 78),Z1393,Z1393⟩,⟨Z2187,(R (R Z5975 u68 68) u88 88),Z2187,Z2187⟩,⟨Z3211,(R Z6741 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z688,(R Z4542 u120 120),(R Z7511 u88 88),Z688⟩,⟨Z1628,Z5221,Z1628,Z1628⟩,⟨Z2367,Z6123,Z2367,Z2367⟩,⟨Z3352,(R Z6841 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z949,Z4780,Z7646,Z949⟩,⟨(R Z1918 u102 102),Z5463,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2575 113),Z6348,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3619,Z6992,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3992,Z7151,(R u65 Z225 65)⟩,⟨Z1277,(R Z4980 u76 76),Z1277,Z1277⟩,⟨Z2110,(R Z5792 u102 102),Z2110,Z2110⟩,⟨Z2997,Z6614,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4206,(R Z7289 u82 82),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z5099 u78 78) u120 120),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z6016 u68 68),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3227,(R (R Z6763 u68 68) u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z741 15),(R Z4640 u120 120),(R Z7542 u88 88),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5257,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6170 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3454,(R Z6873 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z976,(R Z4835 u120 120),Z7687,Z976⟩,⟨Z1936,(R Z5500 u120 120),Z1936,Z1936⟩,⟨Z2700,(R Z6386 u88 88),Z2700,Z2700⟩,⟨Z3684,Z7032,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R Z7040 u82 82),(R u1 Z8 1)⟩,⟨Z987,(R Z4850 u102 102),Z7695,Z987⟩,⟨Z1941,(R Z5599 u102 102),Z1941,Z1941⟩,⟨(R u113 Z2727 113),(R Z6399 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4006,Z7162,(R u65 Z237 65)⟩,⟨(R Z1286 u90 90),(R (R Z4988 u76 76) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2121,(R (R Z5799 u102 102) u120 120),Z2121,Z2121⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨Z455,(R Z4220 u102 102),(R Z7309 u88 88),Z455⟩,⟨Z1470,(R Z5127 u78 78),Z1470,Z1470⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z6028 u68 68),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u63 Z3234 63),(R Z6769 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4676,(R Z7556 u88 88),(R u79 Z746 79)⟩,⟨(R u36 Z1725 36),Z5264,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6179 u82 82) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3462,(R Z6887 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R Z7083 u88 88),(R u65 Z32 65)⟩,⟨Z1075,Z4879,Z7741,Z1075⟩,⟨Z2013,(R Z5654 u102 102),Z2013,Z2013⟩,⟨(R u86 Z2788 86),Z6455,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4052 u76 76) u78 78),(R (R Z7206 u82 82) u88 88),(R u15 Z302 15)⟩,⟨(R u26 Z1303 26),(R Z5011 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6698,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4426,(R Z7407 u88 88),(R u15 Z519 15)⟩,⟨Z1500,(R (R Z5161 u78 78) u102 102),Z1500,Z1500⟩,⟨Z2338,Z6067,Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u76 76),Z7591,(R u15 Z763 15)⟩,⟨(R Z1812 u100 100),Z5294,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2525 113),(R Z6204 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3519,(R Z6913 u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3827,Z7107,(R (R Z87 u68 68) u82 82)⟩,⟨Z1167,(R (R Z4910 u76 76) u78 78),Z7778,Z1167⟩,⟨(R u36 Z2037 36),(R Z5720 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2881 u52 52),Z6532,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z356,(R Z4106 u76 76),(R Z7227 u82 82),Z356⟩,⟨Z1369,(R (R Z5044 u76 76) u120 120),Z1369,Z1369⟩,⟨Z2170,Z5865,Z2170,Z2170⟩,⟨Z3175,(R Z6730 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),Z4498,(R Z7491 u88 88),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5186 u78 78),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2356,(R Z6103 u82 82),Z2356,Z2356⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6827 u68 68),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4764 u78 78),Z7632,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R Z5445 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2546 49),Z6290,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,Z6971,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3879,Z7128,(R u36 Z159 36)⟩,⟨Z1201,(R Z4933 u76 76),Z1201,Z1201⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5740 u120 120),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),Z6567,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R (R Z4156 u78 78) u102 102),(R Z7253 u82 82),(R (R Z404 u68 68) u88 88)⟩,⟨Z1400,(R Z5068 u78 78),Z1400,Z1400⟩,⟨Z2229,(R Z5986 u68 68),Z2229,Z2229⟩,⟨Z3216,(R (R Z6749 u68 68) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z693,(R Z4606 u102 102),(R Z7518 u88 88),Z693⟩,⟨Z1645,Z5242,Z1645,Z1645⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨Z3380,(R Z6849 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z961,Z4802,Z7659,Z961⟩,⟨Z1925,(R (R Z5478 u102 102) u120 120),Z1925,Z1925⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6358 u88 88),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3639,Z6999,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R Z7044 u82 82),(R u65 Z20 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4854,Z7704,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1945,Z5607,Z1945,Z1945⟩,⟨(R u113 Z2738 113),Z6408,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z4020,(R (R Z7174 u82 82) u88 88),Z247⟩,⟨(R u26 Z1291 26),(R Z4995 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2131,(R (R Z5804 u102 102) u120 120),Z2131,Z2131⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6638,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4318,(R Z7319 u88 88),(R u26 Z471 26)⟩,⟨Z1480,(R (R Z5135 u78 78) u120 120),Z1480,Z1480⟩,⟨Z2300,Z6039,Z2300,Z2300⟩,⟨(R u63 Z3239 63),(R Z6778 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4684 u120 120),Z7567,(R u79 Z750 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5278 u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2495,(R Z6186 u82 82),Z2495,Z2495⟩,⟨Z3488,Z6891,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R Z7088 u88 88),(R u1 Z37 1)⟩,⟨(R u86 Z1122 86),(R Z4886 u120 120),Z7747,(R u86 Z1122 86)⟩,⟨Z2024,Z5659,Z2024,Z2024⟩,⟨(R u63 Z2814 63),Z6478,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4072 u76 76),(R (R Z7211 u82 82) u88 88),(R u15 Z320 15)⟩,⟨(R u26 Z1307 26),(R (R Z5024 u76 76) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u44 Z2148 44),(R Z5832 u120 120),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3127 63),Z6711,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4440,Z7422,(R u79 Z555 79)⟩,⟨(R u26 Z1506 26),(R Z5168 u78 78),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2343,Z6072,Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R Z6809 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4744 u76 76),Z7599,(R u15 Z767 15)⟩,⟨Z1817,Z5302,Z1817,Z1817⟩,⟨(R u113 Z2529 113),(R Z6212 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3536,(R Z6948 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,Z7111,(R u1 Z92 1)⟩,⟨(R Z1177 u88 88),(R (R Z4916 u76 76) u78 78),Z7801,(R Z1177 u88 88)⟩,⟨(R u36 Z2041 36),Z5725,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2885 u52 52),Z6538,(R Z2885 u52 52),(R Z2885 u52 52)⟩⟩,⟨⟨Z369,(R Z4120 u76 76),(R Z7231 u82 82),Z369⟩,⟨Z1376,(R Z5050 u76 76),Z1376,Z1376⟩,⟨Z2180,(R Z5958 u68 68),Z2180,Z2180⟩,⟨Z3198,(R (R Z6734 u68 68) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),(R Z4520 u102 102),(R Z7500 u88 88),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5209,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2360,Z6111,Z2360,Z2360⟩,⟨Z3318,(R Z6831 u68 68),Z3318,Z3318⟩⟩,⟨⟨Z924,Z4771,Z7636,Z924⟩,⟨Z1893,Z5453,Z1893,Z1893⟩,⟨(R u49 Z2550 49),Z6311,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3596,Z6978,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3915,Z7133,Z194⟩,⟨Z1235,(R Z4955 u76 76),Z1235,Z1235⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z5746,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨Z2965,Z6595,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4172 u78 78),(R Z7264 u82 82),(R u1 Z414 1)⟩,⟨Z1411,(R Z5090 u78 78),Z1411,Z1411⟩,⟨(R Z2237 u108 108),(R Z5994 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3220,(R (R Z6753 u68 68) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z697,(R Z4618 u102 102),(R Z7523 u88 88),Z697⟩,⟨(R Z1656 u88 88),Z5247,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2397 u78 78),Z6143,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3395,(R Z6856 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z967,Z4808,Z7666,Z967⟩,⟨Z1929,Z5488,Z1929,Z1929⟩,⟨(R u113 Z2633 113),(R Z6367 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3661,Z7012,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z4868 u102 102),Z7716,(R Z1046 u22 22)⟩,⟨Z1998,(R Z5621 u102 102),Z1998,Z1998⟩,⟨(R u113 Z2745 113),Z6423,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u22 22),Z4028,(R Z7184 u82 82),(R Z270 u22 22)⟩,⟨(R u26 Z1295 26),(R Z5001 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2136,(R Z5810 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3061 127),Z6648,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4334 u102 102),Z7355,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1491,(R Z5143 u78 78),Z1491,Z1491⟩,⟨Z2318,Z6050,Z2318,Z2318⟩,⟨(R u127 Z3248 127),(R (R Z6794 u68 68) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4698 u120 120),Z7574,(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),(R (R Z5282 u102 102) u120 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2505 u108 108),(R Z6192 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3495,Z6899,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,Z7095,(R u1 Z41 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4893,Z7755,(R (R u86 Z1126 86) u88 88)⟩,⟨Z2029,(R (R Z5677 u102 102) u120 120),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z6494,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4086 u76 76) u102 102),(R Z7216 u82 82),(R u79 Z335 79)⟩,⟨Z1341,(R Z5029 u76 76),Z1341,Z1341⟩,⟨(R u44 Z2152 44),Z5846,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3152 127),(R Z6718 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u44 Z574 44),Z4468,Z7443,(R u44 Z574 44)⟩,⟨(R u26 Z1513 26),(R (R Z5175 u78 78) u120 120),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2348,Z6086,Z2348,Z2348⟩,⟨(R u63 Z3267 63),(R Z6816 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4748 u76 76) u120 120),Z7606,(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5307 u120 120),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u113 Z2533 113),(R Z6226 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3553,(R Z6953 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7117,(R u65 Z128 65)⟩,⟨Z1187,(R Z4922 u76 76),Z7817,Z1187⟩,⟨Z2045,(R Z5729 u120 120),Z2045,Z2045⟩,⟨(R u49 Z2926 49),Z6544,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z377,(R Z4138 u78 78),(R Z7237 u82 82),Z377⟩,⟨Z1389,(R Z5058 u78 78),Z1389,Z1389⟩,⟨(R Z2184 u108 108),(R (R Z5963 u68 68) u82 82),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3208,(R Z6738 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z678,Z4536,(R Z7505 u88 88),Z678⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨Z2364,Z6119,Z2364,Z2364⟩,⟨Z3326,(R Z6838 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z938,Z4777,Z7643,Z938⟩,⟨Z1911,Z5459,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6335,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3616,Z6984,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3980 u78 78),Z7144,(R u1 Z206 1)⟩,⟨Z1261,(R Z4962 u76 76),Z1261,Z1261⟩,⟨Z2107,(R Z5789 u102 102),Z2107,Z2107⟩,⟨(R Z2986 u60 60),Z6603,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4180 u78 78) u120 120),(R Z7276 u82 82),(R u65 Z437 65)⟩,⟨(R u124 Z1438 124),(R Z5096 u78 78),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R u44 Z2243 44),(R Z6003 u68 68),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3224,(R (R Z6757 u68 68) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z732 15),Z4634,(R Z7529 u88 88),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2401,Z6163,Z2401,Z2401⟩,⟨Z3437,(R Z6865 u68 68),Z3437,Z3437⟩⟩,⟨⟨Z972,Z4827,Z7677,Z972⟩,⟨Z1933,Z5493,Z1933,Z1933⟩,⟨(R u124 (R u116 Z2682 116) 124),(R Z6375 u88 88),(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩,⟨Z3670,Z7020,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3746,Z7057,(R u65 Z28 65)⟩,⟨(R u86 Z1053 86),(R Z4872 u102 102),Z7733,(R u86 Z1053 86)⟩,⟨Z2006,Z5634,Z2006,Z2006⟩,⟨Z2767,Z6442,Z2767,Z2767⟩⟩,⟨⟨(R u86 Z276 86),Z4036,(R (R Z7202 u82 82) u88 88),(R u86 Z276 86)⟩,⟨(R u26 Z1299 26),(R Z5006 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u44 Z2140 44),Z5817,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u124 Z3101 124),Z6671,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4358 u120 120),Z7375,(R (R Z510 u78 78) u90 90)⟩,⟨Z1495,(R (R Z5157 u78 78) u102 102),Z1495,Z1495⟩,⟨Z2328,Z6058,Z2328,Z2328⟩,⟨(R u127 Z3252 127),(R (R Z6798 u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4733 u76 76) u78 78),Z7587,(R u15 Z759 15)⟩,⟨Z1785,(R Z5289 u120 120),Z1785,Z1785⟩,⟨(R u49 Z2514 49),(R Z6198 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R Z6905 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,Z7099,(R u1 Z45 1)⟩,⟨Z1132,(R (R Z4904 u76 76) u78 78),Z7765,Z1132⟩,⟨Z2033,(R Z5702 u120 120),Z2033,Z2033⟩,⟨(R Z2855 u120 120),Z6507,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4096 u76 76),(R Z7220 u82 82),(R u79 Z344 79)⟩,⟨Z1362,(R Z5038 u76 76),Z1362,Z1362⟩,⟨Z2156,Z5853,Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R Z6723 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z586,(R Z4480 u102 102),Z7467,Z586⟩,⟨Z1530,(R (R Z5180 u78 78) u120 120),Z1530,Z1530⟩,⟨Z2352,Z6098,Z2352,Z2352⟩,⟨(R u63 Z3274 63),(R Z6820 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4757 u78 78),Z7614,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1831 36),(R Z5434 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2537 113),(R Z6232 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3574,Z6959,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z146,Z3874,Z7121,Z146⟩,⟨Z1191,(R (R Z4928 u76 76) u102 102),Z7839,Z1191⟩,⟨(R u36 Z2049 36),(R Z5735 u120 120),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u113 Z2946 113),Z6562,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z394,(R Z4148 u78 78),(R Z7247 u82 82),Z394⟩,⟨Z1394,(R (R Z5064 u78 78) u102 102),Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R Z5978 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3212,(R Z6744 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z689,(R Z4544 u120 120),(R Z7512 u88 88),Z689⟩,⟨Z1629,Z5235,Z1629,Z1629⟩,⟨Z2368,Z6124,Z2368,Z2368⟩,⟨Z3357,(R Z6842 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z950,(R Z4781 u120 120),Z7648,Z950⟩,⟨(R Z1919 u102 102),(R Z5473 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2594,(R Z6350 u88 88),Z2594,Z2594⟩,⟨Z3620,Z6993,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3998,Z7154,(R u65 Z226 65)⟩,⟨Z1280,(R (R Z4982 u76 76) u102 102),Z1280,Z1280⟩,⟨Z2112,(R (R Z5793 u102 102) u120 120),Z2112,Z2112⟩,⟨(R u124 Z3002 124),Z6615,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R Z7292 u82 82),(R u65 Z447 65)⟩,⟨Z1464,(R Z5101 u78 78),Z1464,Z1464⟩,⟨(R u44 Z2249 44),(R Z6023 u68 68),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3228,(R (R Z6765 u68 68) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z742 79),Z4648,(R Z7544 u88 88),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6172 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3455,(R Z6879 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z978,Z4838,Z7688,Z978⟩,⟨Z1937,(R Z5503 u120 120),Z1937,Z1937⟩,⟨(R u49 Z2705 49),(R Z6387 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3686,Z7033,Z3686,Z3686⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3703,(R Z7041 u82 82),(R u1 Z12 1)⟩,⟨(R Z992 u52 52),Z4851,Z7696,(R Z992 u52 52)⟩,⟨Z1942,Z5601,Z1942,Z1942⟩,⟨(R u113 Z2731 113),Z6402,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4008,Z7168,(R u65 Z238 65)⟩,⟨Z1287,(R Z4990 u76 76),Z1287,Z1287⟩,⟨Z2122,(R Z5801 u102 102),Z2122,Z2122⟩,⟨(R u63 Z3037 63),Z6627,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z459,Z4238,(R Z7310 u88 88),Z459⟩,⟨Z1471,(R (R Z5129 u78 78) u102 102),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6031,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨(R u63 Z3235 63),(R Z6771 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R Z7562 u88 88),(R u79 Z747 79)⟩,⟨Z1737,(R Z5265 u120 120),Z1737,Z1737⟩,⟨Z2454,(R Z6182 u82 82),Z2454,Z2454⟩,⟨Z3463,Z6888,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R Z7084 u88 88),(R u65 Z34 65)⟩,⟨(R u86 Z1110 86),(R Z4880 u120 120),Z7742,(R u86 Z1110 86)⟩,⟨Z2015,Z5655,Z2015,Z2015⟩,⟨(R u86 Z2797 86),Z6456,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4054 u76 76),(R (R Z7207 u82 82) u88 88),(R u15 Z305 15)⟩,⟨(R u26 Z1304 26),(R (R Z5021 u76 76) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6699,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4434 u102 102),(R Z7410 u88 88),(R u15 Z531 15)⟩,⟨(R u26 Z1501 26),(R (R (R Z5162 u78 78) u102 102) u120 120),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2339,Z6069,Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z6806 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4740 u76 76),Z7593,(R u15 Z764 15)⟩,⟨(R Z1813 u100 100),(R Z5295 u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2526 113),(R Z6207 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3521,(R Z6915 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3829,Z7108,Z88⟩,⟨Z1168,(R (R (R Z4912 u76 76) u78 78) u102 102),Z7781,Z1168⟩,⟨Z2038,(R Z5721 u102 102),Z2038,Z2038⟩,⟨(R Z2882 u52 52),Z6534,(R Z2882 u52 52),(R Z2882 u52 52)⟩⟩,⟨⟨Z359,(R Z4108 u76 76),(R Z7228 u82 82),Z359⟩,⟨Z1370,(R Z5046 u76 76),Z1370,Z1370⟩,⟨Z2171,(R Z5870 u120 120),Z2171,Z2171⟩,⟨Z3177,(R (R Z6731 u68 68) u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R Z4502 u120 120),(R Z7494 u88 88),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5187 u78 78) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2357,(R Z6104 u82 82),Z2357,Z2357⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6828 u68 68),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4765 u78 78) u120 120),Z7633,(R Z887 u22 22)⟩,⟨Z1879,Z5447,Z1879,Z1879⟩,⟨(R u49 Z2547 49),(R Z6294 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,Z6972,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3880,Z7129,(R u36 Z160 36)⟩,⟨Z1202,(R (R Z4934 u76 76) u120 120),Z1202,Z1202⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),Z5742,(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2956 113),Z6568,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),(R Z4158 u78 78),(R Z7255 u82 82),(R (R Z405 u68 68) u88 88)⟩,⟨(R u26 Z1405 26),(R Z5069 u78 78),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2230,(R Z5990 u68 68),Z2230,Z2230⟩,⟨Z3217,(R (R (R Z6750 u68 68) u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z694,(R Z4608 u102 102),(R Z7520 u88 88),Z694⟩,⟨(R Z1653 u88 88),Z5243,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2380,Z6135,Z2380,Z2380⟩,⟨Z3392,(R Z6852 u68 68),Z3392,Z3392⟩⟩,⟨⟨Z964,(R Z4804 u102 102),Z7660,Z964⟩,⟨Z1926,(R Z5480 u102 102),Z1926,Z1926⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6359 u88 88),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3641,Z7000,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R Z7045 u82 82),(R u65 Z21 65)⟩,⟨Z1023,Z4855,Z7705,Z1023⟩,⟨Z1950,(R Z5618 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2739 113),Z6410,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z4022,(R Z7176 u82 82),Z249⟩,⟨(R u26 Z1292 26),(R Z4997 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2133,(R Z5806 u102 102),Z2133,Z2133⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6639,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z472,Z4322,Z7321,Z472⟩,⟨Z1482,(R Z5137 u78 78),Z1482,Z1482⟩,⟨Z2303,Z6043,Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R Z6786 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4692,Z7568,(R u79 Z751 79)⟩,⟨(R Z1762 u100 100),(R Z5279 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2501 u108 108),(R Z6188 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3769,(R Z7091 u88 88),(R u1 Z38 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4888,Z7750,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2025,(R Z5660 u120 120),Z2025,Z2025⟩,⟨(R u63 Z2815 63),Z6488,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4076 u76 76),(R (R Z7213 u82 82) u88 88),(R u79 Z328 79)⟩,⟨(R u26 Z1308 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u44 Z2149 44),Z5839,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3128 63),Z6712,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4448,Z7433,(R u79 Z556 79)⟩,⟨(R u26 Z1507 26),(R Z5172 u78 78),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2344,Z6075,Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z6811 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4745 u76 76),Z7601,(R u15 Z768 15)⟩,⟨(R u36 Z1819 36),Z5303,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2530 113),(R Z6218 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3540,(R Z6949 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z7112,(R u1 Z104 1)⟩,⟨(R Z1179 u88 88),(R (R Z4917 u76 76) u78 78),Z7806,(R Z1179 u88 88)⟩,⟨(R u36 Z2042 36),Z5726,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2912,Z6539,Z2912,Z2912⟩⟩,⟨⟨Z372,(R Z4122 u78 78),(R Z7232 u82 82),Z372⟩,⟨Z1381,(R (R Z5051 u76 76) u120 120),Z1381,Z1381⟩,⟨Z2181,(R Z5959 u68 68),Z2181,Z2181⟩,⟨Z3200,(R Z6735 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),Z4524,(R Z7501 u88 88),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5210,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2361,(R Z6114 u88 88),Z2361,Z2361⟩,⟨Z3321,(R Z6832 u68 68),Z3321,Z3321⟩⟩,⟨⟨Z925,Z4772,Z7639,Z925⟩,⟨Z1894,(R Z5455 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2551 49),Z6320,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3613,Z6980,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3974 u76 76),Z7135,(R u1 Z195 1)⟩,⟨(R u26 Z1236 26),(R (R Z4957 u76 76) u102 102),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2083,(R Z5747 u120 120),Z2083,Z2083⟩,⟨(R u26 Z2972 26),Z6599,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4174 u78 78),(R Z7268 u82 82),(R u1 Z415 1)⟩,⟨Z1425,(R Z5091 u78 78),Z1425,Z1425⟩,⟨(R Z2238 u108 108),(R Z5995 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3221,(R (R Z6754 u68 68) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z726 15),(R Z4620 u102 102),(R Z7524 u88 88),(R u15 Z726 15)⟩,⟨(R Z1657 u88 88),(R Z5249 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2398 u78 78) u102 102),Z6147,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3397,(R Z6859 u68 68),Z3397,Z3397⟩⟩,⟨⟨Z969,Z4809,Z7669,Z969⟩,⟨Z1930,Z5489,Z1930,Z1930⟩,⟨(R u113 Z2634 113),(R Z6370 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3665,Z7014,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7052 u82 82),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z4869 u102 102),Z7717,(R Z1048 u22 22)⟩,⟨Z2001,(R (R Z5622 u102 102) u120 120),Z2001,Z2001⟩,⟨Z2750,Z6434,Z2750,Z2750⟩⟩,⟨⟨(R Z271 u22 22),Z4030,(R (R Z7188 u82 82) u88 88),(R Z271 u22 22)⟩,⟨(R u26 Z1296 26),(R (R Z5003 u76 76) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u44 Z2137 44),(R (R Z5811 u102 102) u120 120),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3062 127),Z6651,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4348,Z7360,(R (R Z507 u76 76) u78 78)⟩,⟨Z1492,(R Z5144 u78 78),Z1492,Z1492⟩,⟨Z2319,Z6052,Z2319,Z2319⟩,⟨(R u127 Z3249 127),(R (R Z6795 u68 68) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4700 u120 120),Z7577,(R u79 Z755 79)⟩,⟨(R u36 Z1771 36),(R Z5284 u102 102),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2509 49),(R Z6194 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,Z6900,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,Z7096,(R u1 Z42 1)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),(R Z4895 u120 120),Z7757,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2030,(R Z5679 u102 102),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z6502,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4088 u76 76) u102 102),(R Z7217 u82 82),(R u79 Z340 79)⟩,⟨Z1343,(R Z5032 u76 76),Z1343,Z1343⟩,⟨Z2153,(R Z5847 u120 120),Z2153,Z2153⟩,⟨(R u127 Z3153 127),(R Z6719 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4470,Z7446,(R u44 Z580 44)⟩,⟨Z1516,(R Z5177 u78 78),Z1516,Z1516⟩,⟨Z2349,Z6088,Z2349,Z2349⟩,⟨(R u63 Z3268 63),(R Z6817 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4750 u76 76),Z7608,(R (R Z810 u76 76) u78 78)⟩,⟨(R u36 Z1825 36),Z5309,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2534 113),(R Z6227 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3564,(R Z6955 u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,Z7118,(R u65 Z129 65)⟩,⟨Z1188,(R Z4924 u76 76),Z7828,Z1188⟩,⟨Z2046,Z5732,Z2046,Z2046⟩,⟨(R u49 Z2932 49),Z6547,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z378,(R Z4140 u78 78),(R Z7238 u82 82),Z378⟩,⟨Z1390,(R Z5060 u78 78),Z1390,Z1390⟩,⟨(R Z2185 u108 108),(R (R Z5964 u68 68) u82 82),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3209,(R Z6739 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z684,Z4538,(R Z7508 u88 88),Z684⟩,⟨Z1617,Z5218,Z1617,Z1617⟩,⟨Z2365,Z6120,Z2365,Z2365⟩,⟨Z3327,(R Z6839 u68 68),Z3327,Z3327⟩⟩,⟨⟨Z940,Z4778,Z7644,Z940⟩,⟨Z1912,Z5460,Z1912,Z1912⟩,⟨(R u113 Z2572 113),Z6336,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3617,Z6985,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3982,Z7148,(R u1 Z213 1)⟩,⟨Z1273,(R (R Z4963 u76 76) u120 120),Z1273,Z1273⟩,⟨Z2108,(R Z5790 u102 102),Z2108,Z2108⟩,⟨(R u124 Z2992 124),Z6604,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4188 u78 78),(R Z7277 u82 82),(R u65 Z440 65)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5097 u78 78),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z6007 u68 68),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3225,(R (R Z6760 u68 68) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z735 15),Z4636,(R Z7530 u88 88),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5254,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6166,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3451,(R Z6867 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z973,(R Z4829 u102 102),Z7683,Z973⟩,⟨Z1934,(R Z5496 u120 120),Z1934,Z1934⟩,⟨(R u124 (R u116 Z2688 116) 124),(R Z6379 u88 88),(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩,⟨Z3677,Z7021,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7068 u88 88),(R u65 Z29 65)⟩,⟨(R u86 Z1057 86),(R (R Z4873 u102 102) u120 120),Z7734,(R u86 Z1057 86)⟩,⟨Z2007,(R Z5635 u120 120),Z2007,Z2007⟩,⟨(R Z2775 u22 22),Z6446,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4038 u120 120),(R (R Z7203 u82 82) u88 88),(R u86 Z285 86)⟩,⟨(R u26 Z1300 26),(R Z5007 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6694,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4360 u120 120),Z7381,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1496,(R (R Z5158 u78 78) u102 102),Z1496,Z1496⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨(R u127 Z3253 127),(R (R Z6799 u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4734 u76 76),Z7588,(R u15 Z760 15)⟩,⟨Z1791,Z5291,Z1791,Z1791⟩,⟨(R u49 Z2515 49),(R Z6200 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3510,(R Z6907 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3817,Z7100,(R u65 Z66 65)⟩,⟨Z1141,(R (R Z4906 u76 76) u78 78),Z7768,Z1141⟩,⟨Z2034,(R Z5717 u102 102),Z2034,Z2034⟩,⟨Z2863,Z6512,Z2863,Z2863⟩⟩,⟨⟨(R u79 Z346 79),(R Z4098 u76 76),(R Z7223 u82 82),(R u79 Z346 79)⟩,⟨Z1363,(R (R Z5039 u76 76) u120 120),Z1363,Z1363⟩,⟨Z2167,(R Z5857 u120 120),Z2167,Z2167⟩,⟨(R u127 Z3164 127),(R Z6724 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,Z4482,Z7485,Z618⟩,⟨(R u86 Z1535 86),(R Z5182 u78 78),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2353,Z6099,Z2353,Z2353⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6821 u68 68),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4759 u78 78) u102 102),Z7617,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5436,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2538 113),Z6242,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3575,Z6961,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3875,Z7124,(R u36 Z150 36)⟩,⟨Z1192,(R Z4930 u76 76),Z7842,Z1192⟩,⟨Z2050,Z5737,Z2050,Z2050⟩,⟨(R u113 Z2947 113),Z6563,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4153 u78 78) u102 102),(R Z7248 u82 82),(R (R Z400 u68 68) u88 88)⟩,⟨(R u26 Z1395 26),(R Z5065 u78 78),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2189,(R Z5982 u68 68),Z2189,Z2189⟩,⟨Z3213,(R Z6746 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z690,Z4552,(R Z7513 u88 88),Z690⟩,⟨Z1630,Z5236,Z1630,Z1630⟩,⟨Z2369,Z6128,Z2369,Z2369⟩,⟨Z3372,(R Z6844 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z951,Z4783,Z7650,Z951⟩,⟨(R Z1920 u102 102),(R Z5474 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2609 49),(R Z6354 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3632,Z6994,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4000,Z7156,(R u65 Z227 65)⟩,⟨(R Z1282 u90 90),(R Z4984 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2113,(R Z5796 u102 102),Z2113,Z2113⟩,⟨(R u124 Z3003 124),Z6616,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4217 u102 102),(R Z7293 u88 88),(R u65 Z449 65)⟩,⟨Z1465,(R (R Z5118 u78 78) u102 102),Z1465,Z1465⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z6025 u68 68),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3229,(R Z6766 u68 68),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z743 79),Z4652,(R Z7550 u88 88),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5261,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6174 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3456,(R Z6880 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z981,(R Z4840 u102 102),Z7689,Z981⟩,⟨Z1938,Z5505,Z1938,Z1938⟩,⟨(R u49 Z2706 49),(R Z6388 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3688,Z7036,Z3688,Z3688⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35652 ok35652)
