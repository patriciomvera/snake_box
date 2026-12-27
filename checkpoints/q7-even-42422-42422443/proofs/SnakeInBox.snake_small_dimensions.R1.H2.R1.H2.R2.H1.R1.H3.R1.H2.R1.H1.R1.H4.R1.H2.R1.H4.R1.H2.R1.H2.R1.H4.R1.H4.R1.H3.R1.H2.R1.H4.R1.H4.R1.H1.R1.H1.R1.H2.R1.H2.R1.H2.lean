import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s30732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620666875920) (lf 1062958370959097926) (lf 57349)) (node (lf 1368227) (lf 102266661453870) (lf 1368227) (lf 1368227)) (node (lf 16309182611) (lf 909832139498405930) (lf 16309182611) (lf 16309182611)) (node (lf 16980599019) (lf 7305757406889440149516) (lf 16980599019) (lf 16980599019))) (node (node (lf 11476885643) (lf 1135009371618508858) (lf 11476885643) (lf 11476885643)) (node (lf 133602945179827) (lf 1116994970222854202) (lf 133602945179827) (lf 133602945179827)) (node (lf 106390194929471084095537232) (lf 122608834805830) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249018081) (lf 846758099980615700) (lf 17249018081) (lf 17249018081))) (node (node (lf 99516339658901) (lf 16912449552) (lf 99516339658901) (lf 99516339658901)) (node (lf 136901614280857) (lf 9298167939321234718810) (lf 136901614280857) (lf 136901614280857)) (node (lf 16040960235) (lf 134153237332060) (lf 16040960235) (lf 16040960235)) (node (lf 3457327) (lf 9002812842170206535722) (lf 3457327) (lf 3457327))) (node (node (lf 12550627467) (lf 7896134288639582126104) (lf 12550627467) (lf 12550627467)) (node (lf 127007486173319) (lf 1062954524816015372) (lf 127007486173319) (lf 127007486173319)) (node (lf 13724936103172250681444) (lf 7748479262460251439112) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3318163) (lf 8707755016679445807160) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 10939990040) (lf 945870277131780176) (lf 872488965)) (node (lf 15503515783) (lf 16643981358) (lf 15503515783) (lf 15503515783)) (node (lf 135804116164807) (lf 909832140035276850) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 8560226075896518934540) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1171471) (lf 16912769148) (lf 1171471) (lf 1171471)) (node (lf 134702859460787) (lf 16912449600) (lf 134702859460787) (lf 134702859460787)) (node (lf 1925351) (lf 122609103241290) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 8707800032884510294036) (lf 3326217) (lf 3326217))) (node (node (lf 14429659287) (lf 8264843990133075312664) (lf 14429659287) (lf 14429659287)) (node (lf 138001260109979) (lf 860280996443275272) (lf 138001260109979) (lf 138001260109979)) (node (lf 1639378441600868452) (lf 7453115184498247565320) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391803) (lf 93464663097386) (lf 3391803) (lf 3391803))) (node (node (lf 85837127663781805736280076) (lf 10469359644) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772377291) (lf 1004413777510744084) (lf 15772377291) (lf 15772377291)) (node (lf 8121147507) (lf 9002947931467330224136) (lf 8121147507) (lf 8121147507)) (node (lf 3260777) (lf 8560235107285029503032) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597689991) (lf 89620667564060) (lf 127550328897624) (lf 9597689991)) (node (lf 1342130966965346314) (lf 123157382692928) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 67626206978123) (lf 846777891391242296) (lf 67626206978123) (lf 67626206978123)) (node (lf 1007727) (lf 7453232284685629177876) (lf 1007727) (lf 1007727))) (node (node (lf 10035389081661512728584) (lf 702645106632753168) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 65424767508503) (lf 119860592590926) (lf 65424767508503) (lf 65424767508503)) (node (lf 7047274567) (lf 122609505894480) (lf 7047274567) (lf 7047274567)) (node (lf 3293461) (lf 9002812839971183280166) (lf 3293461) (lf 3293461))) (node (node (lf 31338296188937) (lf 927840489486008344) (lf 31338296188937) (lf 31338296188937)) (node (lf 139100906021045) (lf 1044957718224109576) (lf 139100906021045) (lf 139100906021045)) (node (lf 62129856946281) (lf 666607517547266056) (lf 62129856946281) (lf 62129856946281)) (node (lf 3227975) (lf 9002902918560800620594) (lf 3227975) (lf 3227975))) (node (node (lf 188431) (lf 100066027552796) (lf 188431) (lf 188431)) (node (lf 43435743043599) (lf 1062954525352886292) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393785) (lf 7305577262904345001996) (lf 66528440393785) (lf 66528440393785)) (node (lf 3539313) (lf 891816086486958140) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1188963496839159814) (lf 837769597188259894) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 25841409253391) (lf 12214337590) (lf 25841409253391) (lf 25841409253391)) (node (lf 12839492374438441861148) (lf 936853738470637628) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 14161240211) (lf 12080119824) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 138553498501216) (lf 1515577) (lf 1515577)) (node (lf 66528037642343) (lf 1062964968028889170) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 7674737338654227218470) (lf 3195173) (lf 3195173))) (node (node (lf 828750302635262088) (lf 9297996766251510611992) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11806208975238779568160) (lf 1004411577950584844) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986896947) (lf 801715506637062152) (lf 7986896947) (lf 7986896947)) (node (lf 3227987) (lf 8707908135768241799218) (lf 3227987) (lf 3227987))) (node (node (lf 8191210140627507527822) (lf 10469900316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1513271053890756686) (lf 1004417077253636134) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303956283577) (lf 6789203536828359393292) (lf 141303956283577) (lf 141303956283577)) (node (lf 3391869) (lf 9002956967253887303740) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 90119) (lf 10939269136) (lf 936859779342139466) (lf 90119)) (node (lf 2392164) (lf 119858847760430) (lf 2392164) (lf 2392164)) (node (lf 16443400341) (lf 105014769680426) (lf 16443400341) (lf 16443400341)) (node (lf 16846315707) (lf 846753701934104588) (lf 16846315707) (lf 16846315707))) (node (node (lf 1155085) (lf 117658683621440) (lf 1155085) (lf 1155085)) (node (lf 133603213631667) (lf 12483166266) (lf 133603213631667) (lf 133603213631667)) (node (lf 140752589668560) (lf 1062972120894373958) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195139) (lf 7453376399873705295892) (lf 3195139) (lf 3195139))) (node (node (lf 810733705035423890) (lf 1117010363385823248) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 33539064487979) (lf 1135043453861691504) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846250187) (lf 1062977070374420584) (lf 16846250187) (lf 16846250187)) (node (lf 3195187) (lf 7674692304856976687146) (lf 3195187) (lf 3195187))) (node (node (lf 1286173) (lf 8265105198911463276568) (lf 1286173) (lf 1286173)) (node (lf 126457663250566) (lf 1099000914021089292) (lf 126457663250566) (lf 126457663250566)) (node (lf 1675407239156768868) (lf 8707709954294892953608) (lf 1675407239156768868) (lf 1675407239156768868)) (node (lf 3473761) (lf 909828285973217336) (lf 3473761) (lf 3473761)))) (node (node (node (lf 106501) (lf 89620399128600) (lf 1044949469739286608) (lf 106501)) (node (lf 1908903) (lf 1117012562409111598) (lf 1908903) (lf 1908903)) (node (lf 1108007568553853078) (lf 945860937054306354) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672121417788) (lf 1044912086343942156) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3154239499) (lf 1008923975214694486) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 981902372551442496) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925283) (lf 1062960569982378058) (lf 1925283) (lf 1925283)) (node (lf 3260685) (lf 1062930883168370708) (lf 3260685) (lf 3260685))) (node (node (lf 14429642887) (lf 98966247424024) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 891817738707189768) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2072813) (lf 630578720796672008) (lf 2072813) (lf 2072813)) (node (lf 3244349) (lf 8707908131370195288106) (lf 3244349) (lf 3244349))) (node (node (lf 6936696433977169445004) (lf 819754098697355292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1712331) (lf 1004417076045676564) (lf 1712331) (lf 1712331)) (node (lf 7986896951) (lf 1044909887320686600) (lf 7986896951) (lf 7986896951)) (node (lf 3195245) (lf 1044936275599753272) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11208351879) (lf 548910) (lf 1099005860212703320) (lf 11208351879)) (node (lf 129205167022219) (lf 13825900622) (lf 129205167022219) (lf 129205167022219)) (node (lf 104576584825608357357895706) (lf 945860937456959544) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 8707610881700160389140) (lf 2105595) (lf 2105595))) (node (node (lf 3422724115) (lf 10200743952) (lf 3422724115) (lf 3422724115)) (node (lf 65424633159703) (lf 138552290541646) (lf 65424633159703) (lf 65424633159703)) (node (lf 6912794663) (lf 1062963868517261392) (lf 6912794663) (lf 6912794663)) (node (lf 3244315) (lf 828753596807315494) (lf 3244315) (lf 3244315))) (node (node (lf 84628054252196339615170568) (lf 98966247964696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685058205) (lf 666609717040283660) (lf 12685058205) (lf 12685058205)) (node (lf 111225898279995991999184976) (lf 9002677715489687502856) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3162443) (lf 936846584934170674) (lf 3162443) (lf 3162443))) (node (node (lf 1319055) (lf 8264979100320919928860) (lf 1319055) (lf 1319055)) (node (lf 131405666967751) (lf 1099000914557960212) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528306077785) (lf 666609716570521612) (lf 66528306077785) (lf 66528306077785)) (node (lf 3277173) (lf 909830484996472892) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1138699) (lf 981884785264377910) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852366) (lf 1135007169977516086) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 794719) (lf 105015977639996) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 7674674278363839266836) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944596496403) (lf 1116992771199516688) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 8043744299713359953998) (lf 66524816023577) (lf 66524816023577)) (node (lf 1621357445551800420) (lf 14966030424) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3326245) (lf 936839987864404006) (lf 3326245) (lf 3326245))) (node (node (lf 6107144219) (lf 981868287690801176) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 936825694683004940) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577896691) (lf 6936804508817045258248) (lf 16577896691) (lf 16577896691)) (node (lf 3424599) (lf 7453331383668640809016) (lf 3424599) (lf 3424599))) (node (node (lf 4362346525) (lf 8043708243428550230044) (lf 4362346525) (lf 4362346525)) (node (lf 63228026216531) (lf 122606687289382) (lf 63228026216531) (lf 63228026216531)) (node (lf 1121531563521933496) (lf 8707664920497642422284) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 3383707) (lf 1098981670956761148) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 9518817189505810874372) (lf 119857706909712) (lf 1044946171204403274) (lf 9518817189505810874372)) (node (lf 1368103) (lf 12482723886) (lf 1368103) (lf 1368103)) (node (lf 48934106587207) (lf 1044957720505810986) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 7674737324360576057356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1206973497100812292) (lf 136350381572160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8929061901273753084066) (lf 9298167921729048674362) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1153045214564843680) (lf 1004417079669555274) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3293443) (lf 909808494495481876) (lf 3293443) (lf 3293443))) (node (node (lf 3691192343) (lf 810733705034432536) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949035) (lf 12818571352) (lf 67623924949035) (lf 67623924949035)) (node (lf 1941613) (lf 1099008059235991647) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 909820589123387434) (lf 3424567) (lf 3424567))) (node (node (lf 51129505521685) (lf 9150566928849641881624) (lf 51129505521685) (lf 51129505521685)) (node (lf 12175328519692063694914) (lf 1004396185324437524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980549875) (lf 909801897694150664) (lf 16980549875) (lf 16980549875)) (node (lf 3162467) (lf 7748569360841078079544) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1543577607) (lf 98966516031516) (lf 1062963868517236816) (lf 1543577607)) (node (lf 1908921) (lf 1008906384169500726) (lf 1908921) (lf 1908921)) (node (lf 66526426882073) (lf 105015306584114) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975724) (lf 1062926485121892364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 13892706439) (lf 1117012565295038554) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319124) (lf 1135026961187029056) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7852597349) (lf 1099000918181838922) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 1098959680724238356) (lf 3408145) (lf 3408145))) (node (node (lf 31337759301653) (lf 963853888912736280) (lf 31337759301653) (lf 31337759301653)) (node (lf 68723839311931) (lf 936853734980976648) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211023) (lf 6124985639985762959368) (lf 7584211023) (lf 7584211023)) (node (lf 3408193) (lf 828760193877082162) (lf 3408193) (lf 3408193))) (node (node (lf 846763051944411276) (lf 927840489754443804) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1663117) (lf 105013293285396) (lf 1663117) (lf 1663117)) (node (lf 16712130775) (lf 1062924286098636808) (lf 16712130775) (lf 16712130775)) (node (lf 3342701) (lf 1062950674377703480) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13356032135) (lf 1474723) (lf 1099008059235991644) (lf 13356032135)) (node (lf 1941675) (lf 1474672) (lf 1941675) (lf 1941675)) (node (lf 1126021967331803290) (lf 101161244287032) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2105535) (lf 7453250299084138692628) (lf 2105535) (lf 2105535))) (node (node (lf 5570453523) (lf 1134990677302771728) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 136353804124246) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257831) (lf 1099000918584492112) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 7305757421183091310630) (lf 3522845) (lf 3522845))) (node (node (lf 88520954912905) (lf 7600878297068635340824) (lf 88520954912905) (lf 88520954912905)) (node (lf 1135011022429913244) (lf 860280996711710732) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 13577380161132323209296) (lf 7453250292487068925960) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293515) (lf 945853784188928050) (lf 3293515) (lf 3293515))) (node (node (lf 1269903) (lf 981870486714056732) (lf 1269903) (lf 1269903)) (node (lf 8781650092566125297806) (lf 860288695038050342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926621024313) (lf 9002677717688710758412) (lf 70926621024313) (lf 70926621024313)) (node (lf 3375481) (lf 936852082492309564) (lf 3375481) (lf 3375481)))) (node (node (node (lf 5033271307) (lf 102265520652346) (lf 5033271307) (lf 5033271307)) (node (lf 63225878470707) (lf 136351656640566) (lf 63225878470707) (lf 63225878470707)) (node (lf 1843423) (lf 1044957721713770556) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 8560117993903508357140) (lf 8658034801) (lf 8658034801))) (node (node (lf 1243008891927830546) (lf 123151745286160) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12416639157) (lf 8265123247394833252438) (lf 12416639157) (lf 12416639157)) (node (lf 16712016103) (lf 129757338239064) (lf 16712016103) (lf 16712016103)) (node (lf 3309863) (lf 9002947947960004640806) (lf 3309863) (lf 3309863))) (node (node (lf 6107389979) (lf 1134990677303099416) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1004418175020449804) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 7748461248061741924360) (lf 16577880243) (lf 16577880243)) (node (lf 3277145) (lf 846777891189915704) (lf 3277145) (lf 3277145))) (node (node (lf 6509830169) (lf 9298122869240100470812) (lf 6509830169) (lf 6509830169)) (node (lf 12470404365078690807826) (lf 1044957720237375526) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615731) (lf 7453313345080875483148) (lf 8389615731) (lf 8389615731)) (node (lf 3539327) (lf 8707908141265799938108) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 138549404860432) (lf 8707908148962381332554) (lf 1204363)) (node (lf 1324114368627269638) (lf 14362001454) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 48934106488855) (lf 1004403883919212594) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727732019293) (lf 909804096448970764) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10537246859) (lf 15033720928) (lf 10537246859) (lf 10537246859)) (node (lf 103916265447603) (lf 14630469696) (lf 103916265447603) (lf 103916265447603)) (node (lf 876647) (lf 111063492919370) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 9002920916466635718676) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 85772107743256) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 860268901815189512) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 13429788193594314408036) (lf 6567671468958578475016) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211577) (lf 936842186887659562) (lf 3211577) (lf 3211577))) (node (node (lf 51131384569877) (lf 1116976278525575192) (lf 51131384569877) (lf 51131384569877)) (node (lf 99740291233317385788735498) (lf 891817739512496148) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712114357) (lf 936823495189987336) (lf 16712114357) (lf 16712114357)) (node (lf 3309923) (lf 8707800052675719594040) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 9003074071839315427408) (lf 4764852231)) (node (lf 1400875) (lf 12483723322) (lf 1400875) (lf 1400875)) (node (lf 1549304248956297240) (lf 1062972119552196658) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1139548161054703804) (lf 9003074034455920082956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 18143082815497) (lf 1135030262339436640) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796967) (lf 136347495825472) (lf 31339772796967) (lf 31339772796967)) (node (lf 958565) (lf 114355115524159) (lf 958565) (lf 958565)) (node (lf 3178773) (lf 6936741474914936373286) (lf 3178773) (lf 3178773))) (node (node (lf 18143619751945) (lf 819754098428919832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1423205656064114716) (lf 122604674023432) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119)) (node (lf 3522881) (lf 8560136024794692288562) (lf 3522881) (lf 3522881))) (node (node (lf 270351) (lf 98966516400156) (lf 270351) (lf 270351)) (node (lf 129756332376204) (lf 81370236551188) (lf 129756332376204) (lf 129756332376204)) (node (lf 16577781975) (lf 9003074032256896827400) (lf 16577781975) (lf 16577781975)) (node (lf 3441009) (lf 9003074058645175894072) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13745036271621) (lf 119858848358490) (lf 13745036271621) (lf 13745036271621)) (node (lf 1941693) (lf 1135024765922148438) (lf 1941693) (lf 1941693)) (node (lf 68725718605853) (lf 1044957721445335096) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 7674647256766074994708) (lf 2056383) (lf 2056383))) (node (node (lf 14161191059) (lf 1008892084880637968) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 136354072559706) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577781927) (lf 115455097012306) (lf 16577781927) (lf 16577781927)) (node (lf 3473695) (lf 846767995585265702) (lf 3473695) (lf 3473695))) (node (node (lf 720660063086346376) (lf 9297978751853001097240) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 516151) (lf 860288693293219852) (lf 516151) (lf 516151)) (node (lf 8255348851) (lf 8707628889501600137224) (lf 8255348851) (lf 8255348851)) (node (lf 3539279) (lf 1062947375842787378) (lf 3539279) (lf 3539279))) (node (node (lf 1564823) (lf 113260167282716) (lf 1564823) (lf 1564823)) (node (lf 62128917192783) (lf 1004411579695415334) (lf 62128917192783) (lf 62128917192783)) (node (lf 113643749955258445145505848) (lf 747674510131773452) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 3539321) (lf 9002947960054632546364) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10403029131) (lf 981886984287633466) (lf 10403029131) (lf 10403029131)) (node (lf 1378164161762451474) (lf 1116992771199991862) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1843297) (lf 936857586962661446) (lf 1843297) (lf 1843297)) (node (lf 8657969217) (lf 7453331363877431509012) (lf 8657969217) (lf 8657969217))) (node (node (lf 99516071190675) (lf 14630469648) (lf 99516071190675) (lf 99516071190675)) (node (lf 16711622839) (lf 1008923971792142422) (lf 16711622839) (lf 16711622839)) (node (lf 8255283307) (lf 127558314950748) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 1062940778773053478) (lf 3309867) (lf 3309867))) (node (node (lf 12550643867) (lf 123155503644696) (lf 12550643867) (lf 12550643867)) (node (lf 12027736546106338197510) (lf 76972190040076) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224480056519836713138) (lf 8707691939896383438856) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3244381) (lf 7453376419664914595896) (lf 3244381) (lf 3244381))) (node (node (lf 10805813401) (lf 1008892085954936860) (lf 10805813401) (lf 10805813401)) (node (lf 16309215443) (lf 1099000915765919782) (lf 16309215443) (lf 16309215443)) (node (lf 8255332411) (lf 828739303424589836) (lf 8255332411) (lf 8255332411)) (node (lf 123156241842243) (lf 936857580318883910) (lf 123156241842243) (lf 123156241842243)))))) (node (node (node (node (node (lf 90117) (lf 12080930832) (lf 8707908146763358076998) (lf 90117)) (node (lf 1400995) (lf 12080119854) (lf 1400995) (lf 1400995)) (node (lf 1089990970954113170) (lf 936853737262678058) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16980599003) (lf 7674692288364302270476) (lf 16980599003) (lf 16980599003))) (node (node (lf 13624369291) (lf 1335360) (lf 13624369291) (lf 13624369291)) (node (lf 102816485367955) (lf 1135009369000771642) (lf 102816485367955) (lf 102816485367955)) (node (lf 106390194929471084095537184) (lf 1044943978019749958) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 141304157634784) (lf 8560136008302017871892) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10537345173) (lf 963883575726948368) (lf 10537345173) (lf 10537345173)) (node (lf 16711622809) (lf 9298276025712291807322) (lf 16711622809) (lf 16711622809)) (node (lf 16846266603) (lf 134148203995228) (lf 16846266603) (lf 16846266603)) (node (lf 3506479) (lf 6936804527508742930474) (lf 3506479) (lf 3506479))) (node (node (lf 14698111115) (lf 9150512885654113337368) (lf 14698111115) (lf 14698111115)) (node (lf 127008023044231) (lf 1062926485121916940) (lf 127008023044231) (lf 127008023044231)) (node (lf 1675407239156768882) (lf 846751502642413576) (lf 1675407239156768882) (lf 1675407239156768882)) (node (lf 3375457) (lf 7674755362948341383224) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1409359877) (lf 963859940656201752) (lf 8560235120479169036368) (lf 1409359877)) (node (lf 1035927981061849222) (lf 16912449582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1108007568553951430) (lf 1004413779524010034) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329235005) (lf 8707800028486463782924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1140973575) (lf 16912449603) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 963883575726948416) (lf 134702322573461) (lf 134702322573461)) (node (lf 1990887) (lf 1044946177043005514) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 9002947938064399990804) (lf 3178765) (lf 3178765))) (node (node (lf 12282159251) (lf 702645112269930520) (lf 12282159251) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 860285394489851912) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980484331) (lf 7674476113383164837896) (lf 16980484331) (lf 16980484331)) (node (lf 3473723) (lf 1044928579018358826) (lf 3473723) (lf 3473723))) (node (node (lf 85837127663780156267462668) (lf 981870486713909276) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14698504331) (lf 936830091722743828) (lf 14698504331) (lf 14698504331)) (node (lf 8121147479) (lf 945830694713180168) (lf 8121147479) (lf 8121147479)) (node (lf 3309929) (lf 8707809059874974351416) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10134560903) (lf 1116982328255512604) (lf 129749620588632) (lf 10134560903)) (node (lf 12550758539) (lf 12080513088) (lf 12550758539) (lf 12550758539)) (node (lf 51133398212635) (lf 1004411580903374904) (lf 51133398212635) (lf 51133398212635)) (node (lf 974959) (lf 7674593213570546450452) (lf 974959) (lf 974959))) (node (node (lf 1204243) (lf 98966247243792) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 123159127523406) (lf 30239992635415) (lf 30239992635415)) (node (lf 7047274535) (lf 1044949475577888848) (lf 7047274535) (lf 7047274535)) (node (lf 3326229) (lf 6936804525309719674918) (lf 3326229) (lf 3326229))) (node (node (lf 48930482233353) (lf 963869286505037848) (lf 48930482233353) (lf 48930482233353)) (node (lf 12685107357) (lf 1062954524547579912) (lf 12685107357) (lf 12685107357)) (node (lf 62129856946257) (lf 666607517815701512) (lf 62129856946257) (lf 62129856946257)) (node (lf 3260743) (lf 8560199075189475590194) (lf 3260743) (lf 3260743))) (node (node (lf 86441664369572614215221262) (lf 9150404801462079504412) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 100949364644900102929465358) (lf 1062930883168428052) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 66528440295513) (lf 7453151215494289850380) (lf 66528440295513) (lf 66528440295513)) (node (lf 3178869) (lf 8707755018878469062716) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1188963496839159812) (lf 100066497396790) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 61026049810471) (lf 927841584031465526) (lf 61026049810471) (lf 61026049810471)) (node (lf 1567320846287716380) (lf 936852082962071612) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958079) (lf 6936804515414115024916) (lf 1958079) (lf 1958079))) (node (node (lf 14161436819) (lf 1474576) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 16643981424) (lf 35737953558553) (lf 35737953558553)) (node (lf 66528037642341) (lf 1062972121699680338) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 891803991590617126) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 10201071640) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601592) (lf 909832137485139980) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255332435) (lf 8560090965708674318344) (lf 8255332435) (lf 8255332435)) (node (lf 3277139) (lf 9003056040948131495986) (lf 3277139) (lf 3277139))) (node (node (lf 1318945) (lf 136349911810076) (lf 1318945) (lf 1318945)) (node (lf 15101206735) (lf 945860936248999974) (lf 15101206735) (lf 15101206735)) (node (lf 1153058410315284712) (lf 6936777489418304241676) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 3416479) (lf 103360267747388) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155655) (lf 1335312) (lf 9002947967751213940810) (lf 155655)) (node (lf 19596607492) (lf 138550545711150) (lf 19596607492) (lf 19596607492)) (node (lf 2007189) (lf 122606955724842) (lf 2007189) (lf 2007189)) (node (lf 16846250203) (lf 8560136003903971360780) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944059559947) (lf 119857706909760) (lf 15944059559947) (lf 15944059559947)) (node (lf 133602945163411) (lf 136351925076026) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709957996704) (lf 1099000917913403462) (lf 123709957996704) (lf 123709957996704)) (node (lf 3219847) (lf 891794096254402580) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 1117015860944044048) (lf 1237015) (lf 1237015)) (node (lf 33539064422427) (lf 122606687084582) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846250155) (lf 1099005865245966440) (lf 16846250155) (lf 16846250155)) (node (lf 3227955) (lf 8560136020396645777450) (lf 3227955) (lf 3227955))) (node (node (lf 15944730714125) (lf 963853890657894424) (lf 15944730714125) (lf 15944730714125)) (node (lf 126458200121478) (lf 860278798225293332) (lf 126458200121478) (lf 126458200121478)) (node (lf 139104933028083) (lf 9002857859474782650376) (lf 139104933028083) (lf 139104933028083)) (node (lf 3490145) (lf 8560199078488010473528) (lf 3490145) (lf 3490145)))) (node (node (node (lf 172037) (lf 1116982327987077144) (lf 1062963868517204048) (lf 172037)) (node (lf 12416508041) (lf 1135030259721961518) (lf 12416508041) (lf 12416508041)) (node (lf 9076798001593970114710) (lf 1004418177570586674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 1062926485121859596) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3154239495) (lf 117658683834454) (lf 3154239495) (lf 3154239495)) (node (lf 134702859460757) (lf 1008923970718318656) (lf 134702859460757) (lf 134702859460757)) (node (lf 1990819) (lf 1062972121162809418) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 1098959680724205588) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 83567179055128) (lf 14429905047) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 1004411577682149384) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1957999) (lf 8559919828922833928200) (lf 1957999) (lf 1957999)) (node (lf 3277117) (lf 9003074050948594499626) (lf 3277117) (lf 3277117))) (node (node (lf 720662262378037388) (lf 837768497206870044) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15906513099) (lf 945860935041040404) (lf 15906513099) (lf 15906513099)) (node (lf 7986667575) (lf 1062924286098604040) (lf 7986667575) (lf 7986667575)) (node (lf 3244397) (lf 1062950674377670712) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13355835527) (lf 100067639058486) (lf 1099008059235991640) (lf 13355835527)) (node (lf 1053944578863022218) (lf 14362771542) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1126021967331868874) (lf 1004418177973239864) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105591) (lf 9002758786880050085908) (lf 2105591) (lf 2105591))) (node (node (lf 5570207763) (lf 963853888912556048) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730989123407855638) (lf 119861129461846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16040927463) (lf 1062972121565462608) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 828753597075750950) (lf 3391773) (lf 3391773))) (node (node (lf 84628054252200188107210760) (lf 1116991673835913240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091061) (lf 1004384090159480844) (lf 16980091061) (lf 16980091061)) (node (lf 13577380161132323242088) (lf 7674593206973476683784) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195211) (lf 936846585202606130) (lf 3195211) (lf 3195211))) (node (node (lf 1564833) (lf 9150422815860589019164) (lf 1564833) (lf 1564833)) (node (lf 131405532717255) (lf 860280998456541222) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528306077753) (lf 666609716838957068) (lf 66528306077753) (lf 66528306077753)) (node (lf 3309941) (lf 8560199080687033729084) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1006739467) (lf 1008906383028650038) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 119858981978166) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 778331) (lf 122608163684412) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 7748461254658811691028) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944596496389) (lf 12482723856) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405189058262908952) (lf 8265105228598277226574) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1621361843598311524) (lf 127556167467096) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162407) (lf 936839988132839462) (lf 3162407) (lf 3162407))) (node (node (lf 3959644179) (lf 1008889885857677336) (lf 3959644179) (lf 3959644179)) (node (lf 581699) (lf 1004417075508805644) (lf 581699) (lf 581699)) (node (lf 16846332147) (lf 7305739390291907379208) (lf 16846332147) (lf 16846332147)) (node (lf 3490135) (lf 7674692312553558081592) (lf 3490135) (lf 3490135))) (node (node (lf 6509830173) (lf 8043744272225569259548) (lf 6509830173) (lf 6509830173)) (node (lf 50033618214931) (lf 105014501277734) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315186360) (lf 9002812825677532119052) (lf 1153058410315186360) (lf 1153058410315186360)) (node (lf 3408255) (lf 1044938474623041596) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138823) (lf 123156241842192) (lf 1062960569982320714) (lf 1138823)) (node (lf 30239724199943) (lf 524334) (lf 30239724199943) (lf 30239724199943)) (node (lf 65426915254355) (lf 1062954526829281322) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072701) (lf 891789697939456012) (lf 2072701) (lf 2072701))) (node (node (lf 1206980094371930122) (lf 138549404860480) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 8929043885775664726162) (lf 9298276008120105762874) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 843877) (lf 945866978798223434) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 909808494763917332) (lf 3318163) (lf 3318163))) (node (node (lf 5838675991) (lf 6715317487938654404632) (lf 5838675991) (lf 5838675991)) (node (lf 67623924949019) (lf 14966030399) (lf 67623924949019) (lf 67623924949019)) (node (lf 68727060930667) (lf 1099008066416705644) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506487) (lf 8560199070791429079082) (lf 3506487) (lf 3506487))) (node (node (lf 51129505521677) (lf 9298140881439586730008) (lf 51129505521677) (lf 51129505521677)) (node (lf 12175256455500754599946) (lf 801722103908155412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16443662517) (lf 8707773004689676255240) (lf 16443662517) (lf 16443662517)) (node (lf 3195235) (lf 936849883469054008) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617319431) (lf 819744752848519196) (lf 1098992666073071696) (lf 2617319431)) (node (lf 1908873) (lf 100067638640694) (lf 1908873) (lf 1908873)) (node (lf 66526963769369) (lf 122607492628530) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345131196) (lf 1098955282677727244) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 113259295359110) (lf 1135026963804553306) (lf 113259295359110) (lf 113259295359110)) (node (lf 1098981675319574676) (lf 123152819290176) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 860261) (lf 945870283775557712) (lf 860261) (lf 860261)) (node (lf 3457297) (lf 8707908119275567382548) (lf 3457297) (lf 3457297))) (node (node (lf 48929945346069) (lf 1008889885857529880) (lf 48929945346069) (lf 48929945346069)) (node (lf 68723570860061) (lf 945860934235734024) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584210991) (lf 6272559592575707807752) (lf 7584210991) (lf 7584210991)) (node (lf 3440961) (lf 9002839868166017318962) (lf 3440961) (lf 3440961))) (node (node (lf 846764701413179532) (lf 963869286773473308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1941713) (lf 81370236518420) (lf 1941713) (lf 1941713)) (node (lf 16712130743) (lf 1098953083654471688) (lf 16712130743) (lf 16712130743)) (node (lf 3285391) (lf 1098979471933538360) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7305658333200028598407) (lf 1474627) (lf 9003074085033454960744) (lf 7305658333200028598407)) (node (lf 15906349227) (lf 16644472952) (lf 15906349227) (lf 15906349227)) (node (lf 9224371956382669815962) (lf 105015709237304) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 765693306419363860) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 98966515712016) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 138552827412566) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911047) (lf 115461539430482) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 7453331373773036159014) (lf 3359007) (lf 3359007))) (node (node (lf 101715631349909) (lf 8043600154838469885976) (lf 101715631349909) (lf 101715631349909)) (node (lf 1564735) (lf 765688908842614796) (lf 1564735) (lf 1564735)) (node (lf 13577380161132188991568) (lf 7674611221371986198536) (lf 13577380161132188991568) (lf 13577380161132188991568)) (node (lf 3342667) (lf 9002956961756329164850) (lf 3342667) (lf 3342667))) (node (node (lf 1564827) (lf 1008892084880932892) (lf 1564827) (lf 1564827)) (node (lf 8781650092566125265038) (lf 1004403883113906214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66527500640313) (lf 6789149493632830849036) (lf 66527500640313) (lf 66527500640313)) (node (lf 3424633) (lf 936852082760745020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2885902347) (lf 12483584058) (lf 2885902347) (lf 2885902347)) (node (lf 63225878437907) (lf 138550679928886) (lf 63225878437907) (lf 63225878437907)) (node (lf 1827035) (lf 1099000917242314812) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 8707691946493453205524) (lf 8658034785) (lf 8658034785))) (node (node (lf 1243006692703223812) (lf 136347495432208) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 101717107974297) (lf 981902374027870294) (lf 101717107974297) (lf 101717107974297)) (node (lf 16644907238) (lf 134153237332056) (lf 16644907238) (lf 16644907238)) (node (lf 3326247) (lf 91265639841830) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957988797898440714) (lf 113259898847256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 56630687948871) (lf 105012756414476) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846315731) (lf 828737104132898824) (lf 16846315731) (lf 16846315731)) (node (lf 3391835) (lf 8560136028093227171896) (lf 3391835) (lf 3391835))) (node (node (lf 4362346513) (lf 8265123215508996046876) (lf 4362346513) (lf 4362346513)) (node (lf 12470512451469747699730) (lf 1062954526560845862) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615723) (lf 7674674273965792755724) (lf 8389615723) (lf 8389615723)) (node (lf 10939293712) (lf 9003056046445689634876) (lf 10939293712) (lf 10939293712))))) (node (node (node (node (lf 1335435) (lf 819744752580083736) (lf 9003056054142271029322) (lf 1335435)) (node (lf 1324114369164140550) (lf 14630469678) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 103366625961301253300994070) (lf 860290894866645042) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 70926889558125) (lf 7748569336651822268428) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537246859) (lf 1335408) (lf 10537246859) (lf 10537246859)) (node (lf 101716973740181) (lf 15033172032) (lf 101716973740181) (lf 101716973740181)) (node (lf 942183) (lf 122609103208522) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 936830092259754004) (lf 3227913) (lf 3227913))) (node (node (lf 10268893331) (lf 7600761203478323494936) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 1004384089891045384) (lf 103916399648939) (lf 103916399648939)) (node (lf 1639371844329750628) (lf 6789032397843495747592) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277113) (lf 936842187156095018) (lf 3277113) (lf 3277113))) (node (node (lf 51131384569869) (lf 1134990677303492632) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698537163) (lf 1004411578487455764) (lf 14698537163) (lf 14698537163)) (node (lf 16980549813) (lf 936823495458422792) (lf 16980549813) (lf 16980549813)) (node (lf 3342691) (lf 9002947957855609290808) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2617434119) (lf 927831143905607708) (lf 1098993765584666706) (lf 2617434119)) (node (lf 32438747488267) (lf 1135009372759359546) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 1098976173398417458) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204256956) (lf 6567788569145960087572) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 44531361882121) (lf 136350381572208) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772796951) (lf 138546787516480) (lf 31339772796951) (lf 31339772796951)) (node (lf 1892455) (lf 122609505861712) (lf 1892455) (lf 1892455)) (node (lf 3195157) (lf 6936777503711955402790) (lf 3195157) (lf 3195157))) (node (node (lf 31337759285257) (lf 837768496938434584) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423205656265465884) (lf 105012488011784) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040943823) (lf 7305577260705321746440) (lf 16040943823) (lf 16040943823)) (node (lf 3547567) (lf 8707709977384637136946) (lf 3547567) (lf 3547567))) (node (node (lf 221207) (lf 1135006072613863452) (lf 221207) (lf 221207)) (node (lf 1695823) (lf 122605479362580) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943)) (node (lf 3457393) (lf 7453376421863937851452) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9739988966106397196292) (lf 123157383241824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1941645) (lf 1008926175378800730) (lf 1941645) (lf 1941645)) (node (lf 68725987057693) (lf 1062954527768805432) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023663) (lf 801722103438393364) (lf 2023663) (lf 2023663))) (node (node (lf 12013723795) (lf 1116978477548142608) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 138553095848026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15503777959) (lf 122609640112210) (lf 15503777959) (lf 15503777959)) (node (lf 3490079) (lf 8560136018197622521894) (lf 3490079) (lf 3490079))) (node (node (lf 828750302635278484) (lf 837753097870065688) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 516143) (lf 1004403881369075724) (lf 516143) (lf 516143)) (node (lf 7852679251) (lf 6936777487219280986120) (lf 7852679251) (lf 7852679251)) (node (lf 3178833) (lf 1098976173398622258) (lf 3178833) (lf 3178833))) (node (node (lf 1826967) (lf 117658213859356) (lf 1826967) (lf 1826967)) (node (lf 53331750412305) (lf 909832139229970470) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905775554793) (lf 8707610877302113878028) (lf 136905775554793) (lf 136905775554793)) (node (lf 3187075) (lf 945859281747066940) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13624254603) (lf 1008908582051905594) (lf 13624254603) (lf 13624254603)) (node (lf 1378164162030886930) (lf 9298276005921082507318) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 53332555800657) (lf 1004418178912763974) (lf 53332555800657) (lf 53332555800657)) (node (lf 8657838145) (lf 7674692292762348781588) (lf 8657838145) (lf 8657838145))) (node (node (lf 10268876947) (lf 15033171984) (lf 10268876947) (lf 10268876947)) (node (lf 136901614297241) (lf 9298167937122211463254) (lf 136901614297241) (lf 136901614297241)) (node (lf 7315742795) (lf 129755190755420) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 1098969576328888358) (lf 3326251) (lf 3326251))) (node (node (lf 14698127515) (lf 10201464856) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504384708614) (lf 122604942491660) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007157) (lf 9002839845076273135624) (lf 2007157) (lf 2007157)) (node (lf 3277149) (lf 7674737348549831868472) (lf 3277149) (lf 3277149))) (node (node (lf 15100813469) (lf 9150593952646429409308) (lf 15100813469) (lf 15100813469)) (node (lf 14430134419) (lf 860288695306485802) (lf 14430134419) (lf 14430134419)) (node (lf 8255266875) (lf 8560117989505461846028) (lf 8255266875) (lf 8255266875)) (node (lf 10939662403) (lf 9002947965552190685254) (lf 10939662403) (lf 10939662403)))))) (node (node (node (node (node (lf 155653) (lf 100066497314832) (lf 9003074066341757288518) (lf 155653)) (node (lf 1466531) (lf 1474606) (lf 1466531) (lf 1466531)) (node (lf 2007251) (lf 936842187357421610) (lf 2007251) (lf 2007251)) (node (lf 16980598971) (lf 7748479264659274694668) (lf 16980598971) (lf 16980598971))) (node (node (lf 13624500363) (lf 548928) (lf 13624500363) (lf 13624500363)) (node (lf 133603213615283) (lf 119859250413626) (lf 133603213615283) (lf 133603213615283)) (node (lf 106390194929471084095471648) (lf 1044957722384859206) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 8707709960891962720276) (lf 3162371) (lf 3162371))) (node (node (lf 12147957909) (lf 1008923970718318608) (lf 12147957909) (lf 12147957909)) (node (lf 1116994424628740248) (lf 1117015860944175200) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 16040943819) (lf 134155384815708) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 7453313361573549899818) (lf 3522863) (lf 3522863))) (node (node (lf 14698373275) (lf 9298086838244058185752) (lf 14698373275) (lf 14698373275)) (node (lf 126458200178887) (lf 1098983321835044876) (lf 126458200178887) (lf 126458200178887)) (node (lf 1675405039932162148) (lf 846751502910849032) (lf 1675405039932162148) (lf 1675405039932162148)) (node (lf 3408225) (lf 7748542339243313807416) (lf 3408225) (lf 3408225)))) (node (node (node (lf 73733) (lf 981874339165716504) (lf 9002956978249003581520) (lf 73733)) (node (lf 1515687) (lf 981897974504865838) (lf 1515687) (lf 1515687)) (node (lf 999917328870719638) (lf 936853737799548978) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68726792364093) (lf 9002947933666353479692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3154255887) (lf 113260637323342) (lf 3154255887) (lf 3154255887)) (node (lf 103916265447573) (lf 1117005965339246656) (lf 103916265447573) (lf 103916265447573)) (node (lf 1892515) (lf 1044957722653294666) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 81370035191828) (lf 3195149) (lf 3195149))) (node (node (lf 14429642899) (lf 9150287705672744402968) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 860288693024784392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980484331) (lf 7748263089678137262088) (lf 16980484331) (lf 16980484331)) (node (lf 3506491) (lf 1062942977796276266) (lf 3506491) (lf 3506491))) (node (node (lf 85837127663781805736230924) (lf 1008892084880785436) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 936853735786283028) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447)) (node (lf 3342697) (lf 9002956965054864048184) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208302727) (lf 1134996726765027356) (lf 134148203970648) (lf 11208302727)) (node (lf 15772115115) (lf 136351522422848) (lf 15772115115) (lf 15772115115)) (node (lf 67626072694811) (lf 936853738202202168) (lf 67626072694811) (lf 67626072694811)) (node (lf 909407) (lf 747678907909849108) (lf 909407) (lf 909407))) (node (node (lf 1543675923) (lf 819738698689216528) (lf 1543675923) (lf 1543675923)) (node (lf 65424633258023) (lf 13825343566) (lf 65424633258023) (lf 65424633258023)) (node (lf 7986798663) (lf 1044957723055947856) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 7453313359374526644262) (lf 3424537) (lf 3424537))) (node (node (lf 48932092846089) (lf 981883685014552600) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091067) (lf 1098983321566609416) (lf 16980091067) (lf 16980091067)) (node (lf 70926084186217) (lf 8559955857719852957704) (lf 70926084186217) (lf 70926084186217)) (node (lf 3293511) (lf 9002920932959310135346) (lf 3293511) (lf 3293511))) (node (node (lf 1319067) (lf 837755296893321244) (lf 1319067) (lf 1319067)) (node (lf 100949364644900102929432590) (lf 1062972117538930708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528440295481) (lf 7674512144379207122956) (lf 66528440295481) (lf 66528440295481)) (node (lf 3195253) (lf 7674755365147364638780) (lf 3195253) (lf 3195253)))) (node (node (node (lf 10268778631) (lf 12215148598) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810447) (lf 1008906378532094006) (lf 61026049810447) (lf 61026049810447)) (node (lf 1567320846489067548) (lf 1004417078730031164) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9445859000902036996286) (lf 7305739396888977145876) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 7748434236364146507923) (lf 100059853537296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023607) (lf 16912449648) (lf 66524816023607) (lf 66524816023607)) (node (lf 13282196226605860044900) (lf 1099000918718709842) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260709) (lf 9002920926362240368678) (lf 3260709) (lf 3260709))) (node (node (lf 1946378259) (lf 927825091357048856) (lf 1946378259) (lf 1946378259)) (node (lf 96718788228421268288241696) (lf 909804096918732812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255332403) (lf 8707664918298619166728) (lf 8255332403) (lf 8255332403)) (node (lf 3293523) (lf 9003074055346641010738) (lf 3293523) (lf 3293523))) (node (node (lf 2214830105) (lf 138548935098396) (lf 2214830105) (lf 2214830105)) (node (lf 15034097870) (lf 1004418176765280294) (lf 15034097870) (lf 15034097870)) (node (lf 9445854497302812360888) (lf 7674647252368028483596) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 3539325) (lf 1044938474623008828) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548871) (lf 113260637044752) (lf 9002956974950468698186) (lf 548871)) (node (lf 19596607492) (lf 100059853537326) (lf 19596607492) (lf 19596607492)) (node (lf 16376283284) (lf 122606955757610) (lf 16376283284) (lf 16376283284)) (node (lf 16846250171) (lf 8707709956493916209164) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944059559941) (lf 123156241842240) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213598867) (lf 138550948364346) (lf 133603213598867) (lf 133603213598867)) (node (lf 140752589668512) (lf 936859785985917002) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 8707754996888236507156) (lf 3227907) (lf 3227907))) (node (node (lf 1677910035) (lf 136347495825424) (lf 1677910035) (lf 1677910035)) (node (lf 67624059232299) (lf 114362027860048) (lf 67624059232299) (lf 67624059232299)) (node (lf 15772246187) (lf 1099005867393450088) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 7453376411968333201450) (lf 3309875) (lf 3309875))) (node (node (lf 51131384569883) (lf 9298122867041077215256) (lf 51131384569883) (lf 51131384569883)) (node (lf 1035945575865442438) (lf 1004393986301149204) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16712114419) (lf 7674737322161552801800) (lf 16712114419) (lf 16712114419)) (node (lf 3514795) (lf 8707773031077955321912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1105927) (lf 1134996726496591896) (lf 1098992666073038928) (lf 1105927)) (node (lf 15637733513) (lf 100067638247478) (lf 15637733513) (lf 15637733513)) (node (lf 66526963769431) (lf 105015306551346) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224719037) (lf 1098955282677694476) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 5301985295) (lf 1117010366271782998) (lf 5301985295) (lf 5301985295)) (node (lf 846777897163571348) (lf 117655261069376) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 133056612319394) (lf 1098989372571549770) (lf 133056612319394) (lf 133056612319394)) (node (lf 3326221) (lf 1044916484390486036) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 10200924184) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 909832137216704520) (lf 1548349) (lf 1548349)) (node (lf 7584211051) (lf 8707493781512778776584) (lf 7584211051) (lf 7584211051)) (node (lf 3350935) (lf 6936804531906789441586) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413228692) (lf 98966516006940) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 14027415693) (lf 945837291984273428) (lf 14027415693) (lf 14027415693)) (node (lf 16712130803) (lf 1098953083654438920) (lf 16712130803) (lf 16712130803)) (node (lf 3260781) (lf 1098979471933505592) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11208417415) (lf 102266662314042) (lf 1062977062656868444) (lf 11208417415)) (node (lf 1548459) (lf 14631207002) (lf 1548459) (lf 1548459)) (node (lf 999919527894007962) (lf 105015709204536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105583) (lf 6789167512429386874900) (lf 2105583) (lf 2105583))) (node (node (lf 3422740499) (lf 83570400100368) (lf 3422740499) (lf 3422740499)) (node (lf 93696104730989123407757334) (lf 123159664394326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577798375) (lf 1098992671106433104) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 8560118003799113007142) (lf 3473693) (lf 3473693))) (node (node (lf 84628054252200188107194376) (lf 1135006072345427992) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 139100905971869) (lf 860278797688422412) (lf 139100905971869) (lf 139100905971869)) (node (lf 13577312605488510992464) (lf 6789167505832317108232) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3244363) (lf 8560226096787239862322) (lf 3244363) (lf 3244363))) (node (node (lf 1826977) (lf 10469507100) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297862) (lf 860285396503117862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528305946681) (lf 8559955859918876213260) (lf 66528305946681) (lf 66528305946681)) (node (lf 3342709) (lf 9002920938456868274236) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1812045835) (lf 100066497790006) (lf 1812045835) (lf 1812045835)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 778327) (lf 105015977672764) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 828743701202665492) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182728842672787832836) (lf 524304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11511308769138242404376) (lf 963883577471844430) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1621361844068098150) (lf 127558314950744) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3211559) (lf 8560226090190170095654) (lf 3211559) (lf 3211559))) (node (node (lf 6107127827) (lf 83570400428056) (lf 6107127827) (lf 6107127827)) (node (lf 614467) (lf 945860934504169484) (lf 614467) (lf 614467)) (node (lf 16443662547) (lf 7453313342881852227592) (lf 16443662547) (lf 16443662547)) (node (lf 3539287) (lf 7748479288848530505784) (lf 3539287) (lf 3539287))) (node (node (lf 2214797329) (lf 8265105201110486532124) (lf 2214797329) (lf 2214797329)) (node (lf 63227757748243) (lf 122606687322150) (lf 63227757748243) (lf 63227757748243)) (node (lf 1153058410180968632) (lf 6936804511016068513804) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 3473791) (lf 1062952873400959036) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204359) (lf 10939662352) (lf 1098989367538155594) (lf 1204359)) (node (lf 56628540203047) (lf 136347495432238) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106587159) (lf 1062972119015325738) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084845) (lf 8560181039900245147660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1206980094170578948) (lf 13825761358) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8929061900174174208146) (lf 13825065024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 876645) (lf 1004418179181199434) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8560199058696801173524) (lf 3350935) (lf 3350935))) (node (node (lf 3691175955) (lf 6862891440528599253016) (lf 3691175955) (lf 3691175955)) (node (lf 67623924883483) (lf 127558314950719) (lf 67623924883483) (lf 67623924883483)) (node (lf 68727060930661) (lf 5460866824533992112136) (lf 68727060930661) (lf 68727060930661)) (node (lf 3522871) (lf 8707773023381373927466) (lf 3522871) (lf 3522871))) (node (node (lf 33537050976269) (lf 9150593950447406153752) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328513094792527882) (lf 1004400583371014164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980582645) (lf 9002920909869565952008) (lf 16980582645) (lf 16980582645)) (node (lf 3228003) (lf 936849883737489464) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4764803079) (lf 837759151358033948) (lf 8707908152260916215888) (lf 4764803079)) (node (lf 15637880969) (lf 1116992775226589238) (lf 15637880969) (lf 15637880969)) (node (lf 1549304248956297302) (lf 1044957721042681906) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606975676) (lf 8707908114877520871436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9346855575561) (lf 123156241973344) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675520925844) (lf 1117015860944044096) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 7852630117) (lf 945870277333106768) (lf 7852630117) (lf 7852630117)) (node (lf 3490065) (lf 9003056024455457079316) (lf 3490065) (lf 3490065))) (node (node (lf 31337759301641) (lf 83570400280600) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311901) (lf 1004418174752014344) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449960527) (lf 6567707497755597504520) (lf 7449960527) (lf 7449960527)) (node (lf 3473729) (lf 7674692309255023198258) (lf 3473729) (lf 3473729))) (node (node (lf 270363) (lf 981883685282988060) (lf 270363) (lf 270363)) (node (lf 1712269) (lf 122605479329812) (lf 1712269) (lf 1712269)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279)) (node (lf 3375473) (lf 8707908139066776682552) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 113261778591822) (lf 1122313) (lf 1122313)) (node (lf 15906201741) (lf 16912908412) (lf 15906201741) (lf 15906201741)) (node (lf 68725987057755) (lf 122607895281720) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 8707628896098669903892) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 85766202163216) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 123159932829786) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 122609640079442) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 7674692302657953431590) (lf 3408159) (lf 3408159))) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 532543) (lf 860285394758287372) (lf 532543) (lf 532543)) (node (lf 1990771) (lf 765686709349597192) (lf 1990771) (lf 1990771)) (node (lf 3359055) (lf 97862709608498) (lf 3359055) (lf 3359055))) (node (node (lf 1826971) (lf 1116978477548437532) (lf 1826971) (lf 1826971)) (node (lf 8781650092016033906830) (lf 860290894061338662) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950943288) (lf 6936723446222775697420) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 3449251) (lf 8560226102284798001212) (lf 3449251) (lf 3449251)))) (node (node (node (lf 5033517067) (lf 927843788759089210) (lf 5033517067) (lf 5033517067)) (node (lf 1378133375436873746) (lf 9150512902146787754038) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1827031) (lf 909835989198389318) (lf 1827031) (lf 1827031)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753))) (node (node (lf 1243008891726479364) (lf 13825064976) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136901614297269) (lf 9150566962934502342742) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925227) (lf 134155384815704) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 1044926379995103270) (lf 3162411) (lf 3162411))) (node (node (lf 10537361555) (lf 117657945423896) (lf 10537361555) (lf 10537361555)) (node (lf 47834057990151) (lf 122604942458892) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315699) (lf 828737104401334280) (lf 16846315699) (lf 16846315699)) (node (lf 3490139) (lf 8707709980683172020280) (lf 3490139) (lf 3490139))) (node (node (lf 6509830161) (lf 981870488190664732) (lf 6509830161) (lf 6509830161)) (node (lf 12470512453668770955282) (lf 1062972118746890278) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615707) (lf 7748461250260765179916) (lf 8389615707) (lf 8389615707)) (node (lf 89620667195420) (lf 9003074060844199149628) (lf 89620667195420) (lf 89620667195420))))) (node (node (node (node (lf 1335443) (lf 837759151089598488) (lf 9003074068540780544074) (lf 1335443)) (node (lf 12282290311) (lf 15033172014) (lf 12282290311) (lf 12282290311)) (node (lf 103367511432038939215151126) (lf 846774592856358962) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889558109) (lf 936825694213242892) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1155211) (lf 917571) (lf 1155211) (lf 1155211)) (node (lf 134702591025331) (lf 917568) (lf 134702591025331) (lf 134702591025331)) (node (lf 942187) (lf 111063492952138) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 936830092528189460) (lf 3260681) (lf 3260681))) (node (node (lf 10268893319) (lf 7895909108658213191704) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 860278797419986952) (lf 102816351084699) (lf 102816351084699)) (node (lf 1639378441600868458) (lf 6936606350433440595976) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3309881) (lf 8560226092389193351210) (lf 3309881) (lf 3309881))) (node (node (lf 85835946946058649289785356) (lf 9298275989428408090648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15772278987) (lf 909832138022010900) (lf 15772278987) (lf 15772278987)) (node (lf 1135043461982863540) (lf 8560226073697495678984) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 3178857) (lf 945857082723811384) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4764917767) (lf 981874339434151964) (lf 8707908153360427843666) (lf 4764917767)) (node (lf 58827831894059) (lf 1474624) (lf 58827831894059) (lf 58827831894059)) (node (lf 67626206978131) (lf 1098976173398679602) (lf 67626206978131) (lf 67626206978131)) (node (lf 1056879) (lf 6789149498030877360148) (lf 1056879) (lf 1056879))) (node (node (lf 10035172900632860393480) (lf 138549404860528) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 1135043453861691456) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449944167) (lf 114362027835472) (lf 7449944167) (lf 7449944167)) (node (lf 3227925) (lf 7674647266661679644710) (lf 3227925) (lf 3227925))) (node (node (lf 48929945329673) (lf 98966247571480) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107381) (lf 122604674056200) (lf 12685107381) (lf 12685107381)) (node (lf 16040911055) (lf 7453151213295266594824) (lf 16040911055) (lf 16040911055)) (node (lf 3162439) (lf 9002857882564526833714) (lf 3162439) (lf 3162439))) (node (node (lf 221199) (lf 6863008536317934354460) (lf 221199) (lf 221199)) (node (lf 44535523139655) (lf 1044940126843371540) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577650871) (lf 6789068428839538032652) (lf 16577650871) (lf 16577650871)) (node (lf 3482023) (lf 7674737350748855124028) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188959098322862084) (lf 12080930928) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15906349197) (lf 1135030263480287328) (lf 15906349197) (lf 15906349197)) (node (lf 1567320846489067610) (lf 1098983324787834936) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647))) (node (node (lf 14161207443) (lf 376848) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 15033303136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076870068535266164902) (lf 1044957723190165586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522847) (lf 8707709970787567370278) (lf 3522847) (lf 3522847))) (node (node (lf 828746454143238280) (lf 102264782405656) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564859) (lf 846753702135431180) (lf 1564859) (lf 1564859)) (node (lf 7852679219) (lf 7453286321284087955464) (lf 7852679219) (lf 7852679219)) (node (lf 3211601) (lf 1044932977064902706) (lf 3211601) (lf 3211601))) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 62127843434513) (lf 1004413778718703654) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905775554745) (lf 9002758782482003574796) (lf 136905775554745) (lf 136905775554745)) (node (lf 3219847) (lf 945859282015502396) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11476787339) (lf 102265521045562) (lf 11476787339) (lf 11476787339)) (node (lf 102816619602099) (lf 12482773050) (lf 102816619602099) (lf 102816619602099)) (node (lf 70925010313305) (lf 122608834773062) (lf 70925010313305) (lf 70925010313305)) (node (lf 17249050873) (lf 7748479269057321205780) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312403) (lf 917520) (lf 10537312403) (lf 10537312403)) (node (lf 12416622745) (lf 1008926170815397978) (lf 12416622745) (lf 12416622745)) (node (lf 7315742763) (lf 129749620613212) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 9003074048749571244070) (lf 3359023) (lf 3359023))) (node (node (lf 12550627475) (lf 136349643374616) (lf 12550627475) (lf 12550627475)) (node (lf 127008023109831) (lf 1044940126306500620) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727597867123) (lf 7453331357280361742344) (lf 68727597867123) (lf 68727597867123)) (node (lf 3293533) (lf 891813887195267128) (lf 3293533) (lf 3293533))) (node (node (lf 15100813465) (lf 9298275991627431346204) (lf 15100813465) (lf 15100813465)) (node (lf 16309248211) (lf 891817740988891178) (lf 16309248211) (lf 16309248211)) (node (lf 8255135803) (lf 8707691942095406694412) (lf 8255135803) (lf 8255135803)) (node (lf 138549404860483) (lf 1044943972181147718) (lf 138549404860483) (lf 138549404860483)))))) (node (node (node (node (node (lf 548869) (lf 102265520603152) (lf 936859779073704010) (lf 548869)) (node (lf 2392068) (lf 117659824472110) (lf 2392068) (lf 2392068)) (node (lf 1728661) (lf 1004417077522071594) (lf 1728661) (lf 1728661)) (node (lf 16846315739) (lf 846753701665669132) (lf 16846315739) (lf 16846315739))) (node (node (lf 7453250302387237781643) (lf 113260637044800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 123157785346106) (lf 102816619585683) (lf 102816619585683)) (node (lf 106390194929471083827036192) (lf 1062958376529264710) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3187075) (lf 9002857866071852417044) (lf 3187075) (lf 3187075))) (node (node (lf 12147990677) (lf 117655261069328) (lf 12147990677) (lf 12147990677)) (node (lf 1531963) (lf 9298276029010826690656) (lf 1531963) (lf 1531963)) (node (lf 16040943787) (lf 1062977068226936936) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 828755795830571050) (lf 3162419) (lf 3162419))) (node (node (lf 8043618171440365453450) (lf 8043744270026546003992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 117661570228358) (lf 1098955282677751820) (lf 117661570228358) (lf 117661570228358)) (node (lf 1675407238955417700) (lf 8560136001704948105224) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3440993) (lf 909828285704781880) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 1008895936929988632) (lf 114355384025168) (lf 1409392645)) (node (lf 1368201) (lf 1008926169741606958) (lf 1368201) (lf 1368201)) (node (lf 1108007568553951382) (lf 1004417078058942514) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672658288700) (lf 76971988680716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5301739535) (lf 1135020366734786638) (lf 5301739535) (lf 5301739535)) (node (lf 134702859493557) (lf 1135020364117164096) (lf 134702859493557) (lf 134702859493557)) (node (lf 1990891) (lf 1062960575552520266) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 1044916484390453268) (lf 3244301) (lf 3244301))) (node (node (lf 12282159239) (lf 9297861658262689251352) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 860290892048072712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1941739) (lf 630578720528236552) (lf 1941739) (lf 1941739)) (node (lf 3522875) (lf 1044928579018391594) (lf 3522875) (lf 3522875))) (node (node (lf 103914386186389) (lf 1116978477548290076) (lf 103914386186389) (lf 103914386186389)) (node (lf 1053962173398212746) (lf 936830092729516052) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986896983) (lf 74772965425160) (lf 7986896983) (lf 7986896983)) (node (lf 3178861) (lf 101161244491832) (lf 3178861) (lf 3178861)))) (node (node (node (lf 13355786375) (lf 1335342) (lf 1062977062656868440) (lf 13355786375)) (node (lf 15771984011) (lf 138550545711168) (lf 15771984011) (lf 15771984011)) (node (lf 104576584825608357357961242) (lf 1004417078461595704) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 747678908178284564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1812111379) (lf 83567178874896) (lf 1812111379) (lf 1812111379)) (node (lf 65424633258007) (lf 136353267253326) (lf 65424633258007) (lf 65424633258007)) (node (lf 7986798631) (lf 1062963874087403600) (lf 7986798631) (lf 7986798631)) (node (lf 3490073) (lf 7674674288259443916838) (lf 3490073) (lf 3490073))) (node (node (lf 84628054252200188107210772) (lf 1008905282778824728) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 139100906021021) (lf 860268902083624972) (lf 139100906021021) (lf 139100906021021)) (node (lf 62129722695761) (lf 8707529810309797806088) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342663) (lf 7748569357542543196210) (lf 3342663) (lf 3342663))) (node (node (lf 1319063) (lf 102265050841116) (lf 1319063) (lf 1319063)) (node (lf 131405666967755) (lf 1098959680724262932) (lf 131405666967755) (lf 131405666967755)) (node (lf 70926621122665) (lf 7748299120674179547148) (lf 70926621122665) (lf 70926621122665)) (node (lf 3228021) (lf 909830484728037436) (lf 3228021) (lf 3228021)))) (node (node (node (lf 10201669766) (lf 927841589735833654) (lf 10201669766) (lf 10201669766)) (node (lf 11142328850567594852390) (lf 100063074844726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1826911) (lf 1004418178241675324) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 7453313349478921994260) (lf 2105473) (lf 2105473))) (node (node (lf 1220629) (lf 12214255632) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 138555109113976) (lf 66524279136281) (lf 66524279136281)) (node (lf 13282196226605860044900) (lf 12818546776) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309861) (lf 7748569350945473429542) (lf 3309861) (lf 3309861))) (node (node (lf 3959660571) (lf 963853888912883736) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 936853735249412108) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7718199347) (lf 9002812823478508863496) (lf 7718199347) (lf 7718199347)) (node (lf 3359063) (lf 7305757431078695960632) (lf 3359063) (lf 3359063))) (node (node (lf 2214830097) (lf 7896134290838605381660) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 105014501244966) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 8560090967907697573900) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 3359103) (lf 1062952873400926268) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 117658683621392) (lf 111056849141834) (lf 155659)) (node (lf 19596607492) (lf 12214255662) (lf 19596607492) (lf 19596607492)) (node (lf 1761367) (lf 1044940128319766570) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 9002857861673805905932) (lf 16846119099) (lf 16846119099))) (node (node (lf 9887580933094851559428) (lf 10939662400) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 6863008549520194945170) (lf 8265069188806141919290) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1153045214564843680) (lf 936859779543466058) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3285391) (lf 9002902902068126203924) (lf 3285391) (lf 3285391))) (node (node (lf 1677910023) (lf 1135043453861691408) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 122609640030271) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224444023324234301610) (lf 1099008064269221996) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 7748542331546732412970) (lf 3359031) (lf 3359031))) (node (node (lf 18143888187405) (lf 8265123213309972791320) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 860280997248581652) (lf 1663051) (lf 1663051)) (node (lf 136905641320629) (lf 909801897425715208) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539297) (lf 9002920936257845018680) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006706695) (lf 98966986522652) (lf 1044949469739319376) (lf 1006706695)) (node (lf 1515657) (lf 12215287862) (lf 1515657) (lf 1515657)) (node (lf 53332287348761) (lf 122607492595762) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664527037) (lf 1044912086343974924) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 13892706443) (lf 119857707090010) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675520925874) (lf 1008926169741606976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 7315726437) (lf 1098989367538212938) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 1062930883168403476) (lf 3375377) (lf 3375377))) (node (node (lf 13745439023113) (lf 927825091356901400) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026781) (lf 1004413776705437704) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211047) (lf 9002641686692668473352) (lf 7584211047) (lf 7584211047)) (node (lf 3375425) (lf 7674674294856513683506) (lf 3375425) (lf 3375425))) (node (node (lf 846764701413228684) (lf 12080873500) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1941707) (lf 1004418175557320724) (lf 1941707) (lf 1941707)) (node (lf 16712130791) (lf 1044909887320719368) (lf 16712130791) (lf 16712130791)) (node (lf 3309933) (lf 1044936275599786040) (lf 3309933) (lf 3309933)))) (node (node (node (lf 13355901063) (lf 12080930880) (lf 1099005860212703324) (lf 13355901063)) (node (lf 1400973) (lf 15033860192) (lf 1400973) (lf 1400973)) (node (lf 1126021967331868826) (lf 122607895248952) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2105567) (lf 6936741465019331723284) (lf 2105567) (lf 2105567))) (node (node (lf 5570256915) (lf 1116976278524854288) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730988573316399126) (lf 14362214486) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15638257863) (lf 1098992666073096272) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 8707691956389057855526) (lf 3490077) (lf 3490077))) (node (node (lf 84122774184073) (lf 100065759117336) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091037) (lf 1004393985764278284) (lf 16980091037) (lf 16980091037)) (node (lf 13577380161132323242064) (lf 6936741458422261956616) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3260747) (lf 9002947954557074407474) (lf 3260747) (lf 3260747))) (node (node (lf 1269911) (lf 963856087936139292) (lf 1269911) (lf 1269911)) (node (lf 8191291231262545068174) (lf 1004400584578973734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 70926621024345) (lf 8707529812508821061644) (lf 70926621024345) (lf 70926621024345)) (node (lf 3252619) (lf 7748569363040101335100) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2885787659) (lf 1135007172595253302) (lf 2885787659) (lf 2885787659)) (node (lf 32439284424723) (lf 12214730806) (lf 32439284424723) (lf 32439284424723)) (node (lf 778319) (lf 122608163717180) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 828743701471100948) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182728842672787832836) (lf 117653516058640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1405189058732695576) (lf 9298122896727891165262) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1621361844068098148) (lf 129755190755416) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3227943) (lf 8707800042780114944038) (lf 3227943) (lf 3227943))) (node (node (lf 3959644171) (lf 1116976278525181976) (lf 3959644171) (lf 3959644171)) (node (lf 680003) (lf 945832893937762316) (lf 680003) (lf 680003)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515)) (node (lf 3178841) (lf 846777890921480248) (lf 3178841) (lf 3178841))) (node (node (lf 4362346521) (lf 963856089681149980) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668972421186) (lf 1044940128051331110) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2056315) (lf 7305739392490930634764) (lf 2056315) (lf 2056315)) (node (lf 3506559) (lf 1098981670956793916) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 136350381572112) (lf 1098989367538188362) (lf 1335431)) (node (lf 56628540137479) (lf 13825065006) (lf 56628540137479) (lf 56628540137479)) (node (lf 65426915254343) (lf 1098983323848310826) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732084829) (lf 8707754992490189996044) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1206980094371930116) (lf 14631067738) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8929061901273685835922) (lf 14362001472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 942181) (lf 111056580591679) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8707773011286746021908) (lf 3178761) (lf 3178761))) (node (node (lf 3691175943) (lf 702645109048705048) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550665754) (lf 860264503768612872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314408036) (lf 6124949611188743929864) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3178809) (lf 9002920928561263624234) (lf 3178809) (lf 3178809))) (node (node (lf 51129237020685) (lf 9298167903037351002136) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 1004406080929234964) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104933028021) (lf 7748569334452799012872) (lf 139104933028021) (lf 139104933028021)) (node (lf 3260771) (lf 8560226100085774745656) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617368583) (lf 89620667170844) (lf 9003056057440805912656) (lf 2617368583)) (node (lf 127555698213000) (lf 102266661503034) (lf 127555698213000) (lf 127555698213000)) (node (lf 1549304248486510616) (lf 1062954527366152242) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1153060609606910140) (lf 9003056020057410568204) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 44531361898509) (lf 1117015863829921888) (lf 44531361898509) (lf 44531361898509)) (node (lf 1499191) (lf 1135030259721961536) (lf 1499191) (lf 1499191)) (node (lf 893029) (lf 1004418179583852624) (lf 893029) (lf 893029)) (node (lf 3522833) (lf 9003074038853966594068) (lf 3522833) (lf 3522833))) (node (node (lf 48929945346057) (lf 1134990677302951960) (lf 48929945346057) (lf 48929945346057)) (node (lf 1423172670715281436) (lf 105012487979016) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449960495) (lf 6789068426640514777096) (lf 7449960495) (lf 7449960495)) (node (lf 3506497) (lf 846774592655032370) (lf 3506497) (lf 3506497))) (node (node (lf 270359) (lf 1008905283047260188) (lf 270359) (lf 270359)) (node (lf 1941645) (lf 105013293318164) (lf 1941645) (lf 1941645)) (node (lf 16577880247) (lf 9003056017858387312648) (lf 16577880247) (lf 16577880247)) (node (lf 3408241) (lf 9003056044246666379320) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13745036271623) (lf 117659825102934) (lf 13745036271623) (lf 13745036271623)) (node (lf 1548429) (lf 1008923976355545174) (lf 1548429) (lf 1548429)) (node (lf 53332555816989) (lf 1044940129259290680) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 9002776801278559600660) (lf 2056415) (lf 2056415))) (node (node (lf 12013707411) (lf 10469212176) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 14630649946) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577781959) (lf 115461539463250) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 846767995316830246) (lf 3440927) (lf 3440927))) (node (node (lf 6789122479188201341064) (lf 819738702581776408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516155) (lf 1004400582834143244) (lf 516155) (lf 516155)) (node (lf 7986913395) (lf 765686709618032648) (lf 7986913395) (lf 7986913395)) (node (lf 3490127) (lf 1044932977064869938) (lf 3490127) (lf 3490127))) (node (node (lf 1237135) (lf 1134992876326354972) (lf 1237135) (lf 1237135)) (node (lf 1712209) (lf 846767995786592294) (lf 1712209) (lf 1712209)) (node (lf 113643749955258445950812216) (lf 7674593209172499939340) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 3506553) (lf 8707800054874742849596) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9597722763) (lf 963872585778118714) (lf 9597722763) (lf 9597722763)) (node (lf 1378164162030911539) (lf 9150593966940080570422) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 1827023) (lf 1004413780866187334) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 7305757411287486660628) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243008891927830532) (lf 14362001424) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12416639129) (lf 9298140915524447191126) (lf 12416639129) (lf 12416639129)) (node (lf 7449976939) (lf 127556167467100) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 1062940778773020710) (lf 3244331) (lf 3244331))) (node (node (lf 10537361547) (lf 119856968712216) (lf 10537361547) (lf 10537361547)) (node (lf 12027736550504854511682) (lf 105012756447244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643)) (node (lf 3178845) (lf 9002857885863061717048) (lf 3178845) (lf 3178845))) (node (node (lf 6510092321) (lf 9150566931048665137180) (lf 6510092321) (lf 6510092321)) (node (lf 14698602707) (lf 1098983323579875366) (lf 14698602707) (lf 14698602707)) (node (lf 8389615675) (lf 828739303156154380) (lf 8389615675) (lf 8389615675)) (node (lf 113260637044803) (lf 936857580050448454) (lf 113260637044803) (lf 113260637044803))))) (node (node (node (node (lf 89070240874630) (lf 89620398735384) (lf 945870276863344720) (lf 89070240874630)) (node (lf 15503646887) (lf 917550) (lf 15503646887) (lf 15503646887)) (node (lf 103367511432038939215052822) (lf 1004411580500721714) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 936825694481678348) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286285) (lf 16644333688) (lf 1286285) (lf 1286285)) (node (lf 103915996995733) (lf 16643981376) (lf 103915996995733) (lf 103915996995733)) (node (lf 13060808272824844976194) (lf 111057050501194) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3293449) (lf 8560226080294565445652) (lf 3293449) (lf 3293449))) (node (node (lf 12282175639) (lf 8043483061248158040088) (lf 12282175639) (lf 12282175639)) (node (lf 138001260109995) (lf 1004393985495842824) (lf 138001260109995) (lf 138001260109995)) (node (lf 1639378441399517284) (lf 7305541231908302716936) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359035) (lf 9002947950159027896362) (lf 3359035) (lf 3359035))) (node (node (lf 85837127663781805736280084) (lf 98966515859484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893197963) (lf 909808494965243924) (lf 13893197963) (lf 13893197963)) (node (lf 2023543) (lf 8707800026287440527368) (lf 2023543) (lf 2023543)) (node (lf 3211625) (lf 945857082992246840) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4765048839) (lf 1008895937198424092) (lf 9003074072938827055186) (lf 4765048839)) (node (lf 1342130966160039946) (lf 113261777895488) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 51133398278171) (lf 860290895269298232) (lf 51133398278171) (lf 51133398278171)) (node (lf 1007735) (lf 6936723450620822208532) (lf 1007735) (lf 1007735))) (node (node (lf 10035389081661512728588) (lf 1135043456478969976) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508519) (lf 117661569302606) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986815079) (lf 114355585384528) (lf 7986815079) (lf 7986815079)) (node (lf 3277077) (lf 8707664934791293583398) (lf 3277077) (lf 3277077))) (node (node (lf 48932092846101) (lf 12080840728) (lf 48932092846101) (lf 48932092846101)) (node (lf 103916399665309) (lf 1044940126038065160) (lf 103916399665309) (lf 103916399665309)) (node (lf 131407344877774) (lf 7674512142180183867400) (lf 131407344877774) (lf 131407344877774)) (node (lf 3211591) (lf 7674737345251296985138) (lf 3211591) (lf 3211591))) (node (node (lf 778267) (lf 819740898383806492) (lf 778267) (lf 778267)) (node (lf 61028197556295) (lf 1044957719029415956) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929)) (node (lf 3506545) (lf 891816086218522684) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1188963496369373188) (lf 138550546030716) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129754989936780) (lf 837769590544482358) (lf 129754989936780) (lf 129754989936780)) (node (lf 1567305453124927516) (lf 1099000916973879352) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2023615) (lf 8707664924895688933396) (lf 2023615) (lf 2023615))) (node (node (lf 12013756563) (lf 100067638165520) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 136354475212896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1908841) (lf 1062964973599031378) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 9002857875967457067046) (lf 3178789) (lf 3178789))) (node (node (lf 828750302635278472) (lf 9150422813661565763608) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564855) (lf 891817738975625228) (lf 1564855) (lf 1564855)) (node (lf 7986896979) (lf 7674647250169005228040) (lf 7986896979) (lf 7986896979)) (node (lf 3162451) (lf 1098976173398655026) (lf 3162451) (lf 3162451))) (node (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 62128917192721) (lf 936853736994242598) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303956283625) (lf 7453250294686092181516) (lf 141303956283625) (lf 141303956283625)) (node (lf 3375485) (lf 8707809062073997606972) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624270987) (lf 1116994973108994106) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 981886979388473402) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332555800609) (lf 108864469696582) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050849) (lf 846758099712180244) (lf 17249050849) (lf 17249050849))) (node (node (lf 12147925139) (lf 16643981328) (lf 12147925139) (lf 12147925139)) (node (lf 16711622837) (lf 9150593986731289870426) (lf 16711622837) (lf 16711622837)) (node (lf 7181262891) (lf 129757338239068) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 6936777505910978658346) (lf 3408175) (lf 3408175))) (node (node (lf 14698111123) (lf 138548666662936) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151111) (lf 1044957718492545036) (lf 118211393151111) (lf 118211393151111)) (node (lf 13724936103172250681444) (lf 7674692286165279014920) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3342685) (lf 8560181064089500958776) (lf 3342685) (lf 3342685))) (node (node (lf 123156108116120) (lf 100067638165550) (lf 123156108116120) (lf 123156108116120)) (node (lf 14698569875) (lf 1004411579963850794) (lf 14698569875) (lf 14698569875)) (node (lf 16980599027) (lf 9002839847275296391180) (lf 16980599027) (lf 16980599027)) (node (lf 89620398407696) (lf 1098987168514900038) (lf 89620398407696) (lf 89620398407696)))))))
set_option maxRecDepth 524288 in
private def p30732 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dea3b8c7b30ee11cae3d9872a8e371ecc38d41738f9e05ca3bcc7cf0ef11d363e7874c8e531f3c39446a78f9e1a9a3aec7dd0eb91c663ee87188dbb1f6c36e46858fb61a123afc7db0ebd191e3f686468f371fc432347998fd6191a3cbc7ef0c8d1e563f38646893f1e5c24f47938f2a127a3c8c793093d1b763c8849e8db71e6c24f46d98f32127a0e1c6db03851b5e36c81c28da71b740e146c98dae070a348c6d3038505ce364817280231a44008468d8d1a0042344c68900211a163428010a26712d4107431786ae0c5a18cc3570631111e2358446883b11b420e441b88da106a20fc46d083d0f1623783c487270db41c9439786da0e5a1c8c36d07210fd61b783f4890711a4241448188d21202892c35d224914862398520a23311c488c510388ea440a88dc203223543d60fa90f4a26319ec86a50fd89fe43f2874c57721d144be25b90baa25b07ec86850d386ae434a867c36b219d437623990dc87ab11dc1ea444b88e6112a831c20520c50f3e23b83ce879b11dc1e643d388ee0f4a16cc35f05b10b761af82dc85bf0d7c16f432b86ba0caa192c35d06490c8e1ae832284470804111428f840a0a3a149c205052510ae23a842a885311d4214442788ea109a16bc35f05ad0b6e1af82da852f081414b4291840a0a4214ac2050529092e101824a884711d4211442588ea1092229c47308a5113e239844e889b11cc226445188e61142245c471091512262388488a14b11d485241b3840a06ca856c35f21591b163ea86c4a257040c0ac46d58daa070a894c4a30b391dae3c6876a8e231f5438851278d821f2a1c6c05109b60e3282cc18120b11b4639d86d0a24b1814192448788d2121a891c35f023e0b5a890c7870fa71f543e9511f9b0e34ac0ca8d449a87447c6a18199033634526a1cd43032a34a288fcd391a3a065c6c2511d8c96194c318511b8a1a12b2246c47103fa19fc246432786ba0c9a88cc1fd0919445e27e806f093e08fc3cd86fb8e5a1bea26cd11503f2073c0d644d589b21354332511583f2055a889c4fd217d4446260803509d6017c3d1869f8f021a7a84dc5510dfb426c37e510f814a09aa34ac4c70ac20b1424f821b0d2a1e6a194c35d065144360bc81ae886f104421b510b80de0902884c431085e2b7a522ca45028a04f46de4a459bee04ec6e44a359a9a393409e8f06927324e45228a2d05d228d2522c2e305ce291249cc94b12720b9449e51078ca619242f551058cd6189a881c121084d41fe1b684ff20fe43f2880c1c5039e056287fc35d0ad615bc19250fd80ea090287dc1c5039e057a37bd0a101e51b063c086c08d871cb4361448f83f6195c32483e3091d1bbe25084a30c211ace1ef81f50cee11a4299835b014a0c1c3c187890fd21ef436986fd0fce1acc3dd90f904d602fc060854f0aa208e4261803300de008427e84af04821be437b87810f9e1a443ca86ef0022127c10d81150b52070c32381630bde0ca287cc53306b6029413447b78fc21f8c3db50f78cde0d9287ac4690cee0f7c24250f3804a083a878c06f2189430625a90c0a1df12dc27e806f217608fc37a86dea1db438433e8664a1d704f4079470780ea08fa0b0c7db0e0d05760ae81c702c143a6071840285970d6416550d586aa4352145c01f20d20a2c16d50e78e5e43963f486fc8d971f8c36550e38242057a870c6010bfe12b286fc6030c6d437630383fd089d436e1a78638a1b311a40fb90d5090a435e39b878b8f1a1e2a86ac1f706d1434e2fe8171062d4346238848c836715dc0718292836306c40e281b2a17f127c85f851e841b12cc10650cf899200fc1bd50cd8416432e02e86998dc217b63ee86988bd317b432585e8a193082c28e90c78f561b8a862c02101760242861c25b1bed4306310851ea17f1e9c3ed8790a17b187c2c350bb8052083a85cc4fb0a3542de27e851a8f571f3c3d550b587623e1a859c6210b0d42c6373820a8d1f1a3c3e48586a15b16f409582da80f301e485650af846635ca3a4c7490fb61b7a856c01300ee019c855c151029e0782854c0cb01e9429e25c820ea14b16f40958426a14703d4850c6e50d7f1ecc35f509f8bb6177c332509d8d8e1e343eb45218c06113a248c4710921147629084950a39426627d851ea1270ec41d78dce8dd7001437940d381aa034c0f0463b8986426427590930dd518e631c86490c75420e027801ea0c308141519060800f001c00190828de7157413c43d188ee0f4234ac6950de51d163c08744a1371fa43da473d8fb61d22343c6870e79426600090978986086284ac73d21271f6c3ce46f58fb61bd2848c61f0a3d423e39f874aa11b1c5c17547638d1e1d8a845c0070002422626083788f3f13ac345c68b0f3d421e275849b0afd42162ae827a8e7f1a2c39f508389f60e52840c74d0f9e1d82376c6ed0fba1c2283fc3950d261be283ec51f20f71d243ed87a6a0f319ac2a847518fba1bb2349c6930ea141de3ed86eaa0eb1bac3ed87168e171c2c839c7cf0ded41c626184eaa0df1e24836c7bd0d6541ae0928129003d41a60938123003d419e08e811b003d419605280c08fbf1c7c3f487de86cf0d541b350638536035c149506181ae15bc149505f838e073c0d7505d839207440d7505b8402128c1448222a0b3194432482430651415e012802b0052345282ac1f706c9) (ReplayFast.packedGroup 6 0x10c4932529186ae17dc3ca41a9839207440d4528f947a0cc451c470f8e1e1cba946c679251707cc8c452898e721e6a943d28725122b0c1ee88faa5130f7c1ec88f4a50f23f456283db15b947062ba91c0a50b17dc31452838056081a940d0d10c9610a293fc1c907a1470e05691c2a4fb009425c908380be1a6634c820e81bb078406e9082a4f70614307844ea4f319f42ca85e6890719b424152778d02179a93ac6812259478e0fe91e2a4e745741b4527182ce17dc18b526f8cfe14a41a28636a4db16ec16f526b8cda115424252698d0243428edc1f507b6476a933c45b0341499608985a30839498e37486daa4c309b42bd82b28a9315243dd8646a4bf41a400f827f05b5497614183268d9b1eec366525b95c60f64563525987b2278292bc2e7022216941665255a4aa3ed42e69052a4ab17242e98fb8a4a73fac70581971d0549464bc924fa2122b32926c19903363722925c12b0855492622a8926a48f07c40a55245a4862b442198974a48710b4217897c81c3168c2eb40dd81c203740f0524187ee108a91fc459072d48f61ae817903c148ee0bc8328a47323fc57183dd158d48de0bd83a108a148d64ce8455132145960579164a4670f7c56f5231863248b41b3522f863248b63908730a2b707dc8ad522b83e643e433c90e50e5e0da28e8c79523a148a683780bea44f04642d581c30e260b2a912c0fb003d474e8e980bea4470fdc21350f788d210bc08990f7090d4886019821aa40f481c0cf521f82460b5a90ec09f068644320d4c09f0351486e06b828ea27b04ac2144483890644f43135217a42e0fdc329844ea433073c08e811b210e459a90bc3f7089a109c1d1906aa42b0e8c0c18450a427484c833815ea427019489ad0672269484600a8108a41f0154060520da28e0302905c1d107a1482636881a0a40f1b3c39252058e421bfa901c033098643aa900c3570e3e1a4418b810b04da0b6a8ffc1d108a147f63458790a3f70fdc85251f982d60c5a8fbc241006647d600886f8a3e7027c88651f183f6122a8ccd19906d147be3068245065147b6362873306d145be301916ea3d70e6c2458489038a192422851e98e5a05a42fa81c3082a111a8f3c11f02b547960bd81aea3c719fc24851d78486475a20dc42f0226121c20d87690f0d47862058638a3bf0d9c0d091dd8d9e1cda8edc0a7017d476633f84888ecf1d9c3c18486a3af0a1c00f51ad82ce46b28eac17502ee007a8d6c3332359474e83686d6a3a31ed42a751cf83f2040c0ad51cd8472097a8e5c64b0ca618da8e4c6ad0f61471e125825ea38b16d433251c38a720f0a8e0c5710cc946fe29c8268a37b13ac8ddc68b0dc11a4e34986d8a373142c12551b78c1a0ca28dac3f7089e194c21351b38cfe43428bdc33522f546c605280bea35f116c3368484a3270cd48c951ad8bee0c628d5c66f23530d9c31487c90e611a9604a84eb0d161a928d3c603234b05ec8b7515983ee45628a7d14f0a9d468e1eb8488a3431a2c3d4519f871e0f0a8c3c679230d467687286aea3370d948ccd14d0295465e83482dca32b02b41e2519383d2116c8c751918b56046420f518f87be45628c6c11f05b545562989154a31702948c4c36722ba02fa8c3d16122a2153a368c6d10fc946160e481d702b1460e08f82dca3030e6c226517fa2ba0d9a8bec113029545ee3378366a2f307ec2485177899e0f328bac17b08a145ce29883c2a2e3136c1c5444982d211642fa8448a2df0e6c228516d896e45ae8979169a18e147a8b3c1f9020606aa8b2c39f010d458e1cd863d830a183c22845538cb610a22a6c5530c7a15328b0c1e922bf19e41b3515d8d6a1cda8adc67b06cd456633d836722af435c2425155814e0f0a8a9c7bb0aa1454639c87c0a29f4524243514d8d8e1cda8a5c48522931e2c3df51478eaa1aba85ed0bd0aa145162fa8446a28703d48a0c00f012944fe0eb815ea27b1f243c2513ba1ea44e683780c0a26f1bec36d5135803e44ae07d815aa21f1e543c150f78d221e0a875c0110db143660e18796a17b1adc3e0508983f244aa843c09b003d41fe05380c0a0cb04ac2de90a507f20b7c0718294a0ab19b43f8c45b09051c9e393878e8fdf038c2bb82948fdb189c25a86288d670d74359428b86be0a2a3f5c4b1210d1fa601290cc8fcf008c87547e3896a42f23f0c4b921651f7625a90908fb70d5486c47d580ea41fa3e7c35b221d1ef61aa90f68e0f13fc383478d86d642223c0c02b214d0da61aa836884d30d6c134439986da0e623bac1f320c91216234848486ef0dac1bb437b86d60dea166c359059909ae1ad826a872b0db41ca42cf86b20b3a133c35b04cd1cee1aa905486cb0d541b2436386aa0d8a1b0c35506c10fce1b783f286f30dac1bc43ef86de0fba1f8c36f07e111262358448878711bc1e146d38e761b4a39cc73b0e711c9e39d87268e2b1cec38a47058e761c1235bc73b0d6d070e3c681c28d9f1e3436747578f1a1d5a396c78d0ee91ad63c686b48d8f1e3436346e98e5a1ba2356c72d0d591a8639686a080231e04008477d8f021df2355c7810d551d963c087648f771ef43dd47018f7a1c023b4c7d50ed11f263f187e08ee71f8c3b947218fc61c823cac7e90f291a463f486908ecf1fa43b347558fd21d5238fc7e90e3d1c3e3f4870e8f671ecc3e4477b8f66)) (q (ReplayFast.packedGroup 6 0xecc12e822704a243341d792ef190612cc5c5825904161b7c37386870d562c9c5af932b16ce4cb45b14b27a60a4ab499b80bb1676066c5935337997a066c63050cda5de320c259825d17162d445fe8b21180600d405d90cca66b320c12e8b8b190e331c97b8ca7098200d41de868706f14ca62e984eaa5df00a401292ef04ba089c58b52ef84ba0edc97752fb84ba320c01292fb005200045c583b707660ebc5af8b6721362d8a977c227211700940148c8304ba2e2c58b8b2916860ed41d88b3121162cb284dc3bd06f1320e12e822725de426c641932899471ba48794c83a5de423c84d933504ba2e2c6418b3f004a0ed41d88cc319460ef499c8c0f00ea4cdc1ca5339849e426a99bd2950ea54cd697784b726530edc683509ba5de2cfc5be909b1a0e4cd424a9328a66b4bbc84d8d07266a094460784ff075e328a994d2ef04ba2e2c641803509260ecc1d78cc319460ef4038932906f14cd6977909b1a0e2df459f802504164bbc12e8b8b19061b7c39e83b3075e330c65183bd266701c41ca509ba5de2df459f8025096e423c84d8ca300e24cc436f86e70dc61cf435587ab072e025428f845919ed4cc625b90f2a1374bbc8478b7d096e2cfc01292f5181e082c03786df0dce1b8c37a86ab0f5608fc04890c50a36147c299866b21361f3a847c4fd09f6303c97a8ca294cf0c24533508b877a001c847908aa65f130427451a1895e13042a384e92342146a996c3bd0f194cae58b803516bd4ca684783948df31be435592aca64f051493e53258c4a2f52991ca6105ce2a7a990c4a704954c7e3478742a26f13fc89b90fca63b1a2c273531b86ba0d7c98cc0d7052d4c5e08980e1213a051a98ad2930dfa1f3a989c03500bd4c46015813b21054c3e253859ca58b04b4962530d806a04ec02f530b844e2c8a984c35d06be4c1e148828f09460054111530580de0242981c22716854c061138b2ca5ff1a2c27452fda52a1b6a97dcb8b06be12ec2608223008a2ca297cc22716514bde01286df04194bd61ae92f38a1a021412552f1898200d427e820b0dbe1b9c37086870dba1a7c345878d06f6159c2b2856100be13a4275853124ca19c43b58796a3fb47f427552ef84520972976c4ff07294bae2f686e1040d2fce65e819717492e665af8bf317314ba611184a3052d4b9e0648be3224e1f9a972c43315e12f8e2588be2a5bb0dec965c3f3257b1d8c3a151bd896646f4106523f8c464b2a850c025041941f62178afe99d710c4219890492132424467842f1215317623780ad0385231646282e5118d315e06490a097e7065c63f4beb832e2cea5f1c55d25bd2f6e25c8d0a979700443734b8b86be2d3626d805104452c7658e8b4d19e6172c6754b4d8ba617346854b1d989a315c2e48c5c84bb48fc0148b4d076e2fcc25b8bcb163a41f491f8029169a0edc5f98bcb07622f6c0018beb04ba2f8c5c5523f97d648fc5f983b7075e2d345ed8071257a1b9c355809503364b7295ec25d1716083c25c92bc97c70e5c21d840717c548fe91f8b4d07622f6c58e8bd5896e083c8639098963b2fac12e8b8b163a187c5ea523f979612dc5f5825d17162c7489786e30f56147c3ee8bd58c4a2f525fbc071247e02525eacbd505562fda971c6df0dce1b8c39e86ab0f560e5404883dd0a3547768ee819ea5c3051402f52d580e22f9e37386ab01292f46023838a979b01d427f83968d7b01c404a425d97d609745fb878104ba2fdc5e692d500561b9c37286c10f664b8212ed2d500562c7432c81d30b3210145f38be3089e1af40cc825d17aa2fcc15384b717a204fc95046bda5aa00ac07a86b90d7a1afc3af87790dca4b8c5ed843b08be0fc42168ad8a5c70ec41d78b4d225e2fca970c7e317e6097407a52df8b92161296ec25917a91b1e3638146a5b74a9c10452d98dca28363d9858092570d7c50682e712554b5e07a92cd8d7e1b94941425d832e06645ea825d16992f362ae92cd17994b5606580c917c62f34969c35d06be4b460718577052d4b3e12b82b4a59b0d741af85550ab60a5c0718be2a5971a3c37252a38f56147a5e5c4fd25462f2a28cc7ab0a312fbe1038ab997de0242533c003000a0904385827a942b2ae41738a6684cf14cc13387050f3505061a9813502824b341738a15259623ca966c35306be283447292cb814a43e438086d6a59303cc8938584a57715bc1484a3b865e28ea956c06f01294a8e1ae84f509f6092c0428bdaa21713f48854bef8d4e1b8a58ed2ad04622c724d5c9ad13560cc44dd4bdf8b92294a58ed2c917de2c741db83b3169a2f7c05d88e297df4b2458e92bb17e62fbc012820d0dc61eac37386ab09660ed41d48beb169a2f6c84c84fb00e218949518bd4a59308bc95652c7832e03d2850c0f321420832962c5bf06094b0e26092bf806a0dea95dcbf317de2f7c2a38a50a55b4ab495d92bf14a54b0601592a0a57f2f440ec81cb17ce056c2e692bd88162fda95dc1d90ca2072c32f815b2573102c2f352b7899e0e2a95ac56701a20fca956d2ad17a14ace4a392b1928a11544a652af8ca2197c2f552ad86be4aae517893f05c628f2954c6510cbe179a953c585254b1ecc37252a386ba147c04a861303120d42950c0f3253f1afc372820ea53b15742c2529b8972157494cc585252f1f3494ac6e9041d4a4e299854ea4cb) (ReplayFast.packedGroup 6 0x273a465c47508e2262423b898105c2259c49888cb131619ec86a853907ba4d0e8a98734a49f16fc23884750866493a9a0c7b30f412d865b0838d169d4cfe0238386a67b19fc89652598c1e0614194495b866a0ccc4ad51a98cde17d48d445658aca17dc13d517180a245c2924d25913b1247e48f924912414cee17b82dc99d70f9c206490999d6242296fc4b125bd1d96360876501e610c41f95339807e086299ac49d07e94cae25b820aa1631aac85852e380e213ec971531b8196065c21d92ad07ea1d7c35150a3a14644ba386c7650e194c56301844aa61b0654985d0a3041d4c2625793372376082a981c0bb012d4c060388090a5f70dbc067806d0d094be627d92f58a8e146a978c61f08b94ba603892e8a5df130401a8378a5d313ec1ca4a5f8982297a94ac4c32441492e26084eaa3bf1bdc897508b8b7a492a394c20f06721ca43714cb3848606041914ca781a209ec63c820e84eb1b7c37a816104e93276107821b04ef1d44370427584ee09d424e800f0481321e0ac823502b5320e3ec85d698ff12e42ae820f04f231e60b086de98eb45ec348872e986f07a48ef4c3181a2159c1fa4c2598ba1e5a610c2b905d5304e09e805e9807003c13d47d98e721f62600c7b30f592fce33a85d70fb21ce41b44b9d8cea0da25ccc49b04f12e2e83b821896bf0d2415a4b33894613ca593c35d06be15bc14e8290925700cc09d805a8e0f172c2c245d1802a019a12ec6e90419050638380250ba2050464184b307660ed41d4825d186e2d546108c3109f601c410586df0dce1b8c39e86ab0f564caa12ec5d107520ed41d98707004a320c12e8b8b06ba0d7c969820d0dbe1b9c39e86ab16664c6c14b80c30032005411184a1049624ac593836d00e2004404a803517312c9e2e883b3076a0ea49698707004a320c12e820d0dbe1cf41ae835f16660a5c00c801504461284125892b26361b9c3558c01193a2c9c5ce4b338e0e0094641825d041a1b8c3d586df0e7a4b4c2e883a9076a0ecc1ae835f09461554253856f0446004c125892b16be2ccc6008c9d195a2d8e27e87dc96bf337c6538cfb182601c427f8bf296671b8c3d586e70d561b7c39e8707004a320c259825d17160db427d8071072e147c36e809508b2130463f492b97022db45b18b7716a213ec03a8bf28e0f174412e835f0e0e24ac599931b0946088c02283b321152cce014802b0ba20ed45a3492b84ba1c1c96985d11906083436f873d076a0ea44958b5f044e2ccc58b8b2d16762ff60388bf388760e5a5afc4fb260124ae2e883b50766320c10686e70d5632cc4958c03170233ec593c19725591c1e0a0930b04b917462e88141190612cc12e835f17fa2c9c6638c2504121b7c37386870d564bec3838b31008a088c251931b076e2d9c5f992ac8e0f17445938cc7190612cc12e82090dbe1a1c97d86e10d161b9c34f86f5171631e42608bfd006a13a4275837900ba19c429883af262a1c1c6464b2797fa174464184b316be2c9c012820b0dbe1b9c37086870d3e1a2c94a4b278ba2320c2598b270056300c97d8b290e8d300e0a0825d06be30dc5a18bc1008a4c6c2518222964f320c2e88bfd0966097410586e70d564c0c12e83b7044e2c5c12c8b2696bf320c259825d1716321c10486df0dce1a1c35592fb25f209745c583b716be02ec9824bfd8ba2320c259825d171631d4012820b0dbe1b9c37086870d3e1a2c6019295190e09445fe5295898200d4274805d07ba0de2601c5d1198e09446014c7598ea32ce0a0825d06ba0d7c25084a7044600540228297164531d62e8892b04ba089c1288b209257050412e835d06be30dc6098b430496011400c92e88ba3320c259825d171624ac97a85d118ea13f46598bfc98eb320c2a384b32199174649592f504ba2e2c63c8c0309fa1742495cc83096609745c5892b18f231d42a384fb219b082484dd0c70a3524ae64184b3125632ce99b8bf78f4a2ca6374820894bf00d484d492b991a13ec2e8c25d0282309498492d31966320c260836b0966082436f86e70dba1a7c2aa855b263633345d2829d044e00ac622930d1661050664184b325de05041da83b10ba20dac260820b0dbe1b8c37087ab0d1624ac99b8c8d197a13ec84c86dd0c3e159c6668405196524ae0a083b1076a0edc12e9335260517460a083b1076a0edc9778c83096609745c58c8718f231d42a384fb0627146c133d2950f61050686692ef190612cc12e835d06a60d7c1138bf7044a082c36f86e70dc21a1c34f868b16520dac2609337161a2cc4622803500be4bc427584e906f604b417482e70b7e168c2e8892b0282297c1898266a66f1304996c54709d12ca69778c83096609741138bf704161b9c355869f17162ca45af8c7925ef431405d800900b92fde86692ef190612cc12e8b8b0752082c97b86df0dce1b8c5af8c7518fe1cf435587ab17ed4cae1cb809508b2426297bc25d044e43349778c830966082c97b8b170dc61eac37386ab0dbe1cf41d492ef190612cc59d8b2d17ef426427d8bf6a5ef4bbc64184b304161b8434586e30f561b9c34f86df0d0e13041b583a9219a0d4c01a931309d60dec218846d25e2339c64c8c09213209343128c68a19b43349778c83096609745c58c870982089c5a1803525ee082c34386e70dc20dec34f868b262613ac2188ceea19b))) (q (q (ReplayFast.packedGroup 6 0x1bee37d8987880a2eba37dc4fb000e10ec5fe87530e9e1cf437d87630f4e30c45ca8987172212bc84c8625049a2e5a4c3c007095e442c84c83070c2618945cb82a106a1261618490fc930315bc06b82a3052924760cd8094887b11c423a8acd07b22b3a003c43d000e10142058cf919ba33b45df813d168225146428411123a0ec41da8ca5198a10ec4c0491d887a101466e8ced000e102c5df813d16822514642841119f211d40e681d516fe06ac0cb89da921300fc26483788d53156c41290a8887b33b421e8d0d0cae193c23884750d520edc1da891c8d53197432785e3000e11c4884443d800e193c238865d19da178c8848d0d16fe1aa4676864f087a2424652865708e211d41d483af123b33e46628d090c6211ec30f8afa921333e40388945190a0dac003847508e610ec66e90e9080e30d45df80c9004e065c09f80f518b21ae4342803f04562fc2361c43b13b91aa63548ca50c9e197467685e307522d045bf8007025a11c423a8cc501762422354cb41087a33e421d8cdd000e101c5df813d19d91536346874d25d110f6003864f08e211d432e847319da178c21e907d15e910f6238847508e610c497243738d8603ba003c00719ba247468686a90a2210f4652854d0cae193c238865d08e633b42f18cf90c6210ec30f8b03085a2c021a0c4fb08760e42003c6a9123a343425a843d194a13ec1b683410a9a076c23a81cd08e643a42038c35177e15740648cf902b21f8c4a287c30f96321439e86dd0d820dcc00380f2928b11d423b933e8d531aa44a28b7e8d531aa448ec3410a9a076c23a81cd08ee10142058cdd19da0564208933f19091aa667c8d0d087a32940388d09123a1aa45df8197012a1aac3738780923b009c5df86a9887a32942038cdd087611c42398ced15aa11ec1d98cc4887b10f466e86a9080e2efa354c3b116fe009c2e08c1100de11d4239843d19ba43a461a80c919f2065c04a86a90d7e03ba468c6e7225d17062398477087f021428683a6887b153467684111262321220ac6e9225d104e2b782948683261c1a085c119f211c44cb8473132611dc4c2891d0a9a2c54233840919da337420a841308fe11f421f843d1336234429880a721b1261e2e0847119f211cc48fc91f039a07544a9c09f03550d0667c85c112a60d0448e82a71235254e67c847108e6170448f81cd03aa31c40d78625128b096c684491d99f2170448d891d177e33e423884730b82041c48f491d9a1a33e423884730b82247c0c48341039a075407381ad123a0a6461a80c9005612e4491d29f01d9247667c85c1123711c423992b28b83170448e891b128a06244918bbf005617043098cf90a9a2c5432b864f08e2343431884b9128e03dc49e86c10cf61f2c4c485a30b1125162e08cf908e211cc4a3894508ae24424a5c43b12ed250e23a847321d124c623a847308ee0e141c384a100260e9a491c6570c9e102c29486309237170432b864f123a18d22e0c3410cae193c2e0891b0b3618d248dc613053218bc1528c351a1a2efc064855d097200ac0798825a24e161a2e0c6570c9e18dc15386308a9307340ea84731322115c492834d12850d0667c86570c9e19742398c59126217944c386310c6a252c1a689ef0682264422b8924868333e462c864f0cba24c42f289870cae18c44a58635069a27bc1a08d0d162a076c23986730b821524412896905ca27ac4a945498a22119c23b8457123624542fe8549124527be0ed84710cba209c4ca896b05ca25544f5c52313cf0b6c16e8281043e12b24a5c9310cae193c4c386350c6219742f28d0d18b233e458a8471129617044a3867313131444233847308ee25144a0845712220d1c49d89490bfa152629883d90a91261e67c847108e64acc67c84710c9e197449885e51a1a31644c4898f130e26524c7c47108e6247c0e681d508ee115491a89850ce6041c0d581ad01120cb4468897107b607d40539188931311cc327865d126217946868c591322261e2e68cec926333e42388473123a24c42cd891f923e261c4c7845b1325261e22b8459132d24c648e8c5919f207340ea89311287041c0d6493183b61974239834d05420b6c498895312d20b942cc8990926311c4239893112d625541728599132924c622a897112b20b942cc9234923b33e42a6847108e6251c4a28455129a16544a5842d19d91536238847508e615344c3898919f2115c22a891d131a24c42cd89429263195c32784750c6a0d344a14907815a46fa2a6c1db039a15340ad8cf908ea11cc081890713b6115c5654907820a11c423a8a56920b273c242490388ea11cc22a845b13d523be238847708ea23dc56683db157d232e065855b21d5153646584750a9a0b84556847508e62bcc23b8aed08e22be40ed81cd0cf607dc86a87370d6a241c05383db01821f6c02a845702b2040c4f7454d85c211d423b89050cee23bc55181f721aa1cdc39a878b0f76240c239847708ea2ba432b864f07be43d4935854d08ae2bbc28889e7069e18da477c67705c211d429883d90aa21efc3e086b50e7244c44778aa923b60224498490585c211c423a847715d62aac48293458cf214c40f983dd15e34d0c1b44aa98cee0f7c87a89cfa29215424c5c6a70d192606238847508e611dc5788af307b22ba24b3c67906c524c623a81d508e644c4554845722ce) (ReplayFast.packedGroup 6 0x11fe1c6843d08fe104423a81cd03aa2bb44ed840b03552bb6208847108ea11cc5658457159911fe21e8405077e07340ea84df16e20fac0cb80e7035611fc576813f0456312a576c43d09be10145b883eb032e009c07b86bf0dca264a23fc0e703b607340ac8b35027a246221ec405071a11fc1d8847508ee0edc1da843d1982336c6508cff0a8e0ef42088aec887b2bf41b8847508ee2e6c208843b157e10f46484afd88ea11cc57e841115952bf6238847319c632dc2a3847b15f911fe1c6837119d20ec464d840519aa10ec1d88c9b076a11fa595c0cb019230aa58fc47508e615b42014b1581964b02585c56f0b392a8e015930a877f0efc5f449f3854216724f7c43b266a2ff24f5c47108ee49244ef43bf871a137c1df847508ee0fac4c38b4f080e0ec45f28bdd08222afc1de83b517c10efe073864f08e211d40e681d50cba11cc26f8bed077e2f741d88b4f0356065c4ed89df13ba10b422a8aa313ca16542f143bf871a2c2c0738475039a07545f683bf17f227ac2028b4f03562f940cb841113b50efe327865d09be15ec2e485e3077d27ae1d88bdd08ea11cc5f6840517ca263e208843b15951aa63a286e6871b137c3548987071a101c603438d89be1aa41f58b6113d62c7c01284b30a920dbc4f989ef0ab60e3458a84f5175e263c63b438d8d52137c1f58b6108ea11dc1c6825b13e627bc2ad836f09be1aa41f58b6113d62c7c01284b30a922fd458a84f509f62ebc5ee49f38d521e9626f8aac8d5327cc4f58b1f004a12cc09e8c570d52250c60380cb25410976012825d0f4927ae4a28b2a932300ac986498f89fe13ec5ff825519111e7e015820e8d5311d423b8bce8a931304261854913e51a4e0cc86230d5115263cf84c109862e844f785c9177e197426f864f0bc61a4c17e8473132211c44ca89eb0a92263a3cfcbd90986130432e84df0c9e2e842f189ef0b92261c3cf89ea97b313042618bd90d252e8634984c10986137c5d08bd915592e865d084c309822c7c24984df004a083c37386c10d3e017c0058c1097431a4c26084c3174130465568bdf805603ca5ecc13d163e2e864a2822b17b11a4e26184c1182a301c5d084df1822261c1f58b610926126c1d88693081627bc5ef87c30f9a1d7c374820f000a0fd421d89ea982b137c6088407130d2f3e60f838d179d30460ed81cd01ce056c26084c313e62e8409f865d09be193c2f585d312f9301e23a847717ca0e3463d4bdf8926126c3834b2b844e2f6258fc47508ee2cac1c68b1e977f15ec26084c30c9e197426f85e317be27ca5d0c47508ee310c1c68bd296c311d423b8b60972b082c00283f4969700945a54b91a0ee1a5a23fccbb08fe31f2350c6a10e8d2d2e0199082955b102c4c3c3eb1696261c12d8bc4930f0fac5a5898707622e824c3c987000e12cc5568ba907d60ed45a54aad97222ab45e48b9506da1e4c3d585470a2e187c5dd4baf88e611dc03d83a6972313ec27e8ba10b822e424c3c98707d62d2c003847108e62eec1d88ba108760ed45d4854715fa11ec5da4b9588ea11cc2ad855d175e43a45ca4b9b88ee338c65b8c9518f6151c1de8ac4972f344c682862518e52e36655843b19c52bce30f857e95df156c2c243eb87d62bbc579847708e20ea49438cca96ff00640844b4180661fa257cc4fd15eb00a42598af895e72bd457984fd07d600a400384b307522be45d44b15a4c6083257ac3eb15e60ea427e8029000e12cc57a8af984ce4bd257ac029096633041338b6308163342579c3eb15de17040148c15000e303457984b30752301c2a390c908e211cc22c845b15f92bce01484b308e611dc4c986e70dc61aac3d5809500d20e9c27a85c125ea0ea46034aef875e0faa575c0d702112ba61de8908955710445684219898600cc10c46fb893616121f5c089039a075437d83eb177606ac5554aad88ea11dc26184c1171a0e345cd4aab9792001c32784710cba2ed42f185c913eb27d4551c9e308ae2b7a4fac47315b111fe2398477077a2b021f5c6fb07d627d423f84070c9e19742f1879f08e6335421d8ad888ff0fac37d89f5080e001c55184b10b9233542ad843b000e11cc23b8ac1155627cc63e84c3128a11fc59c84fb19e20ecc65d80bb11f12aae26083bd08fe32ec27d83b319e12a8e238847319ea339421d8ad508ea11cc2168aca94af295c2e585c9189d295e67a85d318bd27d60038cb114ae27d42e48c9a94af193c32e85e293eb326c3cfc47108ea11cc56c8adf15a2490c22b810313c51a4e23a8477098613045ee838d18ed11fe1b6869317f911f63cf87c487830d0c0d743bf88e211d4233847308ee2b1c56f8ad915a20f041df847f08fa110c2208419082e43624f9c47508ee2fa41c68c7c93df11d423b8bf9071a322a3d1c0d705290fae37d80071942341403889ef000e3414258864f0cba101c66d85e319d217244f5836d08e211d4239847713e61044640838d128a2fb459e803309d61e743d186850d3e0fac83e805e93e711d456849ef93d600040028021167a101c4a28cdb19d232042ad841125b927ae23a8477098613044f4cbed071a32024cbd1490a9d1bee04481cd03aa102c5dd8ba103561bec5e28405177602240e681d5035611c42398477175e10ec12c8b97033627a44f989f507b20ecc5d44993896642ea4c4c43b1861)) (q (ReplayFast.packedGroup 6 0x3f947f3907d1c0d270e0b481671509244e48989c2a70f07bc17493baa6f34e1c9bc491385d2244a928c65b09a604a49284a7783ee07bc4bc495583ee07bc41347678ece29dc174895493d705a422b89eaa77f12cc0db53bd88ae225a9ddc67906d14ee62149244a76f19e42a7514f8cee453a9dac43315354ece0fb867b090e435c8ad454b8cf2152a9d8c13d1cc54ebe33c854b275b45448af49e785e24d4c4f353ab93be10cc48c4921a70e07bc0f48920a75317d40b48459088d270e4e182e312491c9e62c8727235929de3b38a76a4b7496c56f4a9395260cc419a89ca952727f41978a92919f233c15a4a7b933a0b8c53d53a7a65a12b2890c673085a448436153a5839e075c0439066a74706ec18b53a182f6459a9cfc03f04354e7608381b08fe319a421987f08fbf1f7c8d6539b838e43429c9c67527254b7699a924491ab07bc0f288d4a22b3e5c2e48f9a94ff3e4c81685cb2051274619e832891e717d453f48e988aa2742472c1f7090d04060809114919f0cf496e48c5919e231417482e711c9233e47988cf05c623a29ccc1c509214e5e0e382dca6fb36649be8f929227245c1728912a72b00a46e453938cd22ada9c8c33d04fa32ca9c7c243010d4e36219889886cb19d41b249c78662271a559c56f052529e633986751565255e4ab82e512d9285653c8a14a19700948658206a7170fec2135389953a2b8c174897aa70f07dc0f581f1122d4e165ec925ea7072954527845514994e064da89b708aa26ea9adc46d26b54dfe283824aa6fb04ec74d537b982a4912928c4d307092ac632a864d0b2218ca4ebc9d708ae2ac2922d24524a10a2e5ec828a9dc7130c771537992d607944e9537785d224fa9bac6750cf22b8a9b9c99f066a282a9b8c6630caa198432684d5044505de571842d159d05d60fc810105fa13640d6806502ea05dc00f820505594dbe2e59044a3cb080c102888b23ca21c29b6d35310c51f7e3ef9284a6d705a40e153698ed61cda9b3c2e105b14d963ab8736a6c7005c1c45361820a0bf40ae518d85e646329afc1f507b6121a91ac4a3094e14fa364d2350d914d761fc8426a6b7168c948535985fe166493b535787fa0e6c225535582f20cfc13e8326a6a7080410282d8a40f32241998167240d4d4626584f2a69f009486590a0975f14f45d7534d850a0c9a9a5c3fd17f1427684e8bbea693195432d83f90b2615e29a3c64d0cb60bfc2c785e4a6770fe4094c427084604a41c445658aca161a99cc2050aee12b299bc02f00b9025e1728096a31b0a048c65335a0d610a2996c3f922054c5e0f588d48da317d40b486270da2067a8cdc11323354c360658aa2a6170bc497c498b93160252981c673090d4be613e90aca5eb04ac16f52e58c9a196c2f152dd852e0ac2959c047079d455e0e2844e94f30ba41718a78980f073c16f46898222301a2f6c5ed0d111cee33d91570e75107e2d1841ea54319dc24344818cee120294fc4c1237949c62198a9ea4df18943108fb2a4d718543ca5267804a428401a90caa4c704ac16e4b8b97161b7a924c025005234b228cc5190dc5490e26493388f7b07a419a87bc8ee71dcc3984749875211420dbc02921624c120d2c0292162024a0d1c749072d05360d181b5034905260a681b7029148d63888c06a45303243f35227953a29bc171897aa33707bc8cd51eb808610aa8f2c185065505ce0b9868ca3bf1a5c02e51bf8b4a044486c51b18ce607c421984868e8b1bc43a290cea2fb10c48be51af8862433a8c7c0d70525462e2e5904aa313041415a40978b4a1762049c0970006024a890d121090d45ee1848f60a293004c033513d808e0e2289bc55d019209ea893c0c90de5016e012805aa19b12dc8664ca78ace329a851c0292145442601491dea1ef0db489b50e388624c5a86ac46d244d43260f890f68e0f12c4383507d80524c22686c06f12392bce25a8af29a1312bc9964cf980424c0a62bc02b18ad33b60f5926699bb07cc8c54be189962f825cdc1f517350e36216838c999712bc99b4cc5895e4be262ec35b18b932ae0f991b0994b07d48c74bd9824e2f62645c11f267532261999270990b18149374c7783d245ea638c1fb23c931660f591ae98ab07f4871473b8cf61cea5f8c3e323d50efe1df8bf0847f01bc27e823e986b0e7c05783ce982b16f489e4c11899613343324c078b4a0b2a5ffc3f717f123e656a88f907b62b025fcc17b089d2fd6027838697cb073c0e381aa874f14141d34be18a0212b25eec04b03c12f6610e82dc8d330324551405b8d32016a5e7d1c105292efe0f781469047208c25648c183d207cc0f788c08d8710b436148ad915a10bc45b4baf8a7612b25d0c65507a12e6e05283df245243d23edc67b0fb52d8605383dd0a620f125a7c64d0caa18c257ec67d0bc52bb62cc85e893d707ac0cf499583d606823b3c2e505c62652361c67301c111fe3c78739226110f6238847315aa277422d8ada871b19cc0f8876724c908ae0e681d509be101421e822b16ea33541f580e70356137c1f58ce9032e11cc1c683a90d86326a1c6c9eb197508ae202847f19b6102c26f838d0822261c06584df130e15241c6843d08fe0efc5bd8aed15fa04fc1158c5495fb009c8ef80f319fe1ae41d783b30d0e328466083bd06ed2bb60ed8475039a056459e813d12e9) (ReplayFast.packedGroup 6 0x44ba477c4c309d11c4e1ae835f05360a3a36ac4330e661f4c3b486c505d207dc86b8673083e044c2ec86c3248e12c401a90948a4b1494319437589fa147a01cc03908e211dc1da9287198108b623a847728ad00e65bd803919420ebc67f912f0dc61eac2e08c0d09fa12dc4f48b3d0752146c66085470466001a01cc9e9167a2514640847508ee00e425b84b919fe34141d984051982336c674803d877a104455f403996f601c44f48b3d128a3204014820b007a08b401c8d04807b2514640847108ee2eec2038ce919b610444778bec80735194014820b0dca1ecc37386c10dbe1d7c37a807106d62c4c238846708ee518c0088991258203d42c38573007e00f401c8c6f03ca062c34886d503861e0c39087130fe2495c63f8c331912250c87e8cdb181a0fcc18d8375151d08b6373894519020daca339463002200fc116934a93d32dec4f48d05097251a465085c1181a0ea40db80bb198151a64f48d0509722dec038802908e211dc10586e70d5651a24f4d46b08ea11dc019803513d151ae5bd946d19421704606806f080a336c1b7946aa8db2dec1b6807128d751aca319466a8d700a423884770d1a1a9ca34c09101762fb61f28cc0845b08b45f6546788162eea94bc4b9252e4f0aa31c0cb0192518aa32c55d0ab6518e619894319b551862ad83f4a37712cc85091bb24952e2e5c5820aa8bf07f40ad448388b607ac24150d7890e435c9dd545d82f607ec0d6545b814a474aa2cc58d0959515e2678384a8ab122c0e28405089e514e3248488a1bb073c86e53d387ee4f4c911544f8306513a904d2090c4d514694c84ac874b50f425683a508a11bde941802b01921bda5fcc56b0ada2fe2a22c1850c1e0c9a3f2c7e50e720d9aa1fd0812845482e1eb920b09125144905943f07ae192ca229222a8a311bc2368abf24162fc4a1f544f82fe007aa25c30102b9482e2378469158650fc90583f7289551363269351046a179aa25c46d08d22b32905d43f07360f5c905943e9743073c0eb8ba108a551261cd83d0a87f11ac234943f15a9511e32d83d2a8831a048d1543f88da11ac56583d7287e51042139445838e122aa20c3d72881510e0e384292883192c244543fa8820f5ca2184890916192c32681c708de11ac2368acb1582225c1fc842907a20df4a1f544387ae0724245544188d611a456a543f873a12b28ffc3cd079e19548ff520b8896113432a920aa87b181c30584aca87712e431193c2a8734d4427984cf07a550dea1594290efd33f6235846919fa101c22f8197178550d63408488a86700a4853439988de11ac03a84ff0731507e1c8941f285550c6235846908bd50be39e87a72131508e237846b284550b62ad846b08da0fbaa15c46b08d24bc2a14c6e90f0101ee03d801ea84f02eca08476f8ebe1dba3a1c7710e8501de03b807b07a10e46237846b09f60e42a12c4b30f3d508e0388392a84311ac23680cb07e1507e39e877681b3036400f541d8d0e4b0aa0dc03300bd506637a8073048205ac34254178ace09e2a0ac5d309dd504e27d8396a823008402e540f8d024462a06c67709094fae05693ea84eb0ae413a82068e7707dc39d46c9818e031406486c8a8170d7c2d98664a6bf01449af527fa4fe122aa04c1fd0915501e32683d2a6bf136c1c452998b7210a22dad1c1052115ce25c9298885716d43328573085515a62b585690cc94d5e3039356989f0cd44f54c4d989e31340f050958e661cdc3b4878b083e4d7c99790950f1950162d785ad0959149629284aca80714c41ee854ea7ff07cc9ff45d98b4610c42ec540185f6460a9ffd2730181107e0898431083d45368a693ba890f19dc24353fd846617a29fdc67d0c61121e0fa83df090d018e174913080c3018c0008060a7f30cfc91d53f7982213ca9fac5310a66285a9f9ca5111c64fc61ee8a48a7df07cc9e653e3813e07ec08181ab17ca4f8c88053ed83e60d9a9f5c53923864d7413553e9a4e602fa9f3c02b124545fe0f9917f01794f9626784f2a6c712949b153e3845e056a9f0c10303594f7e1ee928c80970e2c02583d0993b0b8c64e53a38e661cbc388871f27460b2a9eec5950c714f6e2cd8638a7b3089416f53d78b2e48c61a5863895fb165457e46ff8cf214cc37f8269037206f491846ff8dfe4394390872f063206d48af5393920e470c9aec7570e054d2e1158006a4bb07f407bc681092103c607b800501e12f2e0198bcb040d2aee04292f324ba007a55bc6770cda2aea557c9d3156e1164557492b804624aa4cbc243132d4cb6339939291ab07b446a52638b6a4d7253cc67114f11a261738688a32b14e48ca518d8b6e463291bc607269547ae2da932ca3d316f493148ad8c1648da415c46b23d11d960658764904f011c8f54823904622b441548239046209c21888a8904710cc2168822a7ab166c15952a584124a942c453d3839e113a4cbc18113a1023e0cb80f5001e023a240c677132e12028a5c6772296153a9e8c59b279f0d2c8c453cba7964eea782c4fb09fa3c129e6d15f279745449db52ed80ea4bb29e4c4b320a54f1e26191bca78b15742c353c38ab6161a9e0c03300b53efe1978fbe920b19dc482495185ca25425f7c06f17dd4de601a80331dc124864909378a68719e49a19160a0fb2b8c1728a6e9f7f059c61b4a6385ce298a542cfbf1fa2)))) (q (q (q (ReplayFast.packedGroup 6 0x207a9f0c1f927c1299e2b38a67194d301e102820104060c941918653180d52a6288825e90471444044825e8d2b08f434a44a982160b5a17ac4ab040a12a410084a516e652a417982f5104552a6102820116e612ac25484a52246500441154a78b2a17a2a52c59f252142f633b8531217a476aa3cc7bb20da0804298907f0aa20154a3c54a386b2081410082031e6a3c2476a830f29430c4416182c521b1527e2cf82dea93b029c9ff5151907e0cbc43d49679012201c19788008a97152c8a88966a93707cc9dd5499909e217c198884ca12b07cc84a549786624fb2a4ac20504060d14892549387ae0ee2a48c459282d523e17c9400a8ff0814101834327bd498625b8374962714a404f8b128baf0614a3f41478b4a044436287110fa6051c34485d701ce4982a46cae113be116456a4347a592460a0d6c3470359522e26184b309d552262d784dca90f093419553bda77a2262a42c333148d520e7018fd3032e39eaa40c1eb03d2079c478547f840a080c307832aa8fb07a40f388088c53116c31440d983ae02bc05880d902b52bc633c8af0a29b07bc8a68bbe88ff19ec23f547b8aa20844a3cc4df046d51de1ea83e4a8eb08cc57654738a6651ca8cec775233a1f3a38cc7190dc151ce108826a98eb0d540b48c74a8e316cc16e45f38be617c43c8546f8b4a0b942eb546d865e0d9a2f6c5ed00bd2396172913088ff11fc472531f89624c7c3c6513983ea44e2a35c33d04fa0ab28a2c16d2289309629c8c24a8d3027c91750958a62425261bc335186d1c2e2b3870aa8cf073c0ad476f886e1044068856707e71dbc1f954658cf215428eed1dd27d920ae1aa882b0e6e31daa31c1e902d2067aa0bc5f50cde189a4e5c029139548b69168c88a80316cc16c4709857230cc384875127151c2e068830904f61c2c87e53df82f20c8a96bc4b709f64bf251dd2d714754f3617c8292a73f0094189c4b7062533a613e82d905ae194c674538f8ca619242f3538b89924e7a9b5c0a5269b07d405f530387ae5022070c67101c14a161999284a5eb073c0e381aca5c348b4869452188261fbc06f852085f70bec8f352d7866a26aa51dca3b13551c9e4e68aa10e4e29f23ded22d0f794b2626b85bd17a1491e0c0938e8a0314042818664a47f149c256522f869206c2906c6490af147b63409178a31728cc4a482e3148545ae0928c2c95774bcc19e8aba99e716c49c54cef8cb619342f5458b8b1612b2673d18b208d334e3258426993304cc0628bde98070c24601824099071fbc8564c69824230b62d88426981307ac22b8484976307d49814b738b7a4bd237cc6f922152cde2619328962305149894a9180664b821f6c03506de1a1c34283ed25852a0e26d8225215a088a350c6a12625272e2ad85728787029c0f4835508de4eec9a2873726d60f0a4e4c5b328010f0e39a87bb0e6e1d5c35a867903e6500c29880a7095e0f0c05f84fb0116147c83d9412938b0cbc8b041a185c64f2a0a4c16706660682066c14918d227140668029139630240378be7139244bc67749cb8292093463449c9829247b2066c14918d2033412c8cee819b052463480cd138b095c5b940cd896e03341ae814918d206241a889c50c2645aa4e2c35d09fa13ec60492f3193105260a4832d0cb2194413ac5290c6d05260a48bb1065a03341ae81cb03a6339c0d68199135505262058b1119e6271467340cd819a30b49698cd319ce0524634827517620a8c67989c5a87612e44decb290f9909d60668c2d25a6334c673814918d20664065802b25ad05260668c2d25a60a8414f840c819b052467381cb0ca243440668c69241a3024184826d02820d740e9835f17620acc15681ad033215ec17089c5137a272416281f70cf60bfc1b48c83139505262058275004a2cdc0738ce70396194486880cd18d24834604830904da19641ae8cf3055e18d431182e102aa2a0c54889610cf6052213acce703960334634920d18120c240a081d903ba074c13a8c4d055233cc2ae90a7097248fa906d20d0052093c5b9520d86ba4bcc64c8251241a33ba48ec071123948360668c69264a339a588c40719a5033612c8cef049a302412b8b73225e1b7c37a8b1102820d4c03790ef2216098c06651ed84b231a210bc1610aba032436e8685042e1bca8cfc7370eae0f7429880a7233e029c1ee87370e6a1ad43dd80bf28064716044909d8a220ee284dc475238942561ee93cc87ff156c06592c882ff05fc1ff844c9a0b28544cc4cff86b204443694ce9839e0c9a61bc66f02d2116461b4cdb814e4f7a660c0a7241a2d82650c32f22c2059c9174c818c124d3263cc5b30bd5273e2998677090e0f7c4e74149829231be0f791ec98670344a0b4c0d81a231e4a0b4bed896608225ddce350b9638e25bdc4f109592c4e101825e8db7129427942db894213ca13fc5b305b509e613f82d6847f19d4089909d0bb1033601482070dce1aac36f86f5047e0c3c1888261019a0b14161809509fa12dc01482070dc61eac37386ab22da02440f390b7038619ac3cb40cd89fa12dc01482070dce1aac04a916b0052081c36f86f5047e098427e84b70dc61eac0b090770dd206dc85b81e70cd6033410d800d00762c4c36d40cd8936131c13c8797019a070a59ed10b0dea1b7c8974b138ac24362547c027032a02524f4c4b72136) (ReplayFast.packedGroup 6 0x45c41a821310e20814101816b224a211c055826110fa19ec102820302d64494294825f01121b6440340ab908e456c10a8737037a029405580a90d9e16aa109c205040605ac89288470a6621f208bc1150c8a11a40b7884706b6081410082131d760c3c08b853304ca223c8ad87370386044415d868d9d86217417e8828822f081410082131d7605bc188830f108e08f408a864508d20d6c346826b022e1c0c38081c3058e191a346c16b0a520804423816f015a05ac309820304be3b7425b851f0f4e1cf497683b11da516a6294816a842b456c873826a842705bc423823d022a1914234816b0c260d6c102826304c2085434686c30cf6456c397821302ce0c5429487f50f2a3cec2d484b7217d084e8ad8737040a211c109864508d205ac1ad81c302220af47968529040a3cec25b820304be022433d822f1ab6016c9cf86d987be4a2a361c64508d2080c0b58809111e19dc1ef94a30a520ed412f468d908e0984131846906b60c3c08b94a08c8b07dc0f58836822f19ec33b888e822b06e4435816f108e0814101816b224a21ec11d883f0c8a059c3fc884706b622344099481116a2714052928d0e6e482c36786b50386067405e8111022e045401185ec8c8b05ac1018641811217ee294825e837306e4446883f040a08045b988a908da07a4101816b224a21ec0b388470a52204c05282cd0e6e4fb41b0867505c2500445b42cd82d6211c1ad82050402070c08582cc83730814101816b224a06e40b184c70a52097c044915b0e6e1ad42fd8835100205c48ed883d22de20ea2fdc163040a080c0b5912502ce05a4403887923b645bc43a44c790e2059c41b41b9908e131c0528809108e131c0528801108e05bc263915b0e6e1b3c13080a9015602940dc85ab8402081475d816b0c26080c294825f1dba022427e84b7033a1fcc28f80c900561eac34644c782d614a4a478469040a08045b9816b108e0d6c8e5863905be0b64645857b02160b844aa86910e5e1f448ad88890d862242166d1cb05bd06fe014929a82df06fc0b7888d107e211c40988b521f2439c4e2416f837e211c101816f101220dc44780a503ce19dc87c83df0e06439435a87b5017e208c949416f908e080c0fb816f10022104052853321f20f7c38190e50d6a1ed405f8823276d05be0b58847040a0804101832f02ce3ae477f915b0e5e439438f83190c8217ec2fc8269014a02ac05487f302de3c0c15c8529100a472c16c41bf840a080c0b59125108e20d443d887103d6201c052887d0a6643e41ef870310ae1e2c35a915b21ea066c05f41b58b360aba0b7c203040a3bfc1008eb9046208bc7858d4f098612cc01286d90f2200443a8826f244105ae45081b5110605ac0f981ef0ffe0bf4401416b910619bc0da82e1040a080c1b4816b0bde19042fa85f7064a21e443e880710ae0f741ef887517e221ea0b5c8830cde06d41708369046208bc0b582f705fa212c0df816f100506fe423853310b905be42e872f0cde211c1ad885724161e5460e94b482d7220c33781b505c20da4397884702d605bc0df84c70a660b841668368898f131c43642cd908e0294397873706b60814100885724161e540e1859f02160b7c43241bf908e08141008815100a14cc5b98c07291e203c403935b102d05be441866f036a0b841b4816b0e6e05bc40581bb86d21cbc423835b1136215c90594b50f2905be423835b0c8a14cc40a8829014a04440e1416b8e661c4444181b5045e0b844238205040606ec0b18323037e190c299887d0ff60cc40b5816f098e21b416682631796353a263c2f110b906fe102820302c60c8c0df81bd0e5e4394441866f036a08c4117884706b609ac1348795098e378c5eb85ab0b4651fca4c830f1ab6488413b91e4a9332184a47887ea8ff0cc4a4c82f110c14796012820697af1cbc87281bd108e09a4102820302c60c8c407887711562f5c42b4de38e5e43940de884704d201cc13582050406058c1918de30fe6201c198816b061e2f2c6ad4de3840a08045b9872f21ca06f4423826b06b619bc0df8795098e080c0b18323183a21b443e85a5058a0cc46ad8f39188300948de4c1d8e5e43940de884704d2081410181630646215c4398bd786620c3c6ad8f390176151c6f1825b1e75215e39a87bb0e6e1ad44238203276e208c65541b5a95e06d442744a98bde17d42fb91e4836b2f5c0da94af108e081410082030cde5264401885710ba07cc9f6846d0a661cdc39790e50952058c60e832305b2529442644a9908e200c052835b040a0804a5c84a903852f5ea57885e836b52bc42f8205295e08045b994b717ae51fc0da866f29320d9c3978c1da1ca081410181630646211c1ad88031096217442690f90a6617dc18787950f9e0afc7964bd7840a080442f9499183a2f5c62082b9109551fea57885f296e08141008b73295e5264a3f81e918ee1cdc39790e52973211c1ad82051006212c42e80a50a66070c13582c3057a3cb2a3fd4af296e5264337820504022dcc42388031096217441793ed0a6651fc39794b525222132a5bd4af109d52d639790e50e6e0d6c05281f30f9e52ce16481c2a96319bc9f68c77100152be10294ad855e102c1564695862e1a5418c4bcb804a2f2aa4cd49928fe0cd4417548f840a0804a474c63a416318aa55c74d25d925564aa888d03e2)) (q (ReplayFast.packedGroup 6 0x11bc33585f703ce211c052853306b6085440f82fd28f205bc39186d70c8e0b1c644421588de211c052853306b609c443182150222224436b82ff28f109c62378847014a0d6c102820116e60bc4444947902261b5a137c0ab03120d4444d832d108e02942998201268619e49f7928d27da137c257808b011a1cdc39786b521ca1c7c3ba90f904d6015401984fd098608dc17f82f105fa1ff427687f710ea219c644826f04e243aa276c847014a14cc33c80ab065a4fb439790e504d61cdc35a8775006643e43ab928d011a022c9f781e708de45545b0836d09da059c0b291f5221513b642380a501560cb49f6872f21ca09ac39b835b038613b440e887310351ff60f38847014a220445387fd217e22fc437882d02ce11bc2fc8214898b1314a4a88a0898b02ac262833d10051316309818901560cf4262885490e752d4948486d908e0d6c102820116e6523c4448891085a168c8878bb090d7116c8ac888e90bf205442081e7108e14e423780ab065a0d6c10282010cde52c439b872f18ba1e54085859f296a0b7c43644ed8226044427644c5908e14e4237882f03ce217c055832d06b60d4442783070bae19bc63b88590e6e1cbc39885f508b246a4396875721ca1e543e48627096a11248ca8907098a155c87b48698a662bc2432c04f17b921863c7873900c5215e058801e838307040a5484385e6479a41dc34b27b520a60bd93e090470f7c0fa913a8e0f12e44de8706901f000400580f28e8b43440e3922289df0d3c0d844ed8e8a4e2a249c4ef092613b23fdc02318251fe6200856f01c91fd684f850b28b11f7624e87dc8fe3156c3ebcb6318022bca3e8c02b253505be102820102de218a3c3c25901551d461a181088e27095c05546d983e60da2368c66f292d1b0e19a94908d1b14cca32405180a22a0a322c6030c6119060fb90d6836b12ac0da419d8b5a067213cc12304f117ee33d8ab68b57035c38945a9a4162e9a188d20b197d0bd69058c04859b482c5b442bba4163322145d20b191d09d69058cb484cb482c6674261a4162c3210ac359237d023e013808e8377116436841b980522fba0dac5b705150676251933a82d70d6486a411783ca1fc204bc675012d02ae0558b1302d5038621991b105ce051c3c340ab81c202ac08b882e81570384400819d02d602ac42388410a6620dc0f9827522bd0676070882f040a080c0b5912501c220d44008837108206d4419819d045e52ba0cec679108e14cc0f98201046e0b84915830d061606ea070c0e1102a0814101816b224a201c0b38967101251f44e287370d9e06e410a80e70c82067210ac20527aa05aa0dcc0e11005045e11894ae81c3211c070811703ce02940b580ab040a080c892835b040208545b98265037221f4455816708da0984348872f05750986102820116e622ac089848d105106e6102884703ce02940b58203224a0d6c299867922be1cbc0dc90e521f21f3c166869102ce098443c42cd908e14cc102820116e60adc1ad810b05ae0b7c2cf8795059a08141888231045e3ce46ad929504ee4282166c205040605ac892887702260b32132c2050402085442380e1022e079c052816b040644941ad846b02d20994299867922be1cdc39781c302160b7c2cf87950bfa21ca132c847014a0814100826505774fb41b0867505c2500445d4265840a08045b988ab08d6211c1ad87370386042c08982d705ee20a210ac84701c2045c0f380a501560814101816b224a0d6c100821504ca11ac0b482bb10fa21b445d85fd0cea0b942d293ed0e6e4e8c0e1811105861a3215dc1e705750b36246881c8577211c299915f02d609d633f91a310ad099610a80e1022e079c44d915f0372211c0f3811722be1cbc33c853302d602ac33f835b04ca22c443485a50f2a17bc13a4265822e211c299816b015609861098511230e0f5c8ec42158b5205ac31c859502d5084e33f90de8373211c299920b10ad03860f38847014a05ac055867f040a080c89284c7111e06e412d86390c6e472c2bd85ef0c06222c23580e110c6084c2ca88908427222c23588470a660d6c33891bf091a207a070c20504022dcc166948f05b2322c44487d711220b8440f843101c106e60b582030bf5045e0dc832f022d06d60b58205036906e6102820302d644940dc821310c206d617881b484270814101816b224a21c40558213103a0444171887d108e079c0528205040605ac892835b0a664eec397885724160f74348887502d22fc443c421382d6123405541b9909a0cbc42740ab8156045e0b5884f022b14a49ed40ab840605ac2fd8205040605ac89280ab22a204544238117065e21f4426853312ce096c1ef885711ca4f5c43f411781560814101816b224a20bc42388410a66454408b811512ce096c42b88e527ae210a08ac1b9022a22320dcc115111e04540558205040605ac8928863109e259c102820116e62224101816b224a131c33b884706b602941ef90c905e205be891881e822b02ac0b78205040605ac892884706b608048a884690c8a19ec08a8835106621041868533105e0bd408b92a10f061e3c3ca87390b3e4d9c898411787be259a08ac16b0a520814101816b224a02ac19793db109902ae0dc81150156218c33d816b108e080c436852904be022440283df19b902ae08a864502de0814101816b224a) (ReplayFast.packedGroup 6 0x2b9c23a85870c6b10b4569458788e22b82047c231011d0efe23a8473184643a464a408f8cae193c00383bf0966023c2c3802b0c6a18c41da8813101a1b24349862307d62042409c3b508e211dc9438cd08d9300ac10786e50dc61ecc3d5880d0d9212742ad88110c3e145c2a38a5518ca0a64613481188ea11cc61c90e919c51b2696f86c8901b00ac10786e50f6615745f186c98fc633c231ac3bf04b6023a2c3c007077e023c25985870c6a095c6394635800e12cc1df808f0b0e193c238865d08ee095c1da8c650bc631ac2e4925a8b0f261c1db832d101a195c327832d0c6a001c23983b50762101c2c383eb171a2b6a2c3c4731a2633446588ce50a8e10ec56b43eb84121b9437187b30f5605562c3849d2181023e00384b3011e2e241f580e703b6193c2388475039a19742f18cf5248a08bc0ac408f800e0b840ed864f08e211d432e808f02d6261c2f18b75248a17240aa908913e905ae073802b041e1b943d9840d12862d5c5f18b74811f001c2a4847108ea07340ea846707d6065c01480e703562a8c107800b0192031c36f86e70dca41dc36086ab0f66425c10d80f1011e0d6c05281ed02d61b244f689030b1117f62fe89e4901b188c5cb4809885e2b4a403cc4d167204ec5da480580661fea401d0e91895200601591bc8fff30ac2088c1e8fe7326c21d8cd48b23164425647df8332319a3eac69f0ff51d662ca911c8c53027c0d845fd938e27322ebc95b122a0cc448b45238a465012263c105289512a62c784ac87ff2afc563843112e50c5e55f842f12e509be05780b1244908f609d83fe84770a5c149829924b1085e4db845914b5080629993ae82df02ac10b816f04de20620b7c21702de02ac4288349067a0d2c11d8881108a22f40b381f3108e0294055832d06b6081410085330cf2458439b872f21ca1c7c3e790f9047a22cc23590d30bfa070ca5087950216527c437423d908e14cc055832d17e222e41ef84c7194908ee055834b1125085e055832d108e081425487f310062054335880906920cf440094b1100e07a439987370e5e1cc42fb81670e221b3c38f87c919420c5c11d823d0c5214542eb91051f7e067c2bd80e7004e0ac498282ff05fa0bc435188170ffe201410b92568baf05bc22d85d68c5317dc0b780ab065a18a494285d7902611645f88810895312a40b783bb01560cb42eb8349067a1d64447884110fa07cc337836702ce17dc39b87310d9e1f243ea88af07362fc445a845b132a471431447d58cde0d9c39887c90e6e1cb42fb8459186e11248d587ed217241ec3ef4759815605bc25485d7067a0d241dd832d108e1d6441a887122c2464c39b872f10f61cb48728bf121f2207443c47598cd6211c29980ab02de12a42eb8349014a0eec196835b040a08042fb87590faa07cc8af87370e5e1ce487287cf101a20f4235817103861e5440d810b0b3e0b7c419480d908e14cc055832d03e6457c39790e50f9e029444b816701560cb48af87310f921cbc38f87370e5a17dc33588470a660d6c235845918ea11243ca87ed00760db434a47d58cd602ac19688371116079c23584590faa1b3c3968149089202343ef87530dd2081a3efd2ed25d21f7a3eac5f70cd6211c299835b0e061c943cb87cf1912167c162886305e24db23acc4a9015605bc1cd875584b2095c1dc42718e6a1eec335853307be464c94982710aa1175e42380a5077602ac196885d109e14cc33581f322be1cdc39787390e5a439487c87cf0bae0d0c04f884d0bee1d5442c839b17e20ee442d851107be4fba3aac84706b60814100846b02e21e540e1881b0b3e042c16f884a8baf184c0558351105e0c1c2eb87d508922162254c3d702de02ac19683e30952204c401880922b2116c1a48800895312a40f9880d0eb112a6254885d116a02ac196834910d62102254c66b09521e2c44c8c59090a214442385330c2602ac1968349106e52c4263c75527dd12a6055832d0e6e457c44680ab065a1cdc8af8847014a14cc381826b21f21c94335884f08d2211c052835b01560d2419e8837095221c4263886d19125284431481d8faa112240dd4b30f3520360fa81ed111a4f8c40f480b87c650d23fec6a32559085685080250dbe1b9c10a86e08fef10c48cd475983ea079c41f4755908e1cd43dd868d1142116c13846b783f2459c08194668d4b029441144ed839212420b7c16f10ba05bc05588a5111e0d241a5833d108222f443e85f702ce217a0b7c16f10160f7444a44c583ea029433b84690a661d643aa87050d6e1ed487c826b018202fc94985510066008427e84af0a3e1e9c3d786f520ee1a7c355910b252a017c956816719fd0b1e1fb842484e3145429981f5014a19dc234835b0e6e1cbc3c586b521ca121c24280c1017e43e41358619004201bc26187950b861a920b7c16f107202ac1a4885082df211c44d8533098a05bc406880704e220643358167108e02b423780ab065a0814100947d10120d9c39b872f18ba4394948810b04d6167c16482df100909c6055826f8696200a0b7c847014a226c29980ab065a08040b786130696220c9a1867927de4a349f684df095e023439b872f0d6a43943ba90f904d601540198375098608dc3d387af0f52085683b869f0d16086c15b84eb258a017a0b7c89b098a0624055835104de21c44498887098e))) (q (q (ReplayFast.packedGroup 6 0x127e25a84fb06da10ec2ad8793093e1d343b1880c903f513c1d18086903310f4318835d06a1205e1d1844c902b294452483d9149d204e22d845513b906060c0881182fa007a403c68b0925200ea21848a8fff0d7c08f81e08feb21848d847f39b1602ec7ec42f385e604023efc027032e42a23d2c4b120e11d0e0b087168d7f49b409184028ccb0c0c0ae466185e24e1232ec4b70411001e00388648caf001c3fa45b5800e16d2280c0070a0110ae003842a8c9f001c5e745c1800e4fda2b4c0070ad1161e003940a8a93001c85544d5800e304223ec0072381037600380dc88ef001c91e4475800e1352239c00721d911c6003909e80f3001c03c40d3800e034a21ec0070cc9078600381e0886f07e45f2815a87d350142f343db801e00140484373896211f42c24039818e062c07a4007800e00e2116c4990729077e55c899283b744bc0148ab883ab293c2168a4a839b1b84345932e835b2a5c217896282d70094a0d401790361d0c21b400782d6102c0b58587002e08b40038a5714a6041c2c3847113e905ae0b5840d128608b432e80170c9e179400382b114ae294a0b5c01702d608b44c381cd027e06b432e81db2696084416e80070a9211cc259802b0f3e1b843458405128a0dcc27582e714d507360b5812d045a005c0ef81db0c9e11c423a81cd03aa19742f59245189905ae116816b155a005c32e81db045a05ac9a5821105ba001c259879f25821b9c06186c1163e2cac1ed856f07d105ae11680170cae261c0b58c5f087a2d6c2e086bf0dca1e0221ec01708e211dc1da9287188d05ae1168657130e001c259942518ae4b0437386e501961b043d980f10312065c21e816b0b960edc2c4861f1021195e116865d002e193c2f2800714ae294c082897c887b195c3278b89076e18c421e45c1802e11d42398197004e03bc2b380cb100630622c3c22d002e193c32e85ea8acf03240794467842208da221c73d0ebe27ba10bc21708b611544da4441a59a2f7a1f4cbdf01862cac150829287b72f7c07880cb0fbd0efe15c8c32845b197400b864f08ea11c40ea81df03b607341df8c4d045a056c1f4422d802e08b41df8c4303aa077c0ed81cd189a08a45e9865d05ba193c1ed85e7081241846258c19082f104440d92bd25690f6e00b83bf03aa077c0ed81cd088231321dfc3bf07b6105c00b865d088649e4220444388e211cc21e810312ee25e422a897e8883076c2388475039a4914119815e882f005c32e864f08e211d409683e9a48a179c93c859908e211cc9c143db877e0f6c09f814504662c6a1edc3bf039a11c432e801708ea076c0ad924524f2193c2f3859912350efe00b81db08e2073423983db02b60efc11981ad123d0efe32e801724f20f6c0e681db02b608a416e83e90b360efa1f4c6570c9e18c467a84b910290f6e0738229045a31f4238847308ee102c20385c1075e0ecc3f988f910310efe0ef81db08e211d40e681d5248a24e4626422b8b32179a0d6c1df03b607340ea88068273521c1a8408f95c220244bf403f8612299a00bc225002e08c40034017811e1e941708473002e0a7401f8a4d025a101401580e708e211d40e681d508ee04e41b992450b2a10f40d583b1076a4a1c65b843b192104e64a289310fe604f4409403f811e0b843d280170ade0a7420280e703b611c423a81cd08ee04e401f8945070e24c40ac80150fe64f34922413988e6293201fc08f05c21e9400b856f040a198426f865d09ba12b427a829d04da101401580e7096608ac2a48471039a0754233847706e604e40d68b0f18f600fc20b841907b6205c1df8cb70882110c1d983b510222dc40d58197034a27a45c589df13b207d42a28c2487b70ebc1d48811261232da1b9cc7d0fe60ebc1d48cf1261232ea0d6c36f011e0b843d280170ade081433084df0cba137425684f5053a00ac07384b30a9204e41f492fc827311c423a81cd03aa25d4566845508ae0c0c17b858713b606b41484017880a00ac073822b08e211d42398b2b002e315c6178c2b02721ffc60f8acb159a433c22b83730e8d04e60ed81cd08e6251449881591296308a00bc405045615242bd8017128a24c441184b30a9211c423a847308ee2ce43f9880102722d0456a8ac115960f6c8904017965600ac259822b0a92137c330865d09ba20b466a8c2f103e0834551836f0ace005c36f81890dba10f427a8590905b1524411d24f1001207e59581db03aa039c072802b096611c42398cd518fa0834551836f007e1b7c9de868500d2007a3d2c7a5011d207625980330429206e20890ce887b11c4239948d087a115c22a89e4903311d42398cbb196e263c648481788e211d440b83bd1936325423d84111599205e238847308ee2b0c560847b0fe520562068943076e0ecc40a8b6b1752309c0cb8698902b11c423b928690272cd421d8b2e901b504c00794608d9312e49e24693804a4a5a2e0c64f0cae18c423884750b822f142038ce319e2104436486928b8312dc32786570c6211c423a85c1179233d4203869319ca1044364c6c908aa2b32364c47508e62b2a2e0c36b08e6187c3498be9176a13242038cd50ab62b6c3f985c12226302a349c47108ea075423986c915ee2bec22b847b101227c4349898c8d9311c40ea847315c22b6c23d842f08ae25fc4f28693a2ce040c1da8ba88b0f) (ReplayFast.packedGroup 6 0x2c41c54c1da4de3ee43118fb098332a844bf82e314e5283650687ac93df13f418949d5947a4ddc52949bf839e07444f74913922626fc48b82e713a9304e36c915d195529160eb8a449823294c52082e9128d2bfe22c8afe9817265c19282830652007c0e781d100a5026604c8958980f09144e84ab7855e4c6415a4a9383ae30b24e3c39d07a1012e025945692c3093455b45d78bae271c4b8832f12c12a065498a808e3335bc09e8e6885df0bbc38c820e8caf080c32b4c05839607640af4bf5839244fa5f7c4cf000d2fa62a384928b1316dc16e450b8b6e0b62283c5070a1611c214bcaf7052d160e2c484970b0516ee2dd8dfe97cf14cc8a74ba99aea187c6bc4a8381be0ca24daca8313692c165d783cc957b4eec1b48a7916092a065d48a8106662af25eec0c901963d425ebd28f14a92f4e0cb886e979f0d2c08a4bcb80524f1a5e4c4b920a51f1e3bc87c6978b407c78c90070e163d225dad0211e3640243858f4a97532a4c4ea42c7858e49125d3d3f9052d251632d89448c9f0a5491a864e95ef036c57b4b1b8d0231e250aca4f08fe28f2284cab30ade037c06d8a150521141628285088bc30ba452945538bc22c6a215c55308552e5e0e483d492070d7c4814b8d9fa6387c0ca8e9c8d531aa48674b899c4e0654752431d863a2dd6990829696e3196c32a8579175d2dae015930887fb0ff44394b69866a29f25adc20301c64b44121801e96af2ebc1e94b398ca6195426e47f78cea1fda59ac5b712b12c6e2ee850128b11fde17487f687b30f6485e40d98392036245bc1e9163506860f781a0902f4d8c45b4039804e00e2262c3df0989182633a946e847f0ba411f42858c120a120f5c1eb20a9060e0c1881685e7047c1794b2f87ba4552190c575064104960928cf2965705bc00f4475842211d258fc1e723b920ae22c882a87870f741e1482190424b7258dc46b18e9068629981a09627196ca26423f886208fa587c20523ad20069a9925e8a93130c400428d82fa0a3203ec07d010215224dbca5d14820cd44db470d98621c346194b0d832a26b257dc2d705ba08142db4959a6a6465a44fcae712fe0ba45504821913e4e3441048b585d20b944ac47678ece22d244dc34b11350a36055828d06512bde06f81e0850b0a141924ac1a602472485c4ab985060c8a3decae113be2a6c3de89df235a2a1a146c245051a0c9a51bd485146d2ade9798c8122352ab68358426954b0cbc5464a83a4e2258a53ac081049529c64d78a3d066a295246fc8df087929ae32a863694d3044c8cc43638cea0d8a533c0f9003d077e01481de8a3314641074475828211d2532c36d25ad204ea46881313ca115c56d4a5ba89e113252bce7f1fc63f6c70386b91f8d29160e7808720d10c8619080df052d10ae2159450942b0d740f049f58b2a4fea4f8c2a1161508f6011823c93df014ca2740d3a0ce007c069815a93db00d40198ed0938f175c49349bd937a25f44a782e512c526f699182e305d229c24dac96b276a2ad24cac97f12c6246461b8976917704fc0a28d32917322ec45c49938c5617024c7c2e5141d263632d864d0bcd261e304860d16f5259e5a784728853197c0ec842892b703fc00f49458ca625124abd4050bc5255632f81d9277203324a5ce691f2237cc7c186b91f2923a622d88e8928b143c2db49438ad21672498c39f07a1247e64190a4923738a42e58e2c800f001c1c5491589664f9a481c5b7087923e633e858691cb140c30484ac91bf426c2dc84ac9187238446182e311bd22be4578abc916b299445a8ab4917f07c446348ab9156351c09f8daa917b495467348bb948a345409f8d269173291468d45bb9bee17246fd45b78b7616dc25645098a1210f20d6c1ad153518462ba8610916b0b9c4b548a99152229e0a288a6916722cc45a8ff30b9a3f9245ac5cb0ba63fa2412c8b51c0503d641280f4916f41ac5fa48b59fa63f1473d86b91f9d22ce7bb8f730b923dba458c8ab1f5522be53482e712e1223e4478e0a9157051409d8ea8915334e409f8d82914f04ec73f48a59ad24ec47b748a19aaa04ec729447d8422050423e82d50a0212b244dc5970c6719f431948978ca619242f248938b260ad2146c28d0959224614282ae911f172c707488d942624b41748a20911711d41114889a3aa0782443c0d7003d220e0b485f52411220602092b290ff12cc25b8e34807b39b47358e6f1cca00f4733412388260a44091886290fb19f443dd0e10c61212e1eb884a90f3239c47f82e511d921de43786e690eb09142874873a87a112a3c9c79325a121c63af898890df009c36086ab228521b696882b090d72f9c1034867942a255c6824865954a0b8c53a4863a8e20b7426684f290c31894311903890bf11ec4ef485d9f3e065c6fa485ba5c644ba42cc40b1f3500f61de83d700792156208843b07e1214625b84b91d6d0fc639e875f2826003c1f8484f805242c4422403d807a11ec4018ac2909b2a6c1728a6c909750d49434847a0d61092422c029260121062ad92a6907f16c4094483d83aa294a0d1d45907d1020e27d81a280ff020c03f854890732a541ee8a9c906f3f3c70189cb1fb120d6312851c9067407c7a48f191fa21c2c803482f8eb211ca416d43d08a1208e013931a8d73032c0cb802708861ae407a480d80e2076a3c9c63d21d1)) (q (ReplayFast.packedGroup 6 0x65c6fd45b9a67e44f42dc91029ff3174c9b74fbfa2e208da2c0c4b10b0100fe27e803e9793083c9958bc89f3f0324851432b839e0d4419582030486419a4b5c54124d522fe53b88be91e329dc4b581ed11e1275e0eb80e510ad243e487890a92d729dc45f896a91d323a44eb4a3f83da28fa35dc73f0d75297600c83fb1559051e0a38732917f07d445f41a7834e042252cca59085e29727a8c8c1122d25464a889649e6f11d41114c798c9631e2682d2d1043e4ce2408c1f324e602f2191c3231966204263dca7f14a5301e7f18f371fba3f0420b8ed880fb01f4912448189023f425fbc4b315452aee34f800b00bd0a1e1438d0494c712cc5fb84ea93fb3fe46cd91bb205d2196531886487d718841f5431d863e4e9a040c0810639092e286824a93f711e463d48878c1a301a34ac205110d18fe31f869485cf0d5ca5041238ade048a0a3c2e7028d264e1018aba917b18b44c9488388b2220a23ec20508f90fae25a83ea905707a4415452581561492297c2e1117914b6296852f0db927de0da821f247d07c60f889fb13fa11544fb4ebb8b6e3aea2c4ca450b112396472923a94c70ba45314c73839e075c6394f3b9e6a066c0cc8dbc90d700a44354b8d8ece23141ef88669607027c9ce41f183e2116c22b8b0295070a4c5418290960f2c1c5c64f359cc63dc40cb8dec9a7f04fc0a28d3e88cf01542334ebb948a279a667c3d723e106fe0df8a52863f192c18f49cba066387c4e5902094ff29fc88a85cd0ba640da647c1f5262d31964728328987316dc4f34bc585b20b5c325939a851b0a4c1468290961b3ecc7d385c91f5d2bfe11491e88a7322cc5294453843e0b7211fc21f046d06fe50182e91251038e07181bf076647c20dfc0e3076650d40df852907660ebc071825104b214442458489038a0724324864d06520f44206823f135630e211fc2b305e24b420dfc3b301c650242458489038e192c0df830515d64f620dfc3b301c60ebc12d848b038e101c244864b084e19340e483d10c9207142298251010e0964194940901ce08c4294816f0a22256c14d802d037e48e42fe822f05c208946ad8c4b161a14e441b87f308b2172454c8acb047e25da29ccaff0a712c366c18e070176432a0dfc5fd037d2bfe2e484b31dbe2d046c5448189023a6a276c3cd079e193427648379c1202ec6c24575838a122a240d01f01963874667902881c7094412c825b0766038c9ce8529075e12049438c8f0c524174117840707a20894118865525ca48ec6738bd71b06381c7f48ed701762bfa240c25b01c609640d8825b01c614a412c8251273a0ecc2038103045e12042df8575106e4f7c5eb457585f215d2240cce7047740b47e890270c463cea071c0e318ea038c5e283b304a2096412d82e10a523aec4d589b724b208ec583938084773a7470f87db1619038e5e283b304b205bc15980e3250e0ebc77f840c81c70bfc2948259178a0acc1288511081a038c2bb82e105fa0bc4490823b102612025e2cbc518ea31945e2c5270a520ebc20383b304a2096412d816f020a0a6c07f81ff1e6a4a1c17f82310d062f1279ac54b10ae128c14283fd07a20f3c331934918492f165e281bf9e6a380c7ec8de3037d2f165e292450bfa0c7c6598aac842b00d410a4f3ba05a3664349901e8fe71fcc7074f3987a20f3c29e838a9dff15dc071854a98eb31d45284ed19102019a75dd483135d3ae64ef89db085e24626f1cfd11faa17247ec4af783fa2bda2a5c857175e0f4229cc8dd11ea23f447685390a95356e46b89e107ba2762024c3cd079e01249b84d1383661032682d059003d33d63f7840c99e700ac0148dc4960f2c1ca414cf184de0f4a673c305214a4912672c5c90f49338e42b83d29263007c42b893099ab157466844d389a62f42668d2d90411333e259899080f7215c03d83ce999302ec0db49bf937e113a583c1990336371257fc4b9168107c657f8b0681c307c40704cbf83f6487253ac68112ad06be0fd81af221a29d235fc4a321d21afa2c0c5c90b0132ee51c8a3d065e26ba65ad171214a2d325b4d1eb247d08562598214954b43fc2ce447783f6417482f847717ad17f62fe8aa5196a2da265bc35d135532d618383330bf932c654e8ae5066a278264dca71146f07ec51b4c9588222b4a61cca4911c628f484a8a5094773f546bf91bb1f7928de5eb921d14e126ae51d8a371355120661c8a13153a2a6c4da848098731f6c56e8c39143932461be8c1498cb14441708c64991f040c31444818a661202641c5330f2d31f63119296921f116c4874c7ba65a19b433b8b088a7f14fc21e4857815e215a63cc64d09b931965028a5111c6319451e4c7591c60f7c527453f88ea14fa639c08720d531ae2e493c698cf130c5c54c6583e630e22bad21b20c615d491d4c5fa0d20b7a62ec1951c5d313619283230c924e62625c90115ca0f745644c478c9207148684c43a6d2107a552caa515410486090842711bf192c46f493b92762534198893c987314cc9e54c3382f611321d5c3ab28ed237e329865b11bd28fe1ad945a863f194c32d865f11bd092e042831f04952506529894105d228fa426c84d15bd27064e082e513c530be2e685d31c6d30b62db91829857294c51782e51479309e28e90c70cb930961c580070026061a611c01501662bda60fc3d1160a) (q (ReplayFast.packedGroup 6 0x13ec39d845922d909762168eb704ba0ebc74c425d885a3adc272802d006a3a3c12e82511cad097675a825d21421b7c26d873d187a0e22272ceb5096613947308eaa845b01c401080bb045a477a272c75d1ce910b675a90a10dbe1cf42168dd10eba12bc27285471ea63a8a216ceb5085a096c75b8547076a3a8a3aec22504b9139675580551d6a39d40ae85e90ba605144cc442d9d6a3aac25990a104ba1b843459415044a39d21bbc4c10e7e1a2c3ae837709ca10b41f041cd806a009477a820b0fd246ec0e681ed0dbe19c4871941c9cc3051477a4bc7882a1d4a12ece4b04ba0f5c7308dd107520edc74c8eb706da13ec6e884c30066009410686df20ee086c373869f09662e2c5e3805d1696044451f824f2832395a730c025041a1b7c39e825d0966398475b8f5387523a641cbc4fb00e21cec8b6839708b23ac2730ce4b09663d4c755425d9d46392c019825d1cc2374212ecea31c96130c12d8eb704ba34227a9c02504161b9c34f8a9101c639d27a7c0bb0fd13d168278e37032e3ad235fc6bf08193d060e881c903553cf66f981971cd111f6856847d23d108b639e8687006a0ef411683789e672dc41ea4f2d824e0b5a761d3410afd11ce8e58a6b08e532de7b78f2d1d863db420b8f6698db19440e58490903319440e590d1076e3cf4799840b019a076432c86630ca2074c32f8407084e18c4227924505fa040c65b8819102631b279ecf330816194432f82310bc53cce20592a903b219440e5865f080e033421390d11e66041441e4f33a48a033260ed08f1a0d17e660e8f771ee2187c7ba44978936125c99442738bf209cc8fc41a7843e30b206ac0d5034d2abe01493048ea3035c14f8751243523a64748aae85cb19e41aa82e50b4a4a24a4d4ec18112473246fc8df084537ae0e481d702b5359e18392f2903b002c02b93e68ed729144a282dc8d3b066407844e9897243ca21cc4c31039107620e8ec10ed63d3c21c8f6309d2359c019869d1bd6398605d934e8d3b1dac7a784391ec6107476084c309d2359c12d90a11eca1b843458d0889d31a740148deb09d2096c7b244e98d3a00a46f5841d1d8210e47b184c309661dac7a7854709d21e743438e611e023d0457483b11e893c0602380669cc310e47b1876b1e9e08bc7998f5b0bd2174c7af940908f62b7a34ec22f1e66107476084391ec6130c8de85d31eb510e634e84391e811a7620e8ec10466359c01980251cc23d6c34e805d0d2e1a1c40d84071ea51a761198d670ed63d3c05d8deb1ebe009412d8f65096e093c12b820b1e023cf437184fd0c4a4a8a21cc4cf0ed63d3c21c869d109613ca34ecf5b0ed63d3c7af847b0466359c118869d028a3cca34ec8c912f202ec5f891f123b2265221ccf5b0ed63d3c7af847b0466359c267841d1d8204b40b5869d0ee210e42df84f2a1eb05bc67885d119c543ae42286ab0dce4a0a730ce6100561074760823104663ccc6b3813b21cf4bac0b54c3d87764bb23b5c76b076a37aa61dc3bb06811dae1d98f65096e1dac37187ab0dbe1cf41d48f451ebe01c484c873b08b2504a3b5c3b51bd600a4103441d883a089c6b3441da1ce08a47b18c3d187643d487590a10dbe1a1c01284b306d6130401a9267237643b497792c3017202d433885310b4610c4089841d0f7e1e5ca0184f90dba17c48b6441d8ed6070c97d841ca1eb089487382291ec637ac12d8f650a8e093c78084fd21421b7c3438025187a30ec79980511e820dac01a926721da4bbca0c81ed014e04d48e950e784523d8c1128f33044e359c85086e10d16439a0e6c4b3039a4282876c4b3006a3bd2875cf4100a301448b850e784523d8c25994151eb5437e90287cea1b71aac86250d7832e03c2839d12f13d21b8424c931c866701bc83986a70f56442c04a833306e93c3e27e84fb1e1d0d3e1a790d58a524f7204cc5b30132417ca384bf38a52027c5f950d3884e49125f9c4ef0816436a4acca7706d1175633a85d4817b07cc05e4519896e146241cc50f0b211ef630085ff16f51cee01492d521751c9e95691c906e91b5642b89590cb64b241ea44458bfa1ef439d8726862b20e4476417387c6502207ac55d019203d20a5c1ef0862168c1748bf2819f0ba4039c6710b4610c429980a503da0d6c089846d270e48ac39987370e5e1b143b481c30f2a052c9328073088a033c18a805700b205ca031c6d500c5432e9a982d90ade12b2120c4fd048143261588138a18f166495450bfa45a31da841d3ad0d19334625c8cd08b0b1b943d98585253a156c7a34ffd832e21aa535c64d14d53efe95b8fbe8e8b0fdc3a290d10ca6455a77ac025210502ce02080b29dc73bd47718ffc93af07444eb50bd86b20d545304da386fa0c72070c67301c1329e6b08ca71b45300630f858318024262858d3ab13c50b7e52282dea15746549ae89069117192c90642d1887a0b4444542df928a0b7a851c919066a258a5c4d0a3249a2e22851ce7f1c0e065c7f1509f93c62a7c56c8c3715cd426e54e89e115ae30dc57250978d32351a4edc9e313b610c448c4f1580e201bc78a4ef58982132477a50899bb6130c71a507b8986086a838d1b9089518ce3028632a0c701c4a09505d95ce2a841728a72a0ab4d1c5d74c65815631921bfc37f18291d663ac9278932303244c84afd8eb22bf2804cfaf1ce2) (ReplayFast.packedGroup 6 0x1aac3d584a91686152459092f31c1a2cb22a4cb63167512a6014825116422fac9564491805216ac59190a70dca1ecc6e8929c86bf31bc5df43538282130c1a9428d8282130c1468353819a1724620428d9032050458c8dd10a91098602d84b317b508f606480cb1851055e2088974818f12e445f405b80b6072c0ab81d30356194406383d7092208cc82b816f0cb20d7433181dd250e08c41e983d128720e7426792f3075e16fc2c5825f06a212a410390c90dce1b8c96986c10d3e1aac3d5828d096e098458b8b19047a2c92130c26121e249845bb861f17090a3666f8cfb17021f7c5e0426182822d445c78bfb017624aa0abc23104c1031e118805b0396074c13081ab03b208cc0ab80c70a2219641ae865106be197c14692d3080a0ac431885e706a230fa146c1d90466072c130815700b6074c0d588d5018e144426f865906ba19441af865f06a603348688427248a3ae44fa90c70b1a13c41a889ab051a3cd45168c1a86a7072c13081d90466055c0638353225e1b9c36084b70d2625441af823d0b7e26f24a8cc530fbe312211ec86f032e2cec66b823d1a011a4e58c8bb7175608b42a6c61f0d25098611981d90ca2072c32f840b080e0334602826086a708cc06384b700b62c5c5bb8b59004a082c37287b306a62d1c2058407170a2db430f93c286a708cc02d8b17096e04ec96080c901962d549698b6c818f08cc02d80c716622d9c663802504b231841d78207191a1b9c355891d1979031e11883b300b62e0411981d90ca2072c0e9865f02be33ec063840b080a2f040d580cd21a2109c27240c799f608cc0e581d902be316c5a1805b1702194432f8d0f09d21b9c36080c71782101c06682618bce434486940c78276435a062c36d00e2153202dc1dd0cc60ed41d883d118da4a1c1da83b7198e0ec464684fb096e08cc5988819174a0984636808903b20d4c0e58231190e311406f813b0f3e4b0402d86df001e0314063873d23a6029c1ca486590ca25444c14e318ff6033261fc939135630fa706c083167523563b688d51ea137462e480cc9a93019400f4a33845e2c5a076c0c901d928b60a082b906be27fc516908314651ede2a887b72209335696592be991f215c1e74c5d863e2ab2605cc0b1d0a373c0cd8eae941b065c6d845c7a28203ba28ec4b10a8a171c506851c983f11ec2324075861201d41204c0b981606640ca8e30981738340cb8fec98073fac8278621209930066008199032e382a600cc5d1fd511164098444957b2af47034b8b9fc63f9c7f48fc715df12d46004abd9c5a1884715485f832e217a0aac621096a05521bbc4af06ed2aee2ae90b295731bd40b0855d180509ae299826a94f317242c0849b09cd18de25690e10a0218da3f0c7b30fc100fe25b803e91e30a8420948bf80561e049608abb0dcd016e960800b00b5207e8b590a505251d9637287b30dce00ac2ad876515dd10a600d8428810712dc04143fd89460ff203cc81900f105f60be8ab881bf23c423c88be8103037c040466d83ee323a187c0ab18150b9e18782e68bc72ebc60f442ba2622af2214c013103d106e214842a871b12e466a40dd840a3bfa025c4cf0095026e0bd816f234e46941cd8bf115ca194c32486550cb230cc0bf8add14f219b41f383f710ae23f456783d503ea0dc404d81f9083625ea04dcacf07ce05bc5f781e101ba486404d897b03560e3420485e315c529e61eb9287234a0e6c32a817f10ae5122525c1850c1e27422c5c58b27f528562e6862693cf0bc4a3548c78ce219ac573476d83ca079c0f488c68a7b24e44d783899e763cd46fc81951cdd08060f9820081ef109c21284d7071101ce61e853d07a2075c0e483cd06fa05646a4807301ee1db417f82e1149e292c49f842f14291db629e83d1039201cc07b876d1a91254e2a3939e8edb0bfc63a475592f223241ef897a89cb065c75c407389ca01cc339ca7915be19ec54f40738a7a0f440e481d112a61d5461e853d07a207240eb81591a920b841e68371099e0df46e884db1c96139433984d7097612840398a6d12b21ccc3b48e570eda0f7c4f38a4e94db2a6c1ef8a9c8edb464472b83df14d901ce6cc9029200e3ba474d8fd1204e0db4019802309662e2c0cc8b4b1882273403989e08ce70b8447f88c911f6107c339876d0e7225644764e5792f6107c5714e4b91ee122c5668a970c822b3a6e8c48b2489352661e853d079a133c26d8236987b14f41e880af03ae07241e68381094a007c033822f2255266617e806690a30ad453380668273192409c44e58a7a49fa12ed40900cd08b611683a91d323ac41d98eb7076a37444288082845b09741198d491d5608b442884e51cea05141148b4b1c9508b612e82331a923a8c75583b7045a37447589435017611ec47d422d84ba08cc6a484f3099e3a3c01a83b7075e37441168e9889cb08c412e4397a8724a1a12ec3971ba20ed41cb8dd1076e3adc12e8d491d6a3a8c2a38eb11d5611ec2728add0ebb502478044e59d6a0e5c6e883b71d6e3a8c2728e9909f6468474744e5872e0ec46e843778a8e0ef466283770f510e5e1cb8eb71d62139474c8eb509660964743819b0e7513961d78eb7072f3ad41cb8ea3085b151c259912f13d21b8424c92fe872f0e5c1d48e98872f0ecc75b912f0dbe1cf475a84b3072d020e038912f0106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xed4132453d8bee23ca272cff122f63ca226ec61f0d91104e8c283d2870b526c9b28b6086eb07cc9f4421582de019427241cb87c645e2093cb7b220d016e02d823100b6049c33f90d1038e08a443141278cfe43440fe933d024e016c642859b0b2a4aec20284f30cbe24e426884cf197632da02dc05b0b36049a02dc1270b2a016a0abc4b722d2082a02dcc850a52049c0b7933d0cfe10148ec83e3076a0ea486881c703fa055c02d8305214a08540e58387070a0054209926c839705bc18282150ad2072c315843d05a309344a24215843e087487082d080b7102c20282150ad205bc309805b046e019c2e884131e5a24e435f81cb049a1e8a02dc56906ea472c02d821f0a790dd6315824d08ea20e210acf0126be08da0e5d1cb09ba016a0abc12723b20ea41da83e3190a14a420292510cb6108c535867f21a207f4205933d0c2618c418282b7049a08bc11281cb02ae0dd470b8d2d1bb6422410a4375a0ae3c54259820b0dbe1b9c83b86ab012a205494a85ff1c91055e6da90471d6640f40ab9002839719fc86881fd060a29ac0e481c70816184c1ba916d02de494432d84230caa19fc27a84fb09fa164429f926d11e200640e5937f1aa23c3c7888e511e1a055e09e815686eb21fc417851f06ea13ec1268dde905f1ec4374820b103308bc82b4631a4a2196c32a863100ce45242e8804517b24dfc47889390d7e1e8e782916d1bee37846fa8def082e374a35fcfb11f4637f47c686b91ce518c62119057046e14fc27a89d50c62276c6fb916d1f5518c680484b3041a1b7c371873d0f56147c7d88fa31bfa2ff47c64127891a0d940934601841a2f222ffcef9032e376a1b2c5292461049e294867f0c62049c0b7887b0c020d942788a7486cb19fc3188639267a18141968645255642f446a88e3135e293451e893f145e294c4e1846b06ca044439b81c3014a2812093c67f0c6217fc302816f10f6447499e812709a21e8c093867f02de21ec26784d10c8a305435f42df91c628f45288cdb1491049e33f86310c724cf4302816f10f62d3c88e82df02de093412b821f024e13723d1c7a316fe317a40acd47141a34b216fcaeb19e9049e16f926d16e6317c093839f070d18de7c580831f69016e02d8636852f016c14b447380b611ca03fc05b00fd1f7e02d88de85a3016c168472980b6259a03ec05b00f914fe02d853e8243016c090469380b63092331c05b17dd195e02d86568a0f016c283450580b614122a9c05b0aa5034e02d80d28cbf016c45e400780b6001a32cc05b1285194602d882e8b6b016c2da450180b614022e0c05b0b8115a602d856889ab016c26a447180b611c221ec05b0879078602d81e08c9f0f7c9d945cb80b6193c00c8c228b5734fc9be458b8c0a226a2a4cf95206627f42e5902e8a2f12cc63344e580b607e444444a983fa484a248c349273911064f3939114cd0dde2e48aaa86bb0e6c1ea423d80561ca20eec58d16f5028e587821d03b901760518e83045208f41d88e7901463a0c11e8e81076a39ec02e8e8509f638fc1198d390066009425b820b273e1b7c371873d0f56426430f822d080a39f41a083dd0fd108f60518e831b7e08f402e8e85225e1b9c355805d1d0a0d7473d90c5001212dc7a7435d9d0201741bb8e84814701747428e81014639ec1ae8dbf06ef020c1d48e7886bb028c1da8e7a81470d7469c90a106ba01747428d39085a151c01284b70dce1b94370869f0e361a2c66588ef1cee028c71f435d80ba3a1425b8e81088236fc1d88e7909f60d7473d854706ee08b430f85170f521a2c3d687b314f239fa1bbce8106ba39ec73f84051cfa11046df83b11cf201747428547096e0ddc85c8e770f4e3c042dc873d1875110602e8e8506ba10b473d435d80ba3a141da83a91b7e39e40418e8085db19ac8a940a39cfe01747428b4d044a0adc73188a70ba65054176805f00c2151c2a280a325150d4e0028cd484c34b0c98984312495017602e8e830966096c6df82511c9e00a410586df0dce1cf4355806f00520ecc1d78e7b0a5239e404a8e81179a4bb422c83bb189508f61198d3880bb01741d98e7a80bb08cc69c82291c7e00cc1db8dbf004a02ec02e869b0d4e2abc1288e4e83bb09141218b3483b30d6c64141cb80b62bdc2e8418180ca06020a0cb912715033630f858280b705040ee80cd00b607640e5815b0816041458e8a528283077402d80cd0282084432881cb21a22554780823683bb033402d92ae83a701c427d9202819b098420581d90cc6077432881cb0cbe08f42028427019a43440e983b507620f4411781591662491417f881483a708f451982610396102c0e981ab0cbe07642028427047a08bc32881cb21a203340ec8b1916760564272423d84c2050402a8b270816016c0ec86510396197c20290d1084e03340ac92450b7e0a345de813d047a1102146c025278d09861468261045e2d12130c26106a6343a130c26104a20edc1d98c17170a3324666435380b6342c85086e10d161b9c34f8141098634241a98b8506ba020c680435d999a0ea46564353828200cc40c8e3104590a36130805b051a08bc59f802506a6341c60e820b0dc61eac130805b212233da1a9c05b04a20edc1a98c0f036e2df21a9c05b076e0ecc5be80bb19850a36117826106ba0a341a98b1709222c643c086e70dc6) (ReplayFast.packedGroup 6 0x89c11983b30abe1e0436f86e70dca1b8483b86c10f661a2c01c886f032e063c8048c511d962c347d384c325be1f442c184e7193215642ab861b0a8214fc22e80370e2a0b2c10d455f9f6a1bdc7d5436f825a3c0201dc03d004e022411382330b0e0ea4354885d032e062c0c79009096e0dbc0658c511d963e24261879f09f601c436f89e90d0a1b742a28541006e00ec2b1855f0a7d1aa61d48089044e0ecc3948f010d221c4c7c28ec51ef212dc3cf84110d511ca6013812d0e263e1425b80cb12451c4e25b873a8b0f00f41d9802701120ea42c343f18e7a0fc41a0840f08220eec99f8dee8b0f37f47c68fa31f62032c2c346a78b92492a2c3c1970b0d10867d983b31f720ed46ff83a901063e3a1f3d2c10dce002c3ea403d87ce36f4737803d1cd2108473980830752399a210c03d076639a21f3c03d076a39a201ec6a71b7a00f41d88e66807b00f47358405045a39bc3538dbd076e39cc30f83d70f2a05bc736847b07ce0eec1de8e65099e515c2798421286a1ca457043e7807a39ac202822d1cde1a9c6de83b71ce6187c25a942f0d4e1e5c6de403d9cde1a9c6de87951cda11ec21d83e7071e0f5c1db8e73007a133c2798759286a1e6c38988728f371a9c6de8b010c4a095c731403d9cde39b423d838f07ae00f427691ff15a91e661f387ee8f2f4bb43cb47958d4e36f412d8e711ce612bc2a386a71b7a0ec4733824f198a39343d487950d1634dc11388ef1c791a9e3538d370f3239cc3cd842d1ce11e6e35382331a6d1a9e353877b1ce51a9e3ff8e71017608a471e803328221a6c35380bb155e1e6a3ffc4b3085a39cc664879a8fdf15ec20641a782de12840d3479b84a239323ccc2331ce212cc1db8dbd075e399c39d825907111e5e1278e4c8e83297c1de94ab0e811e5627f895286bb133c26a835d0ddd1dee05d84b721761fa4373800921b5092625381cf03ae41ac14b8249065111f68f4821f08f91de6818862120651dc610e8f2c8ec3261c883474d838a519a3a2c4b1117d1bde2e4802b0f0246f4372849b0f664b7a36bc84b24711b4e25c855b287610ec3e187cd0ebe1ba45ca46c987520f52115c64d0cb608aa351c67506e90cfe19f939c89af135c1c18a5d003d1a3e02083d48a9b40ac8138d99203e1534816441399e2104a1ccc103073118be053882a8c5b004c03f80668c5704f437b45cb8dca1274347458788861a8c35e45219a4e363c6d580831b4d12360fe87fe874f209c033434d981a1972102c62f04090b461f18488840b15bc150834505220e9c1a6848d0c5a18ac1028903073a0b42246c62d0ade0a841a28291040a18ac1d3890309ea161c3f790a51302095c3098521091a0f949438cf3107a055c815452185420d143168bf30b96016c0ff43a784ae15bc1508345052a08145d7852100320e9c32346919f4e3eac6fb80831f0d191e02d83e50771085679e8f94820308540804287840a0a1a2f2d06f090d1366081924484a7032c48a41a989b24bd40d4821483b3094c0ec42e584a60b922d4c253147d15a6129896a85cf094c173453f84a64362281c25323a111c61298cfe88df094c948446d84a64802235c2530dad070e12981c288d3094c348446184a61b4a22fc2530c8d1176129879a882b094c3cc43ef84a61e5a1d2c2530f290d36316862b087905d61a6817487332f940fc81590356074410a43118086019a17acf951f62151c7d742cd97ae4f7c53842bb8bca225c2d98ba705250a2e2b484ac84eb133c41f945684cb203c3fd425597c213cc20a84ac84a709541328253076a09d212ac253076a0b343b0874d04a60ec4129831108de0a2c1cc834105ea095415d42cda842094c16683b50b510df63a2864b06f90e462828b7a86fb19249e9425388be0b34132846f08d611b4234825307520e4456a8ac3159a22645fc817b074a2ebc0d5837d172d0e461298be503f606ac0bd826508d611b4565840519a644b2129c253075211841d483b317722f0c5cf94230e9e1d8c3b8877b07220174132846b08da11a4202845d175a2ecc309847107de10d45c985550b7e27ca230c265080a11840cb8cd9193e50fca10447188d630c43b0874d0752508c5cf445f859a094c132846b08d216a422f8311032e277ca2a89dc88c311bc235846913b2277c5f889dc88bf0c440c485a908be1ddca18445f84ca1d7ca108275880a09d21c8c46b08d2066c3128460859b102c132425384ca094c2058b4884a709942028b6f28421d843a682cd16ca0e645a9877916f211ac234845f03322d741c8825317050b361d482cc882b140c2384265882a20bc29f8b830d9209945bc941f07522d92417c3b50d930c4429f82bb04ca105416683b1283e0a2a20ac6c904ca14fc15d841506211f760cb88770f011d963ee85808d9309943648765105e101c1d48c9f286e2e7a417c7650d9209941d48c93285a1d843bc942b193d1e8e26884f2882b50ac20a877e8ecb0994364846f25d21d3c3bd942b0ec650b466c846f25d21d4c3748781080e2ee2364c53f075232a4038853f04ca11bc23583930e9e1d8c3bd942d19fa338235fc13d0d3918c618f92408a7f096c29f82648bff12e43b2453f84a209641d982cd05ea318c01494330dce1aac686831084cb099429f83b31a2114fe29f8b8704ca0ea46818083195d16465e392e88a7f)) (q (ReplayFast.packedGroup 6 0x13fc055807f0816017436b812d00ca007c06187151fce442470347158f5a0e7c05586d700ca007c03f840b20ce50241ce840518ba06c427f822f238e1d340728283107a165463a87148fab12dc83946d781561eb41cf839d00fe101462e84ff00ce1744780804119c62d5c32686550b1a12242e09245150901fe05587ad0dae01fc1cf839d080e317411984ff045e17a478090f5150a19343e8c489248901fe032807e8f5b13fc1dc46d7846608bc3af44ff81560ecc1db83af09fe2204128822f00ce1c5c9d283d11e72498c5d744ff84660ebc1db83b304a21b5c7ea8fc51e1212cc27f8e031fa642ec39d86df160e1cf42038bfd1f9d1b5e12882330a4e0ebc1db83b301564a1ca1a9409091208bc11386d71e0231e42c488b3247e26f420584050aaa00f47b88f6d1bda3da44118f028f4f22041e8826f00cd1e6e2dc8f008f2f3c048a488208f2b201c3d44759960a0f3c2b6856f13ad1c2e7e8870b0eb11d7e15a87528eb33f547de802b253d1d4e45987458bd2294a394ccef29111c3e1ce8b0486e721043c042cf8466382c6f684b3059e102c202805d1c0a04fc58a42cf9c1637b42e98e0f0bd2294c70584b11bda15ec44782af04da0dcc68e814509d20094620927d16961b9c37286e105de12fc018869f0e361a2c03082eb282a07cc167870f22bd0dce7058ded0af60ad444782271baa130c1b9855b080e381238ec16120ee0ae4379800b20f51a3e023868e8d93215c364471988b61a9238bc26f1bd51c56585840b0ade26bc5838665060608cc11391071392093c541470b9ed6174c7ea46ef8ba64a7a30ec13f2581185e09e874483a7008425781d2897b05142e682b905d61c5c38e81610d3e1bac54844938dca1b843d9868b0fd6124c275861d0c2e12f2281c4b90b9a4a9c27444bd897a12fc281446b88d61c0413446a987a22a4c2f145aba6fa16ac38c43d387560f4a348c40b00b901fe03f922483bf077c0dc8f0a8c8b48cc57145878cda52044e943419f4e0d0412b8f6f049e3c1c12d8fab0c4a49843d387ad0dea1ecc2c380030056090401e830706123cc44c08fad2876101c7ce45878682093c783825b1f5649843d886e926550d063228691049a3dbc1288df71f523eac25b820300520d046b9820d0dce1aac2c3804700ce04b4007807d0079161e7d48fab1efa4c242c38f92801f0654547800f27cd1a4634883b30b0d1a466fb8f070c8a3ea434882591ede00a410686e70d561aa2348c6451f523e4c7838df715f23eaa322c341215d171e92e9286868319142e38fa9004a0ed41d883b704523e4c7c38fab1f4e3b2427d84b704164e7c0ab86df0c3e1cf47d684051f3a0d041ee8b4081e303cc07846458d221bbc1d786448ddf0ecc34846a99a1a3e9a348cdf71f56161c3bd8f928c8b37dc7c980bb1f0e211487586ab007a1b9c87984b908163eb22e3c5c71f5619147c9842d214237dc37187ab198a42d2322c5870b8f430c1d98f93017609449df8f068b0f0ea41da86908ae7102c01e450f849a143a2b1c8e11486280c4e78a4089ab1bbc26a455f8cfa19122acc6750cde2c222abc7e328521f3221acd47033236c21f9c02b26490c661268f1686270a7c8c7404b87e610d201fc03f076a0ec407882ff02de03cc32d864d25724b3a01fc257007e196c326935105fe4ae415a403f815608cc04e803f10964a1c2798b3309a2133c266866104620ed455b824f09121924187403f876e02ac119803f07620ed418c84f30b7e0bfc15a8407271e20fc0258229049e143c2568555062615cc0128d9e863308c4055809d099a198427884cf09a2128c1db803f076a0ad48c48ab7080e093c18784230c920c4c244924520550c4e1f58f6b1afe27b49938fd083233f5c30f8fd281e70f341e8804b024a215a078d35122ee13ca01fc03f04624b3a01fc407076208cc01f8da5076e36e46ca8db3087612dc078800328262ca43a940f1896e2f5410786250dbe03cc6c5403f8762041420380f1076e0ed40128191007e40ec8259015096e2f5410786250dbe3fa4079c75f01e500fe012847b007e0c4c18c903f1f7210ec0a2897712f2139ea29844a8633009425b8bd5041e189436f86e70ebe1a7c11483191f4a03cc2fc43199522095c76f4313a03a3e3c25b8145169608a4772403f854a0a6c20e8313201a40747e6803f049e3c5a189c313207e3fd4385824f1e550c4e25b8bd5041e189436f88711fc10646012904520a212dc10786e704521a7c77d8a9104623eca078c3b707620ed48059039206603c420390250466368401284b7041e2f5436f86250ebe3f64079c989053e1072078c3b5076e40e425b83b1201613ec8198089045a139c01580f3065a083c1898bd51f361b7c373866b0e7a1b0407882331b4103c625b813b258203c400781911106504a079c02b207212dc11a82991b42107410780c90dbe1b9c3af86c1131203cc18c902489cf096c81c822d00563f641d89033264a402a1f8d07702c22e649104319880e08b409e902c85971aac36081970b8d00ee0b381c30e4a0c6201cc0a50182451c8e14037876a00e401e803704660ecc6fe887f1bf237d46fb83a91be200ec36f879e807710ec1f84039807a00dc1198405084200e43c086e50f660ed46fc861f0b76160a01cc3b3076a37f201bc03d0076101421084b90112) (ReplayFast.packedGroup 6 0x1fb456047e583de310c5ce47e38ba245240b780670cc2215c02394468f6b0f7c33c80a5074e157a3d6c0a503ce31dc19a87a78e6e0f2435a920e8c83439476082688b5b0cf444845798b5a15e2305ca9f066a278a219c90115c210cc55082e90c81181e462886707ba2192093c6070c16049a3d0c1670bee14fa347c0670d1e0f923aec75d1c7208cc829822f0a5e089c5e58efc8ebb08bc1138efd04661e6c829904b1f7214bc2f48b370f3a0ed41d886872072414480e8ae908f640143ae8ade8f3712dc9e4477391522292148cab705211d8e1948b3918c91d3e57182e915391d2e1188afe8e8311bc3da4715820e0d24a2e448da1f62fd4246470b98ee1dcc22446c98f9e47dc134436d8a661c043dd90f906da4eda357c9471222116c4a646a98b9233420c8c1911fb119560128c7c8c8319045724651849a0ad2297d2550a5e0d02323cf6b1ad23da47818f730e823d9a31dc65f00891836306887482030bf4080455f87be4daa2acc6790ab112ae2ca855e840b08144f8401d803a29721fec4ab07f9069e17b81a68c5f17a463d430f867a0c3a2b4c5450ad117860bb8adc8b4302ac472432381560c8a2a5c27d05ad05fe0b783d7250e0e6c0bf93570a9516461e8865522e9148e291825704b63fc2291ce0b04b238d227fc3491605139e1c7808907711366299919c89a7023428a9110893716841d2447d827a00f221fc4051f21103e5d780730d510fd623e8b4c879b12e425b90388797095c00f43c7814a273c24384df078e1e0a1e4c0a503e619e49f690830e5e137c1e3d0e528e608da1d3c5330d5e1ad487287bf28f609aa1c9ca430bc225221b6c23929510a5e1b3915f0ab106be12681ae809731d451e8a5121062812001c29708160e9c14b83bb00960ea40128407005234bc6908d291a4a156c001404b90160e9c14b8407004a00a46978d271a4a348c694847b00960f1a001c005000610ec1fa90810725012e01280291a46349c694847b080e34942ad80050b7e226402584111a3e133c1e483af10e60db469043c9804a00a42038d251a4e156c6918d2908f616fc002804b0822347c44c83b924920f2c30f865115c10f1e01480251a5e156c25c8d27000a16fc2f48d2b05c2012c20784111a3e45c468b948b0c761e843d988fb15361604052866f10210e9e119822f052e102c2f44311845e51d2167c67d0a4610f20a7c14f06210a5e167829686db10ec56a42cfa0ae08cc40c802b0052001400185bf0bd2373420284b31b8e372c16783b30752373c6e1843b28261d3c3a587630d160fd424d84ea859f00ac01488191b962bb4679943508f6293a14bc02b272909260b786c907c9074e0f9807881ef49141a0407d86da074a03cc66f0fca505a022cb330b39007e117807d046601e42f483a9076a102c2028a57046601e42f4840b00fa00dc02e813f003e503c0338045080a3c045768b1b0ba22acc60383b503620b3c0cb8910803f007c1f2807d803e01e4a1a928700f2007c11985e9080a1e6c11980790bd2102c385805c80f301f407b84ff00f2019a03ec4ff01ee102c203801f046622cc03c80ab0026011c423829704920ec41da8b8b248a276c273807c852f041c5294249803e08cc05580f7080e011c009884709fe102c459807904be092493d92f320e1092612f843f1716276c03ecb8b0c722b1c5688a9f11fe2b9c3178ad880f302ac032922500fa01e412f40f7803e08cc07b80470ebe10142dc806681ef03dc0208deb00cd03de00f823300ba13fc07b83b50e16092403392870e1612243258bd9137a3dd47b98b6b1ecd092602e8065074d03de27f801f04661d7c202805d079a03dc1248037075201ec14b85d3055a0f1c323859c81ef13fc00f82330ebe10141e682cf036203dc02e804500ca276c1e48197180d0f3602e8fe71fb62e2425b930c879306c427f801f04661d7c20280f700ba276c79a8297180103de0558847002603da14bc5d300ba04fc14b806512f90a5e00f83c700ba019c12480ab07ca4464254945f03fa416408f8296878f224c5294249803e08cc12443a7803e08cc1da824984ba4a1c38540f78156422c07b84230fbe071c32991cb261e09241564377879a323c06b8b70803f0ddc00f83b5075213fc119807a86ef007c1da837707521a3c03383bb09fe0e9c1e484d3078e3f9a269c3c909fe007c1d483770d1e019c1da83bb074e137c11783c71eea12cc2e984d30bd2462452944d389fe102c202805d18164c347ef43c9803e0ed4703822f059d0f1e1da812d09fe02ac12f807d00ba009c16588d0874f3fb470485911f910dde27f80ab175e2ac400f83c707fa15541f183b50a760f24326865b074e102c2038b1312ae108c1bb8feb1fca13644094377880e102c27f8377102613641fdcfe71c0e020c7e343779fde3f047f183771fb90e9e27f805d036208cc113807b10263fb476c8fc90056130c532407b9fe2382c7e580831fd5007e055801f0e2a0fec1d88baf110201ec206840107f2215c79c407b8762220432d840716e20e9c06b84d300f50fee00f871501560ec444087a7079a24c420683fb187a2f4238ac01f09fe02ac2058405076222043ac8c3d17a20e9c32d83d10e2a019c4cc8716874f440c1d34715815601dc4988aad18ba04948e5930e8daf0724a03407f856a31d200fc7ad073e))) (q (q (ReplayFast.packedGroup 6 0x4f941eb82290afa08c42bd820503761b6c16d84f326a2197c14a850b099a1a0c21e85ef09064914318833d09a9120e19683410ece4ecc45784830692244a0ddc1bb05560a560ee863a83770774102857d003608cc9f28229046215ec1d486db09e6197c5e29129080a0d2414a81bb137e311c22642958afa08cc0ee89bd08e5006e2be829523b2037c0b782330036077411482310b36102c16d8b351272141a14ac2330529103e0e1870304d50a5614a81dd008a0aac11886db0452081416d850b081e15f446a89bd0a0f07742be857b09be11cc4be89630a0b15ac4a7440f852a07741a48044852b0a5400d81dd080a4f9405588470afa08c41a0840f23e24912207c231068208cc039840b007a04f40ee93e50036101405588470afa15ec922945503750a560ee80ab003615f4118822905b62cd44de401b83ba006c11485050afa08c41c889bc8037077414a868303ba0a54022801b045213cc16d85050afa08c44de850b04fa13542028182852b006400d81dd166608a416d85050afa08c42cd85070b82181414a840e8a0f15f4282859b03ba197c11482db003608c449c850b20b2048a282c50723e24764282857d046607742bd84df09e6133420584731232258c4be81bb03d2132c92085a312e906ee48c897b12ee258c4bf81e9032a231c85181ba832b26544bb896312fe06540cb80788a0f08c41a08505003607742be85072489176e30192148a0f0b6c20287de8a0b07749f243918912122c325939683bb102c2cc8233072211cc2be81dd2556177c2ed8505094e05bc28383d709e208a4118874b10c6178c0e39269250d14ae45d88a083bb05bc0ee45078b32080c0b7839109e208a411982550bb6177c2be82310346141420585ab076a1dac955847384621772101c4f10bbe08c4101850703450e460b784f10bb6177c11883910a0a068a1c8c39102de11cc29585990bce15f411884df0cae2aa429989288caf184c23c86af2562049c8ba45e78afa2322295c5990afa176c1189279129911ce2be897a872315f42398979286a49d427885db0bbe15f411884df07c605bc93481c500b614ac093882d0722113a295c3d7065a15ec295896d12e2245c4b489650cd617d422c85310f6d14ae46a83d7065a14ac4bd866f06ce1cd43dd908320f214c4497452b9336420c49b44738bce166429586570462510427882550afa11cc93a8911129a24f43d6892888e702ac239452b8a5608c427882290bb615f42cc86b92196230a35cc5990a5608a42be88c30a0e08c44319401039e46dc09146578a5613c4114857d0b32176c118918b10c6500486581cf0246141c8db452b846208cc2be84df00e614ac1eb91ed12f6258c4649345017625cc8ec8bf1132914ae11884f104aa176c2be86b912da233449a80a524f2266c33783750c820224295865704bd190605286d906ea190439746b98afa137c4b188c9125a07cc43445e78afa25e22eec07308fa0d022eac1c523dd15f61188233081605722b6c02521cd15ae2d284ca89df0a8c58544cb8baa1f645ce44a580120242207c50b12710ef654e83dd11d90d7629986710aa101ce2778d6f081600f46ba80730762346c0cb834102ba11ec1de85df0bb650d4282889913be51642ca862906863d04265835d10950ef69f282db09e6129420287df248a47c44ed40739ada35d420584ef1ade0d040ae847b081e4f942798d6b00e60ef45638ac312e614d42188abe881f102c1a08d7509de35bc23d8d6d286a2264202858d081e2b0c13a83bd1ad513be1d48d7509de35b22a9c02910b514d6a1a93e5100513be20583b5007a346c35c84051ae10e462b68390859f26342f3938f059e4472240c6c50ed21f4c20fc7e522fa00d420f4427813e13ba075c5f50cde07bc0b4833508b21c2c61b832701d6067a20fc66f06aa176420f814b0b4612c499784c10afa1e7434586870dba17cc3c6853508b90c9e38593a9087646a2071c529045e1204071840b06060bf488083b7073210141d9816f084e0ebc585859d225220b42b58259064e26ac4128813106e238a240c0e308160edc12a83b302de109c2028807104217742ca85530b1a0ebc039928704b218a42408b07104a3ae44d58aad103e32ca410c80701c610141d9842719ce101420583b704aa31d42408e9b20523874813820517ba065c5fb480781c6101420583b704aa0ecc0b7842705fe48bc1538593075e201c9438073247d201e2408b0721611fbe4d5801e8eb3102c0b78881187a3b443ac8b690715109e1d991f1075e038c20583b30a520edc3f782fd05fe0a741538405045e094462687ff0c96193424581c70392109c1e888070bfa017452b8c4b1ab6350c09e862b1033258c85f895c900f2c1c4ed88328fff0ecc24447efa86a5024245848916160c140e3864b27b11fae0bf88128f0f0f7483f428b8516177c27940e582360392322cb3327ca2c12003cbd121f6001a280cbaf07562d5a250c64511fd095628082310f0e095425084cd099e13c426887eb04b612441d7840b080a108c12c82510b121fb44de83888fdb244c4ed83408fd7140411881050b1f08cc0ae425589e6163c12a450184b214020d4c1030351140629480450bbe176c28080ab09e208c40d146a18d42206a1f8c2b907e2423225fc5c5097e46f21f3c4b7027a0f9c99540eb81d6) (ReplayFast.packedGroup 6 0x101c0264141896a102c53f92a481ab102c31c80f30156050406a8407028616fc2e693e505b63e447bd87df1929050e20586390282035411981430b061f3437484e881ab102c06a414181e6102c26f85c9027317a457340f38006102c071840701e608c400b81391de23ba47768ee70ab616043e686e9045e42846a541398816038c001840701e6005c117840b0462000c20380f301c60b8411d83cd0c7204e4019802521e61b9437087b30d160504146851711de240433885330c822a820a0d037205e50ec81141399b4236746cb855b0d5103ce0718fd91fae3b547e98fcf096a187c2ad82311fb2378c7ea8ec30f49035681b83eb2069005e4308778800708942058407002e1e8c11384cd003601340018cb50ca6192421187d081a335bc7cd8f910caa3e52026d02d204e407c32a8d98803735fc7b58fd11fb23f3c2ad85028007102c00d801714a61e8c1138407196a152451d8107080e02ac1b28a81132e16b493d895b03e2088424585d50959000600082250002089c0008229000632e48148d99009a144481384b3081640b453f849309d1013600080030816101c2a6400388160894001801b845229fa00bc40b045217a2001c2250006101c65a40038006101c205832d045217a400b848923e2102446a8a9f0cce2b1c47f8ae3233e457a00bd37b248a108c212864b0ca6013479b4003844e102c11481dc8003000420580171de2000c00d85e91dda17247638a53053e3af42ae80030e0e3bb200dc003002e3bb42058ef10b92038c77784071dce156c12b8dd7225e1b943d98af31dd5005e2058003002e096406882a5053e006c81c8f9b083a0ae4203834d2049006e152829f096603542ad855d0035035653f92da81a3005c06885c904b20a34203840b01aa095c1178d231b2e367c897855b0dca1ecc5798d9a81ab000c3a240d1802e102c00180d514fe034206ac439045e3682068c40b002e095c5e58e248037101c7a340178816000c81b84b9002e038c7cb8a7f0c5e0a7c7a6929d05721f0c3e681610dd21bac8534017800640d42059037049a095c78e8e21225e1b8c3d58b63205d0006000840b20590006000840701c6000c8148ee92056130c80f90270c3e127c94b900700520ec470e40018af6000c000829f0c5d000612b8003002e00040148df31bae379471082b90dd61bb483d40179e9212e410786df000640a4774871d0681000e00b82a505560a7c01f823300063ba41a08d99205a3d2401282b918fe0344203901e800708cc00d80d527ca16fc2038275000612e42c2820e81ab03546b78d4b1abe363469182b900524e2c13b90a681ab035401284b9041e1b9c34f80f31d8e2c4477040f38972083c372871b0f661b9c34f80f3028a2c446108f3e81e712e494e8f2e81ab17347638d6f1ef6009485384b90dbe2d2c34391ae803708cc7cd8da11de2107401282b9003616fc9f28ffb02822c4200dc14509960fc200bc40704620354081816f081603ec11983bf002e4f9413a85bf13922634079828f06260ebc1d883070636155400d813906a63c7c712903922161bd436f933086a70d4c2818f9486a70d4c2818f9886a712d45798ca30f99006e816902720561f5c78c4017880e08cc00d80d5002e27240d384f2802f0354118840b0466101c08183bf025a0c4c2aa83531ade36846a58d971b1a173400b43538822105c1a985031ff50d4e1a985031de1105e281902488233b1c7c88f7b06a7104426483530d410efea04812d2246141c2858505077e3bc475e8ee11dce17343b743bf877e365c81284bd1e8d0efe20b85cd077e005c79f4417883a105c7fd450b82de4f9413a938f131a03cc1ce857916f50efe15c85cd077e1d0c17545079dd20d0480f90271e920ae43868a3108ae26a2282cec706823e4479784171ef5006e00d850481ab08c406a41399ade367c6d08d9b1b2e354c2e687f081ab137c19680d501be012a06ac0d5072212248f891d90ea204e2282c2590a9913be52c894c89ab13f455c44cd8816041431744cb81a2101c81240ed827a03b2241c625047911ce8f58da3175e271a204c4890dae122a16cc3510fdd0b3e04f86b6852b12cc37d8c4083bb4d8431741bb8cfa0b3a0a1cd7f1b420fac6cf41239fc605146c240a3935a244417189a8808b06ec055857d00360774114823109e6133412a80450682050c1da83a9080a06c45c4825f12260b6405181230b3617f452b4143846201141a081dd0afa050c2cd89d4828708c4022834103ba0b6c0dd80ab0afa08a4277850b137901160ee857d028626f414a840903ba13cc26681bb0afa08cc114823123d20b6443189db04da071c8d9804509de33a42fe8773087b20644bf4143852a10240ee825509e613340dd857d046608a4118807302860b6443181c7236601142778ce908e600f42eb802307ce3dd2204c1bb03ba006c99e8045076a4e720a1c483046215f400d823300e607741eb857b09be10f40a1840915c62a7c578853314411026118801b046601cc0a181dd27ca0b6c0dd80ab07ae15ec26f843109962a5c20487de8997132c2b5864315e229ba241c57d046607742bd84df08e610f64b1897d129e23042b5429583ba13cc26682db037602ac2be823327ca15ec26f89b526f649149dc87df08124bd4490829508e614144be4295a6f626f20ddc1dd0036)) (q (ReplayFast.packedGroup 6 0x149212ac8fb138a1b444ef817515c108860b78c8b04f208dc9648c351a91080e22d8a1503d505c6098817105d212820b8c75502630d5402d930302620ba433a897f119205c44ae85f70da21cbc49690e5023a0b84052897b0a6609ac1d282110b4647a44ba4171a60604c4174897b26060b8408e805b02620ba446489d525f222344ba85a312fe19d41aa83dd0a6625cc5f889770bea0e943978c77197e2462098c8ff00b62b9c098832d0c160cc40fd91f3151504c6981897d00b62b9c33781ef13aa0f5c08e82e106ce1cbc91c8bf115b217d40989179091e192c9aa8a8b02e211b4052888c82632b64573866f03de0d9c397835513c6427c0b48459016e2c7c098846883e317f4674821d032b05bc220418581120db208ec115179e30aa08ad05d022a26f40ca8184822b21e408a81f1014a04744e08c770e6e1ad419a81f305c2030402a83c920f907c64c78a20832b045408e89c110f2464c83e4185a606213208aca13153a045408ec9bd020651a461541158a662a7c3388a610b4a221443c8c2b217a04744e6819514fa0cf408a905d03e22a640c2884d14da1acc62c41f18bea05a40bb4185949606143078bf10472114454a838f077a4e4a0cad0bd137a21e45308a9f0b4a19c4299811d139a059c0bb85f7154230ac17093d082ef029422e853f0e0a0af43e74115822a30aa0a0c16f248a4524835841a823b079c0f989cc809314a412c825100920f5ca048177023a08cc7808227003e17f42ba8762823b0964128814107ae0124a1a94090a4e05dc1db83af02de038c0ca8315040607c412a8b330f4604742c4829127e6514c187420382de26f475d93f283e30f5c3238c4b066a356a0cac0e326be4f9411b414187ae0124a1a9409076e0ebc0b780e309da3b443228251046e136c5a69171247e291493140498a4e4a1c1d7816f07ae038c02487591da2220461e811d063a03745e88f3906ee37aa03fc015024a0e2a024c3af250e05bc1eb80e304b201240a08b05191e1634200837700fd05061d7804902de05041d780e3046e09544c680f08283038c26d8b4d22e2014491f82810512247a024c3d7250e05bc0718645046e1a0c024917100a20fd4943816f175e2d341408c74809330d40a0804882ef333c1db849118e903c60b783d701e24a1a08ec15f075e047463a91f12606122c24493f3242204240e4864b003a3ce208ec0e30239057e294815b8766056c12c80e302a60ac41db80e3036226bc4718a710712350c3f9805d097204ec45f415b876e09640d880e302a60ac4538801e82a714a41d9815304a20ebc20283b70af6038c12c82ad03622a942ce83fd02b65024245848911aa26ac16c81f1039219344128773032a0f446ad415b836231d458389ae82a709441d78045080a0edc0718599286a441c63a844b04b206c44128b0727022ed208ec259295903ce00c81f9038a078ca07816f01ce054c20585e9271e137c08284070376113c08d83d7102603cc4db811d11f62a6c56e867921062c7c0b48a26823b274c4fc9083134903ce2fd84850f0a1e3c365873901e6235c53893ed139903ce0798a7118ee27ac54c40f394e203ca08dc105281e31d40024019860605dca07801907ca0ea408d840b02de17a4203826f18d2057c799411b80320ea41da817702de056c0ae8deb086e010c1a680d3274a16542cc8203220e0b641958cb28033503c08d8019023a196c32692b90466199208ec11d0b1d00660b78019002a44d208dc31b02ee05bc09685e919de102c0ad815d0086046c4988221205e3d2c62b8e9c8637503c0b794a70bd2441c202840b02b61d3490c844f102505de181817701ae503c20584070bd22634634811d0492057e2678006823b05bc0028233250e057c08e893085f712e41b942539d3a40bc8108b0704a505de0bb82fb06360d341808d12869b4ff40ae431b85f616642844177860637aa087c4b90f3504360bb83f718b90046086810f00210c4e04f839885f3059c0e142b99536298454f80e112c509de2d283ee8477188428c422187ae171a0f8c351135601720eec2f908a5050e1a286328283038c4fb40f3a2b22a8206ad015208a020c71640d1963616cc0229276809b00bc946401b89f613041b584af0dba00d41b5873d0d0a0fb48a29412800b0004001c0030816001400d804d1fa6380c30f83b71fad013600b8623076e387a00dc005000603cc20580890036188c8138f95080e17344e5401b88160352002c00308163f648198017076e38941d7819b201601c44354003881601341db8407075e000c7ec90331c4a4094805819b0876118c3bb877f08861ab4002891c800701341d78407076e000c7e890271c3a407c803819b0876118c3bb877d0e7a1f2c5fe84952785000e02683af080e0edc07980030816006c53f80d10b061f1434581411bae38842588b368283160c3e681398dd250ca068cf6b1f2a3e5c7c88df31f0612c42ad819b087615fc3e384628037013420383b701e6102c119801b01a217342c187cd0dd213a4a198d22809b03cc205804d01ab007c203801a809b102c31c80f3009a29fc09c404d8816013481c903301e63e6c0018ef1205a18e41198da1028a03544a683cd184e4f040819409136e26ec523937303361ed206ac40b007e04140838e250336249a026c40b01e6035481581410466) (q (ReplayFast.packedGroup 6 0xd7c085928106e2465450f40e983de03a45ce40c5a4ea006456b940f12f62a740558ae5016f02dc0628ac4815705bc2ca81bb01c627d43de8afc8033006447e8bf1158a02ac4f081e7022e2b9454e8cb118ee03ac39b911926061ad43ab864920fe0154086838f08a2112c2039100822f045c00c85290425045e00c81170267016c5724117865a23f405589e103ce00645f88ac5014e184c54e83550cde4fb439b872f0d6a1d5c07581fd260641fc02a811715120d440b3810508d2042c0ac41178c7a0e3c086d1c3143d03ae47e80ab153a19bc9f6873706aa27840f3801917e22b14053837d159e25ec0758113286a070c0b38a89075218f2055c8fd00320df4567933d27c649d457280ab065a03ae571866912f607b444e8a9d27124fb4074c7330e721202055c09f18e1006654e88fd15ba05fc33d8019065a026c5728cb1066220a45448a510c1e0cfc9aa8a1f0112489c609409b979e294200ccadd02fe4ecc055809b15ca0e6c98a83f7159e1784217801912f5026e05588fd15ba07d433d83670e6e1e2c0bf8c5901362782055c8fd15ba07d433d83670e6e1ad43c5817f27662b141f291db011203a45728c5901562782074cadd11fa07d433d83670e6e1ad456291db01120f940b7817f276614a42ed84ab07720e8408640b793c2079422c81690cde02dc19a8c770e6e23f435a80a7163e41fc09788b6818b02dc47e81ef0cde184c65883670e6e1ad44f0872d0f16316456e81710182015c075808d0d9e0eec5f88ad708920c9c22c946301d20312075c0b70cde184c65888fd251603ac0538ac4816f07bc337861319620d9c39b86cf0f16278405b811715ba07ac22d8ced029a06f409f813d102223f208bc0b70c26426c1eb81ef0cde32c41b387330fa61da43628739113a0df4567943515c61d3c20f40b787ae07bc337861319620d9c39b872d13c2022405b8ad708920c9c1c7909c816f02dc1eb88fd0176045ca1a8ae2822f184c65887f706fa2b3a05bd287016e03ae0f7866f0c2632c41b387370d9e278484d8bf115ba116c0a49163151102de1dd81ef0cde184c65883670e6e1cb44f080b715ba0f845f8875b15ae1cf422492e9064d02de1eb81ef0cde184c65883670e621f2439b878b13c2045c0f58ae3085e2b3c2d880b715ae0e6c91183f7174102de3c581eb0e5a1b3c0f7835502d2313c0758133016e070a05ac0e7025e02d20d5c0e3046d065621e891883230adc5a640cd9c0e3f442168fe680f7020c6be4023819a02240118f7301c6069c1d4807a819b382c1da81a6804706547f880cd00ba007c6c3813b0046069c99583b51fd61b9c1658e0a819b03340ca8190819b096c170801f1b0e00947f884b704161b943d98feb08163fcc45980cc834f007c7ea81a700923fc20d3cd871faa144425b81ad076212dc0d58d87004a082c37187ab1f9642e436f873d1db63f545a083dd25da069a0d6ce0b032202ec92981a48357361c0d5824f096e361c012820b0dc61eac373869f0dbe06ac7ea8f0b0e7a361c1128f7307623f2c97690b907ba01840a28fe483573f543bd8e0a834f093c7854195832a007c6c383af07663f2c7ea8071017609440ef419f855e1d4a0cac25b1c15064670580e71fe206541eb83a9032106567ea8e0b1fe2007c3bd8d86832344bc37187ab0dce1aac36f873d096e00a47e5808300e213ec98086bd25d242e428f941303ce05a4298819f0d9a41e20c1c24d1e3d005e00b8190807300e423393ea818f44cc11d86e5093a1f82061ce1d000a37140c18e2509721e04370868b018604b409f813d1be6348c11a8f011c421a9c70840c39c3a00146e281831c4a030c2e485cd1c4237cc11a80c71a45030e0618e23000a37140c18e250f021b943d985830c3e387a061c0051b8a38740c18e250f0217fc70d86e70d822f7c0648de50aee030c372871b01c637cc2e682eb056e233c1494183800a37140c1802b034e04b40d58d231c3a04fc6f980e304623c047118e2110fe3844995929f0dbe10c434381948357069c09e8e1c834f4b0425980451c41065670e861d1be63c0470890cf044a375a0c1c0cb080a386a055c1a702f602ac8da8bff07ee194c0c18817248102ae10193a123e249140558255065a12ac04783b9071e069c0ca817b044206ac0f181ad0cde07e212ad1f1034e06c4110d287000902ae9d091f1248a48dc45680e30bd209640558b7a840710149d091f1035a49142ca808f0cde166453b81a7032a05ec93d844d17ae0e3c0fcc3670e6e1d5c0bf91c3143e2cbc46e41a7873630cc2c884071e81065644a8ac3062e05d60bd9216803329440b78301003227840ba832f19622a24294858a82eb2b748ac845b15ca165c0dd401983f200620b8c0a5143d02d604480b50356058c0e1413183d251b208fc1f3014a1e9c1b3410186b611aa050c11d02e204c41708c75014209f43b88194814304c40b884a118ea047433982e1034e07dc05088eb179e240419885f706ce1cdc398878b0f92080c16788d6814331d41ef8a8901421b449f68ae5065e05d44f040a187be31d408f87370e621e2c3e48bcf15ca0cc42fb810504062784179810100aa02847a0808922fd069e8c69287034e05bc33983d711f62a1c56e8a1d0a66095439790e50f9e084464582210b3e192c329865b05b60a2c2378ae10696) (ReplayFast.packedGroup 6 0xa2c093844b1a0a166407c41278642034a092c12708a1037e2938003008a13c407c9339075e07da001c00704a2096492c852701c6037c9f2804504522ccc9a882b5156e2bec0eb83970756000a06fc0b301c608dc0038527024a491418b828b21ba037a092c00701664d82090c66d06e6161a07cc0e301d30964157800681b7073c8b2815881a701240af83b30009001e025800704b2094426f8511003228f450288e301a60802025c25904a2001c02580e3033e034e29482cc8097001c00ac40b02a5001e02580151566001c11480f8800f012c00a8293094609441478ab304b2168400381b301a5001e0258015052615c425384a315660a3c0d980e30242036c93b81fd09e6001c11b818104a209643b140db80960054149828f0946038c05990fb04b2094463240d1927203da00ac0e30096034400a8223260e4dc425184d104a214a412c8a830c920cfc32c80f881a3035c07180db01a2012c0d983890819034607180b328be1742025c04b01a219fc3ff40d18096038c0688b1b16160ecc8f894090722034c2bb80df843e07aa069caeb0819034607180d109e6038c26883b30721012e12d80d30166038c12882590a4e14a40fc80e909be08a443191e92306073c0e381d70cc604944c6938f07a60eac19480df250e030c014814109de4a3c025414181c60d048168d991dd23fdc7e8856309724de42648c9d12750496071851101ee49141cb8393182206fc06f8be681d314a412c80d301c617a4074821f03d60a245eb853881f3038c02483b30c5d03a607180b3046d034e05980e3008a15bc11f81ea81670ecc07480e304b2019411381dd0282084c0228cef035214a4128823506ca02cc069906101f20c8c3f740d381c637ac1d783d0816705b407180b301a607140a887f903d61ca40928386846b096c074821304a2102c0718deb0e9a0ebc04341dd828203a411389c88283038c07485270282089c11a414181c6050408e8340828301240a0883d01d201940718259035204b410980450a52096c08283b3075e101413e881304a5050607482130a4e101409040e98a52096c12c8055028207749ce82d9062e03a44da90b1066a031218bc0e3137a0d0216cc0e3044e4524293822083bb084c0718141008a2bb20a0c22704260114294852701c60774033804705b21a0c0a042d98e52078a0eec25b04b206c410985d104a2096412d852905b2011407191070fde149c0ef90ff064a0ca40f58293039e077216ccaa503620b62109c5290a4e096407183bf0466089c2f48683042605043148a710ebd05060a7806715f6011c49c81410681084e1df852901c608cc2f486832292149c12c82b5062e053c023828b042626f407b43bf81c6096411980490766462431743bd87be44e424343b78b7630bc48d43a1961a3fe482785cd20810e6653688ec872f0f5c1cb4389808a08da0a6cc81110e05321bbc35b014a11821b9c1f311b105d6015814882df05bc0ba431d82de0c721b6c16f08e50dae0b78eba86cb05bc6a4436382de14020ddc16f0375049e0b7812686c305bc387435382de41521a6c16f0e2d0cfe0b78760865f05bc1f4432b82de135a193c16f210d0c7e0b78412863705bc254418182de060218bc16f10a10c3e0b78a66860705bc36a430182de1daa17cc16f0fbd0bce0b78b70857b05bc43e429582de31ca148c16f0b110a2e0b78c3884fb05bc52d426f82de338a133c16f10ad04860b7812084ab05bc18f423b82de256a11ac16f185908860b78b34842705bc20d420382de2ab2069c16f01a507e60b785b683ef05bc43941a382de068a06cc16f01b107ae0b7923e83cb05bc5bd41e382de51620efc16f280906f60b79334835b05bc330417f82de2eba0b8c16f20d105b60b7906682b305bc835414d82de12b20a4c26724c104ce7c585471f19040e1ab82f881d7102c01b40e9803e01ee03d8d7f0292040c0228d8b026603a402e87810dce03ac6c241339afe01246c481031afe01140998d8a81d3040c07482311ad104ce25b83b11b0a35f430f90990f5e1ec43be86e90f0201742038d831b0211ec21d92f0820704cc12780231afe040c68e41339afe04cc0a4c0491b1104ce6a78d7f09fa04cc01184b30a8e146c3d886e90f3e1a42099c0230966353c27e8d7f0a8e146c3d4868b1b162fa42e48d82820710b402480290112007c6c480bb0205045e2e482948207040c9a786e700121aac048410d804a02ec2528f4e820712cc85090bb1a3903ae5e98d1c80f70ed41d983a91a3a362403d8d8481d3360c6c2840b080e362c6c085cd0c3e156c66840c595ce10cc4bf40b7919210c447b40b586c60d840f988fe813712ac50d40798206109a00cc09b003202d484d808900f102d627f8a5080f301e456e801915ae2b9422a8a9d03ee2784658870b235245641c78511292501e60998a9d016a27840f4801915ae116405b833518ee25ec03c87370af61cb452893a9020a33aa05ac8fd018a2b8c54e93e312f607bc9c48b9d0e6e1ad48f883d7016a41fc1f18ac4816b22740628ae3153a4f8c4bd938923e20f5c0f78b9d0e6e006456b818926ea0d5402c8057016a04dc1f18ac5014e0dd40e1806d02da262a05ad1f107c64f8c4bd889d018a2b8c54e933d15ca4e240748acf23e20f5c0f78b9d0e6e1d5c0fd937506aa2b140538375016a))))) (q (q (q (ReplayFast.packedGroup 6 0x31603184c714a9018e23c8ae70266018c31a80c5025642941fb8adb024a279417b91ce826704745118ae7003219dc48083df03ea11e44518533014a2a8421593ff15e21fd41ba93cb24561cbc27084e321ca1c7c0be826a80c7240400c83df15ce2ec43c7873900c644c4550406385c20adc480801907be2b9c5d887890f7641b43c190e503ea288c052826b0abe0d74060821100664a5401091e90de22b4c34f8aa100c6017a092c9010032228c511801187be19dc60487890f7641b43c1871f21ca1e3c0b4845703ea0d6c29980a506ee09ac87c855f0d4a4a4c5548031098601bc04684af002205b208dc4af00b21c9a080c1ef06d21ccc36281c127fd03ce17484310226052c93288cb229903be13a93e481d702e490340d982e20b5a065c80f00bd02b612a81bc80ef01cc08d80eb019602b403b83b1068208cc00980190a8e0bd46fd8227225e3b3436f86e70d0e03647db840508163e8401e881b024a0dbc7bf40d98c3e03ca03bc07700260ee203bc23301de004c9438881187a3b4404f8101039e0e2c1d080770a760c7203bd28707a201dc0e880d9089a080c88e881282030d341e740efa3e247642458489038a19241278257003e0ca42fe40ad80e6046c0778233002602b40998018815b01cc08d80eb076200641a0801304660bd423d8547044e3b346fd912f0dbe1a1c37386ab20ee150c25b81391efe433c9218909083202b41ee8aaf03b606940368193020104e61198f010d6e50243f594a715bd03be11980ef032e37ec09c8fb707d60f2a09cc23301de065c6fd84b7027242647d786250795065e25b8552827312dc3d886e9036503be2a387951989032e065800504663e5c01e802b041a1b7c0778a7f1f060d040e784051ef63e4442a8f9481df08cc7cb803d00563e0c10686e10d1612bc9258f7b039e3e6c5778f94819708cc7cb84af02723e6c7ca8197007a00ac0cf879f033a03bc065843e81df08cc7cb86e70dc21b0434580ef249604b47808f7a833b00f42df86991e5e06740d4c205003d067e1d88214833b0664986843e832f08cc42c81399f2e12bc1a085c91f2a187c95240eb875201cc01b811b076a08cc0758227027237ec6e98dff1be237e4261849f080e37d209cc0730026046c119834101d612dc1eb912f0dbe1b8439e868b02723ebc1d08f890faa492c389884f033a4ba209cd12f0dc61eac37287b3010618dc7c7861f0ec9046e039819f00e6004c7cc834102723e340cb80471e02046c01e825d07623ec435b885f1bf9046e03982330026102c08d862d061e14bc529419780e6004c1138ecf1f0201cc00982331f6a12cc0d4840b080a0ec401e8fa31f6237f40658197154506a6039801304663ed41a084b3009614bc37b924b007a1e74343881b035504e6039823300263ed40d48f99044e3b3c261838f035e3c040e785e90a5e48e425091e323e22fc409c909e839f3c04023840b080a37ac2dc836d1e7106be0098ecf1f3208cc7da8f8115d21d1c34386e90f3a522c29781af041906ce10581af805615ca0d5c4071f4506a6039819f8466004c7da82271d9e130c01b840b0a5e0ed46fe8139805246f2039c0731ade04e41d98d78827301cc6b783b51a3601cc6b783a91aea020c6b6407380e6093409c407380e6346c12b813880e701246bc8d4d09fa067c0398d7b175245b20cfc0491af2353427e8af51aed009e0cb8027255904e60cf8d7b009235e409c8d6d1aea01ec1f9803d0da6101c6b8419f809235e409c8d6d1aea01ec20583f3007904e603d83b11a3604e46bb80491af235d42a388350f5e1df40cd8625183e0d0209ccd751a36066c0248d790c4a01cc1a08d7b08f6119409c877e833b079c660418189e216bc2f541678a6602941ad81f525420ef45f389cf015e1e0c3c7805700b2439487c87cf09fa01bc0088165a83205943fe401188e211a494a80110de10596052816702ca1b220bec03302db13f4037802100be17b434b869b0dea1b7419982730481057e1a1944482a70d2c86a415180b21be20a6c52b1469050619e814c82530ba43f240d381c6097a039c23100e5012e3ae8db88027000c1d980d30466038c0258aed00920014244864b04ba004c02381bd075e192424581c508a243a4206825b17b247c4a0487ed040a2c1a093c24f035d00ee1ab803a824b009c16541218c36147208ac035262103e6253836081e712dc89785cb22d9036e07984f281670d6413b40b186b60afc160840e8007000c128825b0a4e095405881eb07f2498c06d8128816302cc12d80b10356000c12884db25320ebc14a40b1800e149c12c825b04a2000c0718045056a02c4267840705f102c60f584f324c6036c0ce40038006001a057c3df0bca4d32001c25901c602bc02282b501f2035c293825b04a2000c9ce918903fe02c49f284cf0d260a140f240b184b2038c0578045056a03e406b80b104ce0d8c1e9822b166502c694383e5000902be293825904b60944294800301c602bc94383e5075e034c002836b21d20ad44a58599022902be07180b3046e149c12c82510a52000c09081d7015e02c4133828b047605f411182b5055a18442cc868308e9048607180b3046e45c412c836307a6164c9a380f923124914140831681bf5204090400381c6094412c8527000e02cc92c800301be08dc1d78125039e) (ReplayFast.packedGroup 6 0x4a4932914d006a016427083790d7642a2003c01b14920044003880b14a5006e008805b003219e4471813703e614c4053801b0aa21efc3e086b50e7202fc9f68089065a11dc538401b803624fc429801100b6295400380190cf2238c09b802119364fb2010c0a70a6219e40f983550e6e1cbc39a86b50eae1eec3c383c52806015c26085150a2647f427585f10f3a0e9434385a706f5006e0088007281e294a003c8e3003204dc0f9801100b6001c0108a490a62029c037812d27c626bc5388c772686425416f8737011a022c35a872d0eae1e1c8b983c526261a5c39e801b08b2418a037c8e3000e292405380190a62214c01085bf0cf204dc0f9835513aa24fca4d949d15e20e149e586a30e661cdc397805900ae138c27085130ed21d5c8b9807101e64b0c39f85f309361e42010c01100b6023a003c01100b6023c00881730022001c0108bf107c604cc5264021927e214c00c867911c600849f687350f761cbc38f90e50e6e1ad409b8079147217dc502853306ba4a4c3ba8cdd0dfe1f3c23784e30a26015c037863e80f324fc00c88e3004204dc1838a050cf24fb439a87bb0e5e439439b86b525261dd466e815121f10086008805b066a28dc4d7401d8ac2445a008c8e3003a00440558a528023008400e8a3d003204dc52787f5140a24fc4298a4d002201e44d74021803a28f400c8a4f000612ac52980211492469c8b1839b262a0fdc0ea8cbb0c9d008600e80030956294c3098a3d149e006409b83bb00420f9404483b9140a0e3c26291c28043029c33b8375015e174c1ec401d803a00645278a3d0042464c062401d8032293c51e8021232600744a6402180420c4c04c4021947a293c0fa80190cee04dc4cf89bb04e24fb4a4d89ab0042189410b92930c7a1efc3ab80b08133026408d80a3133d046e00c8a3d29361cd43dd87370d6a04dc5278677245609c42af877525261a3408d894c814728f400c8137149e1f6c0af847e8133293c00c8099133e26ec48880a3026a051421786a5136647ec10b409982c60cb404c4163947a293c0fa8019026e3294327915f0e6e1ad40b182710eea05144a64163949e057e505892908aa10bc504816f140d02661708a3d02be06fc505892906620b8c50089ff013e06c40bc91ef0b66026482f80fd17b2087c13f905b161e078c14382290575057e52781f5003204dc0108bd7003204dc9c1809f03620b8491b916302ca057c92c838f0746463c34a82392726087404c8940826b006409b8a4f1062059c4cf40b1871e0e6c0b14021a81a1e0c872878b0f1e14cc8a589050cee2e6c35290f90f9e008437c830b061a0ddc0ec80b1026a17141759075252905960bd81b1080e11320b1c8d313722cbc4d84139a1be3222037c7cf006601bc0108164826f238c63a93f117e2293451e805b011e001c1eb8ccf135e04ce61b84e70e1504ae436840c824b000c41d40b18a6602941ad80b102ed047e45788b514f504660378b3d0c3e481c435401381c6000c12c825b002600142d5815d23e22c1c48c410384d61f3c99b41018c3e00ac2ab849d02ad033e31286230095025e60181a70c461894829408f803a25fc0318ae1281e018c570801d12fe2a8404b80cf011e006433c93e31202047452a8a23023e0cb40f840cf87ae4974050409780322a84480949b0e6e1ad4047806315c200744bf93e313ca079c0678ad3012e29cca04848d07c601543c38ac8819f315405ec05500ed025e550806315c200744bf93e313ca240400c8119078650241f18ac8811f00744bf82fd14a9007600e812d00c62b8444f8c190b664d6452a401d812e007417f8a54803b240400c8aa129361ccc388809703da04b4573801d14e60c14088868924ae288c480801929361cbc33c83550a66029491582e508d208e417385ef02c62744546401d811e10c4569806315c20df456d890100322a84a4d872f21ca1cdc35a8355012e038c0f682f10b7a429460a801d06e20e145648c9106fe288c052826b042241945b980bd026e11a40b1816913ca07ec19383c0817b24040528775017a0f5c04483b9073a4ce204bc06315c2240400c8aa129361cdc39a86b5019e025c5118ccf030a32aa04bc019154219e4047890113ca025c6258ac9078604dca4e409793ca240400c8aa129361cbc872835503da018c5708bf115b605a451180a504d6025c23440f587c647c2067ca5512020064550949b0e5e439439b81ed06920cf44f28a8d144602941358103012f0844088811314e647a4569408f8682038c047890103da018c5708019154219e4534810115a608bc1eb8dab0a6a151c6d4408f9542288c48080571146006433c949b0e661da43e9808f15ce025c569814b0252044c06792650bb2156c1e1931e812f023c5738a550032288c299890129361cbc87287cf04221ccc3e987110cf202941ad805903da018c570837d024a2b6c539860902221a2404b835f08d212c40b480f4824b0bc48f4408f94aa0bfc1a04063954203144bf89010032018c1708c19011e01540a283c71445023e062801912020f7c23c8125011e0ef40528a22824b240400c91e90422136451140639542240400c83df22621cdc35a80630eea288a031c063018a25fc480801907be2a8423f88090b621f6c23c813d14aa0bfc2cc938f007a4f4c0838812818b0314031831114a9)) (q (ReplayFast.packedGroup 6 0x23a429e86268043007409682330006006c576805500ee004408782b5259e2d7c196834b19e6037c0588a7f00aa0bbc1b387370f161ad43ba80a2803b08cc113801b15da015403b8f0100ce010c00e8405084a491474d8ff71dd240a480f902709664c34384819903523d2200ec0670082010c0168f01229217441198003044e006c576805500ee043c15882b5259e2d7c136833d069633cc0ff81e1030e29fc1638035153e3ba47718c9c80370e645768055014201da008ca130036001c00880531439004600d8011004224ca00dc011125a016c9f189a1011e23740f48019000e4d8402a8c770e6e1ad43c382fd0636018c88c94090c920f8c90a8a248023004400d805b1445006e0038011024a0112008c021143a07bc00c867911ba00442fa801b18ee0cd422c81690e1630dc39b81d323562c7c1c780890e5a144403f801d016a0ee203fc4590bea05a417d84468037006c4d0401d8e5e17d400c867906aa14c41d282e50b46283c0468a188023006446e867906aa007404d82e9270e1ccc39787350fa61eec04f807f0b46052c00885d90ad2500a04fc00709fe268a00eca1b11ba006463b801d05d21ccc3e9872f066a19e41aa8bf100fe168c0a585d90ad2425450b401d803a288204dc007003a269c38a8a28811b001c178930b215a2844136833125c21b4203fc37d1431018e22c809e809f19e49f687350f761cdc3ab86b503e60f7484a8cdb16c241fc269808c808b013c515402180fe013a00ec01d08f2000c2df801911ba00844d0919300c601142ca81431976329422b809a804300741a7804e803b006446e801d00420f7450b8a1d0d02072a010c01d0312006446e80ab0b7e2874424868127c632fc0e5892d142202dc9fa86d100420bb439a401d800e287400e82ff0d0206040a081c524d1007600c80ab286a00744d040ab8156023a00ec8dd07ae284433781310e6a1eec39b87570e5e0cc405a8531212a336c5b0808d08de2124260801c816f285c07a89a0803b14542fb90bf003a328205ac3e3142d027e63b87310f921cdc39686cf066a518c36193a901ce1e62043c05b0006478203fcbcf000d014e029804f05fa4f3a029c59b009f023c46e801b134200648c98a12808b28840a9808e807f23240a681b9117100d64b78925133a42fc4af402b808a08c4029804f006a015c9c7898d0056023c33e8153068a23e42da402b809e08cc0ae802b007e029c309800700ae09b404f8034807f013c02b826d006a08cc0ae802b00a601cc003803f02a62d7c19e808f11aa065409f88b9049a09641168d47023234ca015c229009e08cc0438dad1a8200ac003803f1a4e08c401a80570ca209641368d5500fe36aa043c053009e08cc118815d006a015c1368087000e054c04fcb5f067a0652043c05704da0d0401a813b004a095c12c824d045a394c0438ea880a708a4027823327ca08c40ae803500ae0964126826d04ae415c0038b5f067a0d2c0ca88b9029a081c36f9077016a0d04455809f045a014c6a040b5814e01cc08e813f056e34c49c58d3a814f051423e409f8462013c119803504ae415c02b826d049a08a404f8d551b5a01fc693409f896e08c41a0804f006a08cc12b815d27ca04ec464809f01760454709409f846208cc027803504ae415c02b826d049a08a404f83a901aa0404790807f1c4d027e78c80c300fe40b2043c0531b9101fe25c820f0dce1aac36f86f502ea27bc877910b255a2abc30a861b06b614cc85f8c890316063c05287250e461c840e18701082a042c3e7859f05ba0b2453040538972083c37187ab0dce1aac36f86f5029206e488592ad16c603aa027c229080e013c02982db04620be403f8087000a0e44a0484090c0e48e41a080b700320f741ff4087810e0414003408780fe0f8c1da83a907ae016c203804f00a60b6c17c84f3097608c420580130466137c043811d056e218c110829103ae491c12681270bfa01ec4f68025040e029c36f86e720ee1a7c10d8b111dad021e00c808f27ea231c2fc9079065a1ee43e087d30e7202d454f89630bb22a5a03fc407009e014c16d82f904624d4403f824901ae03fc07d921f01a101fe203804f00a60b6c17c823126a208cc00280f1250e0e7c18f8221171a03da029c2310816013c4c681bb00fe021c0298006810f102c009804f010e0ea4124860d01ae03fc07e83510091021e00280f9250d01fe278840b131a101c0ef81a303ca49dc44580d7010e09244258004809f102c20393e504ea013c1798013046201249c7857903ca0e74287404f899e036c9f2807f0816013c04f803f0211013e26780db04624f940278751002609b412f8081000e101c9f282752302004c12f8239081608c44c684cf057a036c119810700a625840a080f1032a17f440981230889021e124826e80a7101c34082d101de49a40e381c90466021c11d822900a5021ea1a83b5075249a40e481c50816021c3408231048e0cba027c22904661d2ca38804f1f7d02c6996855913f62ad2057c40b0091029e7e18fbb1c02020c7e040a3921a236c485890f2819026605283bc811b14c483c408b81aa412a03cc39905710126157800680270ecc024801280df385c924929e80b30ab400340578562001a01ac2b5000d006e27f8007800e28f2008c1f306d21ccc3e987690d8a10c4089917d0bb2) (ReplayFast.packedGroup 6 0x1b7c39e86e3096600941d4805500c62a3c007833300e201b4035813d025e325c0e180110e0600da031c02507ce010a02ad0a10dce1a7c360805500c604f434e816b1bb1018e71383f31c3101566ea8805008500ee01390a10dce1a7c259802101c600d42168b0701a6069440e87fb204e0ee497983070906010a01ad0a10dc21a2c02980c2804f00841708225006a0ea402e90a10dbe41dc01282250076009c10c8e4701063902013c007004a017401d8013056615ec25982e1039a4284370868b00a61b8c3d586e50e561b7c39e822501a608e485592e91c823a4c41a86250336009c5a0403b9b864c946e54035a1421b84345805d00a61b8c3d586e50e561b7c83b84b3004a030c5838e431d3a0ccc0d28219106a1894013d22b0675008612b8021000e0a9c01582a50036009c0108007054e00ac07182a50036415c30086e50f661b9c01a803b045a2f4c6d9403b800e0a94153802b01c6006c82b86010dca1ecc010803500761f7402a8be31b4d0156009801b1ac100ee009801b1a6a35042e4929a806b004c00d8d2f1a322f8c69340279a8a34ac6db87dd1b5d008600382a70056038c152801b20ae180437386c10026009c01090471ec248a47594021804e001c153802b01c60a9400d90570c021b8434586e70d3e1b0411280211dfa08b4402904a8043006c82b80130042185c7158f5901924b1c8214027800e0a9c01582a50026009c01a841d209218ac1164035804e001c153802b01c60a9400d90570c021b9c36080350076032408087e7208100ee37287b30056137475640358056004c72e81011eb9009e00382a7054a015411682250056038c00d90570c021b9c34f86e10d1600ec03280350d56018c1d4808b004e04f42b68efa80ab001c153802b01c60a9400d90570c021b7c0b080650076019c89b912702020324973855d0242089483b86e70d3e1b8434580350d560bf4779807d00aa0ea48074067800e0a9c01580e30c021b8434586e50f660a94112855d00ce339426e8e4680cf391474d84c3075229947484035806a08b471688051bb900d601a92e70202389a032c007054e00ac07182a50036415c30086e10d160894009841d00ca185c0808f5480cb396c6728e3a8077001c153802b01c60a9400d90570c021b8434586e70d56043c0298065007638a43158dcc80cb004c0868de6803b00ac74f8ead07520072013c6e70d56020c013831880c740cc013818280ab3bac10c802d049a0d2478d88d504c60b9a01dc007054e00ac07182a50036415c30086e70d56043c19682fd085a02ec66490c519f20f6c464806b0eda3d1437287b30dbe05842ae90850de604442b2803a80a7151c68484992199012e6968815255a3562023cdcd0ef63aca022c01b009634bc6d980831b29010e01580231fc603341d483fa806b36ec6728dc8804339246728ea8802f43f480c4013800e008400982f1006a0a7414d80e3179e02741da83b1081a4b443c980dd02b2005c1959298802f05040e2848b250e005c0474037920e09a42998537219a4ccc809402d814a02a40484021806a004c069829d05e20bf417f822505360084206879325a209141218b5b015a0e0c99c4021806a124446a829d0536038c91892f305060214286823905c2004401583a9005a00840568c790912491401b40219656038c1c08019011e025c00b85471816356a009c013006a008402182a3010e17e4047404380420d0403b80a7007a009410386e70d3e1b041324021806a010c08e801b005608dc10e82d505a60a2c010825f048e2002021c02b15d900d612c829905420a7c12b833d06960d24021801b02ba00ac2f4826d00ee00f41a0813d119200d41db80bb14fe10843ee83a080870a6400d829f02ba004412b905706920d2c19e824d005608dc150810f04121b9c355821104da065400c808f0a5622ac45c8533167a06dc09c92ac808314cc08140398032006c47f83c9153d00de03c80190ce648ac4ac88ff1192051c473402d810205045ba4021813a008200fc0190036258c4648755003d008616a81ac803f0f24008401d81063a5200dc007003604141178311003a008402d801b00ce053c113822f1e5a152c14f8107003d0086119822f004245242e8801b00ce00b401b8107002208bc02a8bcf00ee047c43388c50ece1c64489403787ca000c0a78227045e3cb4181854b053e0eb41ce91c6805b0f94023823306a60922010c01b00aa001403b8aed014204743f18314803708bc00d802104662bb4113805500ee04748f4802d003651a411985d122922bb4113805b28d606b406c81b50c96194c86881c50e92100c2068205003f17f400f402d84662bb402a8077023a006c11383908043008405e823315da0472010c1fd1085006e11982270022006c1f2803707520084576802d0b2637ac0bf83d5068e0472016c22700360ea41da82b50ca20cf40018301025500861f280550ba2452434783030cb60d4c462876710ce1e5c04c401d80aa047403b401b844e000c119805500ee2bb400e80650e9a006ca568021013a0d9413c811c80430ee412f824b1325006e00e8021059e037c119800300362bb42cd80b11bd61d34202857b002201541968257049a0cf415080c319e60ee40728207071e0d943738069073e10a435580910072029406086b120da1f2439a8297154e))) (q (q (ReplayFast.packedGroup 6 0x3401e8025040e1b8434586e70d561b7c39e8059065a0ea47528e93014e174ca0a92e909f64c0435e82ef009e055a00ec4b707ae003404183a9001e00f400d80250026015c1c482070dce1a7c7488b1100a20072006c00f007a006c0ae80250026081c370868b00b20cb46e488b90ba6505473088c9009a0bba005c00b001e004c02c802b1d3e095c010400b804a003c01e84bf096e006c00982070dc21a2c37386ab0d3e1b7c0b08059065a014c74d85ab1cb22e8c73085d3092e50540308009001a002c0178031237a0bbc296827b0a8a12640f9928d02ae1e8404a4021804a081c370868b00a6011a00ecdc11d16020c7444017803a3732007c02b000e038c00d8021001e005c03d80230552093c08783b104121b7c37286e30dea1ecc3d58029004e00da014c013003635946c989851ab1009e1d8801b00f6009c66283b50069009e009801b1b2a357426a8d508047006c03d802b0762009c6da8daf096e008a013c013003612cc0138d65086a425a013c4b30026006c32e86df0dea008c6b08d9100ea093c6ab40238cba1b8c3d580130036189484c8d3d0066357200bc013000e0084007802b01c60094013802300520aa4127810f0c020ec436f86e30dea1eac01b8f2909ca005a01bc013006e3d7482784d51e4d00de312926121323c4a014c02b0042004c00780270046038c1d880291ec2411c3158eb280530094015801326561b8c3d58029006e3d743158eac806f12dc009862521323a540198f42805312dc01580131eae3a9c0199040804f009c00390a10dc21a2c37287b30dbe1bd40078021044a038c00980290552093c01b83b10076045c20e8f2b130a407201dc03b1eb100a607182250042003c85086e70d3e009c01480130d821b7c37a804300ba0ec402a405d827a1a740b58ef880ab397c74b8985049e3952021c0e3044a008485086e70d3e009c014801309663d647548033208500ee7928985202500a602e8edd100a3f9a013c00f004e4284370868b00a60ed40024027804e003c003802121421b8434586e70d3e1b041128053005200ec09e816b0d3a0ed4775403b81120ed485086e70efa1b7c83b84b30026390c74e8e59252a08641468b411696189416185a901c206342324029a1421b84345802700a6003c2598029076a004c8138f490067066434c4029876a3a6a013c00f0042017485086e10d16009402983e7076a3f42007c0210056001c07180130036003c03d80271ac636d425b865d0dca1ecc01482a9157636da014c00f004e0084015801b01c636d488f8d2b0026358c7cf8d44804f006c0718021001e001c0098bed0dce1b94355872b004e49246968d6500520aa403d8db1033624740678d9306720c1c18492f31ab100a6009801b001e038c0138d651a5a0084259807b1322351a013c0e30042003c0038bed0dc61eac37287b3004e00cc154801b00f600a401d804500c6148201dc3a9006b004c00d8d5f1b3613746d040298052151c01a4033800e004c01082b3004e00a400d800f17da1b9439584b300f6350c389803301a60c1c9798d3d1f3e3572013c021001e004c00d8d19000e2fb437187ab0dca1ecc259807b1a52189484c84dd1a4234bc1548026806b006c06388351b6500ce009801b067218942028ca6804f006c03d8d151a8608f46b380d2801f00840718025004e081c37386ab001e00ac71a8023209a247480c819b012602ec1d49034801f001c01580270042008c01282070dce1b0437287b3006a12dc37187ab0d56003c154810d007605541d480328077004c7a6902f09ba40da007c02b0042009c0118025000e081c37184b70dce1b0437287b3006a0ccc355877b0076007409e800e807712dc01190411e463a9c5c480830c4a08f46b39010806b004c7148e2f1bce137471b82a90d7e3732019d04f0106406a013c027000e4284370868b0dce1aac0128021044a038c009803307ae00d4154803b006e010c02a8ef91d7e3bf42ae86230d51015600390a10dc21a2c372872b0dce1df436f90770966004c672929504320a34477856d083a414416285cf01c20684299854f033611943a083368087410c48e83a9202500de76e8ff519ca3f9a01ad0a10dce1a7c36084b3004a004c605803507521cec0d290131d2e20743fd4033800e4284370868b0dce1aac34f84b3004a038c01b82a9007600cc0868eef18d640e2019d02b00663bda01dce2b1c7233946ed4037a1421b9c355869f0d8212cc0128013181600d40d280950176002481587fb1d4100d67158de901da373a019c033284d009e00380270552039c85086e10d161b8c3d586e70d3e1b7c39e90770d0e12cc0128021044a038c31c803507ae00dc01d83330086098402a80631df60ea410c901721564ba2031d0c10b9212645314043a1421b8c3d586df20ee12cc01282e10026010c8228ef31eaa43040638621071a00cc94a84f709f215143f482c301663bd405c86c68087428401286e50e561b9c35580e30336189404a833922da01a418384f5238d00ee0128043075200ec0418fef18d63b6201dcfcd18d63b4a01bc63921421b843458025006e00ec02a8e3318d6376202ac625011d00ee85086e30f5612cc55e90990752386201bcdd51c0e33947074035804e00d42168004804f009c0108225000e0bf407181b111aa00ec85086e70d56) (ReplayFast.packedGroup 4 0x4c12b80488017001c009825729590006004840b0026003c024832d005617a4000852f004a006c11b82070dce1aac34f801100a2002c97b803880170004009800f00920cb400d85231bfa2eec03740018002003c0048007002652b4007801b0056004411b8211004a001c99586e70d3e0cb415582570bd2002c3bd8025001e006401c80410dfa0d72005c6e50e361b9c34f8dfb1c520edc58881451c2a06441754001801e006c015801106b6004c0048001046e01441eb8211004a001c99586e70d561a7c36f868700322bb420594ad0a8a15040209231065a095c3818701011e00e43ab83b7074200b430f80830c3245cc22f92ef0b863ffa000c00f0026002c00080ae8017003c015802526561b843458013085a2fa4205804904ae0eda004c00f0016005c0128013040e1b9c360802b00123d842b38eb28013003c00580170036004c02b838921da009410386e70d3e00341da805f00a2002470b8e8d1ffa400200bc0a71161003600b8025001e006c10386e70d3e002c02f800902ba232425986e10d161aac36f873d007a3aa475085d3282a04348de83dd212612641ca8e968017003c005800d002f009410386e70d821a7c065400d814e04ec1a0400b801600341eb802b076a005a006c00b001e004c02c8257003a12dc1eb800f0026)) (q (ReplayFast.packedGroup 3 0xd241a5824d11aa004400a83d70752148402584b70012005c1f1808f0cd60064016826b074e1c0c0608757101a45cc47a4019801e006c00080731a561bbc68f40178036000400780150752001c82b82070dc61eac0098059049a1b9c355804b096e0024290834b001e006c82b82070dbe1cf40098059065a05740008073011e0f9400f8513077622e409f93331a790056009800f00b2006c1268011000e0d240ae88d506960cb411b8211000200fc00c808f014a09ac335870321ca1ad439780c10f0e4fb454a800d88120e62004d0b721723542000c0010012004c00a40098002003c00980e880030004004840b001e) (q (ReplayFast.packedGroup 2 0x2c015800f0002000c02d801304b202bc0ad40018002003c00d823700260142000c009001e006c0008007002200141eb83a90002006c290800f00e6001c009840b295a2bb4022832d0b9a00e2002c073000a2bb4050800d06290026007801b046e001c82b82070dc61eac37386ab02ba004c02c82110002) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30732 : (runProg 6 (evenMask 217) (s30732,get4 s30732 0) p30732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 43] [30] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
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
  intro h18 h26 h36 h38 h82 h84 h86 h88 h98 h102 h106 h108 h110
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3978 u72 72),(R Z7792 u110 110),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5419 u26 26) u87 87),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2119 106),Z6318,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3152 127),Z6983,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4510,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1265,(R Z5661 u96 96),Z1265,Z1265⟩,⟨Z2475,(R Z6588 u110 110),Z2475,Z2475⟩,⟨(R u127 Z3296 127),(R Z7124 u110 110),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z497,(R (R (R Z4867 u36 36) u72 72) u100 100),Z497,Z497⟩,⟨Z1436,Z5865,Z1436,Z1436⟩,⟨(R u113 Z2727 113),(R Z6698 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3540,Z7422,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z658 79),Z5030,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1810,Z6094,Z1810,Z1810⟩,⟨(R Z2987 u26 26),Z6833,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3756,Z7658,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4082 u36 36) u100 100),(R Z7819 u110 110),(R u1 Z36 1)⟩,⟨(R u84 Z953 84),(R (R (R Z5471 u36 36) u87 87) u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2229,Z6418,Z2229,Z2229⟩,⟨Z3195,Z7019,Z3195,Z3195⟩⟩,⟨⟨Z300,(R (R Z4586 u36 36) u100 100),Z300,Z300⟩,⟨Z1321,(R (R (R Z5716 u36 36) u96 96) u100 100),Z1321,Z1321⟩,⟨(R u113 Z2530 113),(R Z6616 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,Z7156,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z545 79),Z4917,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1492,Z5970,Z1492,Z1492⟩,⟨(R (R Z2779 u22 22) u38 38),Z6723,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3591,(R (R Z7479 u108 108) u110 110),Z3591,Z3591⟩⟩,⟨⟨Z695,(R (R (R Z5092 u36 36) u87 87) u100 100),Z695,Z695⟩,⟨(R u102 Z1905 102),Z6140,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z3019 63),Z6868,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3797,Z7675,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4178 u120 120),(R (R Z7843 u108 108) u110 110),(R u65 Z115 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5538 u26 26) u96 96),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2303,Z6451,Z2303,Z2303⟩,⟨(R u63 Z3238 63),Z7060,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4733 u72 72),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1351,(R (R Z5763 u36 36) u100 100),Z1351,Z1351⟩,⟨(R u49 Z2597 49),(R Z6640 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3418,Z7331,Z3418,Z3418⟩⟩,⟨⟨Z582,(R Z4971 u26 26),Z582,Z582⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨Z2860,(R Z6743 u108 108),Z2860,Z2860⟩,⟨Z3645,Z7604,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5117 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1990,Z6162,Z1990,Z1990⟩,⟨Z3075,Z6892,Z3075,Z3075⟩,⟨Z3832,(R Z7701 u110 110),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4422,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1141,(R (R (R Z5598 u36 36) u96 96) u100 100),Z1141,Z1141⟩,⟨(R Z2372 u38 38),Z6506,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z5785 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2652,Z6667,Z2652,Z2652⟩,⟨Z3489,Z7363,Z3489,Z3489⟩⟩,⟨⟨(R Z617 u108 108),Z5001,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1627 u24 24),Z6068,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2927 49),(R Z6814 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3701,Z7630,Z3701,Z3701⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6268,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z3110,Z6959,Z3110,Z3110⟩,⟨Z3874,Z7722,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4006 u72 72) u96 96),(R Z7799 u110 110),(R u1 Z8 1)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5426 u26 26) u87 87),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u106 Z2172 106),(R Z6330 u108 108),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3163 127),(R Z6988 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z247,(R Z4530 u96 96),Z247,Z247⟩,⟨Z1274,(R (R (R Z5669 u36 36) u100 100) u120 120),Z1274,Z1274⟩,⟨(R (R Z2501 u108 108) u110 110),Z6596,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3319,Z7137,Z3319,Z3319⟩⟩,⟨⟨(R Z506 u66 66),(R Z4892 u72 72),(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1452,(R Z5872 u120 120),Z1452,Z1452⟩,⟨(R u113 Z2743 113),Z6704,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3555,Z7437,Z3555,Z3555⟩⟩,⟨⟨Z671,Z5043,Z671,Z671⟩,⟨(R (R Z1814 u97 97) u100 100),Z6100,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6837,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,⟨Z3761,(R Z7663 u110 110),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R Z4110 u120 120),(R Z7824 u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5501 u87 87),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2240 u108 108),Z6426,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3201,(R Z7028 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z314 15),Z4678,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1330,(R Z5738 u96 96),Z1330,Z1330⟩,⟨(R u113 Z2536 113),Z6623,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3376,(R Z7165 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4952 u26 26) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1497,Z5994,Z1497,Z1497⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6727 u110 110),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3601,Z7486,Z3601,Z3601⟩⟩,⟨⟨Z718,(R Z5102 u26 26),Z718,Z718⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6144,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u63 Z3031 63),(R Z6875 u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3811,(R Z7679 u108 108),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4331 u36 36) u87 87) u100 100),(R Z7847 u108 108),(R u65 Z126 65)⟩,⟨Z1069,(R (R (R Z5543 u26 26) u36 36) u100 100),Z1069,Z1069⟩,⟨Z2319,Z6470,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z7066,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4741 u36 36) u72 72) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,(R (R Z5767 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u49 Z2610 49),Z6647,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3445,(R Z7338 u108 108),Z3445,Z3445⟩⟩,⟨⟨Z589,(R (R Z4976 u26 26) u120 120),Z589,Z589⟩,⟨(R u86 Z1543 86),Z6031,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨Z2880,Z6747,Z2880,Z2880⟩,⟨Z3661,(R Z7613 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z744 79),Z5134,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2009,Z6168,Z2009,Z2009⟩,⟨Z3085,(R Z6896 u108 108),Z3085,Z3085⟩,⟨Z3847,(R Z7708 u110 110),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z194,Z4450,Z194,Z194⟩,⟨(R Z1153 u24 24),(R Z5607 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6514 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),Z7111,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z460,(R Z4836 u72 72),Z460,Z460⟩,⟨Z1413,Z5823,Z1413,Z1413⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6676 u108 108) u110 110),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3496,(R Z7378 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z622 15),(R Z5007 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z6075,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2940 113),Z6818,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3719,Z7635,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z761 15),Z5167,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2095,(R Z6276 u108 108),Z2095,Z2095⟩,⟨(R Z3121 u108 108),Z6969,(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨Z3881,(R Z7726 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R Z4030 u72 72),(R Z7809 u108 108),(R (R u1 Z18 1) u17 17)⟩,⟨Z917,(R (R (R Z5444 u36 36) u87 87) u100 100),Z917,Z917⟩,⟨Z2191,Z6340,Z2191,Z2191⟩,⟨Z3175,Z7002,Z3175,Z3175⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4546 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1283,Z5704,Z1283,Z1283⟩,⟨(R Z2505 u108 108),Z6604,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3325,(R Z7147 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z518 15),(R Z4907 u26 26),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1465,(R Z5935 u108 108),Z1465,Z1465⟩,⟨Z2753,Z6711,Z2753,Z2753⟩,⟨Z3575,(R Z7463 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z684,Z5049,Z684,Z684⟩,⟨(R Z1892 u38 38),Z6112,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u106 Z2997 106),(R Z6859 u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩,⟨Z3765,Z7667,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4135 u26 26),(R Z7828 u110 110),(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5517 u26 26),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2252,(R Z6434 u110 110),Z2252,Z2252⟩,⟨(R Z3224 u110 110),(R Z7032 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z344 79),Z4702,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1338 u82 82),(R Z5746 u96 96),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u49 Z2543 49),Z6628,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R Z7169 u110 110),Z3393,Z3393⟩⟩,⟨⟨Z568,(R Z4960 u87 87),Z568,Z568⟩,⟨Z1504,Z6002,Z1504,Z1504⟩,⟨(R u63 Z2814 63),Z6732,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3615,(R Z7573 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z722 u110 110),(R Z5107 u26 26),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6150 u108 108),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u127 Z3050 127),(R Z6879 u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3817,(R Z7683 u110 110),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4382 u26 26) u36 36) u100 100),(R Z7851 u110 110),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R (R Z5548 u26 26) u36 36) u100 100) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2345 u110 110),(R Z6477 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3252 127),Z7074,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4750 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z5777 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u113 Z2624 113),Z6652,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,Z7344,Z3458,Z3458⟩⟩,⟨⟨Z602,Z4983,Z602,Z602⟩,⟨(R Z1549 u96 96),Z6042,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R Z2884 u24 24),Z6785,(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3668,(R Z7618 u108 108),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z748 79),(R Z5143 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2027,Z6246,Z2027,Z2027⟩,⟨Z3089,Z6900,Z3089,Z3089⟩,⟨Z3858,(R Z7713 u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4470 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1248,(R (R Z5615 u36 36) u100 100),Z1248,Z1248⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6524,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),Z7115,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4855 u72 72) u96 96),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1422 84),Z5853,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u84 Z2682 84),(R Z6684 u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3505,Z7382,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z634 15),(R Z5011 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1765,Z6080,Z1765,Z1765⟩,⟨(R u113 Z2953 113),Z6823,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3729,(R Z7639 u110 110),Z3729,Z3729⟩⟩,⟨⟨(R u15 Z765 15),Z5182,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2105 u42 42),Z6284,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3125 63),Z6974,(R u63 Z3125 63),(R u63 Z3125 63)⟩,⟨Z3886,Z7730,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4046 u72 72),Z7815,(R u65 Z28 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R (R Z5467 u36 36) u87 87) u100 100),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,⟨Z3185,(R Z7011 u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4574 u36 36) u100 100),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1315,(R (R (R Z5712 u36 36) u96 96) u100 100),Z1315,Z1315⟩,⟨(R u49 Z2514 49),(R Z6610 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7151,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4911 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨(R Z2775 u22 22),Z6718,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3582,(R Z7469 u108 108),Z3582,Z3582⟩⟩,⟨⟨Z690,(R Z5054 u120 120),Z690,Z690⟩,⟨Z1897,Z6134,Z1897,Z1897⟩,⟨(R u106 Z3007 106),(R Z6864 u108 108),(R u106 Z3007 106),(R u106 Z3007 106)⟩,⟨Z3773,Z7671,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4150 u36 36) u100 100),Z7832,(R u1 Z101 1)⟩,⟨Z1023,(R (R (R Z5522 u26 26) u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z2268 u36 36) u42 42),Z6444,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R Z3228 u110 110),Z7036,(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z364,Z4718,Z364,Z364⟩,⟨Z1343,(R (R Z5750 u96 96) u120 120),Z1343,Z1343⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6633 u108 108),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3412,Z7296,Z3412,Z3412⟩⟩,⟨⟨Z576,(R Z4966 u26 26),Z576,Z576⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z6012 u108 108),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3619,Z7585,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5112 u26 26) u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6155 u110 110),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u127 Z3061 127),Z6883,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3828,Z7687,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z152,(R Z4402 u26 26),Z152,Z152⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5576 u26 26),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2358,Z6484,Z2358,Z2358⟩,⟨(R u127 Z3256 127),Z7100,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4764 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R (R Z5781 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u113 Z2635 113),(R Z6659 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3464,(R Z7349 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R Z613 u108 108),Z4990,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6054,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2917 49),Z6791,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3688,(R Z7625 u108 108),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5149 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2038,Z6260,Z2038,Z2038⟩,⟨Z3096,(R Z6928 u110 110),Z3096,Z3096⟩,⟨Z3864,Z7717,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4494,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z5650 u120 120),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2454,Z6574,Z2454,Z2454⟩,⟨(R u63 Z3273 63),Z7120,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z488,(R (R (R Z4863 u36 36) u72 72) u100 100),Z488,Z488⟩,⟨(R u84 Z1429 84),(R Z5857 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2705 49),(R Z6692 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3524,(R Z7393 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5017 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1788 u36 36),(R Z6087 u110 110),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2961,Z6827,Z2961,Z2961⟩,⟨Z3745,Z7652,Z3745,Z3745⟩⟩,⟨⟨(R u79 Z785 79),(R Z5187 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z2112 106),Z6292,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3137 63),(R Z6978 u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨Z3959,(R Z7778 u110 110),Z3959,Z3959⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3994 u26 26) u72 72),Z7794,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2135 u97 97),Z6322,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3153 127),Z6985,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4514 u36 36) u96 96) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1267,(R Z5662 u96 96),Z1267,Z1267⟩,⟨Z2477,Z6590,Z2477,Z2477⟩,⟨(R (R Z3316 u96 96) u120 120),Z7125,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4877 u72 72),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u84 Z1440 84),Z5868,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2731 113),(R Z6699 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3542,Z7423,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z659 79),Z5034,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1811,Z6095,Z1811,Z1811⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6834 u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,⟨Z3758,Z7660,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,Z7820,(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R (R (R Z5472 u36 36) u87 87) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2236 u108 108),Z6420,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3196,Z7020,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4587 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,(R Z5726 u96 96),Z1324,Z1324⟩,⟨(R u113 Z2531 113),Z6618,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,Z7157,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z550 79),(R Z4918 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1494,Z5978,Z1494,Z1494⟩,⟨(R u102 Z2787 102),Z6724,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3594,(R Z7480 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z696,(R Z5097 u87 87),Z696,Z696⟩,⟨(R u102 Z1906 102),Z6141,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z3024 63),(R Z6870 u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3799,Z7676,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4182,(R (R Z7844 u108 108) u110 110),(R u65 Z116 65)⟩,⟨(R u86 Z1057 86),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2304,Z6460,Z2304,Z2304⟩,⟨(R u63 Z3241 63),Z7061,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z406,(R (R Z4737 u26 26) u72 72),Z406,Z406⟩,⟨Z1355,(R (R Z5764 u36 36) u100 100),Z1355,Z1355⟩,⟨(R u49 Z2598 49),Z6642,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3420,Z7332,Z3420,Z3420⟩⟩,⟨⟨Z583,(R Z4973 u26 26),Z583,Z583⟩,⟨(R u86 Z1534 86),Z6022,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2862,(R Z6744 u110 110),Z2862,Z2862⟩,⟨Z3647,Z7609,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z741 15),Z5125,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2001,Z6163,Z2001,Z2001⟩,⟨Z3079,Z6893,Z3079,Z3079⟩,⟨Z3842,Z7703,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4426 u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1142,(R Z5600 u96 96),Z1142,Z1142⟩,⟨(R (R Z2373 u38 38) u42 42),Z6507,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3261 127),Z7107,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z4816 u26 26) u36 36) u72 72) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R (R Z5786 u36 36) u100 100) u120 120),Z1400,Z1400⟩,⟨Z2658,Z6668,Z2658,Z2658⟩,⟨Z3491,(R Z7365 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z618,(R (R (R Z5002 u36 36) u96 96) u100 100),Z618,Z618⟩,⟨(R Z1628 u24 24),Z6070,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2929 49),Z6815,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3703,Z7631,Z3703,Z3703⟩⟩,⟨⟨Z758,(R (R Z5155 u36 36) u100 100),Z758,Z758⟩,⟨(R u102 Z2058 102),Z6270,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z3118 u108 108),Z6960,(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨Z3875,(R (R Z7723 u108 108) u110 110),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4010 u36 36) u72 72) u100 100),Z7802,(R u1 Z9 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z5430 u26 26) u87 87),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6332 u108 108),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u127 Z3164 127),Z6989,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z249,(R Z4534 u96 96),Z249,Z249⟩,⟨Z1277,(R (R Z5670 u36 36) u100 100),Z1277,Z1277⟩,⟨(R (R Z2502 u108 108) u110 110),Z6600,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3320,(R Z7141 u110 110),Z3320,Z3320⟩⟩,⟨⟨Z512,(R Z4899 u72 72),Z512,Z512⟩,⟨Z1455,Z5890,Z1455,Z1455⟩,⟨(R u113 Z2744 113),Z6706,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3557,Z7441,Z3557,Z3557⟩⟩,⟨⟨Z676,(R Z5044 u120 120),Z676,Z676⟩,⟨(R (R Z1815 u97 97) u100 100),Z6106,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2992,Z6838,Z2992,Z2992⟩,⟨Z3762,Z7664,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4114,(R Z7825 u108 108),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u84 Z1004 84),(R Z5505 u87 87),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2241,Z6428,Z2241,Z2241⟩,⟨Z3210,(R Z7029 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z317 15),(R Z4682 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1333,(R Z5739 u96 96),Z1333,Z1333⟩,⟨(R u113 Z2538 113),Z6624,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R Z7166 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4955 u87 87) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1499,Z5996,Z1499,Z1499⟩,⟨Z2806,Z6728,Z2806,Z2806⟩,⟨Z3602,Z7488,Z3602,Z3602⟩⟩,⟨⟨(R Z719 u110 110),(R Z5103 u26 26),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u102 Z1953 102),Z6146,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z3037 63),(R Z6876 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3813,(R Z7680 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4370 u26 26),(R Z7848 u108 108),(R u65 Z127 65)⟩,⟨(R Z1075 u87 87),(R (R (R Z5545 u26 26) u36 36) u100 100),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R Z2342 u110 110),Z6472,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3249 127),Z7067,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4745 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1364,(R (R Z5774 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u113 Z2621 113),Z6648,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7339 u110 110),Z3452,Z3452⟩⟩,⟨⟨Z590,(R Z4977 u26 26),Z590,Z590⟩,⟨(R u86 Z1544 86),Z6032,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R Z2881 u24 24),Z6772,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3663,(R Z7614 u110 110),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z745 79),Z5136,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2015,Z6234,Z2015,Z2015⟩,⟨Z3086,(R Z6897 u110 110),Z3086,Z3086⟩,⟨Z3848,Z7709,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4454,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1154 u24 24),(R (R Z5612 u36 36) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6516 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),Z7112,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z470,(R (R (R Z4839 u36 36) u72 72) u100 100),Z470,Z470⟩,⟨(R (R Z1418 u20 20) u26 26),Z5824,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6678 u108 108),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3498,(R Z7379 u110 110),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z630 15),(R Z5008 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6076,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2943 113),Z6820,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3722,Z7636,Z3722,Z3722⟩⟩,⟨⟨(R u15 Z762 15),Z5178,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2096,(R Z6278 u110 110),Z2096,Z2096⟩,⟨(R Z3122 u108 108),Z6970,(R Z3122 u108 108),(R Z3122 u108 108)⟩,⟨Z3882,(R Z7727 u110 110),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4034 u72 72),(R Z7810 u108 108),(R u65 Z24 65)⟩,⟨Z934,(R (R (R (R Z5454 u36 36) u87 87) u96 96) u100 100),Z934,Z934⟩,⟨Z2192,Z6342,Z2192,Z2192⟩,⟨Z3177,(R Z7004 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4550 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1285,Z5707,Z1285,Z1285⟩,⟨(R u49 Z2509 49),Z6607,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z7148 u110 110),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z519 15),Z4908,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1466,(R Z5938 u110 110),Z1466,Z1466⟩,⟨Z2755,Z6712,Z2755,Z2755⟩,⟨Z3578,Z7465,Z3578,Z3578⟩⟩,⟨⟨Z686,Z5050,Z686,Z686⟩,⟨(R Z1893 u38 38),Z6119,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u106 Z3001 106),Z6861,(R u106 Z3001 106),(R u106 Z3001 106)⟩,⟨Z3767,(R Z7668 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R Z7829 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z5518 u26 26) u120 120),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2261,(R Z6436 u110 110),Z2261,Z2261⟩,⟨Z3225,(R Z7033 u110 110),Z3225,Z3225⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4706,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1339 u82 82),(R (R Z5747 u96 96) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6630,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3395,Z7170,Z3395,Z3395⟩⟩,⟨⟨Z569,(R Z4962 u87 87),Z569,Z569⟩,⟨Z1510,Z6006,Z1510,Z1510⟩,⟨(R u63 Z2815 63),Z6733,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3616,Z7577,Z3616,Z3616⟩⟩,⟨⟨(R Z723 u110 110),(R Z5109 u26 26),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z6151 u108 108),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u127 Z3051 127),(R Z6880 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3823,(R Z7684 u110 110),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z4383 u26 26) u36 36) u100 100),Z7852,Z139⟩,⟨(R u86 Z1111 86),(R (R (R Z5549 u26 26) u36 36) u100 100),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2347,(R Z6478 u110 110),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7077 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4754 u26 26) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R (R Z5778 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u113 Z2632 113),(R Z6654 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,Z7345,Z3460,Z3460⟩⟩,⟨⟨Z603,Z4986,Z603,Z603⟩,⟨Z1553,Z6043,Z1553,Z1553⟩,⟨(R Z2885 u24 24),Z6786,(R Z2885 u24 24),(R Z2885 u24 24)⟩,⟨Z3670,Z7622,Z3670,Z3670⟩⟩,⟨⟨(R u79 Z749 79),(R Z5144 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2028,Z6248,Z2028,Z2028⟩,⟨Z3091,Z6920,Z3091,Z3091⟩,⟨Z3860,(R Z7714 u110 110),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4474 u36 36) u100 100),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1254,(R (R Z5616 u36 36) u100 100),Z1254,Z1254⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6532,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),Z7116,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4857 u72 72) u96 96),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1423,(R Z5854 u120 120),Z1423,Z1423⟩,⟨(R (R (R Z2694 u100 100) u114 114) u120 120),(R Z6686 u108 108),(R (R (R Z2694 u100 100) u114 114) u120 120),(R (R (R Z2694 u100 100) u114 114) u120 120)⟩,⟨Z3506,(R (R Z7388 u108 108) u110 110),Z3506,Z3506⟩⟩,⟨⟨Z643,(R (R Z5013 u36 36) u100 100),Z643,Z643⟩,⟨Z1782,(R Z6082 u108 108),Z1782,Z1782⟩,⟨(R u113 Z2955 113),(R Z6824 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3735,Z7640,Z3735,Z3735⟩⟩,⟨⟨(R u15 Z766 15),Z5183,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2107 u42 42),Z6286,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3126 63),Z6975,(R u63 Z3126 63),(R u63 Z3126 63)⟩,⟨(R Z3895 u72 72),Z7731,(R Z3895 u72 72),(R Z3895 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4070,Z7816,(R u65 Z29 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R (R Z5468 u36 36) u87 87) u100 100),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2211,Z6406,Z2211,Z2211⟩,⟨Z3188,Z7016,Z3188,Z3188⟩⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4578 u36 36) u100 100) u120 120),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1317,(R (R (R Z5713 u36 36) u96 96) u100 100),Z1317,Z1317⟩,⟨(R u49 Z2515 49),(R Z6612 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7153 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z539 79),Z4913,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,Z5960,Z1478,Z1478⟩,⟨(R (R Z2776 u22 22) u38 38),Z6719,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3585,(R Z7470 u110 110),Z3585,Z3585⟩⟩,⟨⟨Z691,(R Z5055 u120 120),Z691,Z691⟩,⟨(R u102 Z1899 102),Z6136,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u106 Z3010 106),(R Z6865 u110 110),(R u106 Z3010 106),(R u106 Z3010 106)⟩,⟨Z3774,Z7672,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R Z7836 u108 108),(R u1 Z102 1)⟩,⟨Z1037,(R Z5531 u26 26),Z1037,Z1037⟩,⟨Z2300,Z6445,Z2300,Z2300⟩,⟨(R Z3229 u110 110),Z7055,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z366,(R Z4722 u120 120),Z366,Z366⟩,⟨Z1344,(R (R Z5751 u96 96) u120 120),Z1344,Z1344⟩,⟨Z2594,(R Z6636 u108 108),Z2594,Z2594⟩,⟨Z3413,Z7321,Z3413,Z3413⟩⟩,⟨⟨Z579,(R Z4967 u26 26),Z579,Z579⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6014 u110 110),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u127 Z2846 127),Z6739,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3620,Z7586,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z731 15),(R Z5114 u26 26),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1977,(R Z6156 u110 110),Z1977,Z1977⟩,⟨(R u127 Z3062 127),Z6885,(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z3829,Z7697,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4406 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5577 u26 26),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2364,Z6486,Z2364,Z2364⟩,⟨(R u127 Z3257 127),(R Z7102 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4766 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R (R Z5782 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u113 Z2636 113),(R Z6660 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3465,Z7350,Z3465,Z3465⟩⟩,⟨⟨(R Z614 u108 108),(R Z4991 u96 96),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6056,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2920 49),Z6807,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3689,(R Z7626 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5151 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2039,Z6262,Z2039,Z2039⟩,⟨Z3099,Z6930,Z3099,Z3099⟩,⟨Z3866,(R Z7718 u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4498,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z5652,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2465,Z6580,Z2465,Z2465⟩,⟨(R u63 Z3274 63),Z7121,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u106 Z489 106),(R (R (R Z4864 u36 36) u72 72) u100 100),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1430,Z5859,Z1430,Z1430⟩,⟨(R u49 Z2706 49),(R Z6694 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R Z7394 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5018 u36 36) u100 100) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1789 u36 36),(R Z6088 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2965,Z6828,Z2965,Z2965⟩,⟨Z3746,Z7653,Z3746,Z3746⟩⟩,⟨⟨(R u79 Z788 79),Z5188,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u106 Z2113 106),Z6302,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3139 63),Z6979,(R u63 Z3139 63),(R u63 Z3139 63)⟩,⟨(R Z3963 u120 120),Z7781,(R Z3963 u120 120),(R Z3963 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3998 u72 72),Z7796,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R (R Z5421 u26 26) u36 36) u87 87) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z6323,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R u127 Z3154 127),Z6986,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4515 u36 36) u96 96) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1268,(R (R Z5667 u36 36) u100 100),Z1268,Z1268⟩,⟨Z2478,Z6592,Z2478,Z2478⟩,⟨Z3317,Z7126,Z3317,Z3317⟩⟩,⟨⟨(R u106 Z501 106),(R Z4890 u72 72),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1443 u96 96),(R Z5869 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2738 113),(R Z6700 u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,Z7426,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z660 79),Z5035,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6098,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6835 u110 110),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,⟨Z3759,Z7661,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z4102,Z7822,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5483 u87 87),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2237 u108 108),Z6422,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3197,Z7021,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z308 15),(R Z4638 u120 120),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1326,(R Z5730 u96 96),Z1326,Z1326⟩,⟨(R u113 Z2533 113),Z6620,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,(R (R Z7163 u108 108) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z551 79),Z4919,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1495,Z5982,Z1495,Z1495⟩,⟨(R u86 Z2788 86),Z6725,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3595,(R Z7481 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z697,(R Z5098 u87 87),Z697,Z697⟩,⟨Z1911,Z6142,Z1911,Z1911⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3800,Z7677,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4186,(R (R Z7845 u108 108) u110 110),(R u65 Z117 65)⟩,⟨(R u86 Z1058 86),(R (R Z5540 u26 26) u96 96),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2314,Z6466,Z2314,Z2314⟩,⟨(R u63 Z3244 63),(R Z7063 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4738 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1356,(R (R (R Z5765 u36 36) u100 100) u120 120),Z1356,Z1356⟩,⟨(R u49 Z2608 49),Z6644,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3434,Z7335,Z3434,Z3434⟩⟩,⟨⟨Z585,(R Z4974 u26 26),Z585,Z585⟩,⟨(R u86 Z1535 86),Z6026,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2870,Z6745,Z2870,Z2870⟩,⟨Z3649,Z7611,Z3649,Z3649⟩⟩,⟨⟨(R u79 Z742 79),(R Z5127 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2002,Z6164,Z2002,Z2002⟩,⟨Z3080,Z6894,Z3080,Z3080⟩,⟨Z3843,Z7705,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4430 u36 36) u100 100),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1145,(R Z5604 u96 96),Z1145,Z1145⟩,⟨(R (R Z2374 u38 38) u42 42),Z6508,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3263 127),Z7109,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z455,(R (R Z4827 u72 72) u96 96),Z455,Z455⟩,⟨Z1401,(R (R (R Z5787 u36 36) u100 100) u120 120),Z1401,Z1401⟩,⟨(R Z2668 u36 36),Z6672,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3493,Z7376,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z619 15),(R Z5004 u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1629,Z6071,Z1629,Z1629⟩,⟨(R u49 Z2930 49),Z6816,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3704,Z7632,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5156 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),Z6272,(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨Z3119,Z6964,Z3119,Z3119⟩,⟨Z3879,(R Z7724 u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4018 u72 72),Z7807,(R u1 Z11 1)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z5432 u87 87) u96 96),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),(R Z6336 u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3165 127),Z6990,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z258,(R Z4538 u96 96),Z258,Z258⟩,⟨Z1280,(R (R Z5671 u36 36) u100 100),Z1280,Z1280⟩,⟨(R (R Z2503 u108 108) u110 110),Z6602,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3321,Z7143,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4901 u72 72) u120 120),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1456,Z5927,Z1456,Z1456⟩,⟨(R u113 Z2745 113),Z6708,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,Z7453,Z3560,Z3560⟩⟩,⟨⟨Z681,Z5046,Z681,Z681⟩,⟨(R Z1817 u97 97),Z6108,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u106 Z2994 106),Z6849,(R u106 Z2994 106),(R u106 Z2994 106)⟩,⟨Z3763,Z7665,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z88,Z4118,(R Z7826 u108 108),Z88⟩,⟨(R u84 Z1006 84),(R (R Z5510 u26 26) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2248,(R Z6430 u108 108),Z2248,Z2248⟩,⟨Z3216,(R Z7030 u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z320 15),Z4686,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1335 u82 82),(R (R Z5740 u96 96) u120 120),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6626,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,⟨Z3380,(R Z7167 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z565,(R (R (R Z4956 u36 36) u87 87) u100 100),Z565,Z565⟩,⟨Z1500,Z5998,Z1500,Z1500⟩,⟨(R u63 Z2808 63),Z6729,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3613,Z7567,Z3613,Z3613⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z5104 u26 26) u96 96),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R u102 Z1954 102),Z6147,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u127 Z3045 127),(R Z6877 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3814,(R Z7681 u108 108),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4374 u26 26),(R Z7849 u110 110),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R (R Z5546 u26 26) u36 36) u100 100),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2343 u110 110),(R Z6474 u108 108),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3250 127),Z7070,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4748 u72 72) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1366,(R (R Z5775 u36 36) u100 100),Z1366,Z1366⟩,⟨(R u113 Z2622 113),Z6650,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,Z7340,Z3455,Z3455⟩⟩,⟨⟨Z591,(R Z4978 u26 26),Z591,Z591⟩,⟨Z1545,Z6038,Z1545,Z1545⟩,⟨(R Z2882 u24 24),Z6781,(R Z2882 u24 24),(R Z2882 u24 24)⟩,⟨Z3665,Z7615,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2024,Z6242,Z2024,Z2024⟩,⟨Z3087,Z6898,Z3087,Z3087⟩,⟨Z3849,Z7711,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4458 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1235,(R (R Z5613 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6518 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7113 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z4849 u36 36) u72 72) u96 96) u100 100),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1419 u20 20),(R Z5825 u120 120),(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6680 u108 108),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3500,Z7380,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z5009 u96 96) u120 120),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6078,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2946 113),Z6821,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3724,Z7637,Z3724,Z3724⟩⟩,⟨⟨(R u15 Z763 15),Z5179,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2099,(R Z6280 u110 110),Z2099,Z2099⟩,⟨(R Z3123 u108 108),Z6971,(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z3884,(R Z7728 u110 110),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4038 u72 72) u120 120),(R Z7811 u108 108),(R u65 Z25 65)⟩,⟨Z935,(R (R Z5462 u87 87) u96 96),Z935,Z935⟩,⟨Z2193,Z6344,Z2193,Z2193⟩,⟨Z3182,Z7006,Z3182,Z3182⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4558 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1286,(R (R (R Z5709 u36 36) u96 96) u100 100),Z1286,Z1286⟩,⟨(R u49 Z2510 49),Z6608,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z524 15),Z4909,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1467,Z5942,Z1467,Z1467⟩,⟨Z2764,Z6713,Z2764,Z2764⟩,⟨Z3579,Z7466,Z3579,Z3579⟩⟩,⟨⟨Z688,Z5052,Z688,Z688⟩,⟨(R Z1894 u38 38),Z6120,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u106 Z3003 106),Z6862,(R u106 Z3003 106),(R u106 Z3003 106)⟩,⟨Z3769,(R Z7669 u110 110),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,Z7830,(R u1 Z92 1)⟩,⟨(R u84 Z1016 84),(R Z5519 u26 26),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z2263 u36 36) u42 42),Z6440,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3226 u110 110),Z7034,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z354,(R Z4710 u120 120),Z354,Z354⟩,⟨(R Z1340 u82 82),(R Z5748 u96 96),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u49 Z2546 49),Z6631,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3397,Z7171,Z3397,Z3397⟩⟩,⟨⟨Z573,(R (R Z4963 u87 87) u120 120),Z573,Z573⟩,⟨Z1516,Z6008,Z1516,Z1516⟩,⟨(R u63 Z2820 63),Z6735,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3617,Z7581,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z726 15),(R Z5110 u26 26),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6152 u108 108),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u127 Z3056 127),Z6881,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3826,Z7685,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4390 u26 26),Z141,Z141⟩,⟨(R u86 Z1112 86),(R (R (R Z5550 u26 26) u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2351,(R Z6480 u110 110),Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z7080,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u72 72) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R (R Z5779 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u113 Z2633 113),(R Z6656 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,Z7346,Z3462,Z3462⟩⟩,⟨⟨Z605,Z4987,Z605,Z605⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6050,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2912,(R Z6788 u108 108),Z2912,Z2912⟩,⟨Z3680,(R (R Z7623 u108 108) u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z750 79),(R Z5146 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2029,Z6250,Z2029,Z2029⟩,⟨Z3093,Z6921,Z3093,Z3093⟩,⟨Z3861,Z7715,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4482,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1256 u17 17) u26 26),Z5630,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6570,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3271 63),Z7117,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R (R Z4860 u36 36) u72 72) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1424,Z5855,Z1424,Z1424⟩,⟨Z2700,(R Z6688 u108 108),Z2700,Z2700⟩,⟨Z3517,(R Z7389 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5015 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1783,(R Z6084 u108 108),Z1783,Z1783⟩,⟨(R u113 Z2956 113),(R Z6825 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3739,Z7641,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z767 15),(R Z5184 u120 120),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2108 u42 42),Z6288,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3127 63),Z6976,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨Z3903,Z7732,Z3903,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4074,Z7817,(R u65 Z31 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5469 u36 36) u87 87) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2212,Z6407,Z2212,Z2212⟩,⟨Z3189,(R Z7017 u108 108),Z3189,Z3189⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z4579 u36 36) u100 100) u120 120),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1318,(R (R (R (R Z5714 u36 36) u96 96) u100 100) u120 120),Z1318,Z1318⟩,⟨(R u49 Z2518 49),(R Z6614 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3355,(R Z7154 u110 110),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z543 79),Z4915,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1490,Z5966,Z1490,Z1490⟩,⟨(R (R Z2777 u22 22) u38 38),Z6720,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3586,Z7471,Z3586,Z3586⟩⟩,⟨⟨Z692,Z5056,Z692,Z692⟩,⟨(R u102 Z1900 102),Z6138,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z3013 u114 114),Z6866,(R Z3013 u114 114),(R Z3013 u114 114)⟩,⟨Z3793,(R Z7673 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4170,Z7840,(R u1 Z103 1)⟩,⟨Z1038,(R (R (R (R Z5532 u26 26) u36 36) u96 96) u100 100),Z1038,Z1038⟩,⟨Z2301,Z6447,Z2301,Z2301⟩,⟨(R u63 Z3234 63),Z7056,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4726 u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1349,(R Z5752 u96 96),Z1349,Z1349⟩,⟨(R u49 Z2595 49),(R Z6638 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3415,Z7325,Z3415,Z3415⟩⟩,⟨⟨Z580,(R (R Z4968 u26 26) u96 96),Z580,Z580⟩,⟨(R u86 Z1531 86),(R Z6016 u110 110),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u127 Z2849 127),Z6740,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3642,Z7587,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z732 15),Z5115,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1978,Z6158,Z1978,Z1978⟩,⟨(R u127 Z3063 127),Z6889,(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨Z3830,Z7698,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4410 u26 26) u120 120),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 Z1122 86),(R Z5583 u26 26),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6490,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z4803 u36 36) u72 72) u87 87) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R (R (R Z5783 u36 36) u100 100) u120 120),Z1392,Z1392⟩,⟨Z2645,Z6664,Z2645,Z2645⟩,⟨Z3467,Z7351,Z3467,Z3467⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4992 u36 36) u100 100),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6059,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2921 49),Z6810,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3690,(R Z7627 u110 110),Z3690,Z3690⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5152 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2040,Z6264,Z2040,Z2040⟩,⟨Z3101,Z6931,Z3101,Z3101⟩,⟨Z3868,(R Z7719 u110 110),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4502 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1262,(R (R (R Z5653 u36 36) u96 96) u100 100),Z1262,Z1262⟩,⟨Z2466,(R Z6584 u108 108),Z2466,Z2466⟩,⟨(R u127 Z3291 127),Z7122,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u106 Z492 106),(R (R (R (R Z4865 u36 36) u72 72) u100 100) u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u84 Z1434 84),(R Z5863 u120 120),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2707 49),(R Z6695 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7397,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5019 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1808,Z6090,Z1808,Z1808⟩,⟨Z2966,Z6831,Z2966,Z2966⟩,⟨Z3747,(R Z7655 u108 108),Z3747,Z3747⟩⟩,⟨⟨(R u79 Z791 79),Z5192,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u106 Z2115 106),Z6314,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3140 63),Z6980,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨Z3971,(R Z7788 u108 108),Z3971,Z3971⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u72 72),(R Z7798 u108 108),(R u1 Z7 1)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z5425 u26 26) u87 87),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6324,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R u127 Z3162 127),(R Z6987 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z244,(R Z4522 u96 96),Z244,Z244⟩,⟨Z1273,(R (R Z5668 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2479,Z6594,Z2479,Z2479⟩,⟨Z3318,Z7127,Z3318,Z3318⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4891 u72 72) u120 120),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1447,Z5871,Z1447,Z1447⟩,⟨(R u113 Z2739 113),Z6702,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7429 u108 108),Z3553,Z3553⟩⟩,⟨⟨Z669,Z5042,Z669,Z669⟩,⟨(R (R Z1813 u97 97) u100 100),Z6099,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6836,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3760,(R Z7662 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4106,(R (R Z7823 u108 108) u110 110),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5499 u87 87),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2238 u108 108),Z6424,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3200,(R (R Z7027 u108 108) u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z309 15),Z4646,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1327,(R Z5731 u96 96),Z1327,Z1327⟩,⟨(R u113 Z2534 113),Z6622,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7164 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z555 79),Z4920,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1496,Z5986,Z1496,Z1496⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6726 u108 108),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3596,(R Z7483 u110 110),Z3596,Z3596⟩⟩,⟨⟨Z703,(R Z5100 u87 87),Z703,Z703⟩,⟨(R Z1923 u97 97),Z6143,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u63 Z3030 63),(R (R Z6874 u108 108) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3810,(R (R Z7678 u108 108) u110 110),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4330 u36 36) u87 87) u100 100),(R Z7846 u108 108),(R u65 Z118 65)⟩,⟨(R u86 Z1059 86),(R (R Z5541 u26 26) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2318,Z6468,Z2318,Z2318⟩,⟨(R u63 Z3247 63),(R Z7064 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4740 u72 72) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1357,(R (R Z5766 u36 36) u100 100),Z1357,Z1357⟩,⟨(R u49 Z2609 49),Z6646,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3437,Z7336,Z3437,Z3437⟩⟩,⟨⟨Z588,(R Z4975 u26 26),Z588,Z588⟩,⟨Z1536,Z6030,Z1536,Z1536⟩,⟨Z2871,Z6746,Z2871,Z2871⟩,⟨Z3651,Z7612,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5128 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2006,Z6167,Z2006,Z2006⟩,⟨Z3082,Z6895,Z3082,Z3082⟩,⟨Z3845,(R Z7707 u108 108),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u100 100),Z4438,(R (R (R Z189 u66 66) u72 72) u100 100),(R (R (R Z189 u66 66) u72 72) u100 100)⟩,⟨(R Z1151 u24 24),(R (R Z5605 u96 96) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2401,Z6512,Z2401,Z2401⟩,⟨Z3264,Z7110,Z3264,Z3264⟩⟩,⟨⟨Z459,(R (R (R Z4828 u36 36) u72 72) u100 100),Z459,Z459⟩,⟨Z1404,(R (R Z5788 u36 36) u100 100),Z1404,Z1404⟩,⟨(R Z2669 u20 20),(R (R Z6674 u108 108) u110 110),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3495,Z7377,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z621 15),(R Z5006 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),Z6074,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2932 49),Z6817,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3716,Z7634,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z760 15),Z5166,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R Z6274 u108 108),Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z6968,(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨Z3880,(R Z7725 u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4026 u72 72),(R (R Z7808 u108 108) u110 110),(R u1 Z12 1)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R Z5433 u36 36) u87 87) u100 100),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2189,Z6338,Z2189,Z2189⟩,⟨(R u127 Z3166 127),Z6991,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4542 u96 96) u120 120),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1282,Z5683,Z1282,Z1282⟩,⟨(R Z2504 u110 110),Z6603,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3324,Z7144,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z517 15),(R Z4903 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,Z5930,Z1464,Z1464⟩,⟨Z2750,Z6710,Z2750,Z2750⟩,⟨Z3572,Z7462,Z3572,Z3572⟩⟩,⟨⟨Z682,Z5047,Z682,Z682⟩,⟨Z1871,Z6110,Z1871,Z1871⟩,⟨Z2995,(R Z6858 u108 108),Z2995,Z2995⟩,⟨Z3764,Z7666,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4134 u26 26),(R Z7827 u110 110),(R u1 Z89 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R (R Z5511 u26 26) u36 36) u100 100),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2249,(R Z6432 u108 108),Z2249,Z2249⟩,⟨Z3221,(R Z7031 u110 110),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z341 79),(R Z4698 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1336 u82 82),(R Z5743 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u49 Z2542 49),Z6627,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R Z7168 u110 110),Z3392,Z3392⟩⟩,⟨⟨Z567,(R Z4958 u87 87),Z567,Z567⟩,⟨Z1503,Z6000,Z1503,Z1503⟩,⟨(R u63 Z2811 63),Z6730,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3614,Z7571,Z3614,Z3614⟩⟩,⟨⟨(R Z721 u110 110),(R (R (R Z5105 u26 26) u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6148,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R u127 Z3049 127),(R Z6878 u110 110),(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3816,(R Z7682 u110 110),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4378 u26 26) u96 96),(R Z7850 u110 110),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5547 u26 26) u36 36) u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2344 u110 110),(R Z6476 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3251 127),Z7071,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4749 u72 72),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1367,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1367,Z1367⟩,⟨(R u113 Z2623 113),Z6651,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,Z7341,Z3456,Z3456⟩⟩,⟨⟨Z593,(R (R Z4981 u36 36) u100 100),Z593,Z593⟩,⟨(R u86 Z1546 86),Z6040,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R Z2883 u24 24),Z6782,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3666,Z7617,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z747 79),(R Z5142 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2025,Z6244,Z2025,Z2025⟩,⟨Z3088,Z6899,Z3088,Z3088⟩,⟨Z3854,Z7712,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4466,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1247,(R (R (R Z5614 u36 36) u100 100) u120 120),Z1247,Z1247⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6520 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7114 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4853 u72 72) u96 96),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5827,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6682 u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3501,Z7381,Z3501,Z3501⟩⟩,⟨⟨(R u15 Z632 15),(R Z5010 u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6079,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2947 113),Z6822,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3725,(R Z7638 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u15 Z764 15),(R Z5180 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2104 u42 42),Z6282,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3124,Z6973,Z3124,Z3124⟩,⟨Z3885,(R Z7729 u110 110),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4042 u72 72),(R Z7814 u110 110),(R u65 Z26 65)⟩,⟨Z937,(R (R (R Z5465 u36 36) u87 87) u100 100),Z937,Z937⟩,⟨Z2197,Z6346,Z2197,Z2197⟩,⟨Z3183,Z7007,Z3183,Z3183⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4570 u36 36) u100 100),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1287,(R (R (R Z5711 u36 36) u96 96) u100 100),Z1287,Z1287⟩,⟨(R u49 Z2511 49),(R Z6609 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z529 15),(R Z4910 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1470,Z5954,Z1470,Z1470⟩,⟨(R Z2774 u38 38),Z6715,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3581,Z7467,Z3581,Z3581⟩⟩,⟨⟨Z689,Z5053,Z689,Z689⟩,⟨(R Z1896 u38 38),Z6128,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z3004,Z6863,Z3004,Z3004⟩,⟨Z3771,Z7670,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4146 u96 96),Z7831,(R u1 Z100 1)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5521 u26 26) u96 96),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z2266 u36 36) u42 42),Z6442,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R Z3227 u110 110),Z7035,(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z357,Z4714,Z357,Z357⟩,⟨Z1341,(R Z5749 u96 96),Z1341,Z1341⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6632,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3399,Z7172,Z3399,Z3399⟩⟩,⟨⟨Z574,(R Z4965 u87 87),Z574,Z574⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6010 u108 108),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 Z2821 63),Z6736,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3618,(R Z7584 u110 110),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z727 15),(R Z5111 u26 26),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 (R u98 Z1969 98) 102),(R Z6154 u110 110),(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u127 Z3057 127),Z6882,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3827,Z7686,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z146,(R Z4398 u26 26),Z146,Z146⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z5573 u26 26),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2352,Z6482,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z7081,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4758 u36 36) u72 72) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R (R (R Z5780 u36 36) u100 100) u120 120),Z1388,Z1388⟩,⟨(R u113 Z2634 113),(R Z6658 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3463,(R Z7348 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z612,(R Z4988 u120 120),Z612,Z612⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6052,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2914 49),(R Z6789 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3686,(R Z7624 u108 108),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z751 79),(R Z5147 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2030,Z6251,Z2030,Z2030⟩,⟨Z3094,Z6925,Z3094,Z3094⟩,⟨Z3863,Z7716,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4490,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1257 u17 17) u26 26),Z5648,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6572,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),Z7119,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z4862 u36 36) u72 72) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R u84 Z1428 84),Z5856,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2701 49),(R Z6690 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3521,(R Z7390 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5016 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1786 u36 36),(R Z6086 u110 110),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3742,Z7642,Z3742,Z3742⟩⟩,⟨⟨(R u15 Z768 15),Z5185,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u106 Z2110 106),Z6290,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3128 63),(R Z6977 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨Z3943,(R Z7777 u108 108),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4078 u96 96),(R Z7818 u108 108),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u84 Z952 84),(R (R (R (R Z5470 u36 36) u87 87) u100 100) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨Z3194,(R Z7018 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z4582 u36 36) u100 100),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1320,(R (R (R Z5715 u36 36) u96 96) u100 100),Z1320,Z1320⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6615 u110 110),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3357,Z7155,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z544 79),Z4916,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1491,Z5968,Z1491,Z1491⟩,⟨(R (R Z2778 u22 22) u38 38),Z6722,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3589,Z7473,Z3589,Z3589⟩⟩,⟨⟨Z694,(R (R Z5088 u26 26) u87 87),Z694,Z694⟩,⟨(R u102 Z1901 102),Z6139,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z3018,Z6867,Z3018,Z3018⟩,⟨Z3794,(R Z7674 u110 110),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4174,Z7842,(R u1 Z104 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z5534 u26 26) u96 96),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2302,Z6450,Z2302,Z2302⟩,⟨(R u63 Z3237 63),Z7057,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z377 u24 24),Z4730,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1350,(R (R Z5762 u36 36) u100 100),Z1350,Z1350⟩,⟨(R u49 Z2596 49),(R Z6639 u110 110),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3417,Z7330,Z3417,Z3417⟩⟩,⟨⟨Z581,(R (R (R Z4969 u26 26) u36 36) u100 100),Z581,Z581⟩,⟨Z1532,Z6018,Z1532,Z1532⟩,⟨(R (R Z2855 u87 87) u120 120),Z6741,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩,⟨⟨(R u15 Z734 15),(R Z5116 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1989,Z6160,Z1989,Z1989⟩,⟨Z3071,Z6890,Z3071,Z3071⟩,⟨Z3831,(R Z7700 u108 108),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4418 u26 26),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5587 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6492,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3259 127),Z7105,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4813 u26 26) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z5784 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2647,Z6666,Z2647,Z2647⟩,⟨Z3488,Z7352,Z3488,Z3488⟩⟩,⟨⟨(R Z616 u108 108),Z5000,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6066,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2926 49),Z6811,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3697,(R Z7629 u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5153 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2050,Z6266,Z2050,Z2050⟩,⟨Z3108,Z6938,Z3108,Z3108⟩,⟨Z3873,Z7721,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4506,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1264,(R Z5658 u96 96),Z1264,Z1264⟩,⟨Z2467,(R Z6586 u110 110),Z2467,Z2467⟩,⟨(R u127 Z3293 127),(R Z7123 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u106 Z495 106),(R (R (R Z4866 u36 36) u72 72) u100 100),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u84 Z1435 84),Z5864,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2719 49),(R Z6696 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,Z7412,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5020 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1809,Z6092,Z1809,Z1809⟩,⟨(R Z2986 u42 42),Z6832,(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3749,Z7657,Z3749,Z3749⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5418 u26 26) u87 87),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u106 Z2116 106),Z6316,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3151 127),Z6981,(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z3974 u72 72),(R Z7790 u108 108),(R Z3974 u72 72),(R Z3974 u72 72)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30732 ok30732)
