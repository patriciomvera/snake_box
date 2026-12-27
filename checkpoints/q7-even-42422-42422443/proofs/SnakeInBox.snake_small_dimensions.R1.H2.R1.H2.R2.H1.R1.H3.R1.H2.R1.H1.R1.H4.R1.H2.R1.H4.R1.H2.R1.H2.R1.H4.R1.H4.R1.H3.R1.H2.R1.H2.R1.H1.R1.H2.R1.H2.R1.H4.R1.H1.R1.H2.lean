import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s22259 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1135026963804553306) (lf 90117) (lf 90117)) (node (lf 24741897609229) (lf 7822257252446690033710) (lf 24741897609229) (lf 24741897609229)) (node (lf 1810645) (lf 115454224236580) (lf 1810645) (lf 1810645)) (lf 3522871)) (node (node (lf 11275411588) (lf 981884780365135888) (lf 11275411588) (lf 11275411588)) (node (lf 12282290327) (lf 120952655151152) (lf 12282290327) (lf 12282290327)) (node (lf 108807751488355205487820840) (lf 14093533232) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3219847)) (node (node (lf 117108525670547) (lf 954865381221548056) (lf 117108525670547) (lf 117108525670547)) (node (lf 5973270537) (lf 8117450172732132589576) (lf 5973270537) (lf 5973270537)) (lf 16712130743) (lf 783715955829489692)) (node (node (lf 1269911) (lf 774711502401011752) (lf 1269911) (lf 1269911)) (node (lf 990910679573217476) (lf 118756651761676) (lf 990910679573217476) (lf 990910679573217476)) (lf 3350935) (lf 981880387217866798))) (node (node (node (lf 1335443) (lf 5234688016) (lf 1335443) (lf 1335443)) (node (lf 61026049810471) (lf 1135002771931398190) (lf 61026049810471) (lf 61026049810471)) (node (lf 106994141370981130044981282) (lf 1044943972181000228) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539273)) (node (node (lf 15944059559947) (lf 1117010363385823248) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550758555) (lf 7231754255613330292744) (lf 12550758555) (lf 12550758555)) (node (lf 16846250155) (lf 120958225186866) (lf 16846250155) (lf 16846250155)) (lf 10938941456)) (node (node (lf 14429642887) (lf 119854284357656) (lf 14429642887) (lf 14429642887)) (node (lf 1810635) (lf 115457848393736) (lf 1810635) (lf 1810635)) (lf 16712130777) (lf 1116999920441557020)) (node (node (lf 88255274378863047984037892) (lf 92366493564968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 135804116164807) (lf 91269397528596) (lf 135804116164807) (lf 135804116164807)) (lf 3424537) (lf 1116992774085738550))) (node (node (node (lf 13221568645) (lf 774711497837576208) (lf 13221568645) (lf 13221568645)) (node (lf 62125695688721) (lf 963872582355566650) (lf 62125695688721) (lf 62125695688721)) (node (lf 8929278100447367282850) (lf 11140464678) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490135)) (node (node (lf 95667109314694) (lf 774711497837576216) (lf 95667109314694) (lf 95667109314694)) (node (lf 516155) (lf 765686706262540296) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 118760409858116) (lf 7584211023) (lf 7584211023)) (lf 117660831105040)) (node (node (lf 10537361555) (lf 9297933718055750565916) (lf 10537361555) (lf 10537361555)) (node (lf 50033618231379) (lf 891789696731217932) (lf 50033618231379) (lf 50033618231379)) (lf 68727732019293) (lf 1116985077504344104)) (node (node (lf 26940786663461) (lf 9150368781461153497132) (lf 26940786663461) (lf 26940786663461)) (node (lf 136903762043093) (lf 7748524305053594992660) (lf 136903762043093) (lf 136903762043093)) (lf 3178789) (lf 116559171977294))) (node (node (node (lf 13356032135) (lf 981879282806915088) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376418857106) (lf 9298122900026426048596) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6912794663) (lf 8707908131370195288106) (lf 6912794663) (lf 6912794663)) (lf 3408241)) (node (node (lf 12013707411) (lf 94565516541976) (lf 12013707411) (lf 12013707411)) (node (lf 1026937276495052932) (lf 8560054936911655288840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986896947) (lf 129755660517446) (lf 7986896947) (lf 7986896947)) (lf 107214866432024)) (node (node (lf 10537361549) (lf 1116978477548552220) (lf 10537361549) (lf 10537361549)) (node (lf 48933972369477) (lf 891789696731316236) (lf 48933972369477) (lf 48933972369477)) (lf 1007711) (lf 981879287706239020)) (node (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 1126020867820175514) (lf 129752305074196) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3457327) (lf 116559172206676)))) (node (node (node (node (lf 1106053) (lf 136347495825475) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 9150422825756193669166) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810589) (lf 129749620228132) (lf 1810589) (lf 1810589)) (lf 3473723)) (node (node (lf 2885787659) (lf 954865381221548048) (lf 2885787659) (lf 2885787659)) (node (lf 2039991) (lf 13288333382) (lf 2039991) (lf 2039991)) (node (lf 1117020816129425576) (lf 1044956066809086000) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3441021)) (node (node (lf 116558702747794) (lf 116553870327832) (lf 116558702747794) (lf 116558702747794)) (node (lf 7046995977) (lf 7453376393276635529224) (lf 7046995977) (lf 7046995977)) (lf 16577781943) (lf 878304192388087836)) (node (node (lf 2214830105) (lf 6862972514117985091624) (lf 2214830105) (lf 2214830105)) (node (lf 990910679573102740) (lf 129751768203276) (lf 990910679573102740) (lf 990910679573102740)) (lf 3244301) (lf 1135014320159031342))) (node (node (node (lf 872488965) (lf 7516389392) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 100063074959414) (lf 131403384971431) (lf 131403384971431)) (node (lf 1876163) (lf 13556596772) (lf 1876163) (lf 1876163)) (lf 3293515)) (node (node (lf 9887652997285959254020) (lf 136347495825424) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001260109979) (lf 76974940848136) (lf 138001260109979) (lf 138001260109979)) (node (lf 68727060930605) (lf 7453376426261984362564) (lf 68727060930605) (lf 68727060930605)) (lf 92369915805712)) (node (node (lf 48930482233353) (lf 6346436651858344083484) (lf 48930482233353) (lf 48930482233353)) (node (lf 1941701) (lf 8560280116893024223240) (lf 1941701) (lf 1941701)) (lf 8389615707) (lf 878296496611885096)) (node (node (lf 88859811084653856798556166) (lf 9298113868637915480104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1108004270018969750) (lf 882786895388868628) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3244315) (lf 107214866595898))) (node (node (node (lf 882786900221427845) (lf 92364211552272) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 62125695639569) (lf 1116994970223247418) (lf 62125695639569) (lf 62125695639569)) (node (lf 7047258149) (lf 8560262118987189125158) (lf 7047258149) (lf 7047258149)) (lf 3277149)) (node (node (lf 26940249612297) (lf 954855485616750616) (lf 26940249612297) (lf 26940249612297)) (node (lf 565315) (lf 891787497707962376) (lf 565315) (lf 565315)) (node (lf 16040911023) (lf 127556503011396) (lf 16040911023) (lf 16040911023)) (lf 13087146000)) (node (node (lf 14698111115) (lf 7895990175650529263644) (lf 14698111115) (lf 14698111115)) (node (lf 133605092925651) (lf 1062926485121433612) (lf 133605092925651) (lf 133605092925651)) (lf 14020102025499227553884) (lf 783720904101576748)) (node (node (lf 57727649128487) (lf 8043600165833586163756) (lf 57727649128487) (lf 57727649128487)) (node (lf 1794139) (lf 8560199058696801173524) (lf 1794139) (lf 1794139)) (lf 3326245) (lf 119857706909774))) (node (node (node (lf 1677795335) (lf 819750793317302288) (lf 1677795335) (lf 1677795335)) (node (lf 20669939748) (lf 9150566962934502342742) (lf 20669939748) (lf 20669939748)) (node (lf 15638257831) (lf 1062947375842476080) (lf 15638257831) (lf 15638257831)) (lf 3506545)) (node (node (lf 12013756563) (lf 837765192095219736) (lf 12013756563) (lf 12013756563)) (node (lf 5302181895) (lf 891787497708060680) (lf 5302181895) (lf 5302181895)) (node (lf 16846315731) (lf 8560280157574954451026) (lf 16846315731) (lf 16846315731)) (lf 117660831105048)) (node (node (lf 990878240020267148) (lf 963856089681149980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 46734814781461) (lf 1062926485121531916) (lf 46734814781461) (lf 46734814781461)) (lf 2056439) (lf 94565516730412)) (node (node (lf 96218878664843) (lf 981879284283686956) (lf 96218878664843) (lf 96218878664843)) (node (lf 51133398294557) (lf 972868784883023908) (lf 51133398294557) (lf 51133398294557)) (lf 3211569) (lf 1135023665269669972)))) (node (node (node (node (lf 1597573) (lf 138551552344176) (lf 1597573) (lf 1597573)) (node (lf 15906218155) (lf 7896161322331974303790) (lf 15906218155) (lf 15906218155)) (node (lf 778331) (lf 891820483057057828) (lf 778331) (lf 778331)) (lf 3178821)) (node (node (lf 9597722763) (lf 116553870327824) (lf 9597722763) (lf 9597722763)) (node (lf 1531963) (lf 14764728412) (lf 1531963) (lf 1531963)) (node (lf 7315742763) (lf 15838576688) (lf 7315742763) (lf 7315742763)) (lf 3359103)) (node (node (lf 1237015) (lf 138546787237912) (lf 1237015) (lf 1237015)) (node (lf 1663051) (lf 8560181037701221892104) (lf 1663051) (lf 1663051)) (lf 13872528070710259417176) (lf 954870333855924252)) (node (node (lf 303139) (lf 783718701655769128) (lf 303139) (lf 303139)) (node (lf 103367511432038939215151126) (lf 801722100888141844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408145) (lf 107214598160438))) (node (node (node (lf 1409392645) (lf 774704900767711248) (lf 1409392645) (lf 1409392645)) (node (lf 130853629149350) (lf 963870383332311094) (lf 130853629149350) (lf 130853629149350)) (node (lf 1892547) (lf 1062968266563715108) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 11611119757) (lf 774704900767711256) (lf 11611119757) (lf 11611119757)) (node (lf 2072763) (lf 7231790284410349322248) (lf 2072763) (lf 2072763)) (node (lf 13429788193594314358828) (lf 8560181070686570725444) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 100066497314832)) (node (node (lf 10330573011789929414664) (lf 9150341751067296202780) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1941645) (lf 129751499767816) (lf 1941645) (lf 1941645)) (lf 16980599019) (lf 878304193193394216)) (node (node (lf 127005338443943) (lf 1134999473396514856) (lf 127005338443943) (lf 127005338443943)) (node (lf 8120901719) (lf 1062930883168043028) (lf 8120901719) (lf 8120901719)) (lf 3473693) (lf 981886984287633466))) (node (node (node (lf 9597689991) (lf 1116985074618007568) (lf 9597689991) (lf 9597689991)) (node (lf 1466419) (lf 1117009263874179150) (lf 1466419) (lf 1466419)) (node (lf 15906709733) (lf 97867943788586) (lf 15906709733) (lf 15906709733)) (lf 3162467)) (node (node (lf 10035244966473436872712) (lf 1134999473395925016) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 1614019) (lf 9127100424) (lf 1614019) (lf 1614019)) (node (lf 62129722695729) (lf 8560235114981610897478) (lf 62129722695729) (lf 62129722695729)) (lf 138551552344080)) (node (node (lf 51129237069837) (lf 9297942725255005323292) (lf 51129237069837) (lf 51129237069837)) (node (lf 133605361377491) (lf 91268860657676) (lf 133605361377491) (lf 133605361377491)) (lf 16980484317) (lf 837764099630121004)) (node (node (lf 57727112224777) (lf 7822257251347178405932) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139091) (lf 8117540251321749930004) (lf 138003542139091) (lf 138003542139091)) (lf 3326247) (lf 136347495546947))) (node (node (node (lf 2751602697) (lf 981880382318559248) (lf 2751602697) (lf 2751602697)) (node (lf 30239992635415) (lf 9127321608) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577781927) (lf 1044942872669356080) (lf 16577781927) (lf 16577781927)) (lf 3375481)) (node (node (lf 1220629) (lf 1135002771930857496) (lf 1220629) (lf 1220629)) (node (lf 126458200121538) (lf 1062924286098276360) (lf 126458200121538) (lf 126458200121538)) (node (lf 2023543) (lf 127557845188696) (lf 2023543) (lf 2023543)) (lf 136350381572120)) (node (node (lf 221207) (lf 1134992876326748188) (lf 221207) (lf 221207)) (node (lf 51132995510293) (lf 7305793435686459179020) (lf 51132995510293) (lf 51132995510293)) (lf 8658067577) (lf 1135001675037114412)) (node (node (lf 8633913991695816810658) (lf 9298276000423524368428) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1567320846287667228) (lf 891806189405683748) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 3391797) (lf 117658683834454)))) (node (node (node (node (lf 1597575) (lf 94560952975376) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 963865985285799982) (lf 1433647) (lf 1433647)) (node (lf 1802456) (lf 1044942872669356068) (lf 1802456) (lf 1802456)) (lf 3211591)) (node (node (lf 11476885643) (lf 116555749425168) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957843482) (lf 5460866824533992112136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15906726059) (lf 8560199075189475590194) (lf 15906726059) (lf 15906726059)) (lf 3473791)) (node (node (lf 5838921751) (lf 1135023662652096536) (lf 5838921751) (lf 5838921751)) (node (lf 12175328519691862294538) (lf 8707773004689676255240) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 13872528070710259417176) (lf 981891931620196380)) (node (node (lf 1400995) (lf 819747498674798632) (lf 1400995) (lf 1400995)) (node (lf 119311441748119) (lf 990873288056274964) (lf 119311441748119) (lf 119311441748119)) (lf 3522833) (lf 981884785264377910))) (node (node (node (lf 4630683653) (lf 954848888546885648) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365777) (lf 1135007169977909302) (lf 26941189365777) (lf 26941189365777)) (node (lf 1925283) (lf 15570108452) (lf 1925283) (lf 1925283)) (lf 3359063)) (node (node (lf 5301739535) (lf 954848888546885656) (lf 5301739535) (lf 5301739535)) (node (lf 2072749) (lf 8117233999950018412552) (lf 2072749) (lf 2072749)) (node (lf 15906676909) (lf 8560235113882099269700) (lf 15906676909) (lf 15906676909)) (lf 10939383824)) (node (node (lf 3959660571) (lf 7822194192156302082076) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339946054) (lf 81373255860236) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16846250203) (lf 963862690173468712)) (node (node (lf 8486285992611741450374) (lf 7822203208151649861676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5973385241) (lf 7748515297854340235284) (lf 5973385241) (lf 5973385241)) (lf 3408159) (lf 1116994973108994106))) (node (node (node (lf 11208351879) (lf 837764092583575568) (lf 11208351879) (lf 11208351879)) (node (lf 133602945163411) (lf 136347495825486) (lf 133602945163411) (lf 133602945163411)) (node (lf 1892455) (lf 8707755008982864412714) (lf 1892455) (lf 1892455)) (lf 3244397)) (node (node (lf 3422724115) (lf 94563234840600) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (node (lf 13577312605488510992432) (lf 8560280150977884684358) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107213926793240)) (node (node (lf 10478164982626875817996) (lf 837755300114546716) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8929206032956583854226) (lf 8707628891700623392780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056879) (lf 954857689941966892)) (node (node (lf 15637749927) (lf 94565516820524) (lf 15637749927) (lf 15637749927)) (node (lf 138003407790235) (lf 8560280123490093989908) (lf 138003407790235) (lf 138003407790235)) (lf 3244331) (lf 963886879429279828))) (node (node (node (lf 9195012228) (lf 837769590141796368) (lf 9195012228) (lf 9195012228)) (node (lf 11437512784544503480342) (lf 778276) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8121098345) (lf 1044943972181000240) (lf 8121098345) (lf 8121098345)) (lf 3473785)) (node (node (lf 46730922074117) (lf 100063074762776) (lf 46730922074117) (lf 46730922074117)) (node (lf 5973270597) (lf 7305793433487435923464) (lf 5973270597) (lf 5973270597)) (node (lf 113038991888536552793096246) (lf 129757942218856) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 756694358065217564)) (node (node (lf 778263) (lf 774711500119310376) (lf 778263) (lf 778263)) (node (lf 121510599237829) (lf 8707754992490189996044) (lf 121510599237829) (lf 121510599237829)) (lf 3195139) (lf 107214061289518)) (node (node (lf 1417261) (lf 8043600166933097791534) (lf 1417261) (lf 1417261)) (node (lf 14832853149) (lf 11408850980) (lf 14832853149) (lf 14832853149)) (lf 3359031) (lf 1135024766928781398))))) (node (node (node (node (node (lf 90119) (lf 1135026965952036954) (lf 90119) (lf 90119)) (node (lf 59926403964965) (lf 7896044228741662457902) (lf 59926403964965) (lf 59926403964965)) (node (lf 16980353237) (lf 118753161773092) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 1138699) (lf 100063074762768) (lf 1138699) (lf 1138699)) (node (lf 16577388711) (lf 778288) (lf 16577388711) (lf 16577388711)) (node (lf 136355080093924) (lf 1044953867785797680) (lf 136355080093924) (lf 136355080093924)) (lf 3375485)) (node (node (lf 117108525670533) (lf 963872580610506776) (lf 117108525670533) (lf 117108525670533)) (node (lf 7047012361) (lf 8560172030501967134728) (lf 7047012361) (lf 7047012361)) (lf 16577880279) (lf 819744752848519196)) (node (node (lf 1269903) (lf 9150359772062875484200) (lf 1269903) (lf 1269903)) (node (lf 990910679573217428) (lf 120955675049996) (lf 990910679573217428) (lf 990910679573217428)) (lf 3211529) (lf 107214061568046))) (node (node (node (lf 1597587) (lf 116553869885456) (lf 1597587) (lf 1597587)) (node (lf 91277957943850287122169870) (lf 9298276001523035996206) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1892581) (lf 1062958370958917668) (lf 1892581) (lf 1892581)) (lf 3162443)) (node (node (lf 24740957921293) (lf 1135024762163740688) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845856939) (lf 7305541231908302716936) (lf 16845856939) (lf 16845856939)) (node (lf 15772246187) (lf 8707908135768241799218) (lf 15772246187) (lf 15772246187)) (lf 13086425104)) (node (node (lf 14429905047) (lf 1117012562409111576) (lf 14429905047) (lf 14429905047)) (node (lf 1941707) (lf 8560262102494514708488) (lf 1941707) (lf 1941707)) (lf 16712016089) (lf 1134996726765027356)) (node (node (lf 1368103) (lf 1116985074618318888) (lf 1368103) (lf 1368103)) (node (lf 1108004270019068102) (lf 8707628896098669903892) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3473689) (lf 1116999922186387510))) (node (node (node (lf 10000375941) (lf 783718697226534928) (lf 10000375941) (lf 10000375941)) (node (lf 26941055115281) (lf 9150548933142830039098) (lf 26941055115281) (lf 26941055115281)) (node (lf 1876069) (lf 97867675353126) (lf 1876069) (lf 1876069)) (lf 3539287)) (node (node (lf 26939175854093) (lf 783718697226534936) (lf 26939175854093) (lf 26939175854093)) (node (lf 516151) (lf 74770012209160) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 8560280149878373056580) (lf 7584210991) (lf 7584210991)) (lf 119857706909712)) (node (node (lf 10537361547) (lf 6715398554930970476572) (lf 10537361547) (lf 10537361547)) (node (lf 102158438002440724053245970) (lf 909804095509135372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 70926889492573) (lf 1116999921246863400)) (node (node (lf 22542605918217) (lf 9297942734051098345516) (lf 22542605918217) (lf 22542605918217)) (node (lf 16711885015) (lf 7969885233938512265236) (lf 16711885015) (lf 16711885015)) (lf 3195173) (lf 116561319460942))) (node (node (node (lf 1122313) (lf 94565516541968) (lf 1122313) (lf 1122313)) (node (lf 8929061901273685835922) (lf 9150566961834990714964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16040927463) (lf 129753781469226) (lf 16040927463) (lf 16040927463)) (lf 3441009)) (node (node (lf 14161191059) (lf 1116987273641295896) (lf 14161191059) (lf 14161191059)) (node (lf 1630279) (lf 8707628889501600137224) (lf 1630279) (lf 1630279)) (node (lf 7718199347) (lf 127556905664586) (lf 7718199347) (lf 7718199347)) (lf 13086867480)) (node (node (lf 10537312397) (lf 954848890426392604) (lf 10537312397) (lf 10537312397)) (node (lf 48933972369429) (lf 972854491231944716) (lf 48933972369429) (lf 48933972369429)) (lf 974959) (lf 981891932693938220)) (node (node (lf 32438747504683) (lf 9298113870836938735660) (lf 32438747504683) (lf 32438747504683)) (node (lf 1126020317460381850) (lf 91262686642212) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3506479) (lf 116555749425219)))) (node (node (node (node (lf 1138821) (lf 136352529055856) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 9297996778346138517550) (lf 59926672416781) (lf 59926672416781)) (node (lf 16980353181) (lf 393252) (lf 16980353181) (lf 16980353181)) (lf 3506491)) (node (node (lf 5033271307) (lf 102262098051088) (lf 5033271307) (lf 5033271307)) (node (lf 16711606441) (lf 13556768842) (lf 16711606441) (lf 16711606441)) (node (lf 136355080093864) (lf 14764703792) (lf 136355080093864) (lf 136355080093864)) (lf 3473789)) (node (node (lf 116558232961156) (lf 119852807864344) (lf 116558232961156) (lf 116558232961156)) (node (lf 7047159817) (lf 7748524298456525225992) (lf 7047159817) (lf 7047159817)) (lf 16577650871) (lf 89620667285532)) (node (node (lf 2214830097) (lf 783718699374067752) (lf 2214830097) (lf 2214830097)) (node (lf 1761367) (lf 747678904554389524) (lf 1761367) (lf 1761367)) (lf 3293453) (lf 837769597188259894))) (node (node (node (lf 1409359877) (lf 136347495104528) (lf 1409359877) (lf 1409359877)) (node (lf 131403384971407) (lf 1116992771199713334) (lf 131403384971407) (lf 131403384971407)) (node (lf 1876131) (lf 990907372917112868) (lf 1876131) (lf 1876131)) (lf 3342667)) (node (node (lf 9887652997286160605188) (lf 138546787516432) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1126002723126591642) (lf 666607514057605128) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13429734148749317144620) (lf 7748524331441874059332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 107213658325008)) (node (node (lf 10330320810210796666888) (lf 6420223628153316507676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1613965) (lf 120955406614536) (lf 1613965) (lf 1613965)) (lf 8389615675) (lf 783718705078321192)) (node (node (lf 88859811120682653817520134) (lf 963862686750916648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1108003719927611542) (lf 891794094777827348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3375389) (lf 954865386523361338))) (node (node (node (lf 2617319431) (lf 954855485616750608) (lf 2617319431) (lf 2617319431)) (node (lf 11215841098488869093392) (lf 1135009369001164858) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7315693637) (lf 127554489745446) (lf 7315693637) (lf 7315693637)) (lf 3293533)) (node (node (lf 82208726765350394861289480) (lf 963862685005709336) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 581699) (lf 972852292208590856) (lf 581699) (lf 581699)) (node (lf 131407344877742) (lf 129755526299716) (lf 131407344877742) (lf 131407344877742)) (lf 136350381572112)) (node (node (lf 14698373275) (lf 8043564128240474112028) (lf 14698373275) (lf 14698373275)) (node (lf 118211795902611) (lf 9395535884) (lf 118211795902611) (lf 118211795902611)) (lf 1711436586065690716) (lf 878297596391964716)) (node (node (lf 57727112241161) (lf 819749697698054188) (lf 57727112241161) (lf 57727112241161)) (node (lf 51133398278219) (lf 111060607123476) (lf 51133398278219) (lf 51133398278219)) (lf 3162407) (lf 119859854393422))) (node (node (node (lf 1140924421) (lf 837765192095219728) (lf 1140924421) (lf 1140924421)) (node (lf 20669939732) (lf 1117010363386036310) (lf 20669939732) (lf 20669939732)) (node (lf 16040911047) (lf 11945787440) (lf 16040911047) (lf 16040911047)) (lf 3539313)) (node (node (lf 14161240211) (lf 954858784151683096) (lf 14161240211) (lf 14161240211)) (node (lf 6912925767) (lf 972852292208689160) (lf 6912925767) (lf 6912925767)) (node (lf 16846315699) (lf 120960372670546) (lf 16846315699) (lf 16846315699)) (lf 119859854393368)) (node (node (lf 270359) (lf 9150548916650155622428) (lf 270359) (lf 270359)) (node (lf 51133264076869) (lf 9395634188) (lf 51133264076869) (lf 51133264076869)) (lf 2056431) (lf 107213927350316)) (node (node (lf 102815948431499) (lf 9150566939844758159404) (lf 102815948431499) (lf 102815948431499)) (node (lf 68725718605853) (lf 1044926379994693668) (lf 68725718605853) (lf 68725718605853)) (lf 3244337) (lf 1135023667417153620)))) (node (node (node (node (lf 1138823) (lf 1135043458626453624) (lf 1138823) (lf 1138823)) (node (lf 130303739125901) (lf 954858786031042606) (lf 130303739125901) (lf 130303739125901)) (node (lf 778327) (lf 945863679390810148) (lf 778327) (lf 778327)) (lf 3227973)) (node (node (lf 10403029131) (lf 7516831760) (lf 10403029131) (lf 10403029131)) (node (lf 11584834533905444192282) (lf 15570108479) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7181262891) (lf 8560172053591711318066) (lf 7181262891) (lf 7181262891)) (lf 3383707)) (node (node (lf 3691192343) (lf 963886874261880856) (lf 3691192343) (lf 3691192343)) (node (lf 12175328519692063694914) (lf 8707754990291166740488) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1693423836756623464) (lf 963859940924637212)) (node (node (lf 319523) (lf 9150368779262130241576) (lf 319523) (lf 319523)) (node (lf 103367511432038939215052822) (lf 882786895388770324) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440913) (lf 954863187500105782))) (node (node (node (lf 2483134469) (lf 783712100156669968) (lf 2483134469) (lf 2483134469)) (node (lf 130853629149326) (lf 9150548930943806783542) (lf 130853629149326) (lf 130853629149326)) (node (lf 1892515) (lf 14496235556) (lf 1892515) (lf 1892515)) (lf 3490127)) (node (node (lf 774704907278172292) (lf 783712100156669976) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12550774941) (lf 7305577260705321746440) (lf 12550774941) (lf 12550774941)) (node (lf 16980484331) (lf 8707755023276515573828) (lf 16980484331) (lf 16980484331)) (lf 107214597963792)) (node (node (lf 10330573015638421454856) (lf 6420241642551826022428) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15906414733) (lf 666609713080860684) (lf 15906414733) (lf 15906414733)) (lf 16980599003) (lf 92369916117032)) (node (node (lf 100617059360903) (lf 9298275998224501112872) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973401625) (lf 9932505108) (lf 5973401625) (lf 5973401625)) (lf 3490077) (lf 981891933633462330))) (node (node (node (lf 10134560903) (lf 1134999473395925008) (lf 10134560903) (lf 10134560903)) (node (lf 3959873587) (lf 1135023662652096590) (lf 3959873587) (lf 3959873587)) (node (lf 15638241477) (lf 7305793452179133595690) (lf 15638241477) (lf 15638241477)) (lf 3342691)) (node (node (lf 10035244966473436856328) (lf 783720896249823256) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1630403) (lf 747672308155727880) (lf 1630403) (lf 1630403)) (node (lf 70926084186161) (lf 8560262136579375169606) (lf 70926084186161) (lf 70926084186161)) (lf 89620666875928)) (node (node (lf 51129237020685) (lf 7822239228152575868956) (lf 51129237020685) (lf 51129237020685)) (node (lf 133605092909203) (lf 765688905688498188) (lf 133605092909203) (lf 133605092909203)) (lf 139105000063196) (lf 878304193461829676)) (node (node (lf 57727649128457) (lf 837764096207568940) (lf 57727649128457) (lf 57727649128457)) (node (lf 121510733439131) (lf 8560262109091584475156) (lf 121510733439131) (lf 121510733439131)) (lf 3457321) (lf 136352529055822))) (node (node (node (lf 2751668233) (lf 95665028186128) (lf 2751668233) (lf 2751668233)) (node (lf 65424633258023) (lf 9127583752) (lf 65424633258023) (lf 65424633258023)) (node (lf 15503777959) (lf 1062957271447273520) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 1946361877) (lf 100060793061400) (lf 1946361877) (lf 1946361877)) (node (lf 117661100425350) (lf 9127198728) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121147479) (lf 129756868477016) (lf 8121147479) (lf 8121147479)) (lf 136352529055768)) (node (node (lf 221199) (lf 6420241649148895789096) (lf 221199) (lf 221199)) (node (lf 119311307530389) (lf 8560172032700990390284) (lf 119311307530389) (lf 119311307530389)) (lf 8658067569) (lf 1135014320024813612)) (node (node (lf 8633859947400709554314) (lf 6863008546213539004462) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832853205) (lf 909820588183601188) (lf 14832853205) (lf 14832853205)) (lf 3424565) (lf 117660831318102)))) (node (node (node (node (lf 1204363) (lf 95660598820880) (lf 1204363) (lf 1204363)) (node (lf 26941189349415) (lf 9150548926545760272430) (lf 26941189349415) (lf 26941189349415)) (node (lf 876645) (lf 1062957271447273508) (lf 876645) (lf 876645)) (lf 3375433)) (node (node (lf 13624369291) (lf 1117009263874179088) (lf 13624369291) (lf 13624369291)) (node (lf 12550824107) (lf 630578717038575624) (lf 12550824107) (lf 12550824107)) (node (lf 16040943819) (lf 111062620389426) (lf 16040943819) (lf 16040943819)) (lf 3506559)) (node (node (lf 12282159251) (lf 117655261069336) (lf 12282159251) (lf 12282159251)) (node (lf 14698504331) (lf 111059801817096) (lf 14698504331) (lf 14698504331)) (lf 1693423836756508760) (lf 89620667564060)) (node (node (lf 1466531) (lf 7822257249148155150376) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 1044916484390027284) (lf 135804250415303) (lf 135804250415303)) (lf 3293461) (lf 981891933365026870))) (node (node (node (lf 4630814725) (lf 85769423388688) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688749) (lf 1116994970222968890) (lf 62125695688749) (lf 62125695688749)) (node (lf 1990851) (lf 15838576676) (lf 1990851) (lf 1990851)) (lf 3408215)) (node (node (lf 5301985295) (lf 85769423388696) (lf 5301985295) (lf 5301985295)) (node (lf 2072733) (lf 8559955857719852957704) (lf 2072733) (lf 2072733)) (node (lf 16980484269) (lf 115461874925636) (lf 16980484269) (lf 16980484269)) (lf 13086867472)) (node (node (lf 6107144219) (lf 7895981168451274506268) (lf 6107144219) (lf 6107144219)) (node (lf 12322920488879339945998) (lf 765688905285795852) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16846119099) (lf 963877533915988008)) (node (node (lf 8486322021408760414342) (lf 7895990184446622285868) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 66526426865689) (lf 7969876226739257507860) (lf 66526426865689) (lf 66526426865689)) (lf 3440927) (lf 1116999922454822970))) (node (node (node (lf 13355835527) (lf 94563234840592) (lf 13355835527) (lf 13355835527)) (node (lf 837769598262853778) (lf 138546787516494) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7986815079) (lf 111062083518506) (lf 7986815079) (lf 7986815079)) (lf 3342701)) (node (node (lf 5570453523) (lf 954857684640038936) (lf 5570453523) (lf 5570453523)) (node (lf 11953940565910645915652) (lf 765686706665242632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13577380161132323242032) (lf 120959567364166) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 95668450738200)) (node (node (lf 10478164982626875768844) (lf 9150422815860589019164) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8929206034056095482002) (lf 93467883945996) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1056863) (lf 954870334929666092)) (node (node (lf 128104447402121) (lf 1116987273641574444) (lf 128104447402121) (lf 128104447402121)) (node (lf 1126020867820241098) (lf 120956211920916) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326251) (lf 963886881576763476))) (node (node (node (lf 92368171745412) (lf 100060793061392) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388647) (lf 11140849702) (lf 12282388647) (lf 12282388647)) (node (lf 66528037642281) (lf 1062958370958917680) (lf 66528037642281) (lf 66528037642281)) (lf 3506553)) (node (node (lf 5704458261) (lf 1116992771199516696) (lf 5704458261) (lf 5704458261)) (node (lf 7047012421) (lf 7453367386077380771848) (lf 7047012421) (lf 7047012421)) (lf 16712130803) (lf 878294296783290396)) (node (node (lf 516111) (lf 7822194198753371848744) (lf 516111) (lf 516111)) (node (lf 121510599237781) (lf 108861046964236) (lf 121510599237781) (lf 121510599237781)) (lf 3219847) (lf 954858789453594670)) (node (node (lf 26941055131685) (lf 819750797209681966) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510733455517) (lf 97859890708516) (lf 121510733455517) (lf 121510733455517)) (lf 3408183) (lf 119857707090010))))) (node (node (node (node (node (lf 155659) (lf 136347495825443) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 8043618181331607306286) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832803997) (lf 120952453464100) (lf 14832803997) (lf 14832803997)) (lf 3391803)) (node (node (lf 1006739467) (lf 1116992771199516688) (lf 1006739467) (lf 1006739467)) (node (lf 1107986125593821334) (lf 909834881834975295) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117020816129425576) (lf 1062968266563715120) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391869)) (node (node (lf 85771907383428) (lf 102262098051096) (lf 85771907383428) (lf 85771907383428)) (node (lf 7047159877) (lf 8707745983091911983112) (lf 7047159877) (lf 7047159877)) (lf 16577880247) (lf 878301993364799516)) (node (node (lf 1237135) (lf 9297933724652820332584) (lf 1237135) (lf 1237135)) (node (lf 972894631594852500) (lf 8707908114877520871436) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293449) (lf 1116988376039227438))) (node (node (node (lf 7158066364012550996100) (lf 117653515730960) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122137102) (lf 9150422830154240180278) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1925349) (lf 13288128548) (lf 1925349) (lf 1925349)) (lf 3195211)) (node (node (lf 9887652990688889487364) (lf 119854284357648) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16845856923) (lf 8559919828922833928200) (lf 16845856923) (lf 16845856923)) (node (lf 1941613) (lf 127555295051826) (lf 1941613) (lf 1941613)) (lf 89620666875920)) (node (node (lf 963870385950048390) (lf 136347495825432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1663117) (lf 8707836055084459556872) (lf 1663117) (lf 1663117)) (lf 136905708339416) (lf 1135014318951071772)) (node (node (lf 30239724216359) (lf 954855487496159272) (lf 30239724216359) (lf 30239724216359)) (node (lf 972895731106496662) (lf 93468420816916) (lf 972895731106496662) (lf 972895731106496662)) (lf 3490073) (lf 1135014320695902262))) (node (node (node (lf 13221601413) (lf 819747494782369808) (lf 13221601413) (lf 13221601413)) (node (lf 62125695672361) (lf 981886980865081402) (lf 62125695672361) (lf 62125695672361)) (node (lf 7315726437) (lf 7453367402570055188518) (lf 7315726437) (lf 7315726437)) (lf 3359067)) (node (node (lf 26939175854089) (lf 837761893560287256) (lf 26939175854089) (lf 26939175854089)) (node (lf 516143) (lf 801715503818375176) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 120959433146436) (lf 7449731119) (lf 7449731119)) (lf 119859854393360)) (node (node (lf 14698127515) (lf 6862972507520915324956) (lf 14698127515) (lf 14698127515)) (node (lf 102158438020455122562727954) (lf 972854491231846412) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 1711438235534573676) (lf 1134999476013858856)) (node (node (lf 57727112241189) (lf 7822239236948668891180) (lf 57727112241189) (lf 57727112241189)) (node (lf 16711885013) (lf 8117459186528457113620) (lf 16711885013) (lf 16711885013)) (lf 3227941) (lf 117658683621454))) (node (node (node (lf 13745036271623) (lf 1116987273641295888) (lf 13745036271623) (lf 13745036271623)) (node (lf 3422855189) (lf 1117009263874408532) (lf 3422855189) (lf 3422855189)) (node (lf 16577798375) (lf 990889780730806320) (lf 16577798375) (lf 16577798375)) (lf 3457393)) (node (node (lf 12013723795) (lf 1135001672419213336) (lf 12013723795) (lf 12013723795)) (node (lf 5839118407) (lf 801715503818473480) (lf 5839118407) (lf 5839118407)) (node (lf 16577880275) (lf 129755928952906) (lf 16577880275) (lf 16577880275)) (lf 116561319460888)) (node (node (lf 14832345237) (lf 9150539909450900865052) (lf 14832345237) (lf 14832345237)) (node (lf 51132995625029) (lf 990868890009862156) (lf 51132995625029) (lf 51132995625029)) (lf 974943) (lf 94565516541987)) (node (node (lf 90068884478223274941366282) (lf 963864885774172204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1810525) (lf 801731996492808228) (lf 1810525) (lf 1810525)) (lf 3522863) (lf 116561319690324)))) (node (node (node (node (lf 1204357) (lf 138546787516451) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 954858784151945262) (lf 59926403915789) (lf 59926403915789)) (node (lf 16980353237) (lf 990889780730806308) (lf 16980353237) (lf 16980353237)) (lf 3350935)) (node (node (lf 5033385995) (lf 1116994970222805008) (lf 5033385995) (lf 5033385995)) (node (lf 2039977) (lf 14093639762) (lf 2039977) (lf 2039977)) (node (lf 136355080077480) (lf 1062977062656868400) (lf 136355080077480) (lf 136355080077480)) (lf 3506557)) (node (node (lf 954848892909928580) (lf 7516831768) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1477229060987322376) (lf 7969885227341442498568) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 9150697582724241866934) (lf 107212853329948)) (node (node (lf 2214797329) (lf 7822203205952626606120) (lf 2214797329) (lf 2214797329)) (node (lf 65426780905495) (lf 765693303332306964) (lf 65426780905495) (lf 65426780905495)) (lf 3326221) (lf 878304194132918326))) (node (node (node (lf 2483101701) (lf 138546786795536) (lf 2483101701) (lf 2483101701)) (node (lf 131403384938639) (lf 954863184077553718) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925351) (lf 14093533220) (lf 1925351) (lf 1925351)) (lf 3359055)) (node (node (lf 11610988683) (lf 1135043453861691408) (lf 11610988683) (lf 11610988683)) (node (lf 1532077) (lf 6124985639985762959368) (lf 1532077) (lf 1532077)) (node (lf 13429788193594314407980) (lf 7969885260326791331908) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 94568939094032)) (node (node (lf 84628054144109948558278664) (lf 7822176177757792567324) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1941725) (lf 8707908112678497615880) (lf 1941725) (lf 1941725)) (lf 8255135803) (lf 819747502097350696)) (node (node (lf 100617059377319) (lf 9150548923247225389096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777753) (lf 990873288056373268) (lf 1777753) (lf 1777753)) (lf 3391773) (lf 954870335869190202))) (node (node (node (lf 4764803079) (lf 963862685005709328) (lf 4764803079) (lf 4764803079)) (node (lf 11216124826914795126824) (lf 963886874261880910) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 7315693605) (lf 801734195516145706) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 10035172900632860393480) (lf 92366493253656) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 614467) (lf 1044909887320260616) (lf 614467) (lf 614467)) (node (lf 62129856946281) (lf 8560199086184591867974) (lf 62129856946281) (lf 62129856946281)) (lf 136352529055760)) (node (node (lf 8043618171440365453450) (lf 783712104586002460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 133605361361107) (lf 7231871351402665394188) (lf 133605361361107) (lf 133605361361107)) (lf 1711438235534458972) (lf 819749701120606252)) (node (node (lf 26940786647049) (lf 9150404810258172526636) (lf 26940786647049) (lf 26940786647049)) (node (lf 50033349713947) (lf 8117513229723985657876) (lf 50033349713947) (lf 50033349713947)) (lf 3211559) (lf 10939662414))) (node (node (node (lf 22541666230281) (lf 954858784151683088) (lf 22541666230281) (lf 22541666230281)) (node (lf 20669825044) (lf 1135024762163953750) (lf 20669825044) (lf 20669825044)) (node (lf 16040911015) (lf 891820483057057840) (lf 16040911015) (lf 16040911015)) (lf 3252619)) (node (node (lf 14161436819) (lf 95665028186136) (lf 14161436819) (lf 14161436819)) (node (lf 47834057990151) (lf 990866690986606600) (lf 47834057990151) (lf 47834057990151)) (node (lf 16309182643) (lf 127557442535506) (lf 16309182643) (lf 16309182643)) (lf 10939662360)) (node (node (lf 270351) (lf 9150566931048665137180) (lf 270351) (lf 270351)) (node (lf 51133264076821) (lf 8560090967907697573900) (lf 51133264076821) (lf 51133264076821)) (lf 2023663) (lf 1116987276527599660)) (node (node (lf 129205167055019) (lf 1116987273641852972) (lf 129205167055019) (lf 129205167055019)) (node (lf 68725718556701) (lf 11140382756) (lf 68725718556701) (lf 68725718556701)) (lf 3309873) (lf 981902377450422358)))) (node (node (node (node (lf 1204359) (lf 85763786211344) (lf 1204359) (lf 1204359)) (node (lf 15906218125) (lf 9150539919346505515054) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 972885277557686308) (lf 778319) (lf 778319)) (lf 3293509)) (node (node (lf 11476770955) (lf 136347495546896) (lf 11476770955) (lf 11476770955)) (node (lf 11585104751532957909034) (lf 15570108511) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16040960235) (lf 107764085456946) (lf 16040960235) (lf 16040960235)) (lf 3408255)) (node (node (lf 5838675991) (lf 116555749425176) (lf 5838675991) (lf 5838675991)) (node (lf 12175256455500754599946) (lf 108860778528776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1693423836756623448) (lf 963877533110681628)) (node (node (lf 352291) (lf 9297942731852075089960) (lf 352291) (lf 352291)) (node (lf 119311441748167) (lf 909808493555646484) (lf 119311441748167) (lf 119311441748167)) (lf 3457297) (lf 954870335600754742))) (node (node (node (lf 4630618117) (lf 819740897712504848) (lf 4630618117) (lf 4630618117)) (node (lf 130853629116558) (lf 981884781841825846) (lf 130853629116558) (lf 130853629116558)) (node (lf 1990891) (lf 14764703780) (lf 1990891) (lf 1990891)) (lf 3539279)) (node (node (lf 1171471) (lf 819740897712504856) (lf 1171471) (lf 1171471)) (node (lf 16980074653) (lf 7748299118475156291592) (lf 16980074653) (lf 16980074653)) (node (lf 15906726061) (lf 108864805060676) (lf 15906726061) (lf 15906726061)) (lf 102265520603152)) (node (node (lf 10330573015638421438472) (lf 6715389547731715719196) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1062970471896088716) (lf 666609713886167052) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16980598971) (lf 107213658636328)) (node (node (lf 127005875364007) (lf 6715398563727063498796) (lf 127005875364007) (lf 127005875364007)) (node (lf 66526426882073) (lf 97866467393556) (lf 66526426882073) (lf 66526426882073)) (lf 3522845) (lf 102265521045562))) (node (node (node (lf 11208302727) (lf 783720896249823248) (lf 11208302727) (lf 11208302727)) (node (lf 3691405331) (lf 1117010363385823310) (lf 3691405331) (lf 3691405331)) (node (lf 15906676933) (lf 8560172049193664806954) (lf 15906676933) (lf 15906676933)) (lf 3211625)) (node (node (lf 1204243) (lf 819749693805658136) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 8560036922513145774088) (lf 1663171) (lf 1663171)) (node (lf 13577380161132323242088) (lf 8707836089169320017990) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107212852920344)) (node (node (lf 10477894764999764770828) (lf 819740901605031964) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 8929206034056162730178) (lf 7305676342096147333132) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1056891) (lf 94568939372588)) (node (node (lf 10920940892388331913224) (lf 9150422824656682041388) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 120410684874907) (lf 8707836061681529323540) (lf 120410684874907) (lf 120410684874907)) (lf 3506473) (lf 138549404860494))) (node (node (node (lf 79790579942186610048679940) (lf 1116988373152940048) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11437260579116744491030) (lf 9396019212) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076870068535266164902) (lf 13153894448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633)) (node (node (lf 46731190542357) (lf 954863182198259736) (lf 46731190542357) (lf 46731190542357)) (node (lf 126457193447558) (lf 8560090965708674318344) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147447) (lf 127558113624156) (lf 8121147447) (lf 8121147447)) (lf 138549404860440)) (node (node (lf 778267) (lf 6715389554328785485864) (lf 778267) (lf 778267)) (node (lf 121510330785941) (lf 107761535320076) (lf 121510330785941) (lf 121510330785941)) (lf 8658034801) (lf 819750800632234030)) (node (node (lf 8633913990596238000266) (lf 7822239238048180518958) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1810651) (lf 1044928579017981988) (lf 1810651) (lf 1810651)) (lf 3506485) (lf 1117010368419266646)))) (node (node (node (node (lf 1335435) (lf 100059182202896) (lf 1335435) (lf 1335435)) (node (lf 61026184060971) (lf 981880383795314734) (lf 61026184060971) (lf 61026184060971)) (node (lf 876647) (lf 13153894436) (lf 876647) (lf 876647)) (lf 3457353)) (node (node (lf 13624500363) (lf 1135023662652096528) (lf 13624500363) (lf 13624500363)) (node (lf 12550824091) (lf 6272523563778688778248) (lf 12550824091) (lf 12550824091)) (node (lf 16040943787) (lf 115460666966066) (lf 16040943787) (lf 16040943787)) (lf 3539327)) (node (node (lf 14429642899) (lf 1117010363385823256) (lf 14429642899) (lf 14429642899)) (node (lf 1053962173196812426) (lf 8117513223126915891208) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 136905775456473) (lf 107212853608476)) (node (node (lf 3020234789) (lf 837761897184313384) (lf 3020234789) (lf 3020234789)) (node (lf 119311441649815) (lf 1062930883167944724) (lf 119311441649815) (lf 119311441649815)) (lf 3375385) (lf 100066497790006))) (node (node (node (lf 9463472261) (lf 1116978477548142608) (lf 9463472261) (lf 9463472261)) (node (lf 26941189333009) (lf 954865383100809274) (lf 26941189333009) (lf 26941189333009)) (node (lf 1990819) (lf 7231889380094826070054) (lf 1990819) (lf 1990819)) (lf 3424599)) (node (node (lf 11745222795) (lf 1116978477548142616) (lf 11745222795) (lf 11745222795)) (node (lf 16979959965) (lf 81372987424776) (lf 16979959965) (lf 16979959965)) (node (lf 1135037413930598572) (lf 8560262135479863541828) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 116561319460880)) (node (node (lf 6107389979) (lf 774704905331245084) (lf 6107389979) (lf 6107389979)) (node (lf 12322920488879339913230) (lf 76969035464716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 9298289549712696230074) (lf 981891932425502760)) (node (node (lf 8486322024707295297670) (lf 8043564137036567134252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8120901657) (lf 8560172037099036901396) (lf 8120901657) (lf 8120901657)) (lf 3490079) (lf 1135009371618508858))) (node (node (node (lf 11208417415) (lf 954857684640038928) (lf 11208417415) (lf 11208417415)) (node (lf 1089973376620322978) (lf 963886876006727764) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7986798663) (lf 115460130095146) (lf 7986798663) (lf 7986798663)) (lf 3285391)) (node (node (lf 10134659219) (lf 963864884028997656) (lf 10134659219) (lf 10134659219)) (node (lf 15369674949) (lf 7231889363602151653384) (lf 15369674949) (lf 15369674949)) (node (lf 13577380161132323209264) (lf 8707908146763358076998) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 107214597963800)) (node (node (lf 86322065875085) (lf 954848888547295260) (lf 86322065875085) (lf 86322065875085)) (node (lf 1744981) (lf 801717702841729036) (lf 1744981) (lf 1744981)) (lf 1007735) (lf 963864889196724268)) (node (node (lf 15637749897) (lf 7896161321232462676012) (lf 15637749897) (lf 15637749897)) (node (lf 990912328639266970) (lf 8707908119275567382548) (lf 990912328639266970) (lf 990912328639266970)) (lf 3359023) (lf 981901280086278228))) (node (node (node (lf 92368171745412) (lf 954863182198259728) (lf 92368171745412) (lf 92368171745412)) (node (lf 12282388631) (lf 11409285162) (lf 12282388631) (lf 12282388631)) (node (lf 7584161833) (lf 13288128560) (lf 7584161833) (lf 7584161833)) (lf 3539321)) (node (node (lf 5704491029) (lf 1135007169977434136) (lf 5704491029) (lf 5704491029)) (node (lf 4765294601) (lf 7748515291257270468616) (lf 4765294601) (lf 4765294601)) (lf 16712130791) (lf 774708756574732316)) (node (node (lf 778255) (lf 7895981175048344272936) (lf 778255) (lf 778255)) (node (lf 119311307415701) (lf 8560199054298754662412) (lf 119311307415701) (lf 119311307415701)) (lf 3227907) (lf 954870335063883822)) (node (node (lf 26941055131661) (lf 9150404811357684154414) (lf 26941055131661) (lf 26941055131661)) (node (lf 16980353243) (lf 107756703318052) (lf 16980353243) (lf 16980353243)) (lf 3424567) (lf 119859854573658))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136350381572208) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 837765195719196718) (lf 26941055082509) (lf 26941055082509)) (node (lf 2072797) (lf 127550328537124) (lf 2072797) (lf 2072797)) (lf 3440955)) (node (node (lf 1812045835) (lf 1135007169977434128) (lf 1812045835) (lf 1812045835)) (node (lf 1499305) (lf 13154115652) (lf 1499305) (lf 1499305)) (node (lf 128108541542568) (lf 14496235568) (lf 128108541542568) (lf 128108541542568)) (lf 3416479)) (node (node (lf 954848892909928580) (lf 1116994970222805016) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5973254153) (lf 107761266884616) (lf 5973254153) (lf 5973254153)) (lf 16577781975) (lf 837759151358033948)) (node (node (lf 10335993998) (lf 6715398561528040243240) (lf 10335993998) (lf 10335993998)) (node (lf 990909030104334484) (lf 127552744914956) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178765) (lf 1135002774548742190))) (node (node (node (lf 1089541) (lf 119852807421968) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 954863182198456374) (lf 96218744414351) (lf 96218744414351)) (node (lf 1990885) (lf 1044946171204288548) (lf 1990885) (lf 1990885)) (lf 3260747)) (node (node (lf 9887652997286160605194) (lf 1117012562409111568) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816351084699) (lf 8707493781512778776584) (lf 102816351084699) (lf 102816351084699)) (node (lf 68727060930661) (lf 129754318340146) (lf 68727060930661) (lf 68727060930661)) (lf 107212852920336)) (node (node (lf 48929945346057) (lf 138546787516440) (lf 48929945346057) (lf 48929945346057)) (node (lf 1810629) (lf 118756383326216) (lf 1810629) (lf 1810629)) (lf 2056315) (lf 774711505823563816)) (node (node (lf 88858040197222780681601030) (lf 9150539916047970631720) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1108004270019068054) (lf 801722100888240148) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3522841) (lf 102265520767034))) (node (node (node (lf 13221666949) (lf 837761893560287248) (lf 13221666949) (lf 13221666949)) (node (lf 62125695672337) (lf 9150566947541339553850) (lf 62125695672337) (lf 62125695672337)) (node (lf 7047258181) (lf 107763280150566) (lf 7047258181) (lf 7047258181)) (lf 3391835)) (node (node (lf 26939175837705) (lf 92364211552280) (lf 26939175837705) (lf 26939175837705)) (node (lf 1597507) (lf 882780298319003656) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 8707908145663846449220) (lf 16040943791) (lf 16040943791)) (lf 10939662352)) (node (node (lf 14698111123) (lf 7822203199355556839452) (lf 14698111123) (lf 14698111123)) (node (lf 120410953392339) (lf 1044912086343516172) (lf 120410953392339) (lf 120410953392339)) (lf 1711438235534573660) (lf 1135014319756378152)) (node (node (lf 26940786663433) (lf 7896026213243641315372) (lf 26940786663433) (lf 26940786663433)) (node (lf 136354006221012) (lf 108861583835156) (lf 136354006221012) (lf 136354006221012)) (lf 3309861) (lf 117660831105102))) (node (node (node (lf 1140924423) (lf 1135001672419213328) (lf 1140924423) (lf 1140924423)) (node (lf 169328146415636) (lf 1135023662652325972) (lf 169328146415636) (lf 169328146415636)) (node (lf 15638257863) (lf 1044932977064558640) (lf 15638257863) (lf 15638257863)) (lf 3482023)) (node (node (lf 14161207443) (lf 819750793317302296) (lf 14161207443) (lf 14161207443)) (node (lf 6912860231) (lf 882780298319101960) (lf 6912860231) (lf 6912860231)) (node (lf 16577880243) (lf 118761349382226) (lf 16577880243) (lf 16577880243)) (lf 117658683621400)) (node (node (lf 14832345229) (lf 9298113862040845713436) (lf 14832345229) (lf 14832345229)) (node (lf 51132995624981) (lf 1044912086343614476) (lf 51132995624981) (lf 51132995624981)) (lf 115457138689183988937637950) (lf 94568939651116)) (node (node (lf 102816082665643) (lf 9150548925446248644652) (lf 102816082665643) (lf 102816082665643)) (node (lf 68725718605909) (lf 882796790993436708) (lf 68725718605909) (lf 68725718605909)) (lf 3178801) (lf 1117009268907638868)))) (node (node (node (node (lf 1335429) (lf 138549404860528) (lf 1335429) (lf 1335429)) (node (lf 11611234445) (lf 1116988373153202222) (lf 11611234445) (lf 11611234445)) (node (lf 14832803997) (lf 11945787428) (lf 14832803997) (lf 14832803997)) (lf 3547567)) (node (node (lf 5033517067) (lf 1135009369000722448) (lf 5033517067) (lf 5033517067)) (node (lf 16644489384) (lf 14496292952) (lf 16644489384) (lf 16644489384)) (node (lf 7315742795) (lf 15570108464) (lf 7315742795) (lf 7315742795)) (lf 3539325)) (node (node (lf 116558702747780) (lf 136347495546904) (lf 116558702747780) (lf 116558702747780)) (node (lf 1477237858288320520) (lf 8117459179931387346952) (lf 1477237858288320520) (lf 1477237858288320520)) (lf 2039929) (lf 954852741669879836)) (node (node (lf 1335331) (lf 7895990182247599030312) (lf 1335331) (lf 1335331)) (node (lf 103366625961301253300994070) (lf 81367081975828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3375377) (lf 100066497511478))) (node (node (node (lf 4630585349) (lf 756690501989793808) (lf 4630585349) (lf 4630585349)) (node (lf 96218677297294) (lf 9150539923744552026166) (lf 96218677297294) (lf 96218677297294)) (node (lf 1990887) (lf 1044953867785797668) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 10537246853) (lf 756690501989793816) (lf 10537246853) (lf 10537246853)) (node (lf 1532061) (lf 666607514862911496) (lf 1532061) (lf 1532061)) (node (lf 13429788191944845590572) (lf 8117459212916736180292) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 107213926793232)) (node (node (lf 10330573015638421454868) (lf 756690506821730332) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1810573) (lf 127552476479496) (lf 1810573) (lf 1810573)) (lf 16980599027) (lf 837761900606865448)) (node (node (lf 96218610196615) (lf 1116985074618597416) (lf 96218610196615) (lf 96218610196615)) (node (lf 5973401685) (lf 1044916484390125588) (lf 5973401685) (lf 5973401685)) (lf 3440925) (lf 963872585778118714))) (node (node (node (lf 4765048839) (lf 92366493253648) (lf 4765048839) (lf 4765048839)) (node (lf 11216124826914795094032) (lf 116555749425230) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6778560549) (lf 1062942977795948586) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 10035244966473436872716) (lf 1116985074618007576) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 680003) (lf 1062924286098178056) (lf 680003) (lf 680003)) (node (lf 62129856946225) (lf 8117513257211776352326) (lf 62129856946225) (lf 62129856946225)) (lf 138549404860432)) (node (node (lf 1286173) (lf 9150368772665060474908) (lf 1286173) (lf 1286173)) (node (lf 120410819158163) (lf 8707610877302113878028) (lf 120410819158163) (lf 120410819158163)) (lf 16980599021) (lf 878301994438541356)) (node (node (lf 57727649128485) (lf 9297978762848117375020) (lf 57727649128485) (lf 57727649128485)) (node (lf 104576584825608357357961242) (lf 115458653700116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227943) (lf 13087146062))) (node (node (node (lf 1677860873) (lf 963865983540641808) (lf 1677860873) (lf 1677860873)) (node (lf 1499191) (lf 1135043453861691504) (lf 1499191) (lf 1499191)) (node (lf 16577781959) (lf 972885277557686320) (lf 16577781959) (lf 16577781959)) (lf 3309943)) (node (node (lf 7748434236364146507923) (lf 1116988373152940056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217821735768159698950) (lf 1044909887320358920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126035163082014898) (lf 120960775323736) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 13087146008)) (node (node (lf 778273) (lf 1116978477548830748) (lf 778273) (lf 778273)) (node (lf 48933972254741) (lf 97865930522636) (lf 48933972254741) (lf 48933972254741)) (lf 16779231470) (lf 1116999921515298860)) (node (node (lf 6862972516324592599178) (lf 1135001672419770412) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1567303803656110108) (lf 93461709930532) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3375413) (lf 981902379597906006)))) (node (node (node (node (lf 1335431) (lf 92361661284368) (lf 1335431) (lf 1335431)) (node (lf 129753983303820) (lf 9298113871936450363438) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810649) (lf 990899676335603748) (lf 1810649) (lf 1810649)) (lf 3342661)) (node (node (lf 11476787339) (lf 138546787237904) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957909018) (lf 15838576735) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846266603) (lf 108863597101106) (lf 16846266603) (lf 16846266603)) (lf 3441023)) (node (node (lf 3691175955) (lf 1117009263874179096) (lf 3691175955) (lf 3691175955)) (node (lf 12175328513094792527882) (lf 8560199052099731406856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 1693419988264484952) (lf 981874339434151964)) (node (node (lf 1368227) (lf 7822239234749645635624) (lf 1368227) (lf 1368227)) (node (lf 135804250415315) (lf 945837291111481364) (lf 135804250415315) (lf 135804250415315)) (lf 3490065) (lf 963877534855512118))) (node (node (node (lf 2483200005) (lf 837755296490422288) (lf 2483200005) (lf 2483200005)) (node (lf 26941189365801) (lf 1116992771199991862) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925315) (lf 1062977062656868388) (lf 1925315) (lf 1925315)) (lf 3162451)) (node (node (lf 3154255887) (lf 837755296490422296) (lf 3154255887) (lf 3154255887)) (node (lf 1417373) (lf 7969660047360073564168) (lf 1417373) (lf 1417373)) (node (lf 16980484325) (lf 8560199085085080240196) (lf 16980484325) (lf 16980484325)) (lf 107214866432016)) (node (node (lf 1269787) (lf 774704903049543708) (lf 1269787) (lf 1269787)) (node (lf 61028197556295) (lf 8559955859918876213260) (lf 61028197556295) (lf 61028197556295)) (lf 16846315739) (lf 954870334661230632)) (node (node (lf 6715398561535624495238) (lf 6862972516317008347180) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8120901717) (lf 7305793440084505690132) (lf 8120901717) (lf 8120901717)) (lf 3359007) (lf 107214866874426))) (node (node (node (lf 13355786375) (lf 819749693805658128) (lf 13355786375) (lf 13355786375)) (node (lf 7718002739) (lf 1117012562409111630) (lf 7718002739) (lf 7718002739)) (node (lf 129757943210180) (lf 8560181056392919564330) (lf 129757943210180) (lf 129757943210180)) (lf 3178861)) (node (node (lf 1812111379) (lf 837764092583575576) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 8707610875103090622472) (lf 1728707) (lf 1728707)) (node (lf 111225898279995991999184944) (lf 118760544075846) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 94568939094040)) (node (node (lf 10478164982626875818004) (lf 9150404801462079504412) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8929188018558074372242) (lf 8560054939110678544396) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1056887) (lf 107213927071788)) (node (node (lf 11342766217) (lf 954857684640317484) (lf 11342766217) (lf 11342766217)) (node (lf 138003407855771) (lf 118757188632596) (lf 138003407855771) (lf 138003407855771)) (lf 3162411) (lf 138551552344142))) (node (node (node (lf 92368171745412) (lf 1135002771930857488) (lf 92368171745412) (lf 92368171745412)) (node (lf 11437512784544503578646) (lf 516132) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1908841) (lf 972886377069330480) (lf 1908841) (lf 1908841)) (lf 3449251)) (node (node (lf 1677893637) (lf 963870381587218456) (lf 1677893637) (lf 1677893637)) (node (lf 1035945575395639430) (lf 97865662087176) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986667575) (lf 129757136912476) (lf 7986667575) (lf 7986667575)) (lf 138551552344088)) (node (node (lf 188431) (lf 6862963506918730334248) (lf 188431) (lf 188431)) (node (lf 117112149942421) (lf 8560181039900245147660) (lf 117112149942421) (lf 117112149942421)) (lf 3162371) (lf 837765199141748782)) (node (node (lf 8633913991695749628042) (lf 7896026214343152943150) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16980353243) (lf 1062942977795899428) (lf 16980353243) (lf 16980353243)) (lf 3522869) (lf 1135024764781297750)))) (node (node (node (node (lf 1597579) (lf 102258473893904) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 1116988373153480750) (lf 25841409253391) (lf 25841409253391)) (node (lf 942183) (lf 972886377069330468) (lf 942183) (lf 942183)) (lf 3490121)) (node (node (lf 1155085) (lf 117655261069328) (lf 1155085) (lf 1155085)) (node (lf 16845856947) (lf 630578717843881992) (lf 16845856947) (lf 16845856947)) (node (lf 16846250187) (lf 118759201898546) (lf 16846250187) (lf 16846250187)) (lf 10939662403)) (node (node (lf 12282159239) (lf 1135024762163740696) (lf 12282159239) (lf 12282159239)) (node (lf 1663173) (lf 8560235080896750436360) (lf 1663173) (lf 1663173)) (lf 16712130793) (lf 1116982328255512604)) (node (node (lf 2751766533) (lf 954855485617061928) (lf 2751766533) (lf 2751766533)) (node (lf 135804250415255) (lf 9932406804) (lf 135804250415255) (lf 135804250415255)) (lf 3408153) (lf 107214598438966))) (node (node (node (lf 10000343173) (lf 1134992876326060048) (lf 10000343173) (lf 10000343173)) (node (lf 62125695688745) (lf 9150539925943575281722) (lf 62125695688745) (lf 62125695688745)) (node (lf 1597603) (lf 1044926379994775590) (lf 1597603) (lf 1597603)) (lf 3473751)) (node (node (lf 11745222791) (lf 1134992876326060056) (lf 11745222791) (lf 11745222791)) (node (lf 138550948757660) (lf 747672307484622856) (lf 138550948757660) (lf 138550948757660)) (node (lf 1957999) (lf 8707836088069808390212) (lf 1957999) (lf 1957999)) (lf 117658683621392)) (node (node (lf 85232590957988797898440714) (lf 9150359765465805717532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1728595) (lf 882782497342259212) (lf 1728595) (lf 1728595)) (lf 2072701) (lf 107213658914856)) (node (node (lf 1384489) (lf 783720900679024684) (lf 1384489) (lf 1384489)) (node (lf 14564384981) (lf 107762072190996) (lf 14564384981) (lf 14564384981)) (lf 3522847) (lf 1135014320964337722))) (node (node (node (lf 13355901063) (lf 963864884028997648) (lf 13355901063) (lf 13355901063)) (node (lf 1089971177395601554) (lf 9150548947436481200212) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7986798631) (lf 120957688315946) (lf 7986798631) (lf 7986798631)) (lf 3375473)) (node (node (lf 10403094675) (lf 981879282806915096) (lf 10403094675) (lf 10403094675)) (node (lf 14295801989) (lf 7305676339897124077576) (lf 14295801989) (lf 14295801989)) (node (lf 13577380161132188991536) (lf 127556637229126) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 102265520603160)) (node (node (lf 10537361557) (lf 85769423798300) (lf 10537361557) (lf 10537361557)) (node (lf 51133264076883) (lf 882782497342357516) (lf 51133264076883) (lf 51133264076883)) (lf 1007727) (lf 963877534184423468)) (node (node (lf 127554691580040) (lf 954857686519414828) (lf 127554691580040) (lf 127554691580040)) (node (lf 1126020867820241050) (lf 127553281785876) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3408175) (lf 116555749425187))) (node (node (node (lf 11275411590) (lf 963870381587218448) (lf 11275411590) (lf 11275411590)) (node (lf 16577388723) (lf 120952453586992) (lf 16577388723) (lf 16577388723)) (node (lf 8121032745) (lf 13556596784) (lf 8121032745) (lf 8121032745)) (lf 3187075)) (node (node (lf 83418980732527781374738436) (lf 102259816349720) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7047159879) (lf 7969876220142187741192) (lf 7047159879) (lf 7047159879)) (lf 16712130775) (lf 878296495806578716)) (node (node (lf 86441664369572614215221262) (lf 8043555127638289121320) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 121510330671253) (lf 8707836057283482812428) (lf 121510330671253) (lf 121510330671253)) (lf 3318163) (lf 963865988708352046)) (node (node (lf 59926672416811) (lf 9297978763947629002798) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832853149) (lf 111055640854564) (lf 14832853149) (lf 14832853149)) (lf 3506487) (lf 1117012567442522202))))))
set_option maxRecDepth 524288 in
private def p22259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12ba5c9c52b0c9a130c0f1865f0bba180c5c982229a9b052c29d83e089bf03d40ab41e18532078411944d989be156426c4d4189820b9419e4d3d82ae34562d6859e861f0b941874b9382e60a6234ec69100f51a6e09d852906820f3a34cc4c105ca034419e862d0b1d1a5e068866b09b916c62ca85b08d2b350c2a441cb8396301a349c37b02111a460288053030d1a1e0bf85be8d0b033c26d866b8b3219aa340c0b901a119fe30182968cef03b427682608cdb168409945db832a176a139c19304e5199e0cb8d5a8c9f0ed468a464d8ae635020d2c23f034918ce2088b928c1f0b246a64317892634f2111c2c5044507960ca81e484f30b0c13c41ab832606aa0d4c1930351069e0c981a6859b0b3418b4275858609d214ac2c105290b6e16482da86870b3c1a142ef85960bba19dc415067516de30785b68c03183c30045f78c1e17da2f2c60f0bc9169e30785a68b33183c2cc417f8c9e05fa2d9c64f0b65187e32786328b2f193c2cb460d8c9e187a2d2c64f0b49172630685c88b1b18342c6464b8c9a192a2c5c64d0b15199633386648c63199c318461d8cce18722f0c6670bc1174e33385d28be719dc2f9463d8cee18f232ec6870d09191e34386468c0b1a1c30245f18d0e17c22ddc6930b7515f6349857c8c8b1a4c32246398d2618e2316c6930c59180e34986028bf31a4c2fc46498cba192209fc66d027d17ae33685ea8b1319b42c445e98d0217a2210c67f084115de33f85768c6f19fc31b45678d32159a337c69d0acd194634a85668b7f1a6c2b345bd8d2e159a2ddc6910acd13e633784f888431944210417f8b7a05fa2dbc5bf02fd16a62dd817e8afb16dc0bf413f8b5204fa003c57d000d15e62bc80068aef15dc003429385820a4a14bc2c1052d0a661608298879f10441e7439188260e421c7c413071d0e4e20983928673105419c433d882a0cf218ac2cd06290c66166831886270b341894345859e0d12170c2d105c1306e2298c1a9a6b11cc69a4d3989da34e2692c0571a4934ce1608d329a07114c68141ef833207ba0f9c19903e507c60cc81f0863b0b5418e4c4f8336313a1aac2d706a906ee0cb81ba837b065c0de41f5833207d2601c0971805096e0cd825a84bf066c12f435b85ae0d6a0dbc197036d098e0cd826284bb066c12e4261833609820fbc19903ed0bde16982f685eb0b4c17a42f185a60bc2179c2d305e50d6616b83589abf0b4c6b54d598332356221fc43f1abd34b60cd8d2c895b065c25645a18cee1682065c18b0146032c0b981549ae7038c0864d7180da2bc26b7c22f017e01da2dcc5b902fd190632786408bfb19dc2fe4d6d8ade08b40c34d6b80c211cc17b4d69817e02f40124d67886200640dc435785ae0d5a60bc451091116d630785b4972704f42968341079d16162c28c1317260d9c60b42e180820b8233ac6770ce9359602a803f00ed0d8e5df8cc106c632ea675cbdb198a0da46754d638ad2154a1abc4ed01da0d5a6b0c7430de601b43664d5f886200640dd465380aa01da2edc491011210840f286530c1a176a6aec011003201da6adc46d00aa06ea236c47108da15ba5ccc2d701c60d5a2c2c585172e0d945cc458586e20da4615458185ae0d5a270c64d0b09117e169846705e909ce22f84e104e610840d585810ca53566251809d03e9355e2b8854699a708c465ec4c9098e1102656ccd3197a0c0c6564cd386120bf46694d55914e20f41f588ac9aa72b5c57881c9165935462b985469a9f00d46a6c44b05b5185632686148b3719342cd4d4b885a10bc29e4d49884a109c29e422588e608926a3c0fd02ad351626182c5048202dc1114d438d0a1a1c3304d41898612a426d4c1b88a2306a69fc51f0add34f604781e49a7730742268cca9a7303b41ad4277858609da69bc2d300b60bda69ac27b0449177634985dc8b5b1a1c2d64cfd8a6214bc22041b9832e06e2112c19719f9069626181a504490d3629b834d07bd34ce296813d052d34c620284189a5f14ec2b74d2d89da03b412f45838b861a042c14d2b8cb21712694c6390d261672693c1d103413496214842305e9348e26884aa9a43010403c4d1f891e12aa68ec05300a2346e15081868c27184c32cc66d0cb1188e311867f0b813466009800b00f1345e2858123074d161e311867f0b0d345608a84f30266344e28c8d118b4a193c33d410f8586044c27a82790a3217e434986708213043c00681089a1f343c1048207154d343e54d820b159d020604a80b280ff0204004807e896314742b744ad88d20764140805d0375106e258841b0959343668481049a17123c2574d0981be03740c345d1866231ca2c0c5810ba1341e2b384dd0d221a4c32f4d058cfe188a2ebc67f0bad1956059801b020915ee2bd86548c3315ec30c45cd8d021732314c453183915fe2bf86289a070df468045cb8cfe172a680c2d105c1176633685d899ff038c1b9810c8b2b199c2ca411f823a0484012411b823e046c0124cfd80c206ea627c0e104bd032e05180ca96a72d645a9820d189d2d66104820703f62d62604cb3d181208145f74c03832e089c0f74b459862300c1058b4499f730ec605820b16952cce106820916d52c3617d8309060a2c320d0c19103412a6602c805d030d00ae0158a99005200b45994a9980562aac0198a98805700ac01880371535) (ReplayFast.packedGroup 6 0x10ac3d087b9097a094c634438f85ae0b541ee4149881e02bc34e8ac2823735a40c3811b050205242b5823481df103c0a280af0eda1dbc1248241130627041438da1071e04041a783dd07be03bc6ac856b030a08ca1c7cd69030e0e3c2b584c7029200940fa805d045d0e3e11982351ab206bc1ee834702490ce60f18d4510120a620f0c4f704ed05ee0bd896f107a07841c78419075a259445e8339031a03ec03785f50b4a04d21c7c1e107ca0fd44b685291aa21a242f9833992ca22f408480fb176609ac1248247126224fc14382ad12ae094c4ad41e1880210644b083ad077e02e445e896b031a248a0bdc53f02f622a40f0889b07da03f419c85db114d0ce62db8189105507862008419112a0eb41df84c1105622840798189022a0b94097859d0b3e180c31686390b5a350419c838f072605cc05d8311067e15740ab88751aaa0f6c2b5853b03c222320bdc17b0841176e1fa810908b916de09d85291b59052618d814907c115fe2ca81510199116e260858f0b2e18b4334862084af00fc03c817d802a04120bdc573031605ec0be83e507da106452883ad082a02e4260845b0d0a1a5c12b445b831609241238257934e278414382ad145e245c51f82c3022601bc09981390ab105f62b9818b02fa05cc05c8a511a8e16cc3468d510a9a14ac2548a3b055a276a0bec17d191605f420b83f50afe0ab4084845b04ae130434289e08aff291c0c5810904ae298c48b813b01e636b212bc0fd176505f6123817d021211744f082ad04ad117607e8bda84af15fc0798bda82fb105c1fa8247021205f415689e104ae238a0bec45b0492062c523857f01e605f422e85b682fb05f451f445d898210542b9818b058204e46d981570b5619142be85bb08ba0f3c08884f1067e0e9a2bfc249120e233c6d984a7850e23ea22dca51121e095e07e817d87722f5a0bdc5730316100420c83ad077e15fc1f58a2b0cda05cc0bb817b02fa02e405b87d1121e283c079806f026616742cf85a30b42180c2d685950cca055406589db055a28ec2958299052e078412b84bf0b7a136c26e845b094e176a336c3eb145615cc0c58a2509821a1433682ad14d21a5c14389828cdb289426083eb0ae6062c34b866c9457062c515817302ee02e406180c5121e03cc0998a339a2a0552515c2470492062c33682ad13b6238c49189e68cdb062c3368a2b14ad18d609986351a8128ae26084150ae6062c09c852b145609bc143845d119e26b42ce806f1ab528ae09c82c1031628ac5198db5052d19b60c58a3b121e2954160813900de045409984130ab115fe0c5857f055a19b4576828714d205cc69e4a69944a130434288e313ce36244e646858ae6062c25480a30d0928960c5890f14aa03cc03781151b2204ba336c18b048e19b44ed88e31502279a2bfca690afe29fc57682871b4231945158a3b120e290c51280b91b13350408a82e509ee35de6c4862e9457062c09c8253146602e4515457f831619b42bf8a3b120e290c540cd4101e604546bb862e8aff09240c582c1027236cc51982871346233c2bf89ac946728cc20a8a2a94d315cc5238a69150229fc57682871b72289451d8a43017213046d38d409b73062c09c8db91a7b05dc05c890f01e601bc69e81329b7304e40c58db314652bb603f8aed1b4701c403788ce94d3062c124866d0b6e28ec52bc9071486248e6a0806f022a04cc31ac5a70c6916de16081390b6e295c4918a690aff350420a857e8cdb062c0bb80b9018a368c487866d0b5d16de20882c11b6e28cc14389a3119e16dc4d64db788220b041298d331b6b182c0bf811302322472519ca2b146623ec2dbcd410aff045427cc5b70c69117620a82c10c0618b42be85bb05320a5c19d833d011e124c12b838d08ba0c642bf84f8948f14ac2948a469b6714ac09c857304a60a5c30186830a8d36c62da81589b5f16cc3054dad82ae36962da8d50901318142ef44218316108415689ed0146296405c880907ca10641d6892501e601bc6c1c1351b060332404c18b101226bc03880cd0b2216b46d2480983160a1c51b8925022603cc037812b1a2a056a210c18b0a7e292415f82c1027207e452c8415017210841f283ed083229941d683bf124a29ac079806f022a201609a85598b4216a2210c4150a5604e41608805101236b453280fd1a8e16bc2d585b30be6180c316868d04da09ac14c854b0a8e113412b84910956156432b833d05ce10826d6c40108320efc4928a6b01e6045434781569b5716d42a34da9808602ca6d3c4f71b1507a60f482329b4b056c07989249b4705cc06181589b43097412d80e90699367e04e81f29b3b044c0994621867a0bfc26e45998b3218826cdc5630725366623e807109b219ac069469788fa01c434b4d97826636466c180d08bcb130c05b86350c5a16642f2865f1a8a3644067465b8b1a196a6cac5030add364e262833a89cf139c2b74223898a088a6c8c20509b5363e02b80789b1b12840fb4d8b8c3e16fa6c4c63d0725361e03780d083c302d40b981e0820703c409640af815e040c0b44d85845e08d426381f49b0716842c94d81848e02dc0f180cf1a8a17742c743e38a760f8a6bfc0f5025d35f61728d7b89ee04641c94d798b5e35de2d0812e9aeb19142d5468f8b5a16e22dac5b50d1d35ae23481b89ab7045409944af9a56)) (q (ReplayFast.packedGroup 6 0x7be04a820f00a2015468e8d8503dd386601f810a881f142c2074e1788c611942b74e1589ea09da709c095012208ca708c1810d223482707c4310852120a706c05f05e5382e0a2835107fe0f7a1a9c015023a0d4a24dc49b063938260ee807e9c0f11ac17a4e058ada04841d48e0380b6061a700c10b02d137fe64b8265178d2596652826517bd160e0e1858300e91ba627382608dcf1b9c3748440917b22f407d8964979b0d041f48bcc84d7094c1354dfd895215cc26d4dfb8172130419e4df9812a07d26fbc56b0aa537d60b18095041e36a26f9c6390ce137c60b18da892db01544b64def84f609726f6c165021137ae07081049bd300cc2248207039e0682693c4491a4d379e22481a09bcb12640fa44f989f20cea6aacd550be9378e24c84bc9bc30f2c06d4ddf81c209826eec5110cea16f21adc43506b5376e00980b29ab700ec6ad4dd9808e0df408542238176088a534c52d14d219b26ebc21b035134e616b8d389bab015c179440b88161062255c48f089612aa6e9c04f0351374630282969b9f08045714dcd8a660f6a6e5c42f037537260e98c0a8b9b022c05242cd8116123c16645798b9a15e251dc50b1475371e019802d154137162f585ce9b8707040d04dc18076113c16d44e3872a0bc206dc0db09c60d126c5cd8b0b7d36fe01e8d8e9b7b119c24946138b9606a2255c2db0c2612aa6adcd5b034136ee22884829b73006c12d4db780ae17926dac03d00f1356e6ad85c69b6708340d04d2b9a5612aa6d7c0550bc936b623484829af307c46bc81ee9b4f04545158da39a2204ba6d0c009002a042a6cec25d04b610bc00a81bc9b3702240524d93894602740fb45838b0606826c5c415017605fa6c4c47300c206f26bcc42d002606f26a9c08b1aa5124e1ca805705ed023e0478493063135c604580a89ab7185416d4d558b4a04ba6a9c5c70b1602a2681c0471a05348e2228d229a7b022405445898b1217122bdc09503dd12062e1857b0b8a1964224820909a212ac20e84809a670e545cc4d15872a323623382f68687138c06d8342990b038c0854c7b808e340263cc2c10a5616ea1a9c42f05ea0d4a634c199032e08c21a9c3530755139e27584e68a9314ac2a441e9804a35a40f44c658176364a5bfc14b0a760f7a5b3c1390a560a5a5a2c50905092bb62008418950313dc08c827894ff0abc6c24a698c0a1942531cc7905fa31c252bc11309ea09e252aca55041a082c6034a5596ce08245a34a47986e32341038b84936711e44d94a43968a290c106820916c5290e642820716fd28fe254854c9477048c1d54a2b89e61452512c113022a271a073c0eb01ce061a4b6c04100f925ae1f5831892c301bc6ce41e1823207824adc09512af12640f9448d82760fa46a343398a5a0ce2245c48b08461232491c11909ee05fc2ff8276836702fc0d98234920f00f405947d182720b040c587d102aa030c06388098b52168409547d18b5e16ac2d0857d018a04aa3dcc22f030a0a123d0c06f02651d0625081f48de303cc0c481568d3b14a42a4466f8b4a17fa0adcd7902b505ee6d78156809301240bd45e5807e01e20a0c69100f104060a0810102d117460af8690809301242e888a911360abc44685e5105519b61298d328bcb14ac2b980fb056e219425485450d1217cc135826d04a60674442828710a1174615785d081df046407745d18092102415b8419075a0f1c2e885e5050e19b412384a90cde322c648832918ea0d941b88c811766038c1ca810b18fa00fc17e8af28cdf245c5178a51031a044c05c806f1b2d19b64f089d511c627340c680fb00de094c09a863584d618862f8859e8bcb050c03f8da315e517464928a6513da29640c680fb017201bc09a859f0b4617c42ca826d01a2081c066442181c2096a207c1230751050e12482471305012669882b7055e0efc02488a910ca223441588a1112a15cc2958115098203bc442828710a201fc122819d00e62b0a077c413058213dc1298277015f180433740499a620efc1d682af056e18842b980ef0c6a0124057818d0236103c507814309820a1c34b8992881f15cc5c985e51486350451d41438ae628244fe8a0f14360b0429584f7082a13046c58d40823702e405b8a0e815f241c5c988ee80930abc15b840f015e060c0a0814302be05846c281970236108414781af03ae0122210c197050e06cc03f8049804a0b7c024414986b60e1a08dc2d705a20e1a057cd31075a0efc31082b70c6a12a415780ef081e14fc057811b051e174412d84210291174620780af002a040403c85d0829305246b480bf086e10a43798079097a01bc5784149830e049400981af1b09046e20780af1a620eb41df8621056e18d425482af01de14fc143807f029219b408d8433032e10e421586f10e82122c25e806d1aa519b603f840f002a04042e8c2f302d20cc419585d115e20bf463d411b895214fc08d8d69148e19b20a4c7431ac206740a4466d895215cc0c38281046a12fc26d86610c8b19742a2463591c6279c4ed818d022a01bc05c863481df0924123898313aa03bc47189db050e27ac0c680b9139a04f46db4621924a29ac52c818d022a01bc17280b9026616742edc62d0c72366c19e45b7846a06bc0d9828e898f35a411a411b871e046c0cc8197087210ac37887411ade12f46b844218872) (q (ReplayFast.packedGroup 6 0x8240fd8c6397c209946318e41194d389e7138655137e07bc72580f31d1330c455e4e27884a0abc6fc8e27041207ec6314e27855e0aec71189770ae614ac744832b1c4d3a2e26885129d1325dc25f828912ea03bc4be83c31cf5389e2458456937f26fc1228e26937f20bc12389288cab264432a898110c608f44df4e8785ea02fc1174e8580c2381a6b7c4791add3a0e50f823911513a064288247135d39e641980f31035017602e81ba98370ec41db8912969339e45a4449b8936382460d4dc59b8a093a73fc91b05ca243273eca21047222aa73dc32f083130de68c803d186e050601e814083df00f432981ee93232644123823b048a210a730c3fd0aa538165238d0f0616290a55fc303168106e603081b883932afc0e48acc8c530174730449b893618a460d4bf78ad615b42568d6c8c53114c3148425084638142298bf70c52108c4c8848b182a0a241128906983739ec24d4bf78c5210942118c1b17ee114c702c1d90996241c60a4c1b848a091c3148bf71836106420384a910a518a62128423099639ec291848b03b238143144d1389ea344c4b04e7b88ae0cac67d4e579cf6395c0ff8bf506062fc25fbc425084639f40ef8e5d1cfe132a5a4cbf703fa2d2273ec423048a08ec1238425108639f44838e5709a207fc2548a5517ea214c1588df89cfb108c6d98e5d1cf939fe1148e7d9cae13440ff8bf49cf72b3c0ff8ac09cf3082c0ff8b3a9c5f15ac7174e5181f60eec5eb4d559cb603ec6aa4b0d822a044c5184aff96462c3457f4a6f83063944117413f80de03de58a8b2f05f62c1a024c04914dd01962b880b9082a063428a867b0ce2169430f817f18f216ec09781330676035c046852901e603dc0328007827e001a73bc14b028a0afa4c8c991109e08dc43949918472090c4c84e75905208e44764e7380be0e7417b4d85853a098268dc5f30b5d241e4838d1b1b0917de2fb867c9ce319d428a4e6f8a5603ba6c2c2f71a6e004c6c24e6d84a6385271ec56b1c79346e1ce8e07002602fc68d4e6b81f62f7c2688be09cb703ec1364d6f895233e224dc49b1cb6018c6b78287051a2384734c9cb13da0ef408984bf1cce04cc098818901f624f44ef82bb055e34c44f789d3077e15c429580ef13c9399e27a859d0b4a17e433d827704a6274c15889ef1ccb15c428a4d6f80fe396a0f7c03d00ee07bc6b74c2f89ea044c3434be9985e07245f44e5b8936238472d88629bb700246ed4e598cea146a723c07308fe2b32720c29b1bf136a64bd824910b930de0b080b28cab390411f824910a9176602186548937176470485d9186e0a1c14681d9084a108c71684cb1c0a15d42298477182a105c6fb8da9066a2b446fb856b097e39640c1822b017a126c1ef8d2d0556397c40c885710b6219c42c8e4709ea1054731cc790ce1397e0638b4a9cb308bc04e8d5914fe126c1508b7f030e0e6472c88191062217c0c480f31b31396603780c711b223741728b409b53114c60a8417064a2b441d6857508a611dc212856b097e36a40c183e111be01bc723885710b6219c4308671058613d420a85290b75237e46c88e511aa237c708c415058613d42948ddc9b5308bc6fc809505420abc6d4818701660024006812507320efc2c288db00de2172702c45f002602fc6c2c05f1a37361468d822e986f122c144852308a610942118c15044a132c483ce0705e2004c05f8e051b0a0a8411745d99cbe06fc72c81d7186e13442128423099634646928c2117d611840278425043206a42e785d9120e2d1c0448bf5045607d422b82a11c22061a483cd19007a241c03c805114fd30de72f828d050e30dc23c8e2c9cb3396421181df1cba395a72fc07f1cbd398614081ba9cbf30ec2688acd1862392a720c841048225ca618c06f1c81305660a8c31158e0be45644c3186020c1c6084c1b983630c45674e5d80c20bd272dc06f15a139662688c389caf30dc6118ace9cab2064729c24111a5307e4da824110ad18a631480ab81562b4260acacb182a0bf460f461b85ca0c3c1c986390c3538862ba8e209ca30a8404c8d849c9f0a840fa4e4d970e031c5974e4b903209244604e4984be097414e80e5030d391e1d6851909ea01bc42b4e4585ca0e4a721c2b104c1390603988408287050c4324e3f88fe260271ec4070aa538ee1818309196538e623c8e3790ca09044e04e2d90ca238c4e689db1c66044c20a82bb056224fc71689d49c6b270c12088669c6701244f8465582c61952718c01b016538be206855282b706240ad4e2d81e61f42715c0fb127138a62c585cc9c4f092441840ab85fa3092053c4f50a3100060558001014d389602b845e9c47261412488669c4313d470fc4d50a3219d43314c31860e30c270dce1b1301371e2fc8dc69c3b015c17a4c238606308a6d9c425084636ca70dc4791305001600280a89b8f19c428a4db3845206e400981f28b0700b42c14da7878a2bb26ccc3b51b4d07a663481e89247104c49145b7817e16da6a7c2491b3112060e78480948f29545234a3f8ae628fa4b0c18d12c111761f6845c9a6703a43744d27806636ca685c03505b51a6e2258d0a8c9b0fa434d4205847619320d2c2c50349022610280889a3b00b4693495b8076371a248c3731a650c5e1648d4e832b065418b42138426256a0f2c3c51a610226044849103c9) (ReplayFast.packedGroup 6 0xa241d68e89048a19847404e8980fe050c6188479165d307e079812e815f040422a8451084e108c0578063183e0a1c1468e371c3a387c0eb8a6f075a38b4348824700f2221444a800d007e05b412f8b7d11420efc44d80fb170a39a617d8bbe9c6f38dc72ec23b048e21d260fc101094a12fc453c3bd0cc311e42ba8dc48c8b307c31fc23b048e21a20d1c67b014d02be080845508a215ac25f81df050e0a340d1863f1c5a08ec1238875110a06bc70388951c3e1054191832d096e22b42d78573114e14a405788a1077e226c1f380f719b60c0c67a40af858613dc0578a808c7f15d4080845103be068c1438455094a12fc0878479077a3974123863f09aa12dc2ae86610c8a221a72ec1df183e215c0d7806f1c0e03da72cc0f3117935de6bb833c9c730ef41dc8a649c4f0ef450f4e1f865a1062321c115188a34a4099463f8aea387a0b6c11305ca13dc1c9863f0c8618c42d38d4102da04ca622c3bd022a311270ccc19039a2c0a708c1131c2937fe0898cdd81e628ca656ca2914620b945be4c4585ca13cc1c94c11996a0c2466f4b8592ca2e6a5becdff184928ce0c48a33025d2d5e0bb833c95ff32b457f410f88f20ef40874b5586120c0c6084b4f9a120492592cb2309a22c925a6c559025d2cb6074818695af34440994a9d9b363112177c46105dd134e099849b9a221452080c49b09a636140804443953a0682080c49b0202134c2218ad6953b1714126c5eb0499237e54e8b5506062d5a221cd8511be077422181bf11be114c4ad81a10b8a17ac2e085cb084a108c2658219049607644838b2d018e2b646cd8b14965b256c0d085c10b962cb45508b4d16e201bc5a788d8965b2aa417e8b7a96330dec6f648df91be109421184cb03ae29bc34880790082115a46fc1bf084a110c21181df11be134458c85c10b8a175c2f58b2d09960864114824b0112031c5704b2d88462a9472e8b7705fa2dcc2128423099608641148b7c91bf077c0d1828d050e108c72e88df165a2e1466e80c70602206442b8865021f15d408748df851a110c46f8e3896fb2d5c18f819516f9184e30985c09b673864631c01500f12d3e17482e703512c660d08d27005a2a9246fc219037e077c0d18229035e381c5bc8b19169e237a58cc033034217042eb8cbf018e2cb458982fb032a2c1418f8b1896f32e14553830316f1134e080849b09a6082463144d3986e134c56bc86311c201bc143828d1cd1237e571822915ad134e192832f1b6613442698209013e109c2b584bf08320a1c14685d9075a38b42a985af11be389c42d885710c238444334e2780de389c05a8e490c45389e037818d019a39642c94e23858613d408980649ba70b946fd4db39b66318e0fd84250bb2318a6d9c32f065612fc20c8287051a0eb471685751b6611dc6e2c4d51cb2198a6d9c42303be397423c8cc7965a331c17e8cdc9b3711846e94cd59b8a06a265fc0330b12366a651c033000216262c481a097bb328c1328bdc9967148c22b469d827636c434e4bf797ee2c9458982f916092fde5fb8cb3060232fa5fbc2fd060e33525a7cc5906063182311cabd04ca2bda0b5c16b157516be73b83e086eb148c24541ef8c460c620f2c5730b5e16cc33a868d1aae15342ae8e8a825700dc0d04101893607bc1ba81c1020208245ac82071b662d3a080c10106ea07340e081cf03ca24f443189d9082a2384079812b13da2fdc2ab83bd0262344428b412b81e6062c14489cb022604ac3e8859d0b3e274c2fc865d056209e454089ef0aae15744f28ddf878635442a341e5839a073c15782bb13de23844e98863031a07944f685710c9e279431a89df1acb0eec57ac0fb026918d61df8d3083cb0a240f289cb13be044c12980fb0c6a04aa080c37502022bd26a8c3e508312bd61248245039e07044df81cd1c9603cc57a88570512050c2ba8bf7877a04d257ac18901e6044c095859d0b3e17e432e8275150209e4129885f0aba21641588e231aa20f941f583ed10c221741a38b7e82d7099457a410186ea091415d8e230ae6092415781cd0382073c2138e4b17ee050c0808135075a0eec698885c826b146c33d85a5026304d40b58130820303c407d885d080a0404130848b12c92fde42c828903ca215c12e885d04a603ec57b8c431aca2ed24c1c4f3022a01bc23c861a86eb36144c08bf7137e21040c5856d118203cc6ef828f130615d44608d9912fa048c7138109077e10641ba83a69bbf26fc46080f31bbe38ce6d381089bbf230403f8e8897ef36144c08bf71b0b08241038b8897ef0abc15d8655084e108c25f856d108223047118977031a15cc2958bf701e205940af8ddf0ca610646c28e33051e3664142812312f9361614483c312ea03bc4be4bf791820abc2138bf71b0a389e5f084d109162f7a6c2c8c1108203ec132897b080a05a40808d8500fe01bc57b4bf792ee0a240f2897504ba25ec12980fb176907be0f7849a8ca715ac2b686291ad907be71381cd0382073c32a85d90ca606745fb893d03de3a344704bf782c207bc5fb46539c4e07340e081cf0caa109c12282490ca609144df85d903de392c746c0f31579194e32a82af02c23a345fb803d0ca6122c6254bf7965e2fdc56c4e8d90b20a2442b825d03de094c57b4e41877e1062713c5d9084a389c72089809c4f17642128e271c83)))) (q (q (ReplayFast.packedGroup 6 0x4e40bd412d88c6120a06bc0070caa0a340038e370aea035c00386551caa0a1c096816d076a11e40d1416d9376090442f412d9caa18d41df812d0832062407983e508060fcc71a81e502ae04ec4de824110c1035e0038655051a035a096c933048220c206bc00701ae195472a8e370aea0eec1438645022613d471f818d1b51035e4dc824110b9001e42d80af02da001c47088630ece1dac65e89d9099215b409689ed078a035c29289e5051611dc08a89cb09ee01bc1d9861a825b218c4ec87670ed632f409689e5049b0ed40c68642825b13242b680f9877e0d2206bc56d1861001e42d886313be05b4146885b11c2216c4f6816d0776001c42d80d7015e1d9c3b58cbd02da13242b68ccd1396044c161818d0776276405c84150936258409089ef0b3a0d44205857d13d204ec49e40d790b6276405c84bf075a23840c680d70786279403782e5022a0cf431785a101f604b206bc85b049a27b2003c9e5000e27bc14382bb1821001e057885b0ece1dac65e816d0ae213cc08a818d13b202e420a87690eca12fc14389cb058618f46cc862f0b5216f406b80f501f20cf419d808d0a5214ac1768006849b0eb442d89d9017205b40df8219097e0a1c4e584f5022625842ce85f90c5a09e419e8d9b049a173a24dc571050e272c27a849b12c1048e0918c491475216e0b6828d10b52ade5dd8bc305fa2ada5eacbd509a22f4a57acaf511c60ee44f04af5877a37ca42dc85b075a05b41438e2d15ea2bb46f9c3b711b52bd60b682871c5a0ef442d4a258232391228dc51b1889216e26480af090605b425f82871c5a11e42ba81a311b2206446a8415017213d40538d770ce22374512885b077e2bb2512c4bf055e0aec46b8c7911c9216e46d88b1021203f45ef41a395ea2bb41df81a310b6217c42b8c451be6029a0d1ca2500de0634099864f0b4a068c4e34af595ea215c42e81131c7d2bd60378d1315ea271271fc4f51b5203ec0c48515106219cc15785f104d621626d4c0fb173533360d681231a2e3126276828498630f041a443a3835a077a1a4c34902430e9c1d1812105e9308616b82d30745306636b86d908811db63b6876f08812fa630f8d4085d30ba41274acb87ea0f6a31ec4f7023215ac2b6863d0bfa31224becc2105fa306228dc4f30c7219c428c416d815e132424384bf00fe36a46188acb1b4e0a2466683b912fa146c1e1816d10c627644f289cb164b02e46bb416d8492216c42f816d10ad25f66d38ccd077230c44c0869112ea05b44be83c31c3e2c92565cda91862050c333807f165d199e23c8e3e8a3715ac56586670a362fa209ac0fb08f615d41dd813494d329a446d80fd1161146e0e7851a98930e440f0833f04a213ba28dc1c11891145e28d85570a2d36a673388e08287050c4f64ccd9b52277a654cb09199a0c246544e97828a0d6274ac0c1030d3a4e2fc8e149d231a0c6ab4e8f812e07ca746c18107553a2e07d892c9d0b02ec6bbc1191aed38ae2a385b502ad28ce51986829aef0b9427b8d7697d717f413b4acb9596073c5914ad5839e070456a4b5983a6071c0e68bea96932d645a44d83828a0ffc1f0464380de190a5cdcda30a2928ce27a8c78852b0a1c28a84f5103905de2088a5682e70a54079817302ee28ca14ac18d014603cc6c142758bf2180c13a821b052915360918284820307345cd40af815e38ac4708101094a15ac25f882904862334486828d050e105405c892511f20b0c27a8e1f096e0eb449385710a2a19ec33886730c3e16ec32e833b0a521534188892107ca16ba740c2cb16fa0c0c1274e2b9d0a091c0808e2b051a02bc25284bf10560a1c740881c9d0b38ac0578101051a238c25284bf050e2354740ce21075a387a725c119072138ae0578e2b1c9539b61d68e209c9702bc7254e679c9638ae1228247102d2036406892e9b8f26c412188aa92c703cc07d8962995b2e7c1038b3894d303cc7154a57858629a24bcce8313d925965fc81fd1695203649e824310751a46424824712f1188e0a182451d010ba60e981cd18710b9e09c8a328597259461c424f8c462b42057c425084602bc26540cd827e08e44fd80cd140d04fe441888b019b044c73640af815e04042288e67051a0a1c22a82191c3e12dc02480cd03be06bc70381bf075a04fc198824f05ce17a466f85c3184a37a45bd40cd820212dc733828d015e012470f8219050e06fc2528427084612fc03181d71c3a29bc3488079001a009c01f825f075a2df416582e7031a32b42ce85a30bf218b42ca8cd51472296c406811314ae385405c82e90676366c12a80cd011615e2656c3ad12c204c465680fb077e28b266ac5710b3e169432e867b0a8a157428a42e79126220c45582e905ce044c27a857119aa371c13c4e67815e040422a8451084615ac32a807f1c3e12dc4838e67078a0c8c19685af027e213c4558899114a01cc1f38b2a9ccf01fc7428e669d1326bc12188a89d0b0124723813f109d241e74289069c8f06747234e6780fe260461889ed08fe2cba66ec83b0472253260fc13919b930464f689cb127a044c73388a78312307a057c10108aa11442528423097e02bc7448e1f075a229c122824710922114710885107860bc442682e5182205b2710c4791c41229e03f84a51862229c0a183c305e203da744c0af0202114425284bf1c3e) (q (ReplayFast.packedGroup 6 0xaec0b980f9000e0ac432a8cdd050e062407980cd0bfe17ec2d986050b5e08e4445888303c604e412982928b5f281c439813901460552136c5af050e001c136823902e603e4455888309ea0ef42fa8e6519ba19c415785f9019909b60b980f9000e12fc2da826c8beb03cc0c485710cdd17be4ff829513f109b6510887313f615c40c684f50226225c509826d19ba0abc31a8a071cde2862136c5711c4e09b22dac2870b5f03e44c88006852b14a41f5813b0b6909b607981890a2a2e6c33d867302e216cc2f88155040e09b2128cb8d03fe2e720b9c0f9000e091c11d86551c6e0a1c434825105760ac4419886b0272094c0b983ad07761064201886c84a3001c11d82470caa0a1c434811309ea15d41288515075a0eec20c840110d9094643b84a90ad619c433985f90cba09dc51f854504a2094c1f2852910d621c40a582ab0b5e12746cf4267822a13cc44b424d8cc619d428b41239b46146207cc0f90246001c057824d055e0aec2b584bf0dde1bb4492890d1052249c4828cbd082a090c2b8852b119a0a1c47c84f514ae03bc4908e0b1235093607c82af0576048c00384bf048e399c4158821105a207c1438575082a12a4295881d1466151207cc1230992001c057856d049a1bbc376890d117620a465e818b0486028c05c88cd050e23e416182670562241409c82531246246c14a80f912290a5609c80fd04d6346c0aa4267849a048c00388290486233414388f9121a02e405786ed0dde32f426484bf0ada099c57680f9075a35dc48d4267815e09e445d8007122a03f4608424d8246001c05784bf048e399c415881510420a1c2ba8415103a13d412682b1103e295c41383f708320eb41338823178638ba133c0fd04d617dc14a424d905612fc13c882d095209347368aec849b20544118109027f03f45f04123824604fc12682bb00910936091813f14b21054003896f1152216c1438a370092044c07982b10fa2292209fc123027e02bc15d8279055e001c12384bf0c4622b44468287095215cc295888501de094c4508635113603ec653842117c104fe0038247024602bc311883d050e221409f82b1111a04e41298ccd02e703cc0898189025e37fc2cf82070be2099a09fc83d01e6044c0c486cb0d9a32f444a84c90ada09e445684a9027e2bb407c83ad114204bc27b864c827f04245f041238d2205cc05782bb055e04b409185ef15da18d41d6862109ea09342b885150cf619c42d285f912c204fa126c8ab14b6093453645ef8d2205cc15d84bf015e09e471c812d02460abc2f780fb113228b43f18a4f0fbe388c53345ef8ca609b42fa85ef0b4a17e4098806f027d194e0038209040e2f842ec8b88824702bc15d82790992001c2b687b9050e24cc03f89071746391c65e884f00de093468789ab02c2194c0914173815e04b4348800702e62bb41d683bf101a0a1c514883b12be09344b44a2995da0efc58683ad031203cc097859d0c7235bc4498c45113d18864418a29049a28c20b9c0af025a1a440038e3912c630c4158880d050e05cc41d895512b22584310826a82e70ac44b181891b52044c0978d290b3a081c2fc813f00de05ca6d4cd6f11052036003807f101a391c4278d6f80de028c0b94d558ae221ea694c1891a520eec6aa4d29913228f452784150fa130c60578279000e258c608c109137f2e7c4a9c20917c1228e07980fb12a5225e1dd8da890f706241dd80f50cdd1a46057812d000e12fc34882bb04f221ec1438247114634c431a83ad112d228e1de8247114615d423c8e21014e12a41048673113a17c472d48a39ade221a43dc575000e12fc3b483bd08f212a46e24691815e04b4348800711460ac412389bf15da0eb41df887b1c7a2f0e25f84a51c4126fe2ba8247021226fc1de8b8582262f0c61888371072385407d85fb0be209aa4dfc247106a11e40798bde914702bc096869104f2001c12384bf137e2bb41d683bf112f21ec5c28575112e3044451487b8aea21ec43f8c1188f2146a5c2c4a91c4126fe12381091cd620e40798c108d2315d40038247048a1324057856d0f720a1c34886ab137e0ef423c8cbd120e146c42680f301f228ec08484ed170933361d68c49880e1062618cbc304a620da608c89d021212a45f04bc38312044c27a80f31b5204bc444859d04a63a4a5ddc2bb0da92e8e00880190e7e01f47234a25841207ec5d149bd89ea39c2499c9a10486224a430c6ab048e1cfa3dcc199032e066c3dc485f937e203242dc6231d111da66e38245048e214a326cd291449191612988d681af118c243400781ae001c14686548c5f005c17a40d78c5e035c470462f8c5e035c4f6462f8c8a193431a8d31075a12fc06b82bb055e27944f789d3082613cc2b8862e8c9b191406b80070c991d962178435099519364ef83bb057627bc2b880fb0caa218c143818d0cde272a322c0d7000e19343b2840308320eb432247658c9a035c49e89ef031215c40798d9913ca0efc20c83e507e627a409d85290b6b055c2da8d568ebf381c1d5466f822613d45cd464d81ae001c4ef83bb0c8b19541438c108c870b5c1698a3b0ebd18f608a8b4c8c5f398c51545a987da38aa24dc43709950d4609c8d46869303cc129812f0cde385219dc4790a310bb6021810484f3125425e41a38826193429486470ca105ee1f6816d96ce) (ReplayFast.packedGroup 6 0x19c47328557875a10620b8c5f90c0605c226fc25316ce03f426f860689af15142af84d6891b0f9c31943cf87d212346ba86328723155c2aa834107220f3c31dc6470c751596264856e8ab7119c17845399b62151a29bc1db091505d61f68dab02e90f8e0a583e287fb0ff41ed416f8a6e14e422041238aca05bc0bc855b024519262e48a4a808301046c74627892210bc24943ef8c4e19241f74c1b89fe14924a4c16312910c5620a84110629304620a8411091e0c4a604cc0914e90c560458314981337a45414beb81c600925f1c48f06312d6e2278dc28a0314042b74b55877a344a566c18d00da193a053c3bd014d01860308acc92cb259410381fb16b52b7654c81bc9593314c62a830315b925f65648b5512f92b3623982f495932b3456382fb15911d06151874097372e6c1184bc389ce09725d1c231046602fc0dd4b9d80da093a272c4e909ca15ba5cdc0bd03e92e4e23481ba970b075c03f4b778316028c0ac45358a6a0aaa5b1c4fd09f611022c3c4c109b509de2e685870599095612a82768f4306343d043a989fe0ea243fc87f15d6320c1848c6e90ff21fc185830515cd1a46178869116b311bc2b74b579c2e120a5a9c2fd18e92cb66af86910469093623c824d0cfd2c9616a82d106692c862118d00961b338c67a83cb19d919fe2ba867e95d30d041728cce95c712f419a4ad788ce120a51eca3d199129065208c868c5f10cc3174ad5885e16ba0e5c1cb19152b4e211842d09792b3e2608b24954f0f9c67549a5934e11e44d24aa588063902551c22318ca187c2f14a6d88a210b424b8d3f0909298e0ec837494bf07345254a5b891e08246914a5799e20c0c66b4a3384762e4a281cb491465112e252844a86a7140c1a94a4b889a349a0dcc473037113e620a84f8946730245198b5304022da2524c46308a6121a522c3d30299290663a836f1765174e2e985a286c30d8c1b78361179d28fe2358e1c947b33b41b48bde83972ecc1b88c74839307240e54a3596c62a7c1838b5e946730241018b52899711ac2654a3195460bec5524a2986120bf466f4a0188fe11f4532497188fe11f449241c996b22b540e4495f889233e24accc0b089e31d24aacabd160e0da459041cb83962bbc4aa8ac2839725640e58be292b307440e18c3e92ab07440e28ad292a331dc63782fd15d5252e2318451090d160e0258582924324845778ae905f62b9a490ca6306060c246364907954e373c567488d86c22c82440ce070ca200541ac44af841a12ba076c4ed01d9112e2258d3a90ff2bbc1838c7090f32d24003467f88f21372328c56d08d6048434840ef89ee03ba30dc2fd16ed17be33284d68b7b080465f456181c613ba26fc5f304d505c670a8171052d0e661cc812486a30ef44b04349877a257a13ac1130fa101961da84f3022a01920d5c04f035505de08a8ad71455012606682b7050e01220bac3ed09bd03be08a861a8093033425f82ad057203bc024817512420b0c27a81771176241449382530a5615c413a4177848222cc474867f11e2094c29583ad16ce106430183e51d2105d60c6817502ee255451c80f30ae20a546cc8a35146205ec0848a2d07ea11720bbc18d0aea09044a189f313fe03cc09c85ef1b3227dc0bd89f507da07946a34175897e0b0c27a8177069225c44ac857104a614ac70885fb0bfa18142de8175052d0d260c680f302da292c2b88d55052a28f46cc8a4502f629020b6c0f3022605b20bbc11309ea063425f857504820d244a2889710f2251c0bd817712950d26120818d0692355407985f5052a0eb420c83e503ca055c09c8a0107e628121a4c113141603cc0b6c25302721f4470885611ba217ea024c9070092254451b404982da0904024416d822628244a78a2304a603cc5b387d10c0e15945f540ef897e03bc0b68829103a205440f882d0aea0b0c27a82530a5609d65b386070c0a17f432881791c2905b625f80ef02da220c41a88870aea062407982951b32220443f817b02120d4443e83ad1ca105ee1f98e4082db12fc07783bd022603bc27a816d106620fc41b8e6504a609d20b6c5f50312044c1a4888e81df241c4548885107a2234456818901e6094c295857302da05ec07783e5113639044504979876a28aa4b4ccf3082e33da4afc06f026119fe45988f111d219fc473487381e621ca4a8c24113f9252607082ec81db03b41ac42ef809e0bba45ec401070d19fe27a8e65027214ac129867f0ce121e64a1894512a239bc4a44351917a15d45c2883510fa221c43c818907da07941a8493385fa335a490c8f90482239a483c92511de090441548bd915220ec45585f5110521ce129816c84eb14ac13a867081cb03945964827886610e426546538ca622f21a5c34b074d203640683b3077a0ee452f480d9836245c1d7891c8fc712740fb47df88a604b2348c46b05e1194e72c80fd122d193608283868c47066410b462188a204b224dc431093517fe6628cf505f6336a049c4791652336417e8cc28123024c04881868bef26ac123884c8b6b002400580c081d303a414e825a8b5f016c17a439389e60b945ab83928527395c0fd820918c231641818ae284db02640c3417381c6041207cc0f30529033600380cd01f208e411d882881f303e406680071036091c47640cd81f205cc066826d12f1033607c817312f2))) (q (ReplayFast.packedGroup 6 0xefc1d686c10a361a8a053c6c908f21aec260841505a60b5c1db858505ca1b0451d86b309ea0b0c23c857500320b4400882d305aa0b5c35180791c42029c04986710b76149c2a083db0da20ac4362852d0d6d161616882d305ae3364658836519a110fe36486bb085210c4169841907860a343608d5d0d461aac24382e500e611f458840cf878a106203dc07b0576033c16882d7070e10a421b82d105aa0adc0b18ae282a320443df87d71006204c37b87a5098215d4160813d082a02e4296818d185d033e15b8429086e0aec25e8d1b0876008c16882d5055e098406781630669033e06782d105ae05442c28ceb12121dcc1f3876282a31d6c12387e4819f0b4416a82d7039631fc6458c8107961f7203dc151003e0044059843f019e062c156809f0876008c00c8429086e0b4421882d30832083c15c807b090e2ffc0a6853d0c521cc439f87470e7a348c3a140cf855a027c0118287051a106410782b905da0eb45ff864d0272033c37b8dff0f49033e09c82d105ae0e1c0c580cf1bfe1e7c6918794819f0b4416b83870dd61bbc55380ce8c9b1e3437087bb0bea1efa21fc01f0022054405982ad0e1210fc1438705051a0ae439081710e4905460a8864d087f1c7437d8019085210c4008871900f6121c21f81c88c9b19345928151003210a4218801103162eb43a38c010e7e01ec24384190ae60ab4398852b02720b44169821117fe16a439e87438e6e0fac1e280930e853006214843709792eb63268b2502a210ec0118429003e10dc25e82ad04222ffc29e814d0c5300642148431002201ec24381c9037618a45d64bff85aa0b5c1c783db030615ac119471985a60b5c51d871505121b5439086ff8aea11ec566464d82a22c9425d88090dfe1c64394876b0ec60924645802305a2004416b83e90c9a1d6a38cc0a316d6090c43046ff85aa0b5c37f86fb10be1c640ce8c0517fe0f2c6004bad850635b2404c2d505ae3732337c2430146067459e415185a20b5419a866f02a20a1c0118429086e00443cf87cf0e3a12f420a82b1020a1bbc40487b68cdf054414382ad0cde1e7c3db881102e20a34405466f89762c920a8c28705a20b543378151055a0cd4011843b04c6054425d87d70f7e1e945d3c41504a61c9401180110dee041408980f30fa22e9a0a8c43b004610a400f843700222c9425e825f020a0ac40fa8bad048e0544384870504a631345ae820117f52eb60088023020a1d3c3ab86d90dfe1d4c20a8809822603cc3e88151831610ec011825f05a20b4c69580a30e9e1d5c36c82c3082a02e408980f3175a2ea45d5815105fa2022695cb5d167a099459a466f8ae60a1c16880230032004416b828d0832041403c83ad070e2e0c3378b1d963a1c42337c18b07da034c3f3879501e619ba5c1cb831656031c6454c2189fe3082694c163070d16a607e85a89a4f0f0c1d24d23827214ac2b983ed0a7133a627f83c31841333e1e58b1e87fb0b5416b853307f92f661ff8d1a978b0b4c16b8bd905f6333c1b48bc497b333a41b48bd8963b1b5400c82d100221a9c03c806f156a2bf4580836915712bf61b3836515612ad616882d7156a2c741b88afc9a3705141c74caf85a20b4c6618b01060632ba685c4c10f85338e05c87c289d30b4c16b8113022a0f5e3ca8a3b0fb50d562748354857b0f5c0a682bd1a911036206838698df381c11a44a189420a8c0fb4497892a125c2b7409181223a5242dc8c30482205a0a1c85b028522ee4b180fd117531963a0856e92af04744ab434b89fe0d2a4c9c993048221425f5c4ff0a160a3a4abc4ff074d09e605782789233126448c49538422255a48ccde503e2025c11a4917922e21040398818922f01c403788c08a9b142c2a6491398d609945d94909921209944a98bb2921331ac1048ca6920331bc60e48f5876e093246dcc651abd22e6217842709050cee27983b106751a761de8e208cd704e40ac460787d61a72044c21b01111226217842709110d3e1ae81090395051e0a3834f07b917f6684810a8b33113c6854269807e2faa0f0c19d1585034e48a80cf819e245c13488b901a6236c2cc890105120ae447a891904a615cc2958b670c0e180c2fe868303c2377c489459981a60ab446d40d3904609a445c80a3019e245c0c580d3123212a41468d4f1191034e411824704d222e405180cf122e062c14688c9080e106448483ad078611f4038891301a6166418740cf9046338c46d8915048e09a445c80a30316242405c84c1019e19ac33f4d13847202dc0674ce399c62324287882300fe01c423f8ced89162cba671c28711ea0ae4156891902e2240266dc061081d33365698c168be72bcc647830918e909a66668917051a0adc46488db04d2090c4114269857624646668917051a232415b88db051223d41578901033a242448a82530ae612a42c386630be609a266bc4090831333615d8919199a23d40b882af1201333615b88db050e23240ce8915048a302a65fc09704d931de2608d76969f2d3c0c34c6f992a09945df4485888e30e2212c42d084a1212636c42d084a120a632cd17044915e62bc81a898c3031c0524c59889a34ac5254c559c52171a622c01b0016041261fc4c51d0930c640e8253103d191e5da83691939184e30981a08c672334079892e82e314ac2b8825302e21a0c2a383e509ea) (q (ReplayFast.packedGroup 6 0x6f63c48811098615d4208815b058a16ec29682b30f7d056e16982d709e61aaa00fc1f902ae1bdc00c801f086e0b4421882d700f607cc11b8287037a0f341c383e5080a056c1108ba482b701ec3c482630aae0b5416b81e30f7e0f8c4018411055e1c94079815b0402087a1e6c1f9003e10dc03d81f30f120044011810507f6200c1e6864303c60abc3df464385aa0b5c62d8c5d0796317a1e6c55706f610fa11bc1f9003e10dc03d81f302ae1e243a3828f046e06745f7807b0f12004437b802303c61efc1e682af02090f3616b82d500f61e240f187bf07c6200c1698a3b0ff2104c3a3819d1ace098c1688387080a087c110c0f30441087e162855705aa0b5c5ca8b8b172e0f3410f8b4c880b0624110c4050e49055e01182d100220b5c11082b702ad18f62ab8417087d087621d8429086e10c416982d709e613d43738a3b0db9055e10e81568443041445e421d8852007c21b807b03e60fec21d855708620abc31e87291802140c3b6874b0ec61d4c2b8841102e204f43a782870c86359c2798a2b0ce2180c63c8299043a0884620472985a20b5c0b38d288e3b155c21f469784921a5a1fdc3fb1a351c5616882d305ae1c5438e82e50e521cc439b806f0d921cd4366473785a20b4c16b86f30dde1cd623c809307963342398c2d305ae2c3c1e58b0a8e53155c36287fd0dd6260c3ff471d887610a421b82d108620b4c16b86e70fea1b043f987ef00de11e466780928e2b10ec214843708620b5438a82e50dce1fd436087f300de11e458b471585a20b4c16a8ca88cdf0b5416b866e8e0b0b4c16b879114761f1a37dc303061232aa131c2d305ae045408982628d5713d4131468f88f21e7a326c4c51b1516ae3f78a3b0f35155e2d585568c7b14ac29487b28b5716ac20083b3075e1b922d5c63d0b56100432686e48b570eb461084010b5619361dc83ad18420edc379463d88021f6c21d8429086e10c41dc86e68c53130c3e745ab877a1f9a29cc07b0ef910fe1b48019002201e2201c44f1ab50da61688cc1164e0b4c4994361889e068219bc4c10fa506ae23081aa858f0b4416b8cc104cf2f5c1b48ce684c71e9451d87f882b30eb41b041578022008c08282d105ae22f209fc7090e4a05c4382413592022df417d82ca80f701ec0ab8135081204fc21d826f0046097c0ac86fb0022008c36a8d5d020a2e720acc13f0e3a0a3439086d509ea15d40c68113112e1004388413582ae01ec214801f086e04d40ac86d502ce0abc15b81f50db2078625e850283230a0c0dd4159977604d60ac813503c20a240c841e185761c8209ac159027e064414382bb0df601b4201871d026a1c420c8c2bb0e09056609f815903c2098c0c882870e0a1d3c00f843702ce0abc0fa832d0a0506462878d5d051e15c40c682d305ae28ec0c8806d0df61cec13384050e6d064621d802305a60b545388b1b162a2b440c882c7033a1bec0b282af0d550b1e16387570c860cdc0324263831a0b4c16b87d70ee61e9405c8a3b050e1fe43a38115076a01b41218d9683c3098c0f087a50512204a131c287051a1e8a0f0c159027e0f946ae81e100da1cd437d8729055e218439f87310ae6130421f862883c310a400f843703c21bec3948167055e12f4131873e83c314e412181e08a731d3c144876e84c707d4254890682b30ab40ac82b70e1105660ac828904c60adc390426382b20b4c16b8a3b04c60adc392426387ca14ac2b88d570d1219d415b89790e29056615b870482af01ec09f83e50876008c00882d305ae053c0c5864d02b20ab429c826304c20414347863d0f221e3420a80b901e60b0409c852b02ae16ac2d9857d0d1a044408a8d570f2e349c3d1463d83160b4c16b8a3b050e0a246ae873d00da358439a87310e760ed420a80b9058204e4079863c8e7b00440a78023020a10ec355c261049d1a3e3d282871aba2e743a342638a720564156813f004610ec1378263029e1a3c3eb8ba70f7d1a3e0c583e50d561ea420a80b90d1e04ec1fa87b28d1f044c161868f0de11aae0c583e510e514e609f853901721b8a29cc159055a04fc1f286ab0dba0a1c6ae86e102721bdc295818b029e10ec011801104c2041414486f30ae2093c29c80c70e33244c60546ab8d660ab435581390dc11ace20a86e28d570ab4161818b0dee1b84355817f0c16094c5b346ab887610a421b843105a60b5c08881190dce0eac27f81710de51a8e2b6823082b304fc0c581590d461dcc0a7843b085210dc21882d505ae0a3415f8c190eda0f8c07c87628d4704fc0ac87290d4609243b546a38eae02e43b9818b0ed613042b986968cdf1bac1f186e082b304fc051814f003e004405983e500320b44337828702b2091c20b807914690566051814f05aa0b5c3e7879f02b21ff41f182be82b30b0c05c8415031604ec0ac85ab0afa044c377466f827e053c00f8011016610a421b84bd014619bc1238b3d16d212a40ce87468cdf19bc39f464d880e01ea21fcd431bf904fe21f813f08121a9a09fc6af003e10dc008814f016604fc36882b10aa207d4281413f8022053c35786c9004610a421b853f0952100425e86bd021a04fa21fc6c9056e0ab415c86a70d6e1b4409c843f0ae6100435e85a903121a8a314c4a90a9110fe29582b90da101ee03d86bb0d9210fc3668e0f0aea11e405386bd0832) (ReplayFast.packedGroup 6 0x1dfc27986db076a3994339865d0a8a129408a82b70c461c0404f8c1e82b7056c15c874882b71b6c0cd81970a9a1dfc1448785076a0a1c395811502961ddc0108199001e067415d8701020a03cc5c68b8f03fa0b9a0acc5730952151203ec72b033a052c3bb819b002e065c00782890eea094c5f28bfb038e01f456240cf87ca033a0a5c2af0e0200643c0813b0042003c15882ad0f0e1d241f585290db6041437880f30b661a343c38199174a2e7c101854a8033052c00c415785ca176a0a8c00f002e01e209fc28d00fd04361ca8d5e814f15b4292402386c60564133401f86d60d7c65d40198336066429d82aa8023007c67480a702a2155c011801900221c741e2810b00f2105c09f810d02b61af4274824700de1e84671818d1b2104fe05381f9071e202473b40a78032004403c80110aae10fc00f83c50046042c20b82d1014e1d6c36c80fb027e055c03786ae814f0adc053415b85a203ec09f815700de1b041a086c482af2bf455c413f85a20b4c16b813f1569043600f843b085210dc168843105a60b5c37286e70dd60d0455a85230df628f2053c011003e0f14011810b082e33a421d8429086e10c416b815b014e1b9437380fd179a1bac1fe845d0ded029e00f8ce90aae055c079810d014e1f6c27486bd082604bc0378ce30b462ae42bf8b4c821b03cc00f8ce9021a0ff40bc87ef043a1b020bcc2d305ae2f34362806f0f960b94559410d85a20b5c4aa845d021905463778019002201e4364806f0e3a007c01182d1078a105c08587e5156a2bf407d8ab8821b01bc3684107841e1d02081c1db090d03d61fa853c81270c2462b407b80f2248200fc10d00f6007c01180190022024c37286e10cde0ad420381070daa383c1f48079178a32ba049c10d080e06f400c801100f2054416982d7147604341fe8103003e008c707855902f20ad4083815b01ea024c3fe86c9043b0fa40378ab881270b44169847901260d945de417980f6040c3db81790d6d0546086807b0206007c00c8011080e383c03c8151056a1eb43db86b70dc205e6037840a82a306f400c8011021a01e4707840705a60b5c51d807b0206007c01182d1020e056c0a886e50cde1bbc1f4809282b7008c0088107163905462ac82d105a60b5c55a80f5027f2f0417e8bb8821b043408182d305ae06f451d86f710221e9427c86d0821b043403d815b07da05e40a8821d027e01ec08182d305ae1ff40de84c1147619bc34e879a82a3155c08683e7043e0544677421f8aae04341f3821d065a25a210ec15b021a0f9c2a083ed020615c409f841500f6155c707817904421ff42608479152637720bcc2d505ae0f8c5ec870882b7155c00c82d100220b4c70780790bfe105c1b4415185ae043400f802305a20044085841719d504fe03d81030aae0b5416b87cf1c1e1ea423c83e319e21f2c20b8b0c821b007c3e18103003e1fac2b882d705aa01ec3d683e30fba14a400f80a705ae0b5403d87ad07c61f74208833702061f9435e84c108f2341c1208538814f0b1429c407b803e0b4c16b81bd147601ec2ac86e480f70f34086840905a60b5c0de8a3b087610dc1488bd90a7a040c0a885710a560b0403d8e0f014e087424d856f09e2155c10f867b0ce216942dd81790f421aca086c103003e056c38883cd0522155c011801105a60b5c08682c7027e28ec1e3421d846e18a43bc4181879618ec246415185a60b5c0a88a3b037905461e6815b0e4a2f6414881510da1056e08183cd030208740ad85751021087616a82d70a4e14b4565880282b70f340c087d7079a060440883cd03021b4420a8103079a06040ad82c1098204e40c580b90d0e098c37b41818582040c00f82d305aa0b5c2958571043a0f941f583ed0fba0cdc35e87e5071e0f6c0c085690f86338c68583ab082a16fc5f487da87f71054326421d820615c429585470d1a16cc34486750272155c378821d0a290f361fe83cd037b007c2ab801900220f1c0de43cd85820f3429683fb1c1e101c09e841102060b4c16b8a3b080a10342acc103003e1af43f2879509f315d423c8b54881b006400880790582029c05c818d00de102c3cf81130ab20d42205c2d105a60b5c23c809316060d9458f44058822040c2ab86ef043a15d426084791bb90fee1fd8103003e1c3435d840b078e1b8c3e7838b0aea11e45aa870487f70f34081801f00320b4416987c307d2101c3e78e0f08f2024c66185e517890f5e1cf850c866f040c00f82d305ae0cda1e6c1030ffa15d400f87dd05a60b5c20386c51c1e1f2c23c858505ca1fbc51d879b16aa1baa1e5c3411c950cde27984f507ad08de26084c50f05088616982d709e613d42d54103803e1f9c7078103102608843ff8bd90e420fb41fa82d105a617fa110c1031026007c70787e705a20b4c1f3863d0bfd040e3e9840707fa383c40583370032004416982d7020601e43d18a3b0e29040e379801905a2004416986cd00f201bc0818b01161e0bec59441038d9a063405c811305860ff43ff8411003e1f9c2ab83e90e420ad43dd813d09f215f41e5859d02062ad210fc5570a2a145c27a868e837b01e41b4401f803e0aec00f80110046041416882d70819055e0c4818d0d4d007e2ab81571026007c21f877308020efc3fc807b00460b4400882d7070e0414408857507f6200c0de86710675))))) (q (q (q (ReplayFast.packedGroup 6 0x137433f847d0e3e0a3437c40cf8336065c1fa84191a821c4c2a683c30e0605c438f40218e461c1c295841500f60b1421e8021003a10e438b853d029a04f42b7818709e20444326818d0da502ee215801d0872066400780b303c21bf2051c07b013e02dc03282410032086441382bb05720ac438586fd0e0e04840f187171546351429983f70622178c2b7841907b6187c1cb8d410e25027e00c80650d4a027c15d86ce813f01ec15b82af06721ab200cc07b00ca006404f86b90d6a105405d80a3019e1b3c2b9807b0986054433881550d62094c0b88b670d96182414685e1034a1aa20aac19b032e153414486bf0d421b2c1da84f31cc905460cd81970c0631e45b382530d62153414486bf09e61b2a067c2b90d59028e09c807b098608ec51981e30d9e088c2ef85dd0c0a197c14c85550a4e14b426d86c3094a398204fc06500f609040a7819b0042003c605810512250066156809f00320ac43b8401980ca027c0a8818b00f6090400c80a31a2616442d680cf100204ec0aa80f30de9033e00e814f001e02cc0cd81990a6a04dc067415185621b3a04fc06500320a4403d84c3055a054412080b70d0a027c09d852907d61b5c6d286f082a315cc03d86c30d5a14a41f584a90d2a081204fc75100321d82032c01d00f6086400b80c1013e209c3e68151101e1b1c38d818b082a01ec05b82c5087a008400e8439056a1ed4295813900ca1fec0a6853d030e15bc08884f102fe0fec30585710cda201c280879c80cb203c00783f5083201943f085fd08b9019603d84c50d3e0b140c783c5077e201c37680650fe10ad60c5807b00320ab43fd876702760fac0518b770b62344a0a8c6c7013e1c6c0c587cd00f60ae43b382390146344c2c785dd0446078c15887b4819f2cf40678b5c813f0adc04f807b0ece1b1c11c86ed002e10ac21c8199001e140c25e82b50f6a01e40f1806f15b5027e0a8809f00f60cdc36387cd04720abc3da81e30446178c2cb86ed031a344a19bc151013e01ec15782bb066e1b3c19cca330d690cde15d82af066e063403d86f514661b7a19bc07b1a2636042cb87bd0cd208120a8c16303361ab436b815100de093a173c45109790b9602f8e0283e7027425181f280fb14ac03e42d7840e031c0168c5514bd038e02380e306ee042a081c46902050b562358b58802300442634269802209a20b7c01102dd0b4e0088b6283d300440f442d1802232f2163c01119a5099e0088cfc823f004408f402580220092131c0110881095626a85630a2108de72e8e828443361467d421f8452085c43c4077837e01da10ec575067507fe01d8b5a822f045c12a41bd80760d820d1c3c1069506062278484820f025408341798022086403d8d6882b70ec41c9414b8766146a096c2c31245048609e833880ef005c0cb800f00ee072208cc3eb0de101f609c85a880f701f40cb819918d208bc2b687b900f6046420480171c0e15ac6c18185016a12fc21e80210856003c20c83ad02960d64680817900f20f1c096812102b60cc42918199052624820adc1830042003c700412d8306008400780b11c0104860d1875c823331a42b687b90332065c1178183016a00840078409064a10640b4814b021501ee03e8c690ada1ee40cc8197045e060c05a856b087a008400b842b003a10e4007815b02320c741fa83df083216041ca8323064a0c7c1e18623025a033403d411980fa31a40cb8199045e02d42b687b902b606140c1856b087a008400b812108320f841d6835902f2046435c86c70d6231dc35f411980fa31a40cc8197045e048400b856b0306381c20c83ad07c202d42b687b902b6066c15584bf0302104c0de818b03fe1e3c3e087a70f920b0c27b811902720fa429683910d0d07fe21e802106b235dc3cc879307d22ba20dec70b1aee1c0a0d1c7551aee1d320c0c07d18d2065c0cc822f016a15b43dc815b0856003c090856b0306340400b8185083210f401083e106b205e41d6819b055612fc3e287d90e261fc43f683e90346060419a84bb0eba091c0518b6483471c4c0c5807d032e06643f8819b045e060c634856b05561ebc00e800f013e02cc69182b90fed048603e8c69032e066411780b50ada1ee40ad84bf082e04820c0c1bd03461c0c38387170e1e060439141a383fe1ec43c587ab0f6a1ef416184f70ae6068a0ffc1ff094a08743ce87fb101e06043f0421d831608743f483cf1001087609c82c10316105429585730a921a34341861f02fe16ec1c68dfa83ff066428186230ec21dc43a68759030313dc0c041bd8fb21fdc3d787130fe21fb429485730272062c2d441798ada1d7a090c32f087a00842198199065a0fd4281862306b204843a687590eaa1d741d78d7682b72bb40a5c4bf002e10ac0cb800f075a0f141df812d00f207240ef87390e6635dc39640cf84ca055203ec07d0e92033c15c8786819f01f43a480cf056e1c02067c6db0312056c3ba814b0eee05c443984df0f0a033c3bd407d82b61dd436d807d0f0a052c3bb825302e238443c385fb057617c438080f304d501f603e828d0e5501f60bc81bf00f905e60df828f02b71b6c0a587770336065c0cc854d0efe0a2414387850e5613cc1da815b0f0e14ac2b88e650ce619742a281790e9206745fc81ff181505e6144878502b61e1c2b8814b0eee14ac0cd81970a9a) (ReplayFast.packedGroup 6 0x254c4b2821383f230dc059420b80260f7a103c3dd0a7907f60b881fd111608e450341fd848e08ec43541b38c7e081a0a8ce7d048e08ec43b40b3808a26441438045132202cc1578150816701144c88287008a02cc4c882b102a305440d9820a83f707ec0fe420b808a07e40ef8d79169106ce1948045132205440d940b3808a264414380b283fb39d40798cdc816701140fc82bf132207f40a8804503be2d2415082a3016507f60fc82bf03f22b4c022899102a2077c6c48add054207f2103c883047227ea0fdc247047639e20a8c04502a20a1c4c84151865605420f6c8ef11ce23c40b888e882a301144c881df1b1205420d9c04503be36244be820703490546022897d03da07ec1098092816711b456e4045816601fc0228245016607e402282430a9e06cc02c84c9041629bc0a8833103fb0ffc10381fd07b6102c1818ac0848701141218245848a08c411784c90b5e0a4a122c0450635090e02281f904f208c4105c04506520fda0d9c04503f2153c14480cd04620a0c2b74143821615ba092c1f9012a153c02cc23104660164214409595a609e45d1407b80b206ea022c0b300fe07e40928289008a01ec0598094824b011403d80b3028604920d2c40d14620c2430d4143816601ec0fc8a471a1e06941858225148629bc1e182e505e504960fc80958286291c687847f08f210ac02ec06f109d01160fc8107008a0a2406681b300b901160838045017e0176195807b029a07b2022c04503f229bc04a823514fe03340408009001a39ec0c383c30249011603d80b303f2089c112805d008a07b202ec081055e05846fc8187085a01720d2ca471a1e06941818b7904122d020d2c2070416291c6118d0e80f706942a781f907a61264059821900f612dc1588de50026006c05e82430ada033416880a70512096c0c3839909dd090e10c807b0ade08d40858471037506960fc8de3015e2b4c0598431034a090c122819d03f2378c0578769057e217c15182950866050a14ac82901e606242b88295173e36644528109086f05ec44f443183f2378c0578ad3086206961578de51232004c05e81a5037510c60fc8de3015e1da415f885f054610c4219c3cb1c3d10c621580f3031207e40a18571051e36642b7850b0bed10ae40b8247119910a623681ba881b2dc45b983031541102e5a081fd17e110161b881e287ff237c0fd83db157e2a6a1fecd950a0e098a1fdc2cb12020c1419cc33918650f8621a81f487af227444d887d02e22222073c417077e039a1cfcd5906690db616a8d3683632dec5ba82fd1551059e0b38080835b0dbc1b68cc4829b0b5417a410b8a12141413140b3821607e414680cd0b6e02cc6da82208167042c0598e051cf602ce085822103be06c40fc828d019a0a1c0858e130166058415783d7063502ce0fc828d019a384c0ef85b7021602cc0068045029a0fdc0d88287020e089c6328401035905360fc828d019a384c0598045001a17640ef81b10b6e0a1c08583c707a20944083822718ca0e7c0c381ad05420fd40a643d7844e31946fc8187086a0f5a1d5c4f511ed09465128250835b115c6b181ad057d0c6e030829283db25f410483aa835b086403d81ed0542098c0c38d950249042e143810b03f2075c14680cd0b6e346403c8db504620f8c632803f055e0ac45698de3084e14341968419077e0f44656410b865207e414680cd03be06bc0d681b107ee0f4c11381870662042c2a78551056215bc1f0839f0831042e0fc83f707a6089c0c38499019a12f4213810b0ade14341cf8e1e82170f4c15187411a920afc1f0800b00360ffc0b4831b068e042a1fbc06112fa07ec04943e99202093c18482ca87c7246411843e1844e0f4c6f2818707bf006c09243db97ea07f45a343d9877603ec09840e7830e0f1c5a7812501ce0e1a155c56f0556139c28643d3854202646f243d1872e091c1e7c9631176034a1e6c54f0add0f2e290856e876316bc11a43af823e38321d5ccc71c762c1417d8b1281272b241d5809315bd0eae17d82fd15c106462388190874309ec6c4402581c200921cbc39701f603f440a4397904603cc41c426784ce154a1c9c43504b90e46605838f966632421c6c54f1c2d0e0e0a6818686ef06fc03f4369889a2f821b1c0330b120d7a1b0c40107050d7e01985cc86b708342478c5883df123c0f7434d869a0c721acc4e704bd0d2e1ec8341893e0c7219dc6771a9a34e219ccbd704ca327a18dc31b07b90cde0148c608623130c120867e858b0b0c0898804856b05f40e681cf165d0a6614d867685230fdc20c426d87420f441e982238ade0b947034205833a301a0f1cbdb179e0d945df41e1877635fa0d2c283050209b4632418f8172130434b417d9816323c0e88af282bb08a43f1415582ba34320a8c2e505e904861e18c1a823310bc2138486819f0dfc6f640bb803607d205bc00902f9028e2348486813f0d6c18e407788f211f44984039888e00e416d406585a20042010c4f71c9500762998e60803304ec08c401781460064032807b002e1f5438582b7055e1d5451987a6802f028c03d8065013e006410c8827003a005c0608021055e0adc0328017001e01e403d842b086602dc24380770e8a1c9c519872e816f10ac0cb843303be0a34241402180f602dc12084c30e4615cc05d82ad0e0e0084067862d0cbe)) (q (ReplayFast.packedGroup 6 0x4dc0618123050e018c1568130826f030c091803f056e0412098c25b0269048e0068c6281e313940c08c1c8153175c2e5819518a6366c61e407989ea044c26940638186387c03183c31ba9018e191832d096a030c02b8e1f00f200fc013800d1b6a346403f81d7075a0b8c25d80631baa0e2c1cd8395073a0e1c0f18e1d085e048c2da8211037e07e406982b7050e0ab4130838307ae0f2407885a30c3a0c340c0840305b6184430b8d050c6e163426484c70152054c5c88343172d048e217851118de15940f38183040d03c60988961114503be63e8b5315e5030e0a1843b0422050c1f4845108ee08540fc848b18da120c31081bf085e119c23282b9055a0adc143832d178615bc191853d0792030c4ac834f18ea31fc21582db0c22185c68285c9011e12e2061c323094a08e407881091c3e0eb41b984df07ba04dc0f680c3024601bc0778241146e296461f8a6a81df286c4fe80ef141d048e43a8885112a30fc45040c38246130c037818d06922aa466a80c3058a28e412089fe8987132c2618883112630fc44f44c389861982265c87710d605c443441ed8a0a07b412088f9121a30fc48d44b9837a2fba1f4c3e90877148c70f43e988a218846d68230845f0f140844143845e050c15682b70512137470f83c502120fa20a1c14301ed08265848b1705f62bea0dcc43b132a26c41208852828712e411784bb0422005c25a832d0646132c28d81b9055a0a3c0a1820909d619dc699820684131534104422f842212e411780f68a5b0d344a84527870e0efc19d451b80c2077a28cc0f7017f2cb405f82f28a2b077c03080f68a2308bc03084231d0d14366058c4103862bca0a4c3bf0291142e0e4827b0451141e15a8c391b922b42116cd9d178608b414f42e9960e031c5ba422985d21c620f4c22903d114061248500837308bc0dc4339850e0ce221ec43d1331141640e882b103e05c44164501929a08f449744f183a6073c56344ef97fa31c40e88ae689d3357c68b8d8886af0e541ab422f80c20b1c56a822e84b31a8c12c417984620b1c117856d0ad605e4070856084b30b1c117818504b205e2154c27d04fe15bc0c382a904c10d56299835489cb06042248cc889bf3a341ee44d5986a135460e44dd97861d9412e44db89ca2e6221fc9b31361007e00f843f198113661848cf089ab0d9461644c99686023c59d44c7981a036c61540a99a7a02a40458bf281ef03dc5148cb506063322262c015191912fe0068e3081cb005406080e4897b11f44f644ad864e10621dbc4ad07720edc46744ad81a60ef44d3449f86162be224dc56f05aa143224cc013002a2914172449788a6028a24acaf11586083454f43d39a9a03b20acc3d30abe0562246c011095205646a184d8890b233c23c88cc84c30394130447184be34b44ab4439974a2fe41328c50847708ec0d64435886a10e2235cb3704ca2db214ec27d053a061a1e8c2610eca1ba20f1cceb07a2078a234c5eb0495052e2ba814a87070ab41c1445d8536140a225c39704920f3a142c85b119907ce0f982ad1b25096612c8284888f03cc098444387320982215c03b085511062b48524887f0d946734439884e12f203bc07712de11fc4974433887210ca21ec241130d10ee21d823f049221da21dc8ab047a288221cc439047e092443a4439943e08f44544433932626ba218c2d1046910ae01a8b3c87232ebc603826518cd0af66138c9904ca2f22110c22107210a9615282bc82cf083c0b343af8c5e0eba1e9c0111bf90b1e00b82c684970044125425189d609420ffc01103fd068e10883d2823b04740d1440d832615e20bac18902e90af607582bc8817004422140cb8022032a1ffc20d18b10ff624a8a6c800f004400343f797fa31cc1068b5e87bf00445c78bb1041a2cd211dc36b047506b666081ad177d03e60c480f887b7085c1cc81f687a30d9c2028cba87330a6c10b438d8b9a196c68f435384b60d4c12e434d95e60c1c63a43399b12077a08fc11f074d0c6e04c81f685a70ff42b742a181e21c6214fc0e504b5098e0b888d684a30a7c12e4237869a098a0f0c18903c1082e08a813302ae1672104ce0d03722d1417841fd8416061a092ccdb0a99035e232850c808b0bec5b0401183f2011400881fd1322035c104828912960492104c1fd03f2011400880d708a2005c24c8de305a60a820fec045002207e4146821282a30ce44808307049d03360c284ad046902be04c8e4e8023033400b804503f208240a881fd1692147c14480af18ca002c009801b17260042104c1fd008a148c73d41fd808a033424541fb80de20ba0d9c06f10a105464c880cd851a0332083c24f06720c1c1958900819b0884022815103f203340ec8231020e385c7098c65050e06cc6f88c6d16ae37e421382af0a1a0efc1e889be836707e40668151008a30dc0ec8235017e011422f832b041105461468237050e06cc0a881fb044207e42ec831b04a1054615d82af03fa054218dc1f90bb215ec15781fb137d035e06b8ccc8543153c4a5856e852b114405940d7871a305a057c0af01ad0a4e2ba851884f303ec07e88b2848f23e4493892502e22412122c44f089630ea121c3850046034a11dc1ad17b508e65be890105fa093a109c4511b762b4c2a78b56841330541048bf68167125c25e40458426088402280b31a32) (q (ReplayFast.packedGroup 6 0x2f7c1d4832917c10ea62688445018e00a4008838d06fb0c7c5e5435b843213a2199cabd1c122f7a18cc309177d0b46247808b095e0f8418c832707d62f6a154c01117650a561e183a884d30f3415f41558086060c0aa41ff887a21120f4c37d0211076e0918dd88333114456984830a3a0a5207ac0df05a1029627382a8813b03cc745408f89fa14241474089885e10b462480f5083101560ec8496800300046354039872a156a000c0391886303c0e0801103b6325422781ff0806171c2c586150002329c1988323065a2dbc26f8c9b194212bc06384b506d60dc40a78af7193a327c5da803f19fd000660780391886076c64a81ff0b8a19642e386150b1617042e585d703820044201803b00aa3294047832506422dbc6508089096a0dac1b88c51193a327c5da8199013a000420d83e1083a07a40528003035208640f941e98072310c60781c1018e090457b8d9b1b7a325a000c01107da00040638af7007e09a42e88cfe811f303c01c8c4303b632540ff85c50cb2170468281c10022100c02a8ca519361a6c0f4832f19420dc41f683e7176a023c0b18c51041e0cf20f4cc0f0072310c0ff85c50cb200442278c9b1a3e171c2c585c10b9607045b784df05ae090457b8d9b1c4a325a0edc0391886303c0e0801106560ca418f832716de329c64d8ca114961134247808b095e17041f08d0512d5015601c8c43181e070402a8c9506520cac18f8ca716de326c268835a80ab00e46218c0f038200440ff84030b8a0c2418282fb06ba196457b8c9f192e015c2658ca70902296c2878c9b078e0c841ca8ca10bca07a201ccc0f18d600440ed8ca5039e0ccc01c84d1194e134c5b780c715ee01541948c95065a100c65083710bca2ed201cc1db194a303c63581cf07fe325400881bd05f6325c23985c70c2a124c6d780388927076c65283ff092632521ffc3ff09b9134e19584d887ff31ac26c831f1936123c60781db194a073c1ff84d289b3076c6528c9505f61392199c333170a2bda269c32b16dd0cce0ed8ca518d600446078d1d0b8e162c18484d3192a326c26c8ca706660d7c5b744d9981e076c6528c6b002234742e2865914b5076e0ed84d915ed137e5b784df181d13960308c9683b7076c03f44d38612134a26fc35f193513761948ca689b307645318497193e0c1c64a44d3863e3252249c30915ed0dbe003823080732ed401c836f0c8e0bec64f8493192d132e7048c0f194a31ac0e780110652325422482fb192e015c6db8db5176a2dbc1918c9b095e054c1968ca088cb0c2c5978b07060a2c9a185c30b060e1362185ccc9061633021f1c67714760d4a18dca991725082648b824e812b08240088e1f05ce0c6c15f8095073a01fc1e5c917165d025632a800705120f2c151809486370ca432a800700220abc1f1807f122e018418d8b2f05f62c52104c65506460ca419880070022210423283e305ce2e1403082bf034a25f40a780c7041203c4257446580222614420807f066200441968323055e35345c1833d07d625fa0d1c5e501ed016602c800703460ac448c41a3800e08c432a4059800e19542a783cd08ca0a0c0d1805889930d0419a44c78d2204d216ccc7505b2322a257c0331aa612ba261c5230425117601f8db285530aa472443fd83b2064219ec33d11610d4608a83b30f410cf6418893d07fa24fc19e893b0dfe0d4449443fd926e0a34494893d10620cf449d818d049201b405c8698867b20c419e893f031a24f41e18937189225042b9818f051a24a219ec33d127a20c442f835189f20a1c49a433d867a24f42608936867b20c449b818d00de02e434085930b1e16843168351067a24d4171840f077e0f6449c415781721a040ab858e86e70dcc64240bb8a06117405d825a85cf0ff417344bd880237b225dcc750806302a25ccd4d057d12d61b28dc084ff15bc13f8bc2895f00cc0d04475860e11d224ecc6715ca07445fd447585f22c42234c4f9139d119654c8190887703841ac443186f60df419a442b82e222d2169c149078d086e6eb821b08d2173a13ec54f05a5026613e8099030d072e5208417039510160f1841700450f161e28ba887ef05344904341803a0d042a943f1800e24821f4c55d0a250f8622684af14950b5616a82f687bb15345a282f686370c6c27743d585e60bc40048b2087a728044d242a7994e30ec1328be0848b091469d409981320a9c1f08260878b2ebc1848aae876b381c490439d9c36199c25e420192fa024c10081a4813f018c10b409b81d6026c1ea809e826f0e7409b43ab987211242228c3a873b0e74597830119bd0e7617f830b16290e4e1cc839307b50e2e0a983f086db26744c48241108d0d2e24c82f6868713cc1d54133831a01b40ea85d302650c6e2788e1885a712cc169430d8c8a235216cc36519010b460af8104858b0db411a423b938a27844f1817113a107f60638b06812f07dc18d809703f908ce2b7847502dd074e0e781d31555085600883f684230eb411d420b802e10c20f6c1ed03d30f940f441af893a06ba0cdc09b069500960cd802481cf0f1407342078766082a0bbc3b502ed07b616c8cea83d30b6420241d78022270c433824113dd06be1158e8e832b0b44119418187a619da0a1caaf175e0c0c5d5413794ae2c9a098c32900c5030e0d781e880c7030c70480c300fe) (ReplayFast.packedGroup 6 0x5a204dc3bf135502061ca82f301360b9201ec1cf080500ce53c8033152e00f45398329150e0c8c545833114ea0c54682861106122a5417e8a89065a2a4425a8307151a00e4547403d80662a5c1948a87007a29e40408a8b065a0cc45488a75062a34143088599096a0dac0528a8d0c4e2a3a040c03306462a5a01eca8900662a5c1948a87082a104c198832314ea2a2c18a862505f6186454a845102060bbc53d403394f200cc01e8a8701020bf45444081810229d41068033005a10540a68a8b059a09dc31580710c910536019803d150e0c2454a8467060e2a3c0408a75041a018419082f114f62a441ca81c308060d945464081829a17046828c1101010536019802d089a2a0c09fc011039a068201ec03d065629d201ec033063e2a2c16b8a82806729cc0198a95007a2a1c712813f151100f601e8a75063e0c9c03f8a8b152206fc0db4033807a29d40198a87064e0c7c5488a8b036e06fc0e2896d14f500ce01e8a750066083420a814d15220c841688a8a829b00f453a814d0b8e185418b80a505f636dc544414d981200f601e832b150d00f601e8081864a2a2a01ec03d01021054208848f062618ac2e483770379020620a841103f2080c1928a7d15160204195816302ce123c0a78a8715220c4c05283ee827f0bec7048a94815702ac60e411195fe044418284748223044418082ff1605044624f8cb0821f03cc4cd8275132d042e085801113720adc4a38109017a23aa085c10b021e04fc50b410f941a21b405c88eb031a042c037842f040e164c2c78a110b4218b4509857308b637ec3d082e302220a52085ca1510da2834475818d142615d40c7898d10da0a1c4fa84f911d503c654c842881cb0aa4132800081c309ec12840c181f60aa205ec0f3055102961b882a88127238c23c88e0803b0f4400d80e480270ae4158813f1892101c15d801d091631b410981d91c1206fc1438df71ac62f0c066823101261c640088439049e004c229848308b2119c5be804d0132218c40c88650436043c42b4099802201bc72988e080270ae409f8c49003a122c20382131bee0ac4704828717860aec6b1809300260cd46ed809880270ae409f8c49003a122c20382131bee0ac4704828717860aec6b180930682004c04cc45f0471024e2ec8d0306f9007615c813f1892101c15d80a5003a15ac0038df7096e024c003856b0e32095c05b83f681270ae415880930016006c1e8825b017a09ec04c825881270ac415c8de501260f4412d8511050e07da049c677002a03840a6838707c60f1a00ec0a505720ac420382bb003a09fc374854f003612fc264401d814a0ae4158813f002e0aec00e8331096612dc2a7826904fa042c34880f10182042412b81f506ba0a3c0df82011242024c4be81a50b7a100c0fe40c18a9e131a00ec0a508ae101c15c80a5002e099c6b182b1057600742ec837c803b101c2a9852f003a029415c813f18920aec06084bf1bb60b4c6da813508e6077c2a6828e8183101c2a9852f003a029415c8c4905760cd41a0801b02920d52052c2b9056204fc624840705760ca419581e90aa637dc297853106ce0efc16e80a50182004c68c82f31d0103063a08503067a0b2c1ce828703da0004079830c814b0ae41588e431bde029400d8015041603021b3c1e905720d520b6c9d310c623840b689ec86ab07b41108a68841337e41cf41f780fe24820a1ccbf03ed04fe1588c4905760ae41e184070a46148409f81430652153c134869107e1050e09f828d0a460a246d382bb02120f0c2a9835504a20d9c0a1801104110d9e534801119162bcc6408367074d050e1e283d5028510be0c68d8684172e6c105442d897a10620facc4503e9107607e82a888370424557410182022aea1ffc1bf00fe07221f4c0471bd50a2e145854487cf034c07e88ae87c3100c1ae845c81ff100c1ae8dec800b001407f43a7872e0e96069806d01390e3626880c707190e0e0d6821106e233ba1bec2bf188a09a4264428b8aaa0fa20f7c07f155d06de22681ee832f0a2c03f4195837610bc0cb8423032a06da1b4c2b707050d7e0df850083e3223459340cd83e207d40668cbe86670e6c05f4319874e0e9423782f4804b311401242d187ce0b32154c1ed17ae0b445df8307060a0cca0f6cb9f03da2f2c1688bbf06d22af41af830905fa2f7c5e3846706322ce419782a906fa06fc2458cb3090d0df620184e303c50c661af8be106d20df20f6c369157a0d7c5f082d1177e0c645ef82fd178e119c0308ba105e2070c1928321072a2ce40f683cd841a100a1b4c36916720f346df8bc6879b38245ef82d11cd10da61bb841706be2f845cf820d1c122f7c1688bbf08060bec0f18bc7072a37521afc2d100c62ecc1af805980b202521afc2d1177e2e7c01d844f176600440df81a10b8e162c1988b3908060cb4191821117962f5c1af84c3018e2f7c55e82fb06d22f1a18cc2d106310da651f80171a4a38746ea827d15a50b465cf831f17960c9c5ed832917c20cac59c82d106d207ba1d4c3c3017d0b461688e09157a114c0df81c301462e821becabd05ae2eca168c3cd06fa2e7c1948be10752292c2e08d05041a2f7c22482d087530ea41bb8abc83df022c52581ef091e083425783eb07c10f9e224862b1a0a172432b8de708fa347a1d4cbb307520f361958b388753)))) (q (q (ReplayFast.packedGroup 6 0x213c02e83490b3e168c2d285ad0b2a19ec065843f0ae203b402383bf145626aa076c84f031a017404a86811341032e15d82b900ee032c1ce409f80fe122c04f8b2e804b02dc0048024813f122c0a58165055a011c14780ed039a01fc0b7809f065625f204fc13107fe0a0c13d8281042e32fc0ae856f1b1a027c0cd8431045105be03083fe82cb052c48b8095091608120a5c14b02ca01720a5c1b300de05bc02e83ad1092052c42683bf008e0254126416f80ba1304037884882cb059426088c682cb233c0b2804701a6025447a4165877e232c10e867b0c82187c0ad88c680bb017446640ed8916323a023c07f056e011c6768183072e0e9407e80fb00e222ba023c3d300ee03f40c1403f851e122c5918aed101a03b420c400f877201bc00783d91a22145a007c06f01f60aa46d085e515e6004400c89f08017002c037800d191e3824579400d802200644f1400b9136227442e8899003212a413a400983f2009c01f80470086003c006800b0012059413f8217030e2c640c88457056e05bc0da4191832206fc0238027030e2c640fc82b7036b0d3c25d419182ca122a0c3c1b5004e00fc023800908be14b20b7c1bf03920a3c0c882ad050205742b78d8d044e05ba0b2c04700c638cc0c38165083106d6023803f004e21fa0c3c043042e009c01f8047001600242918521030e12841da856e830f011c0138523007e0adc13e80bf1241027e1408227030d009e013826d007e011c02182870512018c04f848b036a07cc19a8b1908c906d6216804704ee009c0848287051200fc145416f836a05bc1b4428b89160efc28c427f808e018a13ec3c10211028e05182c6804f09b4023806304da0adc084835d055a09f401f80470086009c10b8aed06f60efc19a8d93017e086412280ab037e00440d084030b8a17ac174824a84fb09b415b8e33051d09de15b826d897a0254146828708320eb400880070876004c135823b077e004400c881911c2236446a8acf11b908ee433823b11c909ae0088109055e0004186801910ce08ee4f7846913e104060808818806b00d44ad8ac700522cfa00cc26d012a004413b8019050e08ec4e68865022625842ce859f0c7217c413e89e7077e09aa13ec4f71c8a276a135c9e1018203ec157826b13a908ee04a8287003209dc008857102020634037817700f2271c1df89c51aca11e44e541018022215c0b885f502022162060ca690305006613b826d012a004429f8419050e00640608d3107e60cf407c85f5139103066f682a91ca229a4157823a80330254143841904ee09b400889cd10ca25842cf85ad003227846f680c0803334c41f9833d003227aa13bc26d00220eb45768af484db0a3404a42618a56094c14b41d386fe31ea0e3c4671ce507060a78d7282bf057c0c341bb8786335a0cac963030505f66a58e16827b12c45ab413b924a01bc4544125853a0982075c0eb1d2d00162c5859b02a60012076c40f1a2e09b40768124825f0d0c47d84f7123903c6226820d095d0256008800701e205f402c88c102760a244ba8113027a0abc158833d012a26140c480f3025e167c2d6801912fe34bc290851f08322f541f98dec827b05f402c8011051225d400389771786094c000413b82fa016400883ad051225d409d8977118210641f2819512fe04f4336860b0b661bc466b833c832b0fe414882be827705f402c8011075a230407882af067a06240798419056226142b9813b12fe0fcc0c1c109055104ee4c2813b0a5216a4200897a82fb004403f848b073a0f2a080c2af067903c600889810022001c02c80f113da0ac415789ef067a15c447080f901e606244f48d991a5e2fac4f240f1802203c419e82bb00b227b44f7857110c62384036818d02ee27944f689ef0ae218d44ef839d1ac903c60a78013057d01ee03d81bf00fe0164286407b837e016403d82af01e205f40c181010e3105f60df831b00b206fc03f817c81e3094407480f080f701641168719037e01640ca815f00fe0c6c116849d00f62bca0cac22d00fe0afc38c8af3016e04042148c030a9e17642818916820302dc62284290e82065201ac035005e00ec54d407b80e601c4618405980b20adc719807b037e0dd403f81010376071c55581c1155906ee0308055041504060808059056e369c1e741018492016415b8da7072d01ee02c82b7037e01fc03d8da70896074c080407b80b20adc7194059851206fc003807f00b207241ba8d3f04a201fc0088917085a093a02cc289037e01fc6d3805909fa13ec0c8851f00f639246d0822880b306fc6d38011122e0a24003805900fe15bc1288277085a2c646d08523078606ec5988b2f09b6108c0e784d118f613544ef427780fe093a02cc1bf026201620abc115031a01bc0ab42758ae609d433a828b0a261a2c2b185ee84eb15cc331868909ad09a603f8aee84cf0044063858284cb087c0244033806624b2105cab704160c1c1808bb684b30294201421b9cbe302a108c03f0bca1744082420b95620be45594207802212520e3c1cd038e2e2a101c39b0935043e1df82aa806700cc087420180661a1a0fec0330fa107d601985b882ff00cc0bf41ed8066159a0e2c0330b7d070e01985ba837b357c16241ad842206b41c180a517a1069618c82f282cf004419b414d90ce01bc472414580c228ea081c3f9028a) (q (ReplayFast.packedGroup 6 0x97400a8dca82670a7c1158bc281470464051402582c60092098c8ad105a0ef44438131115a22ac33e84f508f20a4a098c5a70c02221c456882d02263844098883f03c222742d388a7075a2bb2098c2af04a6223a090c2cb014a0a9a00bc0170465047e00b811e822b005c11b40e78582039a02bc56f0736015a086c25f08e21312075c393042e07ac6dc40e7827205fa06cc0f303f9035e23e803e81a3114c2414029888a00a4008838c817330e406b8c1c8167008c1c2803280db00246864063889a184a019c0d3008e004c0198063113a0adc14689e3135202540ce806d08fa07542ea85a506a206ec530406380660adc01980d3008e02cc0dd8cd7075a018c00880b9149a0454146899f033a11f409940b9808e034c01980b30376018c2548011031a15cc05c85870cd2165c068828d01cd018e4ee89d700c602ea059c28d051201ec425403381b2011c0698013006602cc2b98397031a0a34496818f12b9036606980f3006502ce079896680670a3408480331096016406c403385120a3408480d30166036404a82ad0065036614680e703dd02ce02c806d03dd026e2b8847f1599011e023810901330f3c15440478576299c04c8571008e299204cc899122a01bc0c682bb14ce018c2048419149e0eb434080bb0b26297433a81bb14ca26f404c8287145902665328e3907a6145a031c2b70031011e14682b7051201ec02e400d86520cc4031809b008e387c0098ad30332026400680b301820cb4008834e816710240b480eb080902666d082f50345003604d8099051a0a1c06980630026387c1d684a5021a036400680b281b3289c51680d9145d04364488899113603662608660816701bc0c689610b4616543408a5319aa294204dc09b00c6011a04dc4011c82100420c832306621004031801315a60bc40598387067608e4091809b020612e2059c06300262b4c17880c501b10266009810d02620b9c569807f0242387c29080b308aa0bc404c410d827a04c470f8095051e0ca41e3848b007e0ffc0a2810d03ed04f62458131012a2b4c70f8329077e0bc40fb4125813a0aa2080c07b051d015e02b82d481db114c56b40e781ce01cc038882281cf212c03788c881b3002c07b40d785f63092066c241013d032617282f680bb0324497807f00ba0adc04a8af2819300fc0a788cd1b4e0652062c123042102962688011014900de61d80371a420ddc0648ccb006e179415480cd19ee105c06240c99b6a00de704803700ae338467c832b05f6332a01bc0c905522e2406b8ccb01b2054c01b8e0919f232441108de90b8e162c18f8d7119c903661938cf681af015c6708e0905f633e2066c3710197088420140c9818a015c67080151c1233e417d8dd9199503167048cf919e60c1417f8ccb00823382057c44d12bd01e60af80b6801f238400789e5014a218c05d89d8801f23840578635057603141e1886313be27bc4f685710772063403780791396003c143839c818b335c057c0af13de0cf4062828913da03e44f4817b018103164e580c9018a27b2064c0af13de0cf46aa80f913be05ec4f440c5851a01ec4c040af954a0652052c095050e029415d833d1396025414682b102d902964f7801911c1027604e83e6813f09e40854099812a2482046c1f1160d012e092825e805f04241cb82a88017004c20b800b0a46122c45c8287005e1764008804b055e12fc12f87188097004412e8718805f148c2458287005e002c008821318da140c04f80af05420f7c025808d055e0822046c1af021202dc073404b8a46122c14388b918da033415782a3021215bc1df80d6805f002c291821318da114c19587df0a060334151813c8017148c2458e09075a105c00584531a060cac3ef8287027a08ec1288719049e0404072821a8017002c0658523091606fc45c8e0901de322c60582590806124416c400b8196148c531848b1c120eb40768007037e084c45c8c6d08ee0a1c09f81010016100c1ae80c1055e0334118809880170324062802f01da0b2412281bf04362fb453b8c35187617640c9804b0a861504052800b0552183c00083250c22036461485cb0aee123c255808d04e6133c120820104e2069a080c10110c904fe5958ad1080609641ae8c4f04d503b6143823a8197148c109824514c6122c704847718ea032c2ec8b07029a30746238b750032099a065c90100170a1c69681e3070e002c06940bb8766055a016c02d027d027e0fc80ba813705241c44065802e0192023c013086900fe01f809f090a03b44d7884f00ba063402380cb057610fc07d857107a605dc04d40ed81da032c01f809f00ee12141d6814b10a206cc223859d0c5a060c1df89ad1ba6268a0a5c03f08f2027a076c03f013e121403f82b708f202540d98af2819700fc065809e807f03b40ae8095056e052c6a8803e8297233c0798930807f03b40ae8095056e032c31982b9055a01fc01f814b102e234445788c5018e03240f2866a829703cc0fd40ed81da05940a5415d82ba05ba065c63300ee03cc065416f891601fc5758c8302cb017406584790365052e076848b0296025448b8baf0bb210641968a4682970adc245841902ba052c5e9415d883210041db414b88020422076c07f007e01fc0768095073a2abc2ec8419065a081a076c2b715da060a065c479119d011e1de809f08f2) (ReplayFast.packedGroup 6 0x148c006800b01da22e400980d1042e114c5ab82a308b20dd40df802b03f20154143802f048e097438c8b7d054e093c120804d018e2d2c0318b50806b03441fa817c804b340c22981d30831005e0128017001500b600781d700323952012c001002e025401280d70026075c0628019067201640f480f6804b000400b8095051a0a1c2ec8013000e035c2db85e50476006401780931c99005e000802706e6009415b8b19021207a46228105016e035412b801700ce117c0df8035001a085c19a82ad1b260864251835d048a035c0ec831d0792013c20f8069007a092c2f385ed0bd218dc30a85c3068a0b6c0168c1280d32b642308b14809f00d4122806915b22c540278613015501a601a835d048a00f4125802f0bce17b42f480690b9618542e181a905b600b45f3403d818e06c200bc025056e003458c800103d2095c10b83350946009c08280dd055a364c6f580b7188a042407a84571a1a089c1158115063a077c048808f002d00960b18109000200946fa832b001a0914349821906ba009c6f580b706e6035c062803d00ce117c0ec81bf064a02ac2018b07196a00b42e085cb01522a7201ec32b001a0d74000802701ae115c06c8061064a25f4122803d198a2c1c65a802d0b8218dc1818cb71926378465c403d880600f40e68b2e80cf01b4000404580e201cc017401d9cf60cac19280450066035c4a480bd0a4e030410782ad003a14441f14045806602c40b181611cf60c94157832b0282002c05e801d008a0d4c1f183a31a69016600988e5012a0a3414382af11c6098c46a402f80b200bc06b8819055a207c035882d105215cc01984011056106441083bf0982019c412406b81ae0ae440c406789e60b0429581ed038a18c4320815a80b300cc009882d105601644148479091a0adc40c4059802620b4295881f0566035c40c4021829e0084084806f083a034a010c06f080200cc010813b08320efc1d6891d121e01c456784a7007d0086200805908320efc1d6803300de0084038803e804306fc143812f1cca19ec320861f00ce01ac01088f911e623dc260815a8043399433c86650ce6197433885f90cf619040b881170042246c4818159055a2372010c2c30ae2062c0108d7b150235f419f82cf1cfe0bac47f8b7f0622103448580a1014e181a02cc419077e0eb4009806f00e2249c468891f050e23f45678910807f00cc01f4011802600cc02c835d0022030415680df06ba0aa41cb80fd01f6092445788b7117e0a1c21540df86ba194c154405986ba0262019c28d00b200cc20c8001008500ce6d38409021200cc1468059082e12b40e540db81ae003a06cc0b102f2009206bc00d044200440fc85d9008500060008c0a819b03341cb409183be01641ee828e808b077c1ff803e808701140218091019701fc2f94091801a302c0228c8f008631d40df85f305f631f46df81cb019501160218c75181601140df81dd15e60244051c307190d024663a800b03f2096420b8c8a808b0dd438c8043190e0d346438c75008a0be463e4045891604640cb810c8087010c0068c911816382402a832b064e0c7c28680d916d5010e0068c9118160aa4195832716d6322c0a980450a0e010a022c32b16d60c9c6458153001a32446058377008703c418f8c7e80730e6413d813c804b009c05b810501be0374048400180020ddc0ed80251c1236dc0068c910072083410a804514a900e6000837703b60f8463a402582c6035c012810880030034648803902c6035c0f48109000200961ae840318e900060b1810906ba0bb406e80b702aa1764012804319fe11340cf8c7505b6184431b81bf1902141c28680a300020ff46b584250912036c15682b9079214f46b64039871e32445b580e70be600e40df83748073039c25d80ef0072105c16c40e79a060ad418f832701b331fc0db8c8a81af07e42ec403d802200f2064c05900b902f620b8527078d02d61a68c868167046c07340a78ae214a41f585470d121a0c33a81c3099a144a04dc1850135012602480468063003422140058062001204ec2030add026e02d81a48113085c09980ea80bb035c02e406d80b2122a023c06d012a0adc15c82ad037202240238833047e20ea023c059086615c404d823f111614ac09c882901f203cc0c48175114a366421b8046813721ac2958139103615c407c80f3031205d44388d99021605ec437408980b210cc2b88249047a0d7c0c58a0700fa011c47680f9013628740bd8a1880db00fc02cc0a7012a022415b8109004e041408e8059050a0a240ff8113013a0624156806d06da02d412980d9027204b442640a78112016414280bd013b022402c805d012a0adc4958241105d02260928089012a0adc053851f0222118c09f80b3004e311407a811f0192027209fc111014e118c04a82ad056e0494044813f028a02740a48033035a126422f4149868e0d2c1c441458222029c09281191b4e220404e413f804e05ca088c289014e044404ec125011201fc02c8095056e10b46d3809d0415044611284670761029e03f8125011204442928441014e13fc0de4125812a0adc291808900fe04941e08518824b016411781248147148c2834089851204fc04a845306ea292469f84870146079c044413f812a0adc25681e9055a01fc09f800d0656085c0998e80827f0ea4256413d84b6))) (q (ReplayFast.packedGroup 6 0x2b4006803b050e0ab400f825d070e08e42338d15013a120c15282e4801b083c000801d047100160198003000e003410b8c6d1172002c0ec800502a200e401882990036005404d80450081001600180070066003410b8c6d0016010c01682b9056e0a1c1568239000a093c0e380c7009a003c1df803c800f0774001c007065614540038dbf0005001e003800d0086004401182a7049e0b2c002831f005100460038043001a07e468c81231a42012c028805300460a9c165800509a20c7c008808b1a3e195c6828be307920da2003c00700460fea003c5150086001c0118134800f003410b8d19082e0cd4251831d0102040c1c3800680470034011402980520042027c099009e0aa200fc047051a0a1c15682b9001e090404c400f801e10741eb40078132007c268800680ab142c1474023855a02241438022809f086406640478432011a001c0030171013610c81428097000c1d540018a220002024c0c30001011610c83da808331bc000403d817e000201dc219009100e60018c14806f08d400040358006301a015c2270001009e0018ac2804b000c605401f800630ea008c0031851001e0018c38800b2d2c001c0070006001400881cd039e01b45974011804a001c0028af303a2323c0058c75002e028a003c03f0007000c012832f002e1062001c00d000e0094122801701ae06fc01a8003171200440028b31018e0d8c1908ce480230034001800500222cc2001c025037e001c00b8035004e00140018b0715520f341ae8c850119000e0df80d7001a001c0128017006a091400880ff07ca00144ad81a10b8e162c2708cc116ea031c16b81671946000c043808500ea1bc41908127025216b454281f48023001c0df800d004a005c01a80d7005600440138245000a256c0d085c70b16007c1838b7502ce0c0465a846708be16bc03c8083075d007e01281bf001a001c00b8035004e091406b8cc1170233bc20180c7003e0d740e08ca2802300146788b2f060e3322003c007002e00e2003c32b001a00ac005803b000e0e4400880368077001c5ee40118016004400382d7063e0af201bc00708d500ae002803708ee00ac0ef4037806e009401cc0cf083100ae23b8061005500de00b8025800e0392008c007000a05aa003c0070656004401c8007001600140068287051a077c06b80e101d211b4116829b055a0abc06083e90086099408784ac8023001c0058011004600da008c0070016009400840398656001a01ac0050169001e003803508420abc00380351a5a005c0848401070100de080803e806b0a1c13d803f07fe0a24245402384f60042003c007065e0072003c037006a035c003804300da06fc1438d2d0046100a01bc035005b148c06b8043005a0dd201ac035000a119201ac0d7000e0034021802b006a0e84070821f066615ba01ac02b000a00d4184803706ba0d5c51e4035800a00d401bc1c9080500d61ae835712a9001e0038c7501ae00d401b806d050e0a3469688b9070a008c121825d00de0ab442e40378616001a01acc7501ae00d41ba8523005b298c45c828704ba0a6c15682b106de00b201acc75000e07340028cc9005603240ef8287067203840748333044500ae00280f6800f2c1c002c0c501ca001c00281231a420144025842709da0d841704005800e048c69080510086012c21382e100560aa40038329001602bc06b83770256171c32585c10b960cac5c2804100fe0d741bc803519be2e1c6258cf51b3606ac1c58005043209bc0758018806b001c1948123014a0e64143825a8057001c1948036800f001c0628d19001a0ddc38c824512020a9c704803b07f604d4165812109a2102c10c802a800f03140918377007e0a1c1ac825b055a001c021402b9b7e28fc10b84a100ad0096006803880230ffc01f400f826220f441a8171106d000600082ad004a0004156803301ae003c02289c0800300d4015801300020044478803311de0a1c0b888e6805700ac0198013144621dc510800100220a1c27c89fe805700d40158033143e15c401e80da805700040088035006600ac43a818d01ae270415b894f02720a1c4fe811304c202cc305402b8ae600d401584a9007a011642a8001002213e414389b4807b000400882b7050e05c44348943031a03cc07c807d1b3227e4085817b13ed00ae2b98001002200d4295802b056e0a1c0b8854510d2250c34480f30b420d22015c03d02162bb401e810b0ae60efc06b8855005626ec23c806f0c9d00f601a852b077615cc2a2868b0cca1a2433a847904a900d601e8945056e00d201ec86b031600cc50480131416281c2ba8001002223a414380f301f227cc6cc8a0510f6280c0bd810a806b035c4db402581ae234a000c1bf000201140084001804a004402382b7006601fc01a84010832122c0008269155e25c40798076806b027c20d40258022009406b807110a900ae42a818d11a5009606b800f004a2704008847b008e122c134402580220a2403d4011804a24ac15b8010804b004c4ca8843008e00941f283ed0832042c1df898b118602ec4c740258066011c245805d19120c9c065401181ae25ca005c4ad00160cac02a802508a6382400683750a46085c06888b918da004c5ab82a302fa040c0158287006a097438c824f063e004403783d705be051c1df8065012d00ae70480250656) (q (ReplayFast.packedGroup 3 0x411d401180020252007c00101250036000833c8017000448b40098002219a003c00111b1001600088e280072374000c003006600042458005002e119409b80e311b60ffc02e8035008e026c0074005800600cc000848b00aa00fa001c07f000300140008003002e001c0628136800f00cc0058537007100160008003002e001400580c50071001600180c503bd000600281d90006031400b800908ca038c1ad8001005634240244005800603140ef845f00b6017c03c4003800a000c005800703b2003405a810700720c9419783890302026c058804f001f194401b400d8006002c0028033000e0cbc01288b90162) (ReplayFast.packedGroup 2 0x26035c0008009005e005c01240018016004401980d7050e005401283ad002e003c00c80050a2e0034000867b077e0084003860d061e000a00ac03301ae004c00a40118832035c20484010001002e06b801100fe002c01340018002030200cc00100b1005e0008018802b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22259 : (runProg 6 (evenMask 217) (s22259,get4 s22259 0) p22259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6229 := (m.poolC false [17, 57] [30] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h58 h76 h82 h88 h90 h96 h100 h102 h104 h112 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u96 (R u79 Z794 79) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96) u128 128)
  have u92 := (R (R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96) u128 128)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u28 := (R u92 Z1394 92)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s22259 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4706,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1082,Z5447,Z1082,Z1082⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z7209 u82 82) u88 88),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,Z3579⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z4833 u72 72),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u92 Z1375 92),(R Z6387 u88 88),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2669,(R (R (R Z7556 u58 58) u88 88) u122 122),Z2669,Z2669⟩,Z3868⟩,⟨⟨Z492,(R Z4995 u76 76),Z492,Z492⟩,⟨(R u36 Z1827 36),Z6844,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u127 Z3051 127),Z4130⟩,⟨⟨(R u79 Z747 79),(R Z5205 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2183 u122 122),(R (R Z7030 u58 58) u122 122),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3328,Z4350⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4743 u72 72) u76 76) u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R Z5507 u120 120),Z1142,Z1142⟩,⟨(R u49 Z2524 49),(R Z7262 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3660⟩,⟨⟨Z249,(R Z4892 u72 72),Z249,Z249⟩,⟨(R u94 Z1481 94),Z6721,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2744 113),(R (R Z7629 u58 58) u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z5048 u76 76) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6873 u58 58) u122 122),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u92 Z3107 92),Z4184⟩,⟨⟨Z887,(R (R Z5289 u103 103) u120 120),Z887,Z887⟩,⟨Z2229,(R (R Z7067 u58 58) u122 122),Z2229,Z2229⟩,Z3434,Z4462⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4768 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1192,(R Z5695 u120 120),Z1192,Z1192⟩,⟨(R u113 Z2540 113),(R (R (R Z7319 u58 58) u88 88) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3722⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4921 u76 76),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6749 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),(R (R Z7762 u58 58) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4028 u72 72)⟩,⟨⟨(R u79 Z645 79),Z5087,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2084,(R Z6908 u82 82),Z2084,Z2084⟩,Z3185,Z4246⟩,⟨⟨Z971,Z5325,Z971,Z971⟩,⟨Z2271,Z7139,Z2271,Z2271⟩,Z3488,(R Z4622 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4794 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1286 u90 90),Z5842,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2610 49),Z7486,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3827⟩,⟨⟨(R u65 Z440 65),(R (R Z4949 u76 76) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1762 u100 100),Z6790,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2927 49),(R (R Z7796 u58 58) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4076 u76 76)⟩,⟨⟨(R u94 Z705 94),(R Z5170 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2138,(R Z6950 u88 88),Z2138,Z2138⟩,(R u63 Z3239 63),Z4294⟩,⟨⟨Z1023,Z5401,Z1023,Z1023⟩,⟨(R Z2345 u111 111),(R (R Z7172 u58 58) u122 122),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3540,(R Z4662 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4723 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1089,Z5452,Z1089,Z1089⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z7213 u82 82) u88 88),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3594⟩,⟨⟨(R u1 Z200 1),(R Z4842 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z6599 u58 58) u122 122),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2697 u100 100),(R Z7561 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3876⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5029 u76 76) u103 103),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u36 Z1834 36),Z6848,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u127 Z3062 127),Z4144⟩,⟨⟨(R u15 Z759 15),Z5210,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z2188 u122 122),(R (R Z7036 u58 58) u122 122),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3375,Z4368⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4748 u72 72) u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R (R Z5629 u103 103) u120 120),Z1168,Z1168⟩,⟨(R u113 Z2528 113),(R (R (R Z7271 u58 58) u82 82) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3668⟩,⟨⟨(R Z272 u38 38),(R (R Z4901 u72 72) u120 120),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1492,(R (R Z6730 u58 58) u122 122),Z1492,Z1492⟩,⟨Z2768,Z7733,Z2768,Z2768⟩,(R Z3982 u72 72)⟩,⟨⟨Z583,Z5057,Z583,Z583⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6878,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u63 Z3127 63),Z4192⟩,⟨⟨Z940,Z5297,Z940,Z940⟩,⟨(R Z2240 u111 111),(R Z7085 u88 88),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3445,(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4776 u72 72) u103 103),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1201,(R Z5705 u120 120),Z1201,Z1201⟩,⟨(R u49 Z2545 49),Z7389,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3746⟩,⟨⟨Z370,(R Z4930 u76 76),Z370,Z370⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6755 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2850 127),(R (R Z7767 u58 58) u122 122),(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨(R u79 Z659 79),Z5096,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2112,(R Z6915 u82 82),Z2112,Z2112⟩,(R Z3201 u30 30),Z4254⟩,⟨⟨Z977,Z5347,Z977,Z977⟩,⟨Z2295,Z7149,Z2295,Z2295⟩,Z3496,(R Z4630 u103 103)⟩⟩,⟨⟨⟨(R u36 Z150 36),(R Z4800 u72 72),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5855,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u113 Z2624 113),(R Z7499 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3831⟩,⟨⟨(R u65 Z449 65),(R Z4954 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u36 Z1772 36),(R Z6797 u88 88),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2955 113),Z7837,(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z719 u80 80),(R Z5180 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z2145,(R Z6957 u88 88),Z2145,Z2145⟩,(R u127 Z3253 127),(R Z4303 u120 120)⟩,⟨⟨Z1052,(R Z5409 u120 120),Z1052,Z1052⟩,⟨Z2355,(R Z7183 u82 82),Z2355,Z2355⟩,Z3546,Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4728 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 Z1111 94),Z5488,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7248 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3632⟩,⟨⟨(R u65 Z221 65),(R (R Z4876 u72 72) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1447,(R (R Z6699 u58 58) u122 122),Z1447,Z1447⟩,⟨(R u49 Z2707 49),(R (R (R Z7566 u58 58) u88 88) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3880⟩,⟨⟨Z512,(R (R Z5035 u76 76) u103 103),Z512,Z512⟩,⟨Z1871,Z6853,Z1871,Z1871⟩,(R Z3092 u58 58),Z4164⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5219 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2212,(R Z7040 u82 82),Z2212,Z2212⟩,Z3393,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4752 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5640 u120 120),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u113 Z2532 113),(R Z7285 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3684⟩,⟨⟨(R u102 Z293 102),(R Z4905 u76 76),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u96 (R u94 Z1530 94) 96),Z6738,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R Z2779 u38 38),Z7738,(R Z2779 u38 38),(R Z2779 u38 38)⟩,(R Z3998 u72 72)⟩,⟨⟨(R Z589 u28 28),Z5071,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6883 u58 58) u122 122),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u127 Z3152 127),Z4208⟩,⟨⟨Z950,(R Z5311 u120 120),Z950,Z950⟩,⟨(R u36 Z2250 36),(R Z7093 u88 88),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3455,Z4494⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4782 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1235,(R Z5821 u103 103),Z1235,Z1235⟩,⟨(R u113 Z2568 113),(R (R Z7422 u58 58) u122 122),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3765⟩,⟨⟨(R Z378 u40 40),(R Z4936 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z6763 u58 58) u82 82) u122 122),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2872,Z7784,Z2872,Z2872⟩,(R Z4048 u72 72)⟩,⟨⟨Z680,Z5101,Z680,Z680⟩,⟨Z2121,(R (R Z6931 u58 58) u122 122),Z2121,Z2121⟩,(R u94 Z3223 94),Z4266⟩,⟨⟨Z986,Z5356,Z986,Z986⟩,⟨Z2327,Z7163,Z2327,Z2327⟩,Z3506,(R Z4643 u103 103)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4808 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1355,(R (R Z6025 u58 58) u122 122),Z1355,Z1355⟩,⟨(R u113 Z2635 113),(R Z7528 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3858⟩,⟨⟨Z459,(R Z4965 u76 76),Z459,Z459⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6804 u88 88),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z3018,(R (R Z7847 u58 58) u122 122),Z3018,Z3018⟩,(R Z4114 u76 76)⟩,⟨⟨(R u15 Z731 15),(R Z5191 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2154,Z6992,Z2154,Z2154⟩,(R u63 Z3265 63),Z4310⟩,⟨⟨Z1071,Z5417,Z1071,Z1071⟩,⟨(R (R Z2374 u38 38) u48 48),(R Z7193 u82 82),(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,Z3564,(R Z4682 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4735 u72 72) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R Z5496 u120 120),Z1129,Z1129⟩,⟨(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),(R Z7254 u82 82),(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128),(R (R u112 (R (R Z2503 u80 80) u111 111) 112) u128 128)⟩,Z3644⟩,⟨⟨(R u65 Z237 65),(R (R Z4886 u72 72) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1471 u30 30),Z6713,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2733 113),Z7609,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3884⟩,⟨⟨(R u15 Z531 15),(R Z5041 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1896 u38 38),Z6861,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R Z3096 u28 28),Z4172⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5244 u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2219,(R Z7049 u82 82),Z2219,Z2219⟩,Z3399,Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4761 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1185,(R Z5651 u120 120),Z1185,Z1185⟩,⟨(R u113 Z2536 113),(R (R (R Z7291 u58 58) u82 82) u122 122),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3716⟩,⟨⟨(R u15 Z309 15),(R Z4914 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z6744,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u102 Z2798 102),Z7756,(R u102 Z2798 102),(R u102 Z2798 102)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R u15 Z621 15),Z5081,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1998 u40 40),(R (R Z6900 u58 58) u122 122),(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u127 Z3164 127),Z4230⟩,⟨⟨Z966,Z5320,Z966,Z966⟩,⟨(R u36 Z2257 36),Z7131,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3462,Z4506⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4787 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1277,(R (R Z5835 u103 103) u120 120),Z1277,Z1277⟩,⟨Z2594,Z7459,Z2594,Z2594⟩,Z3813⟩,⟨⟨(R u1 Z414 1),(R (R Z4944 u76 76) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,(R (R Z6778 u58 58) u122 122),Z1712,Z1712⟩,⟨(R Z2882 u40 40),Z7791,(R Z2882 u40 40),(R Z2882 u40 40)⟩,(R Z4060 u76 76)⟩,⟨⟨(R Z695 u30 30),(R Z5135 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2134,Z6944,Z2134,Z2134⟩,(R u63 Z3234 63),Z4286⟩,⟨⟨(R u92 Z1005 92),(R (R Z5394 u103 103) u120 120),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2341,Z7167,Z2341,Z2341⟩,Z3521,Z4650⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4826 u72 72),(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R Z1366 u28 28),(R (R (R Z6231 u58 58) u82 82) u122 122),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z2664 36),(R Z7536 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3862⟩,⟨⟨Z474,(R (R Z4988 u76 76) u120 120),Z474,Z474⟩,⟨(R u36 Z1820 36),Z6839,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z3042,(R (R Z7852 u58 58) u122 122),Z3042,Z3042⟩,Z4122⟩,⟨⟨(R u15 Z737 15),(R Z5200 u103 103),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2173,Z7007,Z2173,Z2173⟩,Z3319,(R Z4340 u103 103)⟩,⟨⟨Z1076,Z5438,Z1076,Z1076⟩,⟨(R u112 Z2378 112),(R (R (R Z7201 u58 58) u82 82) u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3572,Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1083,Z5448,Z1083,Z1083⟩,⟨(R u112 Z2386 112),(R (R Z7210 u82 82) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3589⟩,⟨⟨Z194,(R (R Z4835 u72 72) u120 120),Z194,Z194⟩,⟨(R u92 Z1376 92),(R (R (R Z6399 u58 58) u88 88) u122 122),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2694 u100 100) u120 120),(R Z7558 u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3873⟩,⟨⟨Z503,(R Z4996 u76 76),Z503,Z503⟩,⟨(R u36 Z1828 36),Z6845,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u127 Z3056 127),Z4138⟩,⟨⟨(R u79 Z748 79),Z5206,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2185 u122 122),(R (R Z7033 u58 58) u122 122),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3352,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4744 u72 72) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1153,Z5508,Z1153,Z1153⟩,⟨(R u113 Z2525 113),(R Z7263 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3661⟩,⟨⟨Z261,(R Z4893 u72 72),Z261,Z261⟩,⟨(R u94 Z1482 94),Z6722,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2745 113),Z7630,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R (R Z3976 u72 72) u76 76)⟩,⟨⟨(R u79 Z557 79),(R Z5049 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6875,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u92 Z3117 92),Z4186⟩,⟨⟨Z917,(R Z5290 u103 103),Z917,Z917⟩,⟨(R Z2236 u111 111),Z7080,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3436,Z4464⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4769 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,Z5696,Z1194,Z1194⟩,⟨Z2541,(R (R Z7331 u58 58) u122 122),Z2541,Z2541⟩,Z3724⟩,⟨⟨Z356,(R Z4922 u76 76),Z356,Z356⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6750 u82 82) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),Z7763,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u79 Z646 79),Z5089,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2107,(R Z6909 u82 82),Z2107,Z2107⟩,Z3191,Z4248⟩,⟨⟨Z973,Z5326,Z973,Z973⟩,⟨(R u112 Z2274 112),Z7140,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3489,(R Z4624 u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z4796 u72 72) u120 120),Z141,Z141⟩,⟨Z1287,Z5845,Z1287,Z1287⟩,⟨(R u113 Z2621 113),(R (R Z7488 u58 58) u122 122),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3828⟩,⟨⟨(R u65 Z441 65),(R Z4950 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1765,Z6791,Z1765,Z1765⟩,⟨(R u49 Z2932 49),(R (R Z7816 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨(R u94 Z714 94),(R Z5175 u120 120),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z2140,(R Z6954 u88 88),Z2140,Z2140⟩,(R u63 Z3241 63),Z4296⟩,⟨⟨Z1025,Z5402,Z1025,Z1025⟩,⟨(R Z2347 u111 111),(R (R Z7174 u82 82) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3542,(R Z4663 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4724 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1092,Z5453,Z1092,Z1092⟩,⟨(R u112 Z2390 112),(R (R (R (R Z7214 u58 58) u82 82) u88 88) u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3595⟩,⟨⟨(R u1 Z201 1),(R (R Z4846 u72 72) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 Z1429 92),(R (R Z6627 u58 58) u122 122),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R (R Z7563 u58 58) u88 88) u122 122),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3877⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5031 u76 76) u103 103),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u36 Z1838 36),Z6850,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u127 Z3063 127),(R Z4158 u103 103)⟩,⟨⟨(R u15 Z760 15),(R Z5214 u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2189,(R Z7037 u82 82),Z2189,Z2189⟩,Z3378,Z4422⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4749 u72 72) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1171,(R Z5630 u103 103),Z1171,Z1171⟩,⟨(R u113 Z2529 113),(R Z7279 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3670⟩,⟨⟨(R Z273 u38 38),(R (R Z4902 u72 72) u120 120),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1499 u95 95),(R Z6731 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2776 u38 38),Z7735,(R Z2776 u38 38),(R Z2776 u38 38)⟩,(R Z3984 u72 72)⟩,⟨⟨(R Z586 u28 28),Z5058,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6880 u58 58) u122 122),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u63 Z3128 63),Z4194⟩,⟨⟨Z941,(R Z5300 u120 120),Z941,Z941⟩,⟨(R Z2241 u111 111),(R Z7086 u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3451,Z4486⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4777 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1203 u32 32),(R Z5706 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u49 Z2547 49),(R (R Z7396 u58 58) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3747⟩,⟨⟨Z374,(R Z4931 u76 76),Z374,Z374⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6759 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7768 u58 58) u122 122),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,(R Z4042 u72 72)⟩,⟨⟨(R u79 Z660 79),Z5097,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2113,(R (R (R Z6916 u58 58) u82 82) u122 122),Z2113,Z2113⟩,(R (R Z3202 u30 30) u58 58),Z4256⟩,⟨⟨Z980,(R Z5349 u120 120),Z980,Z980⟩,⟨Z2300,(R (R Z7151 u58 58) u122 122),Z2300,Z2300⟩,Z3498,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4801 u72 72),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5860 u120 120),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u113 Z2632 113),(R (R (R Z7500 u58 58) u88 88) u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3832⟩,⟨⟨(R u65 Z450 65),(R Z4959 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u36 Z1773 36),(R Z6801 u88 88),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2956 113),(R (R Z7839 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5181,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2147,(R (R (R Z6958 u58 58) u88 88) u122 122),Z2147,Z2147⟩,(R u127 Z3254 127),(R Z4304 u120 120)⟩,⟨⟨Z1057,Z5410,Z1057,Z1057⟩,⟨Z2358,(R Z7185 u82 82),Z2358,Z2358⟩,Z3547,Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1112,(R Z5491 u120 120),Z1112,Z1112⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7251 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3635⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1468 u30 30),(R (R Z6705 u58 58) u122 122),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2719 49),Z7594,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3881⟩,⟨⟨(R u15 Z518 15),(R Z5036 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1892 u38 38),Z6854,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R (R Z3093 u28 28) u58 58),Z4166⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5220,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2214,(R Z7043 u82 82),Z2214,Z2214⟩,Z3394,Z4442⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4753 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5641,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u113 Z2533 113),(R (R (R Z7286 u58 58) u82 82) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3686⟩,⟨⟨(R Z294 u72 72),(R Z4906 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u94 Z1534 94),Z6739,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u102 Z2787 102),Z7739,(R u102 Z2787 102),(R u102 Z2787 102)⟩,(R Z4000 u72 72)⟩,⟨⟨(R Z590 u28 28),Z5073,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u102 Z1969 102),(R Z6884 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u127 Z3153 127),(R Z4222 u103 103)⟩,⟨⟨Z960,Z5312,Z960,Z960⟩,⟨(R u36 Z2251 36),(R (R (R Z7094 u58 58) u88 88) u122 122),(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3456,Z4496⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4783 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u26 Z1236 26),(R Z5822 u103 103),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u113 Z2570 113),Z7444,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3774⟩,⟨⟨(R Z379 u40 40),(R Z4937 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6765 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2874,Z7788,Z2874,Z2874⟩,(R Z4050 u76 76)⟩,⟨⟨Z689,Z5120,Z689,Z689⟩,⟨Z2125,(R Z6932 u88 88),Z2125,Z2125⟩,(R (R Z3224 u122 122) u128 128),Z4268⟩,⟨⟨Z989,(R Z5360 u120 120),Z989,Z989⟩,⟨Z2328,Z7164,Z2328,Z2328⟩,Z3512,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4810 u72 72) u120 120),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1356,(R (R Z6027 u58 58) u122 122),Z1356,Z1356⟩,⟨(R u113 Z2636 113),(R Z7529 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3859⟩,⟨⟨(R u26 Z471 26),(R (R Z4983 u76 76) u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z6805 u58 58) u88 88) u122 122),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z3024 63),(R (R Z7848 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4116 u76 76)⟩,⟨⟨(R u15 Z732 15),Z5193,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2166,Z6998,Z2166,Z2166⟩,(R u63 Z3266 63),Z4312⟩,⟨⟨Z1072,Z5431,Z1072,Z1072⟩,⟨(R u112 Z2375 112),(R Z7194 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3566,(R Z4684 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4736 u72 72) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1130,Z5497,Z1130,Z1130⟩,⟨(R u49 Z2510 49),(R Z7255 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3652⟩,⟨⟨(R u65 Z238 65),(R Z4887 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1478 94),(R Z6714 u82 82),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2738 113),(R (R Z7611 u58 58) u122 122),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3885⟩,⟨⟨(R u79 Z550 79),(R (R Z5044 u76 76) u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1906 102),(R (R Z6862 u58 58) u122 122),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R (R Z3097 u28 28) u58 58),(R Z4178 u120 120)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5251,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2223,(R Z7050 u82 82),Z2223,Z2223⟩,Z3418,Z4452⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4765 u72 72) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,(R Z5685 u103 103),Z1186,Z1186⟩,⟨(R u113 Z2537 113),(R (R (R Z7292 u58 58) u82 82) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3718⟩,⟨⟨(R u15 Z320 15),(R (R Z4918 u76 76) u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z6745,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u102 Z2799 102),(R (R Z7758 u58 58) u122 122),(R u102 Z2799 102),(R u102 Z2799 102)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨(R u15 Z622 15),Z5082,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2001 u40 40),(R Z6902 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3166 127),Z4232⟩,⟨⟨Z967,Z5321,Z967,Z967⟩,⟨Z2258,Z7132,Z2258,Z2258⟩,Z3463,Z4508⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4791 u72 72) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1282 u90 90),(R (R Z5836 u103 103) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u49 Z2596 49),(R (R Z7467 u58 58) u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3817⟩,⟨⟨(R u1 Z426 1),(R Z4945 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1737 u38 38),(R Z6779 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2883 u40 40),(R (R Z7793 u58 58) u122 122),(R Z2883 u40 40),(R Z2883 u40 40)⟩,(R Z4062 u76 76)⟩,⟨⟨(R Z697 u30 30),Z5136,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2135,(R (R Z6945 u58 58) u122 122),Z2135,Z2135⟩,(R u63 Z3235 63),Z4288⟩,⟨⟨Z1006,(R Z5395 u103 103),Z1006,Z1006⟩,⟨(R Z2342 u111 111),(R (R Z7169 u58 58) u122 122),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3525,Z4652⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R (R Z4830 u72 72) u103 103),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u92 Z1369 92),(R (R Z6291 u58 58) u122 122),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2665,(R Z7537 u88 88),Z2665,Z2665⟩,Z3863⟩,⟨⟨(R u26 Z475 26),(R Z4989 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u36 Z1821 36),Z6840,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u127 Z3045 127),Z4124⟩,⟨⟨(R u15 Z738 15),Z5201,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2175,(R (R Z7008 u58 58) u122 122),Z2175,Z2175⟩,Z3320,Z4342⟩,⟨⟨Z1077,(R Z5440 u120 120),Z1077,Z1077⟩,⟨Z2381,(R (R Z7202 u82 82) u88 88),Z2381,Z2381⟩,Z3574,(R Z4698 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4721 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1086,Z5449,Z1086,Z1086⟩,⟨(R u112 Z2387 112),(R (R Z7211 u82 82) u88 88),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3591⟩,⟨⟨(R u1 Z195 1),(R Z4836 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1393 u95 95),Z6537,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2695 u120 120),(R Z7559 u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3874⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4999 u76 76) u120 120),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u36 Z1832 36),Z6846,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u127 Z3057 127),Z4140⟩,⟨⟨(R u79 Z751 79),Z5207,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2186 u122 122),Z7034,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3357,Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4745 u72 72) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5596,Z1154,Z1154⟩,⟨(R u113 Z2526 113),(R (R (R Z7264 u58 58) u82 82) u122 122),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3663⟩,⟨⟨(R Z270 u38 38),(R (R Z4895 u72 72) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 Z1483 94),Z6728,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2753,(R (R Z7631 u58 58) u122 122),Z2753,Z2753⟩,(R Z3978 u72 72)⟩,⟨⟨(R Z562 u76 76),(R (R Z5054 u76 76) u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6876,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R (R Z3118 u122 122) u128 128),Z4188⟩,⟨⟨Z922,(R Z5295 u120 120),Z922,Z922⟩,⟨(R Z2237 u111 111),(R (R Z7081 u58 58) u122 122),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3437,Z4468⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4771 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1195,(R Z5699 u120 120),Z1195,Z1195⟩,⟨(R u49 Z2542 49),Z7354,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3733⟩,⟨⟨Z359,(R Z4925 u76 76),Z359,Z359⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6751 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),(R (R Z7765 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z648 79),Z5090,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2108,(R Z6912 u82 82),Z2108,Z2108⟩,(R (R Z3199 u30 30) u58 58),Z4250⟩,⟨⟨Z974,Z5345,Z974,Z974⟩,⟨(R u112 Z2280 112),Z7141,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3491,(R Z4626 u103 103)⟩⟩,⟨⟨⟨Z146,(R Z4797 u72 72),Z146,Z146⟩,⟨(R u26 Z1296 26),(R Z5850 u120 120),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u113 Z2622 113),(R Z7497 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3829⟩,⟨⟨(R u65 Z446 65),(R Z4951 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u36 Z1770 36),(R Z6793 u88 88),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2952 113),(R (R Z7817 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4096 u76 76)⟩,⟨⟨(R u94 Z716 94),Z5176,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z2141,(R Z6955 u88 88),Z2141,Z2141⟩,(R u63 Z3242 63),(R Z4301 u120 120)⟩,⟨⟨Z1046,(R Z5405 u120 120),Z1046,Z1046⟩,⟨Z2348,(R Z7175 u82 82),Z2348,Z2348⟩,Z3543,(R Z4664 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4725 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5481 u103 103),Z1095,Z1095⟩,⟨(R u102 Z2391 102),(R Z7223 u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3613⟩,⟨⟨(R u1 Z212 1),(R Z4847 u72 72),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R (R Z6671 u58 58) u122 122),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7564 u88 88),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3878⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5033 u76 76) u103 103) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R u36 Z1840 36) u40 40),Z6851,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,Z3068,(R Z4160 u103 103)⟩,⟨⟨(R u15 Z763 15),Z5215,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2209,(R Z7038 u82 82),Z2209,Z2209⟩,Z3380,Z4424⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4750 u72 72) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1174,(R Z5635 u120 120),Z1174,Z1174⟩,⟨(R u113 Z2530 113),(R (R (R Z7282 u58 58) u82 82) u122 122),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3680⟩,⟨⟨(R u102 Z283 102),(R Z4903 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z6732,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R Z2777 u38 38),Z7736,(R Z2777 u38 38),(R Z2777 u38 38)⟩,(R Z3986 u72 72)⟩,⟨⟨Z587,Z5066,Z587,Z587⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6881,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,(R u63 Z3140 63),Z4202⟩,⟨⟨Z948,Z5301,Z948,Z948⟩,⟨Z2242,(R Z7091 u88 88),Z2242,Z2242⟩,Z3452,Z4488⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4778 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1204 u32 32),(R Z5817 u103 103),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u49 Z2548 49),(R Z7398 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3756⟩,⟨⟨(R Z375 u40 40),(R (R Z4934 u76 76) u120 120),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6761 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2860,Z7773,Z2860,Z2860⟩,(R Z4044 u72 72)⟩,⟨⟨Z669,(R Z5099 u120 120),Z669,Z669⟩,⟨Z2115,Z6922,Z2115,Z2115⟩,(R (R Z3203 u30 30) u58 58),Z4262⟩,⟨⟨Z982,Z5350,Z982,Z982⟩,⟨Z2313,Z7159,Z2313,Z2313⟩,Z3500,(R (R Z4638 u103 103) u120 120)⟩⟩,⟨⟨⟨Z158,(R Z4806 u72 72),Z158,Z158⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5861 u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u113 Z2633 113),(R Z7522 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3854⟩,⟨⟨(R u65 Z452 65),(R (R Z4963 u76 76) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1783,(R Z6802 u88 88),Z1783,Z1783⟩,⟨(R u113 Z2958 113),(R (R Z7841 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u15 Z728 15),Z5185,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2149,Z6968,Z2149,Z2149⟩,(R u127 Z3257 127),Z4306⟩,⟨⟨Z1064,(R Z5415 u120 120),Z1064,Z1064⟩,⟨Z2367,(R (R (R Z7187 u58 58) u82 82) u122 122),Z2367,Z2367⟩,Z3550,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4733 u72 72) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u94 Z1122 94),Z5492,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7252 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3639⟩,⟨⟨(R u65 Z226 65),(R (R Z4881 u72 72) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1469 u30 30),(R (R Z6707 u58 58) u122 122),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2727 113),(R (R Z7596 u58 58) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3882⟩,⟨⟨(R u15 Z519 15),(R (R Z5039 u76 76) u120 120),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1893 u38 38),(R (R Z6855 u58 58) u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R (R Z3094 u28 28) u58 58),Z4168⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5221,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2217,(R Z7045 u82 82),Z2217,Z2217⟩,Z3395,Z4444⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4755 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5644 u120 120),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u113 Z2534 113),(R (R (R Z7289 u58 58) u82 82) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3688⟩,⟨⟨Z300,(R Z4908 u76 76),Z300,Z300⟩,⟨(R u94 Z1536 94),Z6742,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u102 Z2789 102),(R (R Z7740 u58 58) u122 122),(R u102 Z2789 102),(R u102 Z2789 102)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z591 u28 28),Z5075,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u102 Z1975 102),(R Z6887 u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u127 Z3154 127),(R Z4224 u103 103)⟩,⟨⟨Z961,Z5314,Z961,Z961⟩,⟨Z2252,(R (R Z7106 u58 58) u122 122),Z2252,Z2252⟩,Z3458,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4784 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1238 26),(R Z5826 u103 103),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u113 Z2573 113),Z7450,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3794⟩,⟨⟨Z406,(R Z4939 u76 76),Z406,Z406⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6776,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2880 u40 40),Z7789,(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z4052 u76 76)⟩,⟨⟨(R Z692 u30 30),(R Z5124 u120 120),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2130,Z6937,Z2130,Z2130⟩,(R u63 Z3232 63),(R Z4282 u103 103)⟩,⟨⟨(R Z996 u28 28),Z5361,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2339,Z7165,Z2339,Z2339⟩,Z3514,(R Z4646 u103 103)⟩⟩,⟨⟨⟨Z162,(R Z4811 u72 72),Z162,Z162⟩,⟨(R Z1362 u28 28),(R (R Z6099 u58 58) u122 122),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2645,(R (R (R Z7530 u58 58) u88 88) u122 122),Z2645,Z2645⟩,Z3860⟩,⟨⟨Z472,(R Z4984 u76 76),Z472,Z472⟩,⟨(R (R Z1814 u100 100) u103 103),Z6815,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z3025 63),(R (R Z7850 u58 58) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4118 u76 76)⟩,⟨⟨(R u15 Z734 15),Z5195,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2169,(R (R Z7000 u58 58) u122 122),Z2169,Z2169⟩,(R u63 Z3269 63),Z4318⟩,⟨⟨Z1074,Z5436,Z1074,Z1074⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z7199 u82 82),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,Z3569,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4738 u72 72) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1133,(R Z5500 u120 120),Z1133,Z1133⟩,⟨(R u49 Z2514 49),(R (R (R Z7256 u58 58) u82 82) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3656⟩,⟨⟨(R u65 Z239 65),(R Z4888 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1479 94),Z6716,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2739 113),(R (R Z7622 u58 58) u122 122),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3886⟩,⟨⟨(R u79 Z551 79),(R Z5045 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1923 u103 103),Z6870,(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3105,(R Z4180 u120 120)⟩,⟨⟨(R u26 Z875 26),(R Z5255 u120 120),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2224,(R Z7051 u82 82),Z2224,Z2224⟩,Z3432,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4766 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1188,(R Z5690 u120 120),Z1188,Z1188⟩,⟨(R u113 Z2538 113),Z7297,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3719⟩,⟨⟨(R u79 Z340 79),(R Z4919 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1546 94),(R (R Z6747 u58 58) u122 122),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R Z2801 u120 120),Z7760,(R Z2801 u120 120),(R Z2801 u120 120)⟩,(R Z4024 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z5085 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2002 u40 40),(R (R Z6903 u82 82) u88 88),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z3175,Z4236⟩,⟨⟨Z969,Z5322,Z969,Z969⟩,⟨(R u36 Z2262 36),Z7134,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3465,Z4510⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4792 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1283 u90 90),(R Z5840 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u49 Z2608 49),(R (R Z7478 u58 58) u122 122),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3823⟩,⟨⟨(R u65 Z434 65),(R Z4946 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1755 102),Z6783,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2884 u40 40),Z7794,(R Z2884 u40 40),(R Z2884 u40 40)⟩,(R Z4072 u76 76)⟩,⟨⟨Z702,(R Z5165 u103 103),Z702,Z702⟩,⟨Z2136,(R Z6946 u88 88),Z2136,Z2136⟩,(R u63 Z3237 63),Z4290⟩,⟨⟨(R u92 Z1016 92),Z5397,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2343 u111 111),Z7170,(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3536,Z4656⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4831 u72 72),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u92 Z1370 92),(R (R Z6347 u58 58) u122 122),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u36 Z2666 36),(R (R (R Z7538 u58 58) u88 88) u122 122),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3864⟩,⟨⟨(R u26 Z478 26),(R Z4990 u76 76),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u36 Z1822 36),Z6842,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u127 Z3049 127),Z4126⟩,⟨⟨(R u15 Z739 15),Z5202,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2177,Z7013,Z2177,Z2177⟩,Z3321,Z4344⟩,⟨⟨Z1079,Z5441,Z1079,Z1079⟩,⟨(R u102 Z2382 102),(R (R Z7205 u82 82) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3575,(R Z4700 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4722 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1088,(R Z5451 u120 120),Z1088,Z1088⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z7212 u82 82) u88 88),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3593⟩,⟨⟨(R u1 Z199 1),(R Z4837 u72 72),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z6567 u58 58) u122 122),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R (R Z2696 u100 100) u120 120),(R (R (R Z7560 u58 58) u88 88) u122 122),(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3875⟩,⟨⟨(R Z507 u76 76),(R Z5000 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u36 Z1833 36),(R (R Z6847 u58 58) u122 122),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u127 Z3061 127),Z4142⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),Z5209,(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨(R Z2187 u122 122),(R (R Z7035 u58 58) u122 122),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3372,Z4366⟩⟩,⟨⟨⟨Z35,(R (R Z4746 u72 72) u76 76),Z35,Z35⟩,⟨Z1167,(R Z5625 u103 103),Z1167,Z1167⟩,⟨(R u113 Z2527 113),(R Z7269 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3666⟩,⟨⟨(R Z271 u38 38),(R Z4896 u72 72),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1490,Z6729,Z1490,Z1490⟩,⟨Z2764,(R (R Z7632 u58 58) u122 122),Z2764,Z2764⟩,(R Z3980 u72 72)⟩,⟨⟨Z574,(R (R Z5055 u76 76) u120 120),Z574,Z574⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6877 u58 58) u122 122),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3124,Z4190⟩,⟨⟨Z938,Z5296,Z938,Z938⟩,⟨(R Z2238 u111 111),(R Z7082 u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3439,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4772 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1198,Z5700,Z1198,Z1198⟩,⟨(R u49 Z2544 49),(R (R Z7361 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3735⟩,⟨⟨Z365,(R (R Z4929 u76 76) u103 103),Z365,Z365⟩,⟨Z1659,(R Z6754 u82 82),Z1659,Z1659⟩,⟨(R u127 Z2847 127),Z7766,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z657 79),Z5095,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2110,(R Z6914 u82 82),Z2110,Z2110⟩,(R (R Z3200 u30 30) u58 58),Z4252⟩,⟨⟨Z976,Z5346,Z976,Z976⟩,⟨(R (R Z2292 u76 76) u100 100),(R (R Z7144 u58 58) u122 122),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3495,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4798 u72 72),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R (R (R u26 Z1309 26) u28 28) u30 30),(R Z5851 u120 120),(R (R (R u26 Z1309 26) u28 28) u30 30),(R (R (R u26 Z1309 26) u28 28) u30 30)⟩,⟨(R u113 Z2623 113),(R Z7498 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3830⟩,⟨⟨(R u65 Z447 65),(R Z4953 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u36 Z1771 36),(R Z6796 u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2953 113),(R (R Z7836 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u94 Z717 94),Z5177,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2143,(R Z6956 u88 88),Z2143,Z2143⟩,(R u63 Z3247 63),(R Z4302 u120 120)⟩,⟨⟨Z1051,Z5406,Z1051,Z1051⟩,⟨Z2354,(R Z7178 u82 82),Z2354,Z2354⟩,Z3545,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4726 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u94 Z1110 94),(R Z5486 u103 103),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u102 Z2392 102),(R (R (R Z7226 u58 58) u82 82) u122 122),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3620⟩,⟨⟨(R u1 Z213 1),(R Z4848 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 (R (R Z1444 u76 76) u90 90) 92),(R (R Z6687 u58 58) u122 122),(R u92 (R (R Z1444 u76 76) u90 90) 92),(R u92 (R (R Z1444 u76 76) u90 90) 92)⟩,⟨(R u49 Z2706 49),(R (R (R Z7565 u58 58) u88 88) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3879⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5034 u76 76) u103 103),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6852,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,Z3071,Z4162⟩,⟨⟨Z811,Z5216,Z811,Z811⟩,⟨Z2211,(R (R Z7039 u82 82) u88 88),Z2211,Z2211⟩,Z3392,(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4751 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5636,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u113 Z2531 113),(R Z7284 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3683⟩,⟨⟨(R u102 Z291 102),(R Z4904 u76 76),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z6734 u88 88),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R Z2778 u38 38),Z7737,(R Z2778 u38 38),(R Z2778 u38 38)⟩,(R Z3988 u72 72)⟩,⟨⟨(R Z588 u28 28),(R Z5070 u120 120),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z6882 u58 58) u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u127 Z3151 127),Z4206⟩,⟨⟨Z949,(R Z5310 u120 120),Z949,Z949⟩,⟨(R u36 Z2244 36),(R Z7092 u88 88),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3454,Z4490⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4781 u72 72) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1207 u32 32),(R (R Z5820 u103 103) u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u49 Z2551 49),(R Z7409 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3763⟩,⟨⟨(R Z377 u40 40),(R Z4935 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6762 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2863,Z7783,Z2863,Z2863⟩,(R Z4046 u72 72)⟩,⟨⟨Z671,Z5100,Z671,Z671⟩,⟨Z2116,Z6930,Z2116,Z2116⟩,(R u94 Z3212 94),Z4264⟩,⟨⟨Z983,Z5351,Z983,Z983⟩,⟨Z2318,(R (R Z7162 u58 58) u122 122),Z2318,Z2318⟩,Z3501,(R (R Z4640 u103 103) u120 120)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4807 u72 72),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1341,(R Z5872 u120 120),Z1341,Z1341⟩,⟨(R u113 Z2634 113),(R Z7526 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3856⟩,⟨⟨Z455,(R Z4964 u76 76),Z455,Z455⟩,⟨Z1791,(R Z6803 u88 88),Z1791,Z1791⟩,⟨(R Z2961 u122 122),(R (R Z7845 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨(R u15 Z730 15),(R Z5190 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2151,(R (R Z6970 u58 58) u122 122),Z2151,Z2151⟩,(R (R u127 (R (R Z3263 u95 95) u111 111) 127) u128 128),Z4308⟩,⟨⟨Z1070,(R Z5416 u120 120),Z1070,Z1070⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R Z7188 u82 82) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,Z3563,Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4734 u72 72) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5493,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7253 u82 82),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3641⟩,⟨⟨(R u65 Z232 65),(R (R Z4882 u72 72) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1470 u30 30),(R (R Z6711 u58 58) u122 122),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2731 113),(R (R Z7604 u58 58) u122 122),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3883⟩,⟨⟨(R u15 Z524 15),(R Z5040 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1894 u38 38),Z6860,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R Z3095 u28 28) u58 58),Z4170⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5240,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2218,(R Z7047 u82 82),Z2218,Z2218⟩,Z3397,Z4448⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4756 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1183,(R Z5650 u120 120),Z1183,Z1183⟩,⟨(R u113 Z2535 113),(R Z7290 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3697⟩,⟨⟨(R u15 Z308 15),(R Z4909 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z6743,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u102 Z2796 102),Z7745,(R u102 Z2796 102),(R u102 Z2796 102)⟩,(R Z4004 u72 72)⟩,⟨⟨Z618,(R Z5080 u103 103),Z618,Z618⟩,⟨Z1989,Z6898,Z1989,Z1989⟩,(R u127 Z3162 127),Z4228⟩,⟨⟨Z964,Z5315,Z964,Z964⟩,⟨(R u36 Z2256 36),Z7128,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3460,(R Z4504 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4786 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1242 26),(R Z5830 u103 103),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R (R Z2593 u82 82) u122 122),Z7458,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3810⟩,⟨⟨(R u1 Z411 1),(R Z4940 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6777,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2881,(R (R Z7790 u58 58) u122 122),Z2881,Z2881⟩,(R Z4058 u76 76)⟩,⟨⟨(R Z694 u30 30),Z5125,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2133,Z6943,Z2133,Z2133⟩,(R u63 Z3233 63),(R Z4284 u103 103)⟩,⟨⟨(R u92 Z1004 92),(R Z5390 u103 103),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2340,(R (R Z7166 u58 58) u122 122),Z2340,Z2340⟩,Z3517,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4812 u72 72),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z6229 u58 58) u82 82) u122 122),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2647,(R Z7534 u88 88),Z2647,Z2647⟩,Z3861⟩,⟨⟨(R u26 Z473 26),(R Z4985 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R Z1817 u103 103),(R (R Z6817 u58 58) u122 122),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z3037 63),(R (R Z7851 u58 58) u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u15 Z735 15),Z5196,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2171,Z7006,Z2171,Z2171⟩,Z3317,Z4322⟩,⟨⟨Z1075,Z5437,Z1075,Z1075⟩,⟨(R u112 Z2377 112),(R Z7200 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3570,Z4690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4739 u72 72) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1141,(R Z5506 u120 120),Z1141,Z1141⟩,⟨(R u49 Z2515 49),(R Z7260 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3658⟩,⟨⟨Z247,(R (R Z4891 u72 72) u120 120),Z247,Z247⟩,⟨(R u94 Z1480 94),(R Z6717 u88 88),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2743 113),(R (R Z7626 u58 58) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,(R Z3963 u120 120)⟩,⟨⟨(R u79 Z555 79),(R Z5046 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6871,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u92 Z3106 92),Z4182⟩,⟨⟨(R u26 Z878 26),(R Z5285 u103 103),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2225,(R (R (R Z7052 u58 58) u82 82) u122 122),Z2225,Z2225⟩,Z3433,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4767 u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1189,Z5691,Z1189,Z1189⟩,⟨(R u113 Z2539 113),(R Z7317 u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3721⟩,⟨⟨(R u79 Z343 79),(R Z4920 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z6748 u82 82),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨Z2806,Z7761,Z2806,Z2806⟩,(R Z4026 u72 72)⟩,⟨⟨Z643,Z5086,Z643,Z643⟩,⟨Z2083,(R Z6907 u82 82),Z2083,Z2083⟩,Z3177,(R Z4244 u120 120)⟩,⟨⟨Z970,(R Z5324 u120 120),Z970,Z970⟩,⟨(R u112 Z2269 112),(R (R Z7136 u58 58) u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3467,Z4512⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4793 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1285 u90 90),Z5841,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2609 49),(R (R Z7485 u58 58) u122 122),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3826⟩,⟨⟨(R u65 Z437 65),(R Z4947 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u102 Z1756 102),Z6784,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2885 u40 40),(R (R Z7795 u58 58) u122 122),(R Z2885 u40 40),(R Z2885 u40 40)⟩,(R Z4074 u76 76)⟩,⟨⟨(R u94 Z703 94),(R (R Z5169 u103 103) u120 120),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z2137,(R Z6949 u88 88),Z2137,Z2137⟩,(R u63 Z3238 63),Z4292⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5400 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2344 u111 111),(R (R Z7171 u58 58) u122 122),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3538,(R Z4661 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),(R Z4832 u72 72),(R (R (R Z192 u72 72) u76 76) u100 100),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨(R u92 Z1371 92),(R Z6385 u88 88),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u36 Z2667 36),(R (R (R Z7545 u58 58) u88 88) u122 122),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3866⟩,⟨⟨Z481,(R (R Z4994 u76 76) u103 103),Z481,Z481⟩,⟨(R u36 Z1826 36),Z6843,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u127 Z3050 127),Z4128⟩,⟨⟨(R u15 Z741 15),Z5203,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2180,Z7029,Z2180,Z2180⟩,Z3326,Z4346⟩,⟨⟨Z1080,Z5442,Z1080,Z1080⟩,⟨(R u102 Z2383 102),(R (R Z7207 u82 82) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3578,Z4704⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22259 ok22259)
