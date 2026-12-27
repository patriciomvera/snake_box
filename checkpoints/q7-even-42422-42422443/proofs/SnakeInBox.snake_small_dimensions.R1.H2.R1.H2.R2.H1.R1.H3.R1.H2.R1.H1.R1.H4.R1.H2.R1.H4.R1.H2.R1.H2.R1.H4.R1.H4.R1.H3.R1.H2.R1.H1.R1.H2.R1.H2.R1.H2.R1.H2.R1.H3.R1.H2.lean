import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s23774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 102265520816186) (lf 57349) (lf 57349)) (node (lf 135801968418967) (lf 9150422825756193669166) (lf 135801968418967) (lf 135801968418967)) (node (lf 1099008067021611204) (lf 1062970465587028060) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3162371)) (node (node (lf 9731956871) (lf 1008885487810838544) (lf 9731956871) (lf 9731956871)) (node (lf 1614019) (lf 1080969471202000960) (lf 1614019) (lf 1614019)) (node (lf 13429734148749317144652) (lf 11140464678) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408193)) (node (node (lf 1319063) (lf 9150666003643397701648) (lf 1319063) (lf 1319063)) (node (lf 13893198023) (lf 945860934235734024) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028069) (lf 111063828348996) (lf 139104933028069) (lf 139104933028069)) (lf 3342701)) (node (node (lf 10994736881380117200906) (lf 100066833039414) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725987057741) (lf 105015306321970) (lf 68725987057741) (lf 68725987057741)) (lf 68727329366109) (lf 117660831105048))) (node (node (node (lf 1105927) (lf 1008913531800387648) (lf 1105927) (lf 1105927)) (node (lf 12953526441) (lf 1135002771931103278) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266164902) (lf 909804095509233676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326221)) (node (node (lf 9731940489) (lf 1134999474738790416) (lf 9731940489) (lf 9731940489)) (node (lf 12027736550504384708614) (lf 9150666030031676768320) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194343) (lf 1044936275599491120) (lf 16175194343) (lf 16175194343)) (lf 3342663)) (node (node (lf 4362346513) (lf 864786790262095896) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 945860934504169484) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880279) (lf 134153975529546) (lf 16577880279) (lf 16577880279)) (lf 3539321)) (node (node (lf 61026184060967) (lf 963875884648546368) (lf 61026184060967) (lf 61026184060967)) (node (lf 1843297) (lf 909834889686761540) (lf 1843297) (lf 1843297)) (lf 1153060609606910172) (lf 105564391104576))) (node (node (node (lf 13745036271621) (lf 113262784577614) (lf 13745036271621) (lf 13745036271621)) (node (lf 1126004372998013082) (lf 9298167915131978907694) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175145189) (lf 8707773006888699510796) (lf 16175145189) (lf 16175145189)) (lf 3227941)) (node (node (lf 14429905047) (lf 8855256889685120040976) (lf 14429905047) (lf 14429905047)) (node (lf 127556637982856) (lf 1135030259721961548) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577312605488510992432) (lf 14093533232) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3342675)) (node (node (lf 160535408844834) (lf 105558753935384) (lf 160535408844834) (lf 160535408844834)) (node (lf 12618104422856248672278) (lf 115461539381284) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 13872528070710259417144) (lf 89619861536784)) (node (node (lf 62126769446929) (lf 1135020367070330958) (lf 62126769446929) (lf 62126769446929)) (node (lf 1892581) (lf 14966898758) (lf 1892581) (lf 1892581)) (lf 2056431) (lf 138549740724348))) (node (node (node (lf 13624254603) (lf 1117015865977405536) (lf 13624254603) (lf 13624254603)) (node (lf 35738221944865) (lf 9150512902146787754038) (lf 35738221944865) (lf 35738221944865)) (node (lf 16040960235) (lf 882806686598234148) (lf 16040960235) (lf 16040960235)) (lf 3162419)) (node (node (lf 1269901) (lf 79170474967056) (lf 1269901) (lf 1269901)) (node (lf 59928551710789) (lf 9298276025712291807322) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 108863999754296) (lf 16443662547) (lf 16443662547)) (lf 3473761)) (node (node (lf 8486285992611741450374) (lf 1117015860944044056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 138003542139083) (lf 1004410480452206634) (lf 138003542139083) (lf 138003542139083)) (lf 8389615675) (lf 1080953530431176720)) (node (node (lf 31339772796967) (lf 7084369475098456277038) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315726437) (lf 1044950575089516626) (lf 7315726437) (lf 7315726437)) (lf 8658034785) (lf 1080971124630487086)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135009369000796218) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651826838) (lf 864786791604420654) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 9127100424) (lf 7047274535) (lf 7047274535)) (lf 3285391)) (node (node (lf 11745222791) (lf 783718703803252752) (lf 11745222791) (lf 11745222791)) (node (lf 1613893) (lf 9298086860234290741312) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 801734195516145706) (lf 16175177957) (lf 16175177957)) (lf 3522881)) (node (node (lf 1269911) (lf 100066832859160) (lf 1269911) (lf 1269911)) (node (lf 13893165199) (lf 990896930509520904) (lf 13893165199) (lf 13893165199)) (node (lf 1135043461982863588) (lf 129755526299716) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3441009)) (node (node (lf 12550758539) (lf 1135007172930797622) (lf 12550758539) (lf 12550758539)) (node (lf 15101305051) (lf 11946156082) (lf 15101305051) (lf 15101305051)) (lf 114852675792889672658419804) (lf 131954482479128))) (node (node (node (lf 9597689991) (lf 1116999922857476160) (lf 9597689991) (lf 9597689991)) (node (lf 1116998273120780456) (lf 981880382318870574) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 13282196226605860044900) (lf 7231952416195958210572) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3490065)) (node (node (lf 3422773267) (lf 783705505100316688) (lf 3422773267) (lf 3422773267)) (node (lf 15503909063) (lf 1008919572671742028) (lf 15503909063) (lf 15503909063)) (node (lf 16040943791) (lf 129749620326448) (lf 16040943791) (lf 16040943791)) (lf 3375437)) (node (node (lf 1581217) (lf 981880382318559256) (lf 1581217) (lf 1581217)) (node (lf 1089990970954113218) (lf 1098983321835044876) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 129756465823826) (lf 16577650871) (lf 16577650871)) (lf 3391869)) (node (node (lf 91277957943850287122169870) (lf 1116998271979421760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12987084341976450695200) (lf 13154902084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056879) (lf 11274911811))) (node (node (node (lf 11342520455) (lf 117660831105108) (lf 11342520455) (lf 11342520455)) (node (lf 173731159212093) (lf 837769591349788726) (lf 173731159212093) (lf 173731159212093)) (node (lf 15638241449) (lf 129751768203276) (lf 15638241449) (lf 15638241449)) (lf 3162407)) (node (node (lf 1261038684137005078) (lf 8264979093723850162192) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 99740291233317385855918146) (lf 1008919572671791182) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 132507192107241) (lf 16375513136) (lf 132507192107241) (lf 132507192107241)) (lf 3424599)) (node (node (lf 1368103) (lf 1116998268757737496) (lf 1368103) (lf 1368103)) (node (lf 1108007568553951430) (lf 1826852) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141303956283625) (lf 783715955024183312)) (node (node (lf 11289920813158002606098) (lf 138549740404820) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 1098987173548294214) (lf 1876131) (lf 1876131)) (lf 2023647) (lf 837765199141748782))) (node (node (node (lf 13624369291) (lf 1117024662070427760) (lf 13624369291) (lf 13624369291)) (node (lf 96718788228421268288176160) (lf 864793388137316410) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16040943819) (lf 13153894436) (lf 16040943819) (lf 16040943819)) (lf 3359031)) (node (node (lf 14832377997) (lf 1116971880478769168) (lf 14832377997) (lf 14832377997)) (node (lf 59928551710733) (lf 1564767) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 9002956965054864048184) (lf 16846315731) (lf 16846315731)) (lf 3162467)) (node (node (lf 128105521160359) (lf 837765199477293102) (lf 128105521160359) (lf 128105521160359)) (node (lf 9224371956933029675162) (lf 14966669354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003) (lf 1134996725959720976)) (node (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852630117) (lf 14764728412) (lf 7852630117) (lf 7852630117)) (lf 8657838145) (lf 837769597188259894)))) (node (node (node (node (lf 1597579) (lf 107215269232704) (lf 1597579) (lf 1597579)) (node (lf 66524816023607) (lf 8855301942174068244526) (lf 66524816023607) (lf 66524816023607)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 1187857) (lf 92368641032208) (lf 1187857) (lf 1187857)) (node (lf 11953940561512599404548) (lf 1135012667535818816) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1957999) (lf 107763548586026) (lf 1957999) (lf 1957999)) (lf 3227973)) (node (node (lf 1237135) (lf 11274977304) (lf 1237135) (lf 1237135)) (node (lf 1695889) (lf 1098983321566609416) (lf 1695889) (lf 1695889)) (node (lf 8121147447) (lf 120959567364166) (lf 8121147447) (lf 8121147447)) (lf 3539313)) (node (node (lf 1392780) (lf 102265856360506) (lf 1392780) (lf 1392780)) (node (lf 794719) (lf 1062954527366152242) (lf 794719) (lf 794719)) (lf 139105067245805) (lf 95668787241006))) (node (node (node (lf 11208351879) (lf 13086916684) (lf 11208351879) (lf 11208351879)) (node (lf 67624059232307) (lf 1135002771931168814) (lf 67624059232307) (lf 67624059232307)) (node (lf 1621361844068098148) (lf 9395732492) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3522841)) (node (node (lf 1677910035) (lf 8264925050528321617936) (lf 1677910035) (lf 1677910035)) (node (lf 1630405) (lf 131948912214092) (lf 1630405) (lf 1630405)) (node (lf 8855513644349823500462) (lf 990899676335603760) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3457359)) (node (node (lf 303139) (lf 1135002771930857496) (lf 303139) (lf 303139)) (node (lf 1089990970954113218) (lf 105015306240036) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528440393785) (lf 129757942218856) (lf 66528440393785) (lf 66528440393785)) (lf 3539325)) (node (node (lf 855780147877691534) (lf 117659019165772) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1153045214564941984) (lf 1062957277017636932) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 974959) (lf 123156577935456))) (node (node (node (lf 1812045835) (lf 138551552344148) (lf 1812045835) (lf 1812045835)) (node (lf 516151) (lf 8265006136212335362102) (lf 516151) (lf 516151)) (node (lf 16712016041) (lf 11408850980) (lf 16712016041) (lf 16712016041)) (lf 3244331)) (node (node (lf 1269787) (lf 864770298930003984) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 8265123242996786741326) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 101167015591986) (lf 17248952557) (lf 17248952557)) (lf 3391835)) (node (node (lf 96218610196615) (lf 123151745384472) (lf 96218610196615) (lf 96218610196615)) (node (lf 9076798001593970114710) (lf 129755190755364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445854497302812360888) (lf 864780748316999696)) (node (node (lf 16308986035) (lf 1117012565630582874) (lf 16308986035) (lf 16308986035)) (node (lf 1892515) (lf 14966931530) (lf 1892515) (lf 1892515)) (lf 1827007) (lf 95668450983982))) (node (node (node (lf 1207006482449645572) (lf 92368640606224) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1153027620231119008) (lf 1008908577555447866) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 14764703780) (lf 1941613) (lf 1941613)) (lf 3522871)) (node (node (lf 270351) (lf 1080943082922999824) (lf 270351) (lf 270351)) (node (lf 59929625468941) (lf 860280996443275272) (lf 59929625468941) (lf 59929625468941)) (node (lf 2007157) (lf 134152767569976) (lf 2007157) (lf 2007157)) (lf 3342691)) (node (node (lf 127555698237606) (lf 95668786593838) (lf 127555698237606) (lf 127555698237606)) (node (lf 53332555817045) (lf 105015708942384) (lf 53332555817045) (lf 53332555817045)) (lf 16846250203) (lf 102265520603160)) (node (node (lf 93696104730989123407855638) (lf 9150404811357684154414) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852564517) (lf 15571083368) (lf 7852564517) (lf 7852564517)) (lf 17249050817) (lf 963877534855512118)))) (node (node (node (node (lf 4630585349) (lf 107215269298240) (lf 4630585349) (lf 4630585349)) (node (lf 12953526455) (lf 963865983540887598) (lf 12953526455) (lf 12953526455)) (node (lf 16040911015) (lf 828739301008506892) (lf 16040911015) (lf 16040911015)) (lf 3293449)) (node (node (lf 10035244966473436872716) (lf 981877087407915024) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 1630279) (lf 9298140903429819285568) (lf 1630279) (lf 1630279)) (node (lf 7584210991) (lf 882806686598234160) (lf 7584210991) (lf 7584210991)) (lf 3162439)) (node (node (lf 1318945) (lf 136350717116440) (lf 1318945) (lf 1318945)) (node (lf 1974417) (lf 105012756086796) (lf 1974417) (lf 1974417)) (node (lf 16712130803) (lf 8707809069770579001418) (lf 16712130803) (lf 16712130803)) (lf 3375481)) (node (node (lf 15839084684) (lf 1116994973444538426) (lf 15839084684) (lf 15839084684)) (node (lf 1843423) (lf 1062954527768805432) (lf 1843423) (lf 1843423)) (lf 139104664527069) (lf 107214598897718))) (node (node (node (lf 13356032135) (lf 123158389325900) (lf 13356032135) (lf 13356032135)) (node (lf 94905178124558541550600218) (lf 8265123225404600696878) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16712016103) (lf 8707745985290935238668) (lf 16712016103) (lf 16712016103)) (lf 3490079)) (node (node (lf 3691175955) (lf 7084369458605781860368) (lf 3691175955) (lf 3691175955)) (node (lf 1908933) (lf 1135024762163740748) (lf 1908933) (lf 1908933)) (node (lf 62129856913457) (lf 13288128560) (lf 62129856913457) (lf 62129856913457)) (lf 3195219)) (node (node (lf 1368227) (lf 1135007169977434136) (lf 1368227) (lf 1368227)) (node (lf 64327672045637) (lf 122608700391460) (lf 64327672045637) (lf 64327672045637)) (lf 13872528070710259515496) (lf 3473791)) (node (node (lf 8781505959233624260750) (lf 138549740404812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 942187) (lf 909835989198389318) (lf 942187) (lf 942187)) (lf 2105583) (lf 136350717116451))) (node (node (node (lf 5033517067) (lf 1117012567442522202) (lf 5033517067) (lf 5033517067)) (node (lf 1564855) (lf 1008906378532192310) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 127550328537124) (lf 7315742763) (lf 7315742763)) (lf 3359023)) (node (node (lf 1532059) (lf 8855301925681393827856) (lf 1532059) (lf 1532059)) (node (lf 1053955576127045770) (lf 1080983764853276756) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 7453367412465659838520) (lf 7852679219) (lf 7852679219)) (lf 3318163)) (node (node (lf 100617059360903) (lf 1117005965339246616) (lf 100617059360903) (lf 100617059360903)) (node (lf 104576584825608357357961242) (lf 14966636582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1153058410180968632) (lf 89619862028304)) (node (node (lf 2007219) (lf 1117024660258488432) (lf 2007219) (lf 2007219)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851)) (lf 8658067569) (lf 981880387217866798))) (node (node (node (lf 3154255887) (lf 864770297587499024) (lf 3154255887) (lf 3154255887)) (node (lf 565315) (lf 105558754033728) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 765703199339659302) (lf 68727060930661) (lf 68727060930661)) (lf 3277117)) (node (node (lf 516123) (lf 9150566924451595370512) (lf 516123) (lf 516123)) (node (lf 61028197556295) (lf 1004410478170505224) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936101522781798484) (lf 15570108476) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3309929)) (node (node (lf 127555698237576) (lf 1116988376374771758) (lf 127555698237576) (lf 127555698237576)) (node (lf 68725718605909) (lf 115461539381296) (lf 68725718605909) (lf 68725718605909)) (lf 2072701) (lf 10939367448)) (node (node (lf 135802102669479) (lf 7600896323561772761134) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241477) (lf 16376127604) (lf 15638241477) (lf 15638241477)) (lf 17248952545) (lf 1116992774085738550))))) (node (node (node (node (node (lf 90117) (lf 1008908582051905594) (lf 90117) (lf 90117)) (node (lf 7010591510958326464662) (lf 9297996778346138517550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892455) (lf 1098999268176199772) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 11745239183) (lf 1080943082922508304) (lf 11745239183) (lf 11745239183)) (node (lf 1630403) (lf 1116998268757835840) (lf 1630403) (lf 1630403)) (node (lf 13429788191944845590604) (lf 101166210285606) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3440961)) (node (node (lf 1319055) (lf 9298239956233342550032) (lf 1319055) (lf 1319055)) (node (lf 16040714443) (lf 12818907144) (lf 16040714443) (lf 16040714443)) (node (lf 16980582645) (lf 115461874925636) (lf 16980582645) (lf 16980582645)) (lf 3285391)) (node (node (lf 12550791339) (lf 1008906383364194358) (lf 12550791339) (lf 12550791339)) (node (lf 68725718556749) (lf 882810542271004722) (lf 68725718556749) (lf 68725718556749)) (lf 68727329366077) (lf 119859854393368))) (node (node (node (lf 2617319431) (lf 1080969474624847936) (lf 2617319431) (lf 2617319431)) (node (lf 16711688377) (lf 927837186387722286) (lf 16711688377) (lf 16711688377)) (node (lf 1908841) (lf 9395634188) (lf 1908841) (lf 1908841)) (lf 3375377)) (node (node (lf 10805715081) (lf 6715398548333900709904) (lf 10805715081) (lf 10805715081)) (node (lf 98531217821735768159698950) (lf 9298239982621621616704) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194319) (lf 1098979471933243440) (lf 16175194319) (lf 16175194319)) (lf 3162443)) (node (node (lf 6509830161) (lf 95662612267032) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020455122562727954) (lf 12818939916) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880247) (lf 8707854105766852788298) (lf 16577880247) (lf 16577880247)) (lf 3187075)) (node (node (lf 25841409253391) (lf 981890283158061120) (lf 25841409253391) (lf 25841409253391)) (node (lf 1585337444088922204) (lf 1004413780731969604) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 1139548161054703836) (lf 107215269986368))) (node (node (node (lf 1188959098322862084) (lf 1008919577168183374) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 68723839311931) (lf 9150666020136072118318) (lf 68723839311931) (lf 68723839311931)) (node (lf 132506789388457) (lf 115458116829196) (lf 132506789388457) (lf 132506789388457)) (lf 3260709)) (node (node (lf 117659959222406) (lf 9150404794865009737744) (lf 117659959222406) (lf 117659959222406)) (node (lf 1663051) (lf 1117024657037197388) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242032) (lf 14764703792) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3391829)) (node (node (lf 1315106069256880132) (lf 981890277923356696) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12618104422856248573974) (lf 122609640030244) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 13872528070710125199416) (lf 107212047581200)) (node (node (lf 1466419) (lf 123156577386580) (lf 1466419) (lf 1466419)) (node (lf 1925349) (lf 990900782491205702) (lf 1925349) (lf 1925349)) (lf 2056415) (lf 138551552704636))) (node (node (node (lf 11476787339) (lf 1135030262339436640) (lf 11476787339) (lf 11476787339)) (node (lf 96716463925156082222497824) (lf 9150593966940080570422) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846266603) (lf 909828284765110308) (lf 16846266603) (lf 16846266603)) (lf 3227955)) (node (node (lf 1810587) (lf 963849490866470928) (lf 1810587) (lf 1810587)) (node (lf 42336231399437) (lf 9298276037806919712880) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 111063023042616) (lf 16443662515) (lf 16443662515)) (lf 3490145)) (node (node (lf 8486322021408760414342) (lf 1135039055815114776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 121510733373595) (lf 891817740988891178) (lf 121510733373595) (lf 121510733373595)) (lf 8255135803) (lf 1080971122617221136)) (node (node (lf 65424767508531) (lf 819750794793762862) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852597349) (lf 1062964973599031378) (lf 7852597349) (lf 7852597349)) (lf 8658034753) (lf 1116988376039227438)))) (node (node (node (node (lf 1138823) (lf 105558217064483) (lf 1138823) (lf 1138823)) (node (lf 9076653868811560468630) (lf 7896071250339426730030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927751) (lf 9127198728) (lf 7449927751) (lf 7449927751)) (lf 3293443)) (node (node (lf 13892706439) (lf 819747500822282256) (lf 13892706439) (lf 13892706439)) (node (lf 55531042086981) (lf 981890277923520576) (lf 55531042086981) (lf 55531042086981)) (node (lf 16980517101) (lf 93462515286058) (lf 16980517101) (lf 16980517101)) (lf 3547567)) (node (node (lf 1269903) (lf 102265856147480) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 1044940126038065160) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 134153572876356) (lf 2023543) (lf 2023543)) (lf 3457393)) (node (node (lf 15772115115) (lf 864793394311331898) (lf 15772115115) (lf 15772115115)) (node (lf 16980353243) (lf 14966734898) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672658419772) (lf 136350381572120))) (node (node (node (lf 10134560903) (lf 1135012670153392192) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 1008901980485746734) (lf 1531963) (lf 1531963)) (node (lf 13282196226605860044900) (lf 7453313345080875483148) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522833)) (node (node (lf 5570256915) (lf 783705505637187600) (lf 5570256915) (lf 5570256915)) (node (lf 14430036103) (lf 1135020364117164108) (lf 14430036103) (lf 14430036103)) (node (lf 16040911055) (lf 134148203708464) (lf 16040911055) (lf 16040911055)) (lf 3457357)) (node (node (lf 1843361) (lf 1008901980485435416) (lf 1843361) (lf 1843361)) (node (lf 119861130453186) (lf 105014769303588) (lf 119861130453186) (lf 119861130453186)) (node (lf 9150697582724241866934) (lf 134154512400466) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3416479)) (node (node (lf 91277957943850287122137102) (lf 1135012670488936512) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1585337444088922144) (lf 13154115652) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 1056863) (lf 13087604812))) (node (node (node (lf 11342585993) (lf 119859854393428) (lf 11342585993) (lf 11342585993)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 16712081641) (lf 134149814779916) (lf 16712081641) (lf 16712081641)) (lf 3227943)) (node (node (lf 1261038683667218440) (lf 8855274904083629555728) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 99739700883462732043010058) (lf 1135020364117213262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194349) (lf 1062970465587003440) (lf 16175194349) (lf 16175194349)) (lf 3473751)) (node (node (lf 10847144907794593103878) (lf 1135012667535654936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 999917328870719638) (lf 120959097602084) (lf 999917328870719638) (lf 999917328870719638)) (lf 136905641238713) (lf 878297594512916496)) (node (node (lf 11289920815357025861650) (lf 1080981569588297814) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 1004418179181199434) (lf 1925351) (lf 1925351)) (lf 2023615) (lf 837765192699297838))) (node (node (node (lf 13624500363) (lf 1135039060579942512) (lf 13624500363) (lf 13624500363)) (node (lf 96718788228421268019740704) (lf 8043645209526441345082) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943787) (lf 13288128548) (lf 16040943787) (lf 16040943787)) (lf 3424567)) (node (node (lf 1810573) (lf 1134986279256686608) (lf 1810573) (lf 1810573)) (node (lf 59929625468997) (lf 105012487553032) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 120958627840056) (lf 16846315699) (lf 16846315699)) (lf 3195235)) (node (node (lf 128104447402121) (lf 864786797241565230) (lf 128104447402121) (lf 128104447402121)) (node (lf 9224371956933029609626) (lf 990896932791222314) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980598971) (lf 1135014318145765392)) (node (node (lf 30239992635415) (lf 8043600166933097791534) (lf 30239992635415) (lf 30239992635415)) (node (lf 7315693637) (lf 14967079004) (lf 7315693637) (lf 7315693637)) (lf 17249050873) (lf 864791194952532022)))) (node (node (node (node (lf 106663500660870) (lf 927847087293972544) (lf 106663500660870) (lf 106663500660870)) (node (lf 66524279136281) (lf 9150449847353957941294) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638257863) (lf 111059801817096) (lf 15638257863) (lf 15638257863)) (lf 3178761)) (node (node (lf 26939175837705) (lf 927833891879370768) (lf 26939175837705) (lf 26939175837705)) (node (lf 11953940565910645915652) (lf 8855401031261475225664) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211051) (lf 120957688315946) (lf 7584211051) (lf 7584211051)) (lf 3260741)) (node (node (lf 1564823) (lf 119858042454040) (lf 1564823) (lf 1564823)) (node (lf 16175079631) (lf 105012755988492) (lf 16175079631) (lf 16175079631)) (node (lf 7986896983) (lf 129755660517446) (lf 7986896983) (lf 7986896983)) (lf 3277173)) (node (node (lf 1933482) (lf 981886984623177786) (lf 1933482) (lf 1933482)) (node (lf 778331) (lf 882810542673657912) (lf 778331) (lf 778331)) (lf 139105067180253) (lf 107214062026798))) (node (node (node (lf 13355835527) (lf 117660831105100) (lf 13355835527) (lf 13355835527)) (node (lf 33539064422427) (lf 8265105211006091182126) (lf 33539064422427) (lf 33539064422427)) (node (lf 136905372803303) (lf 7453367388276404027404) (lf 136905372803303) (lf 136905372803303)) (lf 3359007)) (node (node (lf 1677910023) (lf 8855220860888101011472) (lf 1677910023) (lf 1677910023)) (node (lf 15637995717) (lf 136347495596108) (lf 15637995717) (lf 15637995717)) (node (lf 1974385) (lf 1062957271447273520) (lf 1974385) (lf 1974385)) (lf 3490127)) (node (node (lf 319523) (lf 100060658843672) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 122607492284452) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440295481) (lf 134155988795496) (lf 66528440295481) (lf 66528440295481)) (lf 3359103)) (node (node (lf 1071961176664260774) (lf 123156577386572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942181) (lf 1062972120760156228) (lf 942181) (lf 942181)) (lf 115457138689183988937637950) (lf 123158389915744))) (node (node (node (lf 2885787659) (lf 1080981571400237142) (lf 2885787659) (lf 2885787659)) (node (lf 516143) (lf 8855301946572114755638) (lf 516143) (lf 516143)) (node (lf 9150666052579048063144) (lf 101158828245028) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260715)) (node (node (lf 3959644179) (lf 7896071233846752313360) (lf 3959644179) (lf 3959644179)) (node (lf 120410416439435) (lf 9150593980134220103758) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011731837160) (lf 107764085456946) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473755)) (node (node (lf 127005338443943) (lf 131948912148504) (lf 127005338443943) (lf 127005338443943)) (node (lf 1794139) (lf 134153237332004) (lf 1794139) (lf 1794139)) (lf 1153058410315284664) (lf 878307490117713936)) (node (node (lf 1089973376620322978) (lf 1080987067146436704) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1990891) (lf 1062960575552520266) (lf 1990891) (lf 1990891)) (lf 9445859000902036996286) (lf 107214061273134))) (node (node (node (lf 1155211) (lf 783705503086870544) (lf 1155211) (lf 1155211)) (node (lf 140750441922720) (lf 1080966172667117626) (lf 140750441922720) (lf 140750441922720)) (node (lf 68727060930667) (lf 15570108452) (lf 68727060930667) (lf 68727060930667)) (lf 3178809)) (node (node (lf 778273) (lf 1134986279256752144) (lf 778273) (lf 778273)) (node (lf 12249124504285601153092) (lf 122604673695752) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 66528306159701) (lf 13153894460) (lf 66528306159701) (lf 66528306159701)) (lf 3178857)) (node (node (lf 127554691580040) (lf 963865989043896366) (lf 127554691580040) (lf 127554691580040)) (node (lf 53332555817037) (lf 107764957872176) (lf 53332555817037) (lf 53332555817037)) (lf 16846250171) (lf 105564055535640)) (node (node (lf 93696104730989123407757334) (lf 9297978763947629002798) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6778560549) (lf 15839256684) (lf 6778560549) (lf 6778560549)) (lf 17249018097) (lf 1008906383028650038)))) (node (node (node (node (lf 2483134469) (lf 963877535526600768) (lf 2483134469) (lf 2483134469)) (node (lf 12416639145) (lf 1008901980485681198) (lf 12416639145) (lf 12416639145)) (node (lf 16577781959) (lf 9395535884) (lf 16577781959) (lf 16577781959)) (lf 3178765)) (node (node (lf 10035244966473436872712) (lf 1008898685172187152) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12027736550504854511682) (lf 8855446067257749012544) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960527) (lf 945857082320945200) (lf 7449960527) (lf 7449960527)) (lf 3211591)) (node (node (lf 2214797329) (lf 138549740404760) (lf 2214797329) (lf 2214797329)) (node (lf 131956429406352) (lf 860285394758287372) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130791) (lf 120959835799626) (lf 16712130791) (lf 16712130791)) (lf 3424633)) (node (node (lf 1933452) (lf 105564391178304) (lf 1933452) (lf 1933452)) (node (lf 1827035) (lf 108864469516348) (lf 1827035) (lf 1827035)) (lf 9445872513900345131228) (lf 102265857007674))) (node (node (node (lf 7305658333200028598407) (lf 131954482479180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 855786745484361882) (lf 9150566940944269787182) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136904835915945) (lf 108861046964236) (lf 136904835915945) (lf 136904835915945)) (lf 3522847)) (node (node (lf 5838921751) (lf 819734302119346192) (lf 5838921751) (lf 5838921751)) (node (lf 1613961) (lf 1008926169741606988) (lf 1613961) (lf 1613961)) (node (lf 62129722695729) (lf 13556596784) (lf 62129722695729) (lf 62129722695729)) (lf 3227987)) (node (node (lf 1400995) (lf 102259682131992) (lf 1400995) (lf 1400995)) (node (lf 1531287651155091538) (lf 108864469516324) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 113643749955258445950943288) (lf 3506559)) (node (node (lf 35737416622097) (lf 113260972638286) (lf 35737416622097) (lf 35737416622097)) (node (lf 942147) (lf 945864786217418822) (lf 942147) (lf 942147)) (lf 2105567) (lf 136350717468792))) (node (node (node (lf 9597722763) (lf 1080987066810892384) (lf 9597722763) (lf 9597722763)) (node (lf 1564847) (lf 1080963973643862070) (lf 1564847) (lf 1564847)) (node (lf 7449960491) (lf 129749620228132) (lf 7449960491) (lf 7449960491)) (lf 3457327)) (node (node (lf 1794203) (lf 9150449830861283524624) (lf 1794203) (lf 1794203)) (node (lf 1053962173196812426) (lf 1135039055815114836) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7718199347) (lf 107764488110136) (lf 7718199347) (lf 7718199347)) (lf 3375457)) (node (node (lf 127005875298439) (lf 1135020364117164056) (lf 127005875298439) (lf 127005875298439)) (node (lf 104576584825608357357895706) (lf 105014769352746) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2056315) (lf 963877532305375248)) (node (node (lf 2007225) (lf 1135039058768003184) (lf 2007225) (lf 2007225)) (node (lf 1990819) (lf 14966997074) (lf 1990819) (lf 1990819)) (lf 8658067553) (lf 1008901984982138926))) (node (node (node (lf 5301739535) (lf 79169937670160) (lf 5301739535) (lf 5301739535)) (node (lf 581699) (lf 963875879145537600) (lf 581699) (lf 581699)) (node (lf 62129722662989) (lf 801731996492890150) (lf 62129722662989) (lf 62129722662989)) (lf 3326269)) (node (node (lf 188431) (lf 8855446040869469945872) (lf 188431) (lf 188431)) (node (lf 12322848423038629232654) (lf 891817738707189768) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104933028083) (lf 15838576700) (lf 139104933028083) (lf 139104933028083)) (lf 3342697)) (node (node (lf 1400875) (lf 1135002774884286510) (lf 1400875) (lf 1400875)) (node (lf 68725718605901) (lf 1564720) (lf 68725718605901) (lf 68725718605901)) (lf 68727732084845) (lf 5100822552)) (node (node (lf 135802102669463) (lf 837765193840148526) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443613413) (lf 16375513183) (lf 16443613413) (lf 16443613413)) (lf 17248952513) (lf 1135007172595253302))))) (node (node (node (node (node (lf 155653) (lf 1116994973108994106) (lf 155653) (lf 155653)) (node (lf 9076653869361651925158) (lf 864786791067549742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986815079) (lf 1099005865245966440) (lf 7986815079) (lf 7986815079)) (lf 3219847)) (node (node (lf 11745222795) (lf 1116971880478343184) (lf 11745222795) (lf 11745222795)) (node (lf 1663171) (lf 1135012667535753280) (lf 1663171) (lf 1663171)) (node (lf 16175177963) (lf 107763280150566) (lf 16175177963) (lf 16175177963)) (lf 3473729)) (node (node (lf 1564833) (lf 9298275985030361579536) (lf 1564833) (lf 1564833)) (node (lf 13893197967) (lf 9127583752) (lf 13893197967) (lf 13893197967)) (node (lf 16712114405) (lf 120959433146436) (lf 16712114405) (lf 16712114405)) (lf 3375473)) (node (node (lf 11745452171) (lf 1080963977402253366) (lf 11745452171) (lf 11745452171)) (node (lf 105181121531399715726983244) (lf 891817741525762098) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 68727329235005) (lf 123156241842200))) (node (node (node (lf 4764803079) (lf 1080971125838446656) (lf 4764803079) (lf 4764803079)) (node (lf 16711622825) (lf 8265069182209072152622) (lf 16711622825) (lf 16711622825)) (node (lf 66528037642343) (lf 990868890009862156) (lf 66528037642343) (lf 66528037642343)) (lf 3440913)) (node (node (lf 720655664502898824) (lf 6862972500923845558288) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 14430101703) (lf 9298276011418640646208) (lf 14430101703) (lf 14430101703)) (node (lf 16175194287) (lf 491568) (lf 16175194287) (lf 16175194287)) (lf 3244363)) (node (node (lf 6510092321) (lf 927837185984806936) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222074355730) (lf 9396019212) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577781975) (lf 120960372670546) (lf 16577781975) (lf 16577781975)) (lf 3219847)) (node (node (lf 61026049810471) (lf 1008911880922333248) (lf 61026049810471) (lf 61026049810471)) (node (lf 1585320401457348640) (lf 1004418178778546244) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 1153060609204256988) (lf 11274911779))) (node (node (node (lf 1188963496369373188) (lf 1080977173353726030) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 173727132655674) (lf 9298239972726016966702) (lf 173727132655674) (lf 173727132655674)) (node (lf 16712016101) (lf 120955675049996) (lf 16712016101) (lf 16712016101)) (lf 3309861)) (node (node (lf 31337759301641) (lf 7084387473004291375120) (lf 31337759301641) (lf 31337759301641)) (node (lf 50033081294923) (lf 1135039055815114828) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323209264) (lf 15570108464) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3359063)) (node (node (lf 1315106069256880132) (lf 1008911876090232856) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116164759) (lf 1564708) (lf 135804116164759) (lf 135804116164759)) (lf 136905775554793) (lf 92369916657680)) (node (node (lf 11289668611578869858322) (lf 131952670539860) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1990885) (lf 1044943972181205062) (lf 1990885) (lf 1990885)) (lf 2056383) (lf 819750800632234030))) (node (node (node (lf 13624270987) (lf 1135030264486920288) (lf 13624270987) (lf 13624270987)) (node (lf 96718788228421268288241712) (lf 9150666024534118629430) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906726091) (lf 12348489764) (lf 15906726091) (lf 15906726091)) (lf 3277107)) (node (node (lf 1319053) (lf 1008885487811264528) (lf 1319053) (lf 1319053)) (node (lf 59929625469003) (lf 12818571300) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 8707773031077955321912) (lf 16577880275) (lf 16577880275)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 1135043453861691416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9224371956933029675210) (lf 12819185706) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 16980599027) (lf 1116982327450206224)) (node (node (lf 31339772698647) (lf 7600878309163263246382) (lf 31339772698647) (lf 31339772698647)) (node (lf 7047258181) (lf 1098993770618060882) (lf 7047258181) (lf 7047258181)) (lf 8657969249) (lf 1116999921649516590)))) (node (node (node (node (lf 1335431) (lf 105564055633984) (lf 1335431) (lf 1335431)) (node (lf 1515577) (lf 8043645202929371578414) (lf 1515577) (lf 1515577)) (node (lf 6912794663) (lf 101164197019656) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 13892968591) (lf 837761899331797008) (lf 13892968591) (lf 13892968591)) (node (lf 11953940565911115702338) (lf 1008911876090396736) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16980484325) (lf 11408900138) (lf 16980484325) (lf 16980484325)) (lf 3178821)) (node (node (lf 1564827) (lf 105564391079960) (lf 1564827) (lf 1564827)) (node (lf 1843407) (lf 1044909887320743944) (lf 1843407) (lf 1843407)) (node (lf 8121147507) (lf 8707854102468317904964) (lf 8121147507) (lf 8121147507)) (lf 3482023)) (node (node (lf 8633913991695749628042) (lf 102265856294970) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16980386013) (lf 990896933328093234) (lf 16980386013) (lf 16980386013)) (lf 114852675792889672658288700) (lf 138549404860440))) (node (node (node (lf 11208302727) (lf 1135014321366990912) (lf 11208302727) (lf 11208302727)) (node (lf 33539064487979) (lf 1080959575597416494) (lf 33539064487979) (lf 33539064487979)) (node (lf 1621357445551800420) (lf 101164465455116) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424537)) (node (node (lf 5570453523) (lf 7895990169053459496976) (lf 5570453523) (lf 5570453523)) (node (lf 118211393151111) (lf 119852807913548) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911023) (lf 909834881834975280) (lf 16040911023) (lf 16040911023)) (lf 3359055)) (node (node (lf 12953329809) (lf 1080959575597105176) (lf 12953329809) (lf 12953329809)) (node (lf 133055269986498) (lf 12818186276) (lf 133055269986498) (lf 133055269986498)) (node (lf 2039929) (lf 129757136912476) (lf 2039929) (lf 2039929)) (lf 3441021)) (node (node (lf 91277957943849737030778894) (lf 113260972589132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 17248821469) (lf 14966882372) (lf 17248821469) (lf 17248821469)) (lf 1007735) (lf 113262785265742))) (node (node (node (lf 92368641532038) (lf 131952334995540) (lf 92368641532038) (lf 92368641532038)) (node (lf 532543) (lf 7600923349557583544374) (lf 532543) (lf 532543)) (node (lf 136905372803241) (lf 8707854071681992327180) (lf 136905372803241) (lf 136905372803241)) (lf 3309863)) (node (node (lf 10330428900450345598984) (lf 9150422809263519252496) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 99740291233316286277107722) (lf 8043744299713359953998) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 141303419347177) (lf 1098999263142838320) (lf 141303419347177) (lf 141303419347177)) (lf 3490135)) (node (node (lf 10847144912192639614982) (lf 113254932774936) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1108007568553951382) (lf 122610311200804) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956185273) (lf 819744752043212816)) (node (node (lf 12550856883) (lf 1135024765116842070) (lf 12550856883) (lf 12550856883)) (node (lf 1990887) (lf 13557555274) (lf 1990887) (lf 1990887)) (lf 1958111) (lf 864786796906020910))) (node (node (node (lf 1155085) (lf 1135043456478969976) (lf 1155085) (lf 1155085)) (node (lf 106115624272032) (lf 8855301948771138011194) (lf 106115624272032) (lf 106115624272032)) (node (lf 16846250187) (lf 13556596772) (lf 16846250187) (lf 16846250187)) (lf 3473719)) (node (node (lf 120957017735308) (lf 8265069165716397735952) (lf 120957017735308) (lf 120957017735308)) (node (lf 51132458639373) (lf 74773166325768) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 127555697705016) (lf 16309182643) (lf 16309182643)) (lf 3228003)) (node (node (lf 128105521160329) (lf 95668786528302) (lf 128105521160329) (lf 128105521160329)) (node (lf 9224371956382669815962) (lf 105015306240048) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16846315739) (lf 13087604760)) (node (node (lf 65424633258023) (lf 8264961095818015064110) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693605) (lf 15570821224) (lf 7315693605) (lf 7315693605)) (lf 17249050865) (lf 878307492667850806)))) (node (node (node (node (lf 872488965) (lf 927848738507571264) (lf 872488965) (lf 872488965)) (node (lf 66524816023577) (lf 9298023799943902789678) (lf 66524816023577) (lf 66524816023577)) (node (lf 15638257831) (lf 120955406614536) (lf 15638257831) (lf 15638257831)) (lf 3211529)) (node (node (lf 82208726765350394861289480) (lf 92368641097744) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 97926681115943859833552900) (lf 8265123235300205346880) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211047) (lf 11945787440) (lf 7584211047) (lf 7584211047)) (lf 3293509)) (node (node (lf 1564815) (lf 123156577386520) (lf 1564815) (lf 1564815)) (node (lf 1974497) (lf 122604942032908) (lf 1974497) (lf 1974497)) (node (lf 7986896951) (lf 115462277578826) (lf 7986896951) (lf 7986896951)) (lf 3309941)) (node (node (lf 15839084684) (lf 1008908582387449914) (lf 15839084684) (lf 15839084684)) (node (lf 778327) (lf 12819300408) (lf 778327) (lf 778327)) (lf 141304224719085) (lf 100066832859171))) (node (node (node (lf 11208417415) (lf 119859854393420) (lf 11208417415) (lf 11208417415)) (node (lf 67624059232299) (lf 8855401021365870575662) (lf 67624059232299) (lf 67624059232299)) (node (lf 16175145191) (lf 107761535320076) (lf 16175145191) (lf 16175145191)) (lf 3440927)) (node (node (lf 3691192343) (lf 9150368766067990708240) (lf 3691192343) (lf 3691192343)) (node (lf 1908935) (lf 138546787287116) (lf 1908935) (lf 1908935)) (node (lf 62129856946281) (lf 1098986069003108400) (lf 62129856946281) (lf 62129856946281)) (lf 3539279)) (node (node (lf 352291) (lf 927841584031383576) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 12818284580) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 134156257230956) (lf 70926621122665) (lf 70926621122665)) (lf 3383707)) (node (node (lf 1071961176664260750) (lf 131952670539852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 876647) (lf 1098986074036666436) (lf 876647) (lf 876647)) (lf 2105595) (lf 131952670957680))) (node (node (node (lf 5033271307) (lf 1135024766928781398) (lf 5033271307) (lf 5033271307)) (node (lf 1581247) (lf 9298023804341949300790) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 107756703318052) (lf 1925227) (lf 1925227)) (lf 3309867)) (node (node (lf 6107389979) (lf 8043645186436697161744) (lf 6107389979) (lf 6107389979)) (node (lf 1053962173398212802) (lf 9298167932724164952142) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990771) (lf 120958225186866) (lf 1990771) (lf 1990771)) (lf 3490139)) (node (node (lf 100616656707719) (lf 136347495530520) (lf 100616656707719) (lf 100616656707719)) (node (lf 51133398278219) (lf 134155384815652) (lf 51133398278219) (lf 51133398278219)) (lf 1121531563521933496) (lf 107212048007184)) (node (node (lf 1515699) (lf 1117015864165466208) (lf 1515699) (lf 1515699)) (node (lf 1925315) (lf 1062972121162809418) (lf 1925315) (lf 1925315)) (lf 2105473) (lf 927848737299611694))) (node (node (node (lf 1187981) (lf 819734300642705424) (lf 1187981) (lf 1187981)) (node (lf 1153027620231119008) (lf 1116994970222952506) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722712141) (lf 15838576676) (lf 62129722712141) (lf 62129722712141)) (lf 3359035)) (node (node (lf 221207) (lf 8855401004873196158992) (lf 221207) (lf 221207)) (node (lf 12249124504285601153036) (lf 860285394489851912) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727329415253) (lf 13556596796) (lf 68727329415253) (lf 68727329415253)) (lf 3211625)) (node (node (lf 1044936279962468488) (lf 1008901985317683246) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 68725987057755) (lf 108864469516336) (lf 68725987057755) (lf 68725987057755)) (lf 16846119099) (lf 107215269134360)) (node (node (lf 101717107957927) (lf 7084387489496965791790) (lf 101717107957927) (lf 101717107957927)) (node (lf 15906709733) (lf 15838576735) (lf 15906709733) (lf 15906709733)) (lf 17249018081) (lf 1080963977066709046)))) (node (node (node (node (lf 4630618117) (lf 981891934036115520) (lf 4630618117) (lf 4630618117)) (node (lf 16711622839) (lf 1080959575597350958) (lf 16711622839) (lf 16711622839)) (node (lf 16577781927) (lf 91268860657676) (lf 16577781927) (lf 16577781927)) (lf 3244301)) (node (node (lf 10035244966473436856328) (lf 1080956279210246160) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 12027664488512300269574) (lf 9150593972437638709312) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449731119) (lf 12348489776) (lf 7449731119) (lf 7449731119)) (lf 3227975)) (node (node (lf 4362346521) (lf 819750793317302296) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 1004410478438940684) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 127556905664586) (lf 16712130775) (lf 16712130775)) (lf 3449251)) (node (node (lf 1433647) (lf 927847087629516864) (lf 1433647) (lf 1433647)) (node (lf 1827031) (lf 1564732) (lf 1827031) (lf 1827031)) (lf 1153060609606975724) (lf 105564391079971))) (node (node (node (lf 1122313) (lf 136352529055820) (lf 1122313) (lf 1122313)) (node (lf 1126004372998078634) (lf 8855446057362144362542) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257833) (lf 111060070252556) (lf 15638257833) (lf 15638257833)) (lf 3178789)) (node (node (lf 12282159239) (lf 7896026197850478526480) (lf 12282159239) (lf 12282159239)) (node (lf 15637979273) (lf 1135026961187029068) (lf 15637979273) (lf 15637979273)) (node (lf 13577380161132323242088) (lf 990902974870536240) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3277139)) (node (node (lf 1466531) (lf 105558217064472) (lf 1466531) (lf 1466531)) (node (lf 1531287651155091524) (lf 111063492804644) (lf 1531287651155091524) (lf 1531287651155091524)) (lf 13872528070710259515448) (lf 3539327)) (node (node (lf 62126769446959) (lf 1080977171541786702) (lf 62126769446959) (lf 62126769446959)) (node (lf 942115) (lf 13289119814) (lf 942115) (lf 942115)) (lf 2105535) (lf 136350717116483))) (node (node (node (lf 10403029131) (lf 1080987068958376032) (lf 10403029131) (lf 10403029131)) (node (lf 1581121) (lf 1116992771199696950) (lf 1581121) (lf 1581121)) (node (lf 8255266859) (lf 134148203610148) (lf 8255266859) (lf 8255266859)) (lf 3506479)) (node (node (lf 12550627467) (lf 9298023783451228373008) (lf 12550627467) (lf 12550627467)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 8560172056890246201400) (lf 16577896691) (lf 16577896691)) (lf 3408225)) (node (node (lf 6715398561535624495238) (lf 131948912214040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510733439179) (lf 93464864096298) (lf 121510733439179) (lf 121510733439179)) (lf 8389615731) (lf 1008895936393117712)) (node (node (lf 16376070322) (lf 1135043456814514296) (lf 16376070322) (lf 16376070322)) (node (lf 8929278100447367282850) (lf 990907379560972370) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 8658067521) (lf 1008913530592428078))) (node (node (node (lf 5301985295) (lf 79170474541072) (lf 5301985295) (lf 5301985295)) (node (lf 614467) (lf 981890277923455040) (lf 614467) (lf 614467)) (node (lf 68727060930637) (lf 828753594659766310) (lf 68727060930637) (lf 68727060930637)) (lf 3350935)) (node (node (lf 86441664369572614215221262) (lf 9150593946049359642640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12322920488879339945998) (lf 891787499385962504) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16712114419) (lf 108864805060676) (lf 16712114419) (lf 16712114419)) (lf 3195245)) (node (node (lf 10994520702000933650442) (lf 837769597523804214) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53332555767885) (lf 778288) (lf 53332555767885) (lf 53332555767885)) (lf 68727732084797) (lf 13086851096)) (node (node (lf 100617327796375) (lf 8264979110216524578862) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906676933) (lf 16376389748) (lf 15906676933) (lf 15906676933)) (lf 17248821441) (lf 864793393975787578))))) (node (node (node (node (node (lf 155659) (lf 1116999922454822970) (lf 155659) (lf 155659)) (node (lf 9076653869361651925142) (lf 7600923345159537033262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 1099008064269221996) (lf 7047274567) (lf 7047274567)) (lf 3252619)) (node (node (lf 13892706443) (lf 1134986279256260624) (lf 13892706443) (lf 13892706443)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 16980484331) (lf 129753513033766) (lf 16980484331) (lf 16980484331)) (lf 3506497)) (node (node (lf 1826977) (lf 95668786282520) (lf 1826977) (lf 1826977)) (node (lf 16040714439) (lf 14966390792) (lf 16040714439) (lf 16040714439)) (node (lf 16980549861) (lf 127556503011396) (lf 16980549861) (lf 16980549861)) (lf 3408241)) (node (node (lf 15772016811) (lf 1116992774421282870) (lf 15772016811) (lf 15772016811)) (node (lf 139103322218715) (lf 12819251250) (lf 139103322218715) (lf 139103322218715)) (lf 68726792364093) (lf 131952334995480))) (node (node (node (lf 4765048839) (lf 1116998271643877440) (lf 4765048839) (lf 4765048839)) (node (lf 136902151184553) (lf 9150512897748741242926) (lf 136902151184553) (lf 136902151184553)) (node (lf 66528037642341) (lf 1062926485121531916) (lf 66528037642341) (lf 66528037642341)) (lf 3457297)) (node (node (lf 3422740499) (lf 7084333429808762830864) (lf 3422740499) (lf 3422740499)) (node (lf 13893165191) (lf 981897974504865868) (lf 13893165191) (lf 13893165191)) (node (lf 16040943823) (lf 120952453562416) (lf 16040943823) (lf 16040943823)) (lf 3293515)) (node (node (lf 1319057) (lf 95663149137944) (lf 1319057) (lf 1319057)) (node (lf 133605361377491) (lf 14966423564) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781943) (lf 127557442535506) (lf 16577781943) (lf 16577781943)) (lf 3375485)) (node (node (lf 91276186993368266130636814) (lf 1080969474960392256) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12987084341976450695200) (lf 13153894463) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1056887) (lf 11275624524))) (node (node (node (lf 9731907719) (lf 1117005970372755534) (lf 9731907719) (lf 9731907719)) (node (lf 173731159187514) (lf 9298276001523035996206) (lf 173731159187514) (lf 173731159187514)) (node (lf 136904835899561) (lf 127552744914956) (lf 136904835899561) (lf 136904835899561)) (lf 3326245)) (node (node (lf 1261025489527685128) (lf 837748700628860944) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 58829174317131) (lf 1135043453861691468) (lf 58829174317131) (lf 58829174317131)) (node (lf 13577380161132188991536) (lf 15838576688) (lf 13577380161132188991536) (lf 13577380161132188991536)) (lf 3408215)) (node (node (lf 1315106069256880132) (lf 1080969471201902616) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 135804116066455) (lf 778276) (lf 135804116066455) (lf 135804116066455)) (lf 136905775456441) (lf 107213659176976)) (node (node (lf 11289920815357227327522) (lf 136350717116500) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1876163) (lf 1062958376529264710) (lf 1876163) (lf 1876163)) (lf 2023663) (lf 837765192095219747))) (node (node (node (lf 11476885643) (lf 1117024659922944112) (lf 11476885643) (lf 11476885643)) (node (lf 96718788228421268288241696) (lf 9298276005921082507318) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726059) (lf 491556) (lf 15906726059) (lf 15906726059)) (lf 3326259)) (node (node (lf 1810593) (lf 1080943082922934288) (lf 1810593) (lf 1810593)) (node (lf 51132458688525) (lf 108864469721158) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 115461069619256) (lf 16577880243) (lf 16577880243)) (lf 3539297)) (node (node (lf 101716168335497) (lf 819750800967778350) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191345281055680184474) (lf 11409285162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599019) (lf 1116999919636250640)) (node (node (lf 65424767508519) (lf 819750795330633774) (lf 65424767508519) (lf 65424767508519)) (node (lf 7047258149) (lf 14765514844) (lf 7047258149) (lf 7047258149)) (lf 8657969217) (lf 1135002774548742190)))) (node (node (node (node (lf 1597575) (lf 105558217089088) (lf 1597575) (lf 1597575)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 16040927463) (lf 7453367386077380771848) (lf 16040927463) (lf 16040927463)) (lf 3482023)) (node (node (lf 7600842263877932630150) (lf 864783497096069136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11953868503918561476612) (lf 1080969471202066496) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1135039063399416036) (lf 101166478721066) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3195205)) (node (node (lf 1826971) (lf 11274911768) (lf 1826971) (lf 1826971)) (node (lf 1974479) (lf 1062954524547579912) (lf 1974479) (lf 1974479)) (node (lf 8121147479) (lf 111063962566726) (lf 8121147479) (lf 8121147479)) (lf 3506545)) (node (node (lf 15906201741) (lf 927843789094633530) (lf 15906201741) (lf 15906201741)) (node (lf 138553499295962) (lf 1044940128856637490) (lf 138553499295962) (lf 138553499295962)) (lf 114852675792889672121417788) (lf 138551552344088))) (node (node (node (lf 13355786375) (lf 113262784528460) (lf 13355786375) (lf 13355786375)) (node (lf 33539064487963) (lf 1116988373153251374) (lf 33539064487963) (lf 33539064487963)) (node (lf 1621361843598311524) (lf 8707691942095406694412) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490073)) (node (node (lf 1237015) (lf 8043564121643404345360) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 123151745450060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040714415) (lf 13153894448) (lf 16040714415) (lf 16040714415)) (lf 3408207)) (node (node (lf 15101075617) (lf 1116988373152940056) (lf 15101075617) (lf 15101075617)) (node (lf 133055538421954) (lf 14965669924) (lf 133055538421954) (lf 133055538421954)) (node (lf 66528440393833) (lf 134155183489116) (lf 66528440393833) (lf 66528440393833)) (lf 3506557)) (node (node (lf 131403384971431) (lf 11274977356) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101304993) (lf 1044942878508122180) (lf 15101304993) (lf 15101304993)) (lf 1007727) (lf 117660831776854))) (node (node (node (lf 1138699) (lf 131954482479188) (lf 1138699) (lf 1138699)) (node (lf 516155) (lf 8043645207327418089526) (lf 516155) (lf 516155)) (node (lf 16175145129) (lf 11140382756) (lf 16175145129) (lf 16175145129)) (lf 3162411)) (node (node (lf 1261038684137005064) (lf 864770298393133072) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 99740291233317385788735498) (lf 8265105228598277226574) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177961) (lf 1099008059235991600) (lf 16175177961) (lf 16175177961)) (lf 3359067)) (node (node (lf 100617059377319) (lf 5637767192) (lf 100617059377319) (lf 100617059377319)) (node (lf 1108007568553853078) (lf 127556167467044) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1153058410315284712) (lf 878301992559493136)) (node (node (lf 16308953267) (lf 1080983768611553370) (lf 16308953267) (lf 16308953267)) (node (lf 1892547) (lf 13556768842) (lf 1892547) (lf 1892547)) (lf 1958079) (lf 878307492130979886))) (node (node (node (lf 1206973497100812292) (lf 1135043458626453624) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 140750441922744) (lf 102260219150394) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772246187) (lf 14093533220) (lf 15772246187) (lf 15772246187)) (lf 3506487)) (node (node (lf 270359) (lf 9150512881256066826256) (lf 270359) (lf 270359)) (node (lf 59928551661581) (lf 122604673597448) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 129754720993336) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309923)) (node (node (lf 101166412513416) (lf 927837192024866862) (lf 101166412513416) (lf 101166412513416)) (node (lf 1810525) (lf 97862910623792) (lf 1810525) (lf 1810525)) (lf 16846315707) (lf 95668450738200)) (node (node (lf 93694038668630720082395158) (lf 8855256906177794457646) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852564549) (lf 15570108511) (lf 7852564549) (lf 7852564549)) (lf 17249050849) (lf 927848737836482614)))) (node (node (node (node (lf 2483101701) (lf 105564055699520) (lf 2483101701) (lf 2483101701)) (node (lf 1405189058262908952) (lf 95663149383726) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16040911047) (lf 129751499767816) (lf 16040911047) (lf 16040911047)) (lf 3260681)) (node (node (lf 10035172900632860393480) (lf 963862688898400272) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 15302435010) (lf 8855419045659984740416) (lf 15302435010) (lf 15302435010)) (node (lf 7584211023) (lf 101159096746032) (lf 7584211023) (lf 7584211023)) (lf 3342661)) (node (node (lf 8191210140627507527822) (lf 131952670539800) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1843345) (lf 860280996711710732) (lf 1843345) (lf 1843345)) (node (lf 7986667575) (lf 8560235117180634153034) (lf 7986667575) (lf 7986667575)) (lf 3252619)) (node (node (lf 15839084684) (lf 1080966176425508922) (lf 15839084684) (lf 15839084684)) (node (lf 778319) (lf 14966784056) (lf 778319) (lf 778319)) (lf 141304224653533) (lf 100066832965686))) (node (node (node (lf 13355901063) (lf 123156241842252) (lf 13355901063) (lf 13355901063)) (node (lf 94905178124558541550665754) (lf 9150548926545760272430) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 132506789404841) (lf 8117450174931155845132) (lf 132506789404841) (lf 132506789404841)) (lf 3473695)) (node (node (lf 5838675991) (lf 9297942718657935556624) (lf 5838675991) (lf 5838675991)) (node (lf 1630345) (lf 1008923970718318668) (lf 1630345) (lf 1630345)) (node (lf 62129856946225) (lf 945864778902454320) (lf 62129856946225) (lf 62129856946225)) (lf 3162451)) (node (node (lf 417827) (lf 1008906378532012056) (lf 417827) (lf 417827)) (node (lf 64327135158341) (lf 107764957872164) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077753) (lf 3441023)) (node (node (lf 1071961176664227982) (lf 136350717116492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (lf 2105591) (lf 131954482937968))) (node (node (node (lf 2885902347) (lf 1080983770423492698) (lf 2885902347) (lf 2885902347)) (node (lf 1564859) (lf 100061195894838) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 393252) (lf 7315742795) (lf 7315742795)) (lf 3326251)) (node (node (lf 1269899) (lf 8265006115321614434320) (lf 1269899) (lf 1269899)) (node (lf 981897982089117834) (lf 9298276019115222040654) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 12348522552) (lf 7852679251) (lf 7852679251)) (lf 3277149)) (node (node (lf 127005875314855) (lf 138546787221528) (lf 127005875314855) (lf 127005875314855)) (node (lf 67626072694859) (lf 12819152934) (lf 67626072694859) (lf 67626072694859)) (lf 1153058410315186360) (lf 927848735286345744)) (node (node (lf 16443187379) (lf 1135030262674980960) (lf 16443187379) (lf 16443187379)) (node (lf 1925283) (lf 14094426194) (lf 1925283) (lf 1925283)) (lf 8658067577) (lf 95668451049518))) (node (node (node (lf 1171471) (lf 837748699420622864) (lf 1171471) (lf 1171471)) (node (lf 1597507) (lf 927847081589702720) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 16375513124) (lf 68726792478797) (lf 68726792478797)) (lf 3391803)) (node (node (lf 221199) (lf 8855419019271705673744) (lf 221199) (lf 221199)) (node (lf 1695823) (lf 882810539452432392) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 14764703804) (lf 68727597867093) (lf 68727597867093)) (lf 3228009)) (node (node (lf 1044936279962468488) (lf 1080959579355742254) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51133398294605) (lf 111063492804656) (lf 51133398294605) (lf 51133398294605)) (lf 9298289549712696230074) (lf 5100560408)) (node (node (lf 101717107859607) (lf 837765193303277614) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443580645) (lf 15839518828) (lf 16443580645) (lf 16443580645)) (lf 17249018049) (lf 1080971125167358006)))) (node (node (node (node (lf 4630814725) (lf 1008911880586788928) (lf 4630814725) (lf 4630814725)) (node (lf 136901614297257) (lf 1116988373153185838) (lf 136901614297257) (lf 136901614297257)) (node (lf 15503777959) (lf 882782497342357516) (lf 15503777959) (lf 15503777959)) (lf 3293453)) (node (node (lf 9731956873) (lf 1116985076229275664) (lf 9731956873) (lf 9731956873)) (node (lf 12027736546106338197510) (lf 9298167925027583557696) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194347) (lf 990893079265738800) (lf 16175194347) (lf 16175194347)) (lf 3293511)) (node (node (lf 6509830169) (lf 837765192095219736) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 891817738975625228) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130743) (lf 129755928952906) (lf 16712130743) (lf 16712130743)) (lf 3506553)) (node (node (lf 26941189349415) (lf 105564391243840) (lf 26941189349415) (lf 26941189349415)) (node (lf 1827023) (lf 891820491177246788) (lf 1827023) (lf 1827023)) (lf 1153060609606975708) (lf 105564391891008))) (node (node (node (lf 13745036271623) (lf 138551552344140) (lf 13745036271623) (lf 13745036271623)) (node (lf 1126004372998078618) (lf 9150593962542034059310) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136905372803301) (lf 8117477196528920117260) (lf 136905372803301) (lf 136905372803301)) (lf 3195173)) (node (node (lf 14429642887) (lf 8264961079325340647440) (lf 14429642887) (lf 14429642887)) (node (lf 1908873) (lf 1117015860944044108) (lf 1908873) (lf 1908873)) (node (lf 111225898279995991999184944) (lf 1062960569982206000) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3293523)) (node (node (lf 160531180961796) (lf 927847081589604376) (lf 160531180961796) (lf 160531180961796)) (node (lf 1761367) (lf 122609103093796) (lf 1761367) (lf 1761367)) (lf 13872496543863466164280) (lf 107215269134371)) (node (node (lf 62125695688721) (lf 1117005968560816206) (lf 62125695688721) (lf 62125695688721)) (node (lf 106994141370981130044981282) (lf 13288333382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2056439) (lf 136352529449080))) (node (node (node (lf 11476770955) (lf 1117015863829921888) (lf 11476770955) (lf 11476770955)) (node (lf 35738222010417) (lf 1135007169977614390) (lf 35738222010417) (lf 35738222010417)) (node (lf 7181262891) (lf 11945787428) (lf 7181262891) (lf 7181262891)) (lf 3522863)) (node (node (lf 14698373275) (lf 927820693310636048) (lf 14698373275) (lf 14698373275)) (node (lf 51132458688581) (lf 9150593986731289870426) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 8707746009480191049784) (lf 16846332147) (lf 16846332147)) (lf 3440993)) (node (node (lf 8486322024707362447522) (lf 1008926169741606936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 138003542139091) (lf 882810541734133802) (lf 138003542139091) (lf 138003542139091)) (lf 8389615707) (lf 1008913528579162128)) (node (node (lf 1499191) (lf 6863008546213539004462) (lf 1499191) (lf 1499191)) (node (lf 1876069) (lf 1004423677276291154) (lf 1876069) (lf 1876069)) (lf 8658034801) (lf 1080959579020197934))) (node (node (node (lf 9731956875) (lf 963849490866044944) (lf 9731956875) (lf 9731956875)) (node (lf 680003) (lf 1008911876090331200) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 91263492030502) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425)) (node (node (lf 1319067) (lf 9298167898639304491024) (lf 1319067) (lf 1319067)) (node (lf 12322920488879339913230) (lf 909832137216704520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980549875) (lf 9002902928456405270596) (lf 16980549875) (lf 16980549875)) (lf 3244397)) (node (node (lf 10994736874783047434250) (lf 864791195288076342) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057749) (lf 120959097602096) (lf 68725987057749) (lf 68725987057749)) (lf 70926889558077) (lf 117658683621400)) (node (node (lf 135801968418983) (lf 8855274920576303972398) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443547845) (lf 1062970471157170268) (lf 16443547845) (lf 16443547845)) (lf 9482761497348356702400) (lf 878307492936286266))))))
set_option maxRecDepth 524288 in
private def p23774 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x53405c851501fa16cc068855b048136ae2fe8da9825e09ca6d3c49904a606fc03c81a89b4b17c41394da38bba099a1d4c3910bca0ea26d0c12d04e5169603985a50062004a6cbc3e91b2b005c0a14d938aca17ac2e94d918a8e15342e94d8d80b205fa330c7230cc1362e1ee84fb091d07c612881f09b070514347460d849a18326c0c019052135fe1418033011a0aba6a6c06105ad335e33f85678e6a19622b2c5670aca0f720b0c13902c1334603082d88e4b04e46a6427584aa09d237fc3f70a96114a37ac56907161682371c06105b51a8e34386158dca1b8a306c12504d518262b180d5046d181e12b8573093e174a301c08308ff04b405243bd881a009c15043b78286051e021863f028b1c9430a402f87be00bc67683f918ca336c098801f028e335c322860d0d2a190c30487130c82181c37f802f19da0fe466d827918ca007c1fb8cf107ea33bc1ef8583028a0a5424183bd08ae338a0a2c02f19da0fdc67883f919b60fd467783df078e0f0c1708d9705d6338c67583bd05b61bd41ae84d719cd00be0178c0d18ca180c1db8ce307be05141fe8cef08ae050c32086070dfe1a8c6c1847e8d4705141fe8cef1b2633c42c18cd6828b00bc6068c650262180c1ef8145005e303466d8603076e338c13e83df0c8a183434a829105c60b7c6bf469981d633aa327c1310c7a05122acc423058115562ac85b70aa9180e00b8c64876f0edc1e383c30c0609ec670830105b1180e1db802f181a0f7c1e383c318ca0b640a1863d0c061a646c843bd8672193a1dbc02f181a364c67883df00c230b400a83b719b609e41de8d8105263654327cd8d19d50ef60178c0d00c230b400a83df0d2a18343228daa876f00bc6068061185a00540358c8f026a364c67883df07fa31946778459028618f432086030c0e1ba437f83b719d60eec673827f09ae0efc20382b119c10eee1e383c51b150ede2c082f1090500be6d083b719d600bc6ca82891b4a36a21dbcd9319e2368c26b8ce7005e0f1c1e283bd19c601846c6835d185a0cc400e833f1b2633c426b8ce706ba0eec1db83df078e0f0c16a82f706023384149829b0c0b35a434643bd9b2633c46d184d919a2135c67383bd077200bc02783df07920f146d38c2d00be323c35182e119de181463281430c7a180c32781810456074c1e383c5172e0cb40608529056e0d3a351c02f1b2633c46d184d719ce0eec1dc804f07be0f1c1e28d810d1a180c35182cd06a60cba6d5c14318c936a66c984230801369e1448d9308460b8c6d284009b4700bc6d18cef07fa336c6d38d9519d636a4647805f00d636726cac2ed05be36526d4c3df1b4633bc3028c6502861914306869507fa336c13c8d9319e236a46718d8d052536a61ef8da319de181463281430c7a180c37483fd19b609e4098845f077e101c15b8ce09b1b0f1c1e283371b19369e6d18cef1b4b0f7c6c98cf107fa336c6c086950c1a191463281310c0a05126d1c42308e2364c15d84009b430aec66d4141826205026c2c1311b09367e22b84809b3b30b41718ce2805f00bc1e483c70025192622c84808c0b0ff4632801f19b500be017802d190604cc1ef8c65003e336c1fe8cef0c0a0502017c02f0c923192348c6911b371c5c37f4649805a320c09983df028900be010802f19c218f43018649005a320c09984070296366c647819f1939366e0178ce1080e18f430180210c8a183434a869904f60f7c3028cef07fa063c66d8c2d053e0a4417b82e31aea338a302c3df0c091bd62c184f88c0b18fc30286f5005e33842038d830859364e1fd8cef1b2631941ff8cdb003e0f7c0a14d998d2a183432281429b2f0b841778d9599c601846164d938c8a183434a8c6507fe336c00f827907be0a4417582ef1afd364617b830119c2101c012829e9b1f14a406082069b1b339c6c5c35d065d362635187230d19361e60680931939361600d81469b0712ec64e4d8184f20a341488339003a35fe67580eb185935f61ec83c5052d152629480c1069915162a285490ba535ee31786e50e3d35e625281b69aef094405a851103e6150433487350e3135d6142846f00d60b626b9c3dd0962137c2e94d679ace19220dac25b036934f61cf84af061516960398d3c8b47168c2da85a49a7b04e400980e101ca34f26b8c64d0d3f1b6434f4d6f8b6613143998d6d8e6a1c126b5c7230d4535a630186989acf1c8c37946ab8e1a1aaa6adc2811ab53596391864e9ac70b9465846bd8c121af26b0c407053d357e30286f48ccb1824332469b8c0a1a6a6aec5d90989356e1ff82968363096c0d846a78c1a1a9a6acc7230c9119ce32487230ce5198e33187170ca1027604e8d578dc2355638686269aa702fc0094d51817a004a139c25504e5353e2b480db06d1353601c81628c2304a41394269849a09a2307c4990bca0e4c03c812307521b6c37086110c1e1b3c313870b06b6026417484c29a9716f42dc818503693396080810901d9337e06b80db05b5336666f8ce505de336266fc2e905c6337a6a4c139001e0f3c0b24d478206042c0764ce986720ccc67441438262050a6a2c5bd0b6a036411f4d439a7e20943a981bf0f9d34fe69f87e103761d8a6a0c1bd0382229269fc1bd03821d2a69ec035022d34ee0de81c1116934e669c8c4905da34b269cc2ef05d6311269bc12504cd) (q (ReplayFast.packedGroup 6 0xd3a263c23902f606d2260c4c70b521302714c5e704d1389e31486869c4b020c0da4e23871a384a710c5e904d1387e30a865c9c3b01ec17e4e1b8e16131270cc6890e21385e70883aa9c2b18bc3434e1382560ec2708c6150e1d383e35686229c1b12bc0da4e0b893a06aa704c06d08e206526c0c09b1b021312703c6bd0d2538162af83589c071c4c36e4def9bfe377e6ab809a8caf195c31d4dd78dd61b6a6ddc0290056045a6d1c3f508a5027604e8dfe9b1b03f43784d8b8132130c6c0c62b0e2135de005804c9ac30fd46ea4d37854a0d3a62ec07b0135315662a83ef18b9343604281b0989b12940d940b984ae02e2620c3ef0c9d261e1fd8d8a8c1f0dcc307490984b631321dbc017076d0e9e2f083a68e7b084c6bb473b84ae37ba39cc3931bbd1cde1748d0c8e6b0064620472b9bae1efa394c2531b751c9648489868ca304e43284723849a368a38ec2790e491c5e13c8d808e1b117c6c646e584f6358236cc3f102851b561f38142838b04dc0e2413f826204fa135c24d04d506a612981a8830304d40c0417f826a05fa167c27d059d0a6e13d829a854309ec15041f384a207ca0a6c1330299052e099814a8357094c0d541a784a6069a0f7c25103dd06b612981ac839704dc0e541c7826e071a345c24d1a6d099e126826684cb09341324263849a098a148c27905210a3613c828c852b09e414a429d84f60a7214fc27b053d0a8e13d82a2864309fc190432584fe0c921adc39306b50bf61cb82fc8c6b1a2c31a46898d161a22338c68b0ce1197e345865e8c631a2c318462b8d1618aa07ec6e501f91ace37286b28cfb1b9436a46298dca18a2317c6e50c5d19ee33e867a8c8f19f432346218cfa1882333c67d0ccd002636c80088c3f1b6430f46bf8db21afa385c70d0e151ac638686b08cb71c3432d46c98e3a1b22389c72b0e511b4639586d08d871cac36146778e5619da375c7350dd5182e39a860a8d9f1cd436746c58e6a1b12356c7350d5919d639a86748cd31cd433447038e061c4a36bc7030dad19e638186788d4b1c5c352461d8e2e1872374c7230dd1180639186008d6f1c8c35b45b38e7216ca399c73d0b651bc639d85b28ddf1cdc2d946eb8e6616ca1dfc6eb077d1ba637483be8c771bc41df46398dde0efa07ec63901f918de31b80fc8c6b18ec07e46338c6a03f2305c63301f9002630580088c0318040044237849e08da11cc24f04710d661c9835886830e541a04343872a0d0a17dc39705f50bfe1cb82fe859709f416542cd84fa0b32164c27d05910c8e13f83229c030e441d343a387220e8a1d2c391074937ae1408dea9bc704946f14ddd84ae3772138c25504e1371e09c8dc69b7f095c6df4dff82460ea26fec5e90c1936b622f8dac9a9b0a146a6433189da0cc2371c2850dc537ee1f68d848c13093c3044cd1850a33421dec27b077935e612d8d789a9f0e2c6a741b384b606ca0dcc25b03710c2e1cf830a86cb0e6c1b2429785020a5a16ec28505b90b5e14282d685ab0a1416a420584b20812104c2590411082e12c820a847b095c11e423b84ae08ea0b1c13902c5057e09c815e82cb04e40b2432b850e0caa0aec13902b90d461ce8350869f0e741a7434d873a0d32101c2590405081e12c82069a9702146a5461184ae18420e9c13d03a5063609d818c855f0a0c15742d9850a0b6216dc28505b50cbe143832e86930e741a4434b873a0d2a137c25504dd09b612a826c87630e641d8436d87360db21b4c39b06d10d9e1cd836686d70e6c1b54cdf850a337a6f3c2831bcd0ca614383289bf304a46d24549873a15226c7c2591b1d37de0648df58dbe18b638e862c8d9b1b94366466b8e3a19aa6f9c031022d37c625284d29bdf060c11d471585261a5438a4ded825209ca6f5c3fd052d37a601680390581379e01c841f055d3796044808500250a4e13c82929bc70e442f483a69bc315a41c5859e865b0a1c1964dcd824a37326efc0d50ac60c7c1ac4ddd8ad608f21d5c3910755376e250849f07b937661c885e1074e14e44bfc6df0e371c7438d490992fe2434108890892ff0854109897e9baf1db410a87a29bab10542294dd3805a0132196c4ed0659261e4c389189ba317b4245859c9b9f0e7429282a9069d37361c885e9074e1a8c134423f84ae08fa32bc67d0cad261e4d4820f130d372e007804c9b9331bc1998c689b8f00b40b1432987360e741944dc5883a10642e941c9826e07226e1c25f11b62a846e0c1bf142536fe2b5823e84e317c41384dbd850e0cb237cc6f90c331b6430c4d6d827210540af46599ada19626ddc0790355090612b82409b73095c2b582409b6f036407641b784b606da6dac255025209b26d9c3e5085d05f609a805302f931360d98c3f895a12a41ee428f84f20a3a61cc13500a6060261bc2c1060e0aba619cc33187230dc1708c4c987330cc61f82df187131061f28292987f0b94619cc41187e0bac6194db19aca186a6d7c5bf0b6a155a686c2e705c634326d6c13500b20602392c3eb05291a5636c86948ddb107c392465187ea10542b246279a5a0b8414b8d048a2b09542fe812f04e102e609185e507221264129807904561b6c37087350e1a18cc32c87330c4e1c2c6d381ab0132026c26184c502f610240118053002a11641f081810caa194436c87170c161bb43258009077e) (ReplayFast.packedGroup 6 0x7c7ac825904b600b40b283cb0286191431f86951abe10b425d8b7905220bac1778b7f1e4a2c6257fc01f04f23d6409b8f470c751b9679b825904b605740af8f070042002c1e58afb15fe0b6417b86e49eb33cdc12c825b0806101c0b2802d15f5367e1708d9b803e050c322869505211bde7aa8f3704b2096c59b8aeb16762d440168407165a059425d83cd085a1bcc37b8d9b1eb22cf41708d9e9eb309e409b8f5116561164374848109b63d645a04f559e7e3d545a24f5985d62d2c7abc35d065d396e00c86450d2a1c5c17782e11cb53d565d48af51eaa1c5a57ac01715e93d5600b8bf305de0b8436a8e5b880e009431e86450c7e35a430c8d5f0dca0114021842d023601ec25d84b51cb53d4e00b863d0da93d4612b825b177b11bc035818c96ef050c31f8b771abe2c2e25d842c95eb3d1c34b4af1880e09ec58543ff96ae3cdc14b83df07f20ffc1fe825b04b20f040b2802d04ae0f0c005818d078a074c578802117da2ef412b825b031a2d945a2801717f204d4203827b15ea1b5431e8b0b9ad21ba4372845f08b20bdc16c8bd295eb13645c34af196222c3c57d8b0b15d62bc457a845904f6101c09884d90dd218f40a043bf877e10ba7a7ce6508593d3621786fb1e97191c79e4f49838206fc502495592aa3d0e7a18a5c9e8f191c36a4f45919e22a40de88e69e87083c1098a829e830f340e94e6787ce399c36a4f3f9e6e2ef2307c0d50ac6183a79ec0170da93cee1cb807d01f93ce643a821110f11afe35f86449e6f096412d8f35883e00e40b24f33972a2fe429b8bec9e63112c2a74f2f84b2096c16a82d70796002c0b24f2d88ca1b8a795c3f9052d3ca6322861f00e13c9e1808d749c97392c0a1429b880e0a6a792c35d0dc53c8e02c845f05993c86337862f01913c7e12c825b04aa3c764f0821312413c6e12b82591e3313b40e94f1788ca123a719c06d1c65198e00180050302198c0e54f159542084c5294f1380a601c2788c4591871190630e86409e1f16f42e585569e1b101c6d94f0b8b7a172c2a94f0989c20cba783c25904b63c16016815c9d5f12647574f03849e15843754f018cd219fa71cc5e70242070471c4eff827604e40d94efd8be6113426944e789d6139a77dc5610b1d3be60098de51d31183e0df860e9def06d40db818702a60f72737c07d1cdd3bd62db85c709a53a2e74585889d57048c03d8eab07553bce05b85e11de3047c777c0c90c5a1b7c1d54eed8bea154a040c07f0102004a775c5f51c25389e713826a9dd3149c1054e8382463a0a773c517017607ca772c0b70a1e0d02771c6470c753b8623e890e9dbf12f438585b29dbb04b41364edb84463b662fb82749daf1b7c370871b0e1615042d884bc8c0701d43014ed5875630cc33886e69da708641364ec79aa60d3a301c12d0c0608841364d3984263b1a619c213016a14440f9473798661cdc69c8d009bb313dc6ec4ed1849e158424b86ea9d9f03041a84ecd823e0332765c50f0a793b1e05a8e4e8c07180c6d085fb010616e40db812d1d8e36940c3826d0432371c1e0848f03353b2605b8e4e9893347c62482e31a11393e2f0811f1c9d3b1e0da81b10b7212b413a82210432371a762c25701b2045a761c0d904813b061bf8dcc8cef19dc3404cd799ae06a2710c1251c413afe1c6812b1b6d3af60908da70bce159c33f826a9d77355c04c4db981b236e275cc08902b206da75bc02302993a6e2578e9a9d6b04441054eb38bfa0ec2758c55f0b1d3abe0df84c29d5b16fc29185291b7a0da2755c2fd1d531ac43704ea586fe047c7524ea781820d3a752ce011c061632751c6710e653a8603d8079144d3a7e6f281b69d3b0a1c14283669d3702340db4e0f9c1e026a74bc5b70b723a5a74cc185036908de12786750c1608dc05781c3040d0efe6af83be9d2b053c0d981b10b8e3a52353c2ff05fa101c35382cc9d2f053c0db8e9582220822706c08d1c191a3e6af868e9d2717142d04e918ae6062c1204e6d84ae39b2747cdbb00253a366dd804c9d17380c7004e898c5a1a0c1354e8781b60e240764e5b9cb60bf2742c6d10db93a0e03d80989c97392c1494e559c6a060c13980ff02063952740c6c50db60eaa73fc5fb1b41388e2f78e229b73060c6dc40d781ae004a6d2c12d1b4939f606d80ec8c6f355431b46af8da21aba73dc0d91b7139e601e82c09cef0eac6fa80ce8e0318843804e758bba090c71c4c25984a307c16f8c2099670b8c6594e738a42174a738c2c51cdf127417e4e6d8ade08fc273c4e70ba539ae09485fb04e539a624e81a89ccf10bc732cd5f0c7d398e3438e578c2a0eaa65ec0d91cad1a9e3538638996332c417682e7195932c665882e3197939862b982409cbf18043274e5d80f212646c54e5b9c1e026272cc0790376026271ac1830b6a16e4120810b1c6902e60df80b89caf060c72ace350b820902729c5dd04d239462c784c78e261a0203bc07701ee131a70bce170985393e1d58df501991bf66af86fc9c9b00f40a481729c97191c34b4e498ac60b141ad4e4784ce38540664e459aa20822721c07d05fd39062ba836c9c7f12241ee4e3d8a2e0d0e05d83429c3b125c70e4e3b837601e471cc2691c4e026271bc0831c6b060c0da423981aa158c11c4e3382f60652718c02d02c138be06d836a9c5b157c1ad4e2b8b8e))) (q (ReplayFast.packedGroup 6 0x1c8230bc1cb0cce18ea29ac68904d5138e238819288ef048473a442b8422085448e43ff845a198a124c407085908c632a861f1e25078e0df81c11241011612b825b0c6500865ab825904b60ffc0228d6d02d610ac23b8ba90042007c00c8aea8043096412d84151ada05ac12a84e3165a2d4c1fb81d916622cd412f81e3004203ac1248a05037e113c540402184b2096c6b6816b082a059459a8aeb0042010c30b867900ea08c2124c25904b6352409c85c5021a2d2c17582df16a22cf4796846506d213841ee423184aa233c075824916960e0c46841e3965a097c5758ae50846095c08a824b020a096412d8255014a196458988b9114e231446781e3089e114411882ef1b8623642ef84991dbd138e5bd83f30286190c33c86450d2a1864271825904b635b40b58b0289c7096412d841502ca00846b681690a6a010c1498093165203ac60181dd0666138a29ac25903b2096c20a81650042010c14987170126195c29a8b1b170203ac12483831719195e12f8b9c8a6b2e741228249045a0e0c29a8b6b01d62c5a29ac25904b610540b2800b04ae0634233819b01d62f9a271c25704b23c6c0e984e317c911de2158ba909e2096412d8d6d02d205ac23b853506720cdc5d08bdc8a6b0fbc29a801905261a5c323867b0cad196659680931625195e0a18b35165a2d2c12f8585049114d61f78b5f15d511de12c825b082a05940108d6d02d205ac23b80eb0a6918e600c86388a6b0fbc29a8b2d15d62c4c00c80930c730a4c6c180428a6b0fbc5af447787de13c419b80eb08ee007c0a186450c3214d45d08b008c67066c0c88467031914d60ee8f1b16422de4049804288ef2e845a0442b84b2096c6b68169172909e634f8638826f117c32b8dac808b0ffc022813707ce0f9459b4137975e0fcc5a74045808a2fb2053c66b0c6501165ab83ff168a04dc2de85cb008a14b413c855107f6140c32c825904b6007c0a18af10c7e357c215803d014e100c0bc815e88573cdc12c825b1eb22bec215802d09660594163c3cb091d09e65ab83ff04f214b412c825b044a057c20180a704b62d5c12c822502be0f041ff8bb50a06196213cc52d0b7a09642e5825b09e2154423b822502be100c0538f4d15ed029e00f81430c7e357c6d9404596ae0ffc5a28131026e1b945848279003e050c31e86450c7e35a433086190d2a357c5cc87170e6a0ce419b8b9f163e36cc216852f0a6a13cc3748493014e0094022829f0542010c163807b1dca0bf435886ca814f08345ab8f3704962b9c37b8b6303aa11745c28b9b0e6608b433881cb038e029c0f94b1f9e6e096412d8403080e05945e1802116ea010c04980eb163d2e7e2788f37173e101c5dd8ba19e3607725cfc4f11e6636ca5ccc4f104b2096c581802d08ee05941e68b91972607725afc01f1c9519665ab8f3707fe2e7c203813108e2096412d81410c7a191431f8d650c32357c217842d0966177c24783cb08ca119c0b28ba116be0084016870d15ee126400b865900851b965a286e516231bec32381408dcb1b945844b0f87f614241e9848e96130ffc5d446e596ae0ffc5a281371e6e007c0a186450c861a5433c829305221b945e486f716c607645878b8517362f0c1168383048d1b96203842d16ae0ffc09b8b4515e2101c00f81430c8a1a5414882930c3218f46b4847117221b9423b81db16211b96372825904b600b40b283cd172607745878f3716122f9a5c9c25704b2074a584c3330226172c1a78dbd17ad1b965888b0f16120b7c0bc86e49723177c012804500860a7c150811b092e19645c782151e3d2e3e05b8ecb170735ec0644659837e3abc32c872896e707040df8a0896b712cc2164b3b8b0a13e2595c46519a12c3e1fd825904b6076c2cc8509079a057c0b2802d02f12bd61fd85990a112bc600f8af10285011601280448def063c7a88b1f05c62ee236ac4e11b7911de0b38f06826f1bdc79b8137173e2ebc59b8bb1080e11dc57b80171722050a23bcf37173e101c783816716e62e4c25d85370282399421541378dee11dc79f8bed0daa2d4400f8137161e3c1c0b38b99028614dc578c63f1abe3c3209bc01f080e136409b8279004a3d4c57a8d690dd20a4c148829f06720cdc17b82c717fe2f8c5e9835d1e5d1b565f68b5b168911de37b8477169e2e3c00f8f1b16562f8223bc2791e6e1b5459d8b85178e04c400f8f1b1776135c19b81430c7a191432186950e061cd438e84f91eb211dc37446d58daa3c6c5788b5117c62db600f8b2b866e392a578cf1b04ae096412d8b5b1682135c19b8b6d04f2095c12c825b0042002c01681d315d60f4c39a818d0d1a2cac09a8af096ff095c12c825b1e82057a5adc01f0262101c13c81431882191431f86951abe0a4c1488f0d085a13cc23ac4750dd11bde79b825704b21bdc5ad86d5170600b40e984e3176a2f245888b53180e00645bf4b8397061b525c8c63f1abe10b425d8b729707095c12c825b16db3d040b246d59e6e2e0c5c28b311722007c36a84070c7e357c21684bb16d92dfe72d814296ef06340c94b5b980a07645c746f78dee2fb257fc05f03191bde7aa86f717522fcc00f8f591b3e2ddc7a88aff08b22d6c25d8b199e9e050a57fcd9f16ee2bfc26a84db16312dde00f8f5916ed2c6600f8b191602050c322869505220bac7ab8b089633) (q (ReplayFast.packedGroup 6 0x87c0bb4f7d850e0a0c1a44f7b88a2155a7bcc22104dd3dde0e782069ddf0e342cf45a7843a15422a1c0b71ddd0d662b180d506b114fe2a185a70a7d3dbe7b78a149ee7176c7b94f758486158427b858c9ee70e041d14f71865e0d22357cbd30d5e2f727b7ca1309ee2822725c2151c953db610d802e9d47157c7514be3823e0e9c27b85ad17c53dae10d8f609ed30e2c7174f67970614f27b2c5e107553d8e18e83509bef37dc1d24f61839a363a7afc0c104153d762048f4f0d953d6e05d83409eb3393469c4f57829e05c27aac11f0236226a7a9c69f16013a8e12885171d463b9a7a6c5db06fe38027a3cd55012d3d0618f834094cb08541078a649e7f08446cc4d4f8bbe353a79dc29917713cde0a78f33843605c2797c1cd1b7d3ca60e68dbf0212082a78fc0b517613c360e18bb09e0f178476ac11f1da93c062f283aa952b0ddc54a4ef98bca0e8a66cc02500851be637c824899af14441098540985f179466b83aa98572ee415284b0985333646178c2905c230aa151c40d0545321e14a8c86828f005c79e8025028d3bde0668d7b0a793b7e06082089d9f088428a4ecb8e3614e275ecd57012d2c062068b009d771b4434045078d9e2f4a077c5c10b72141a067c36f025d032e06780ef01953ace6f38d7f0361000600082909c8f178c7234ea9806a058a753c917134e083c4c24e49807205820fbc03503ed359e0428e48829710240a58d67085939762f1811d1cb93a9628883a69697099c5a586829d0f16e42e385569d03144405a8d8c9cef00b4015820a9ceb0c442584e718bc2047c1d54e6985c21c5a34fc64d0d3e0ef20fbc1f702c5399617482fc9cbb30cc78082669cb702d43c04e47823a391a72cc03d0199392e08e8dd69c93017c0d84c25860635d46124e3b824a375a70dc111014937ee6f186a30d15375e2f48dc39cc61a2a37cc6f9008536ce70085631bad367e2dc85c70a9d192e1818d748c3b18743254d998a2215026c2c97f0755360e06c823e9a9f12f42a0871b0e11343604181b099af1b8438584bc996306bc2584c4181fe042c0524c258962343416c4c0786063342347c68f0521301609380a48b4b04e42d243b389b60eca09bc27d026d300e77f8ef897ff30fc77b4bfd823e39da5f2c1bf1cb90e9e2eb83a696170f845854af187ca2bc25f1c5db1d492f860908e3a9733103c5cc4b5782462d5a37bc3f30ded2f7e0e08ebc97bb01f47384bd381aa39225e5c1211cb12eee1f98bba979317ec13a4b81817a2e025e3c12b1d0d1c3609a870c8d1717a43454bc38736353a5ddc01f052119ee1f2867a977314a47534bb5881e10442e94bb18a2207c25d7c18304812e867008ea905fd2e7e06d83689737171c2e084ef1bb52e6623083f507b92e2e01981169703055410442fb80f60bea3c0c11d01911dfe3bf878107b911be237806b07160b6a253c4a707b92d5e0df80791d7637fa5a9c07b092e0bfa097c12f1d651bde00f86f6969b17ac2a749618422083c4b04b438bc23b2a16ec5e1023e3a04772428d9ab62d6413d8b5107360e7c2118bad07ca041c1468b1f03b22c9c5a48bf717b62e2c098801f09b60b74374868d05220b8459fcd4d17a10b7622a845705ba2f422acc2990ab12cce36287188c9f1a7c32246178262185c37480050c9d2c560b38dc6851b041c5f8839b163e2d4c5a18b151e5a356c5ab8b3f16722d341f282df06662ccc1464afb86660b7c57d4b5396a6356c5d64b5397e20f9c58f81070736007c59381431e5a191434a829105262d5c5a9833317d52d4e5ef82df17950b761cd839f00c20b7204ec12301392d46204840716b10a5601183b6820f041c58d810716a201b40ca410797e2041c5a4801b052a2de4322861f17322f542e185bb00aa2d4c2ce80711ab62e025cccbf100362de45e882e900aa3ca214ac01b17e20f9c14a8697171b191c5bc42959bd62c7c5ab8294970b19840e3414b8812008c0a54b8185c62eca5bdc1250bd209ac3518de2852b2eb45e88bfd17b60cdc14a4b59873a0e7c5ac8de71781043e70884c2820f01b4083810f01d92de61f38d848ccf0d543334b3386aa1a3435b866703b22cca5bac71b0ddd2dae013840d053d2d8e4bf85408e3b02dc08f85db1bee380235ec2e108ae1aec35e86a50d260b34001871c96af16645a9429585c60a525a9c39907360e3a5a8c39b073e01ac23782dc969f16a47004b4b8e361502598c1c116612d06263858a967b081c10481cf02ae0f7259bc07d1cd12cd65968e008c1b17a4306807d093a335a598c5e7092e0484594cb2904d52cb670884c49653386c3424b21898e163258fc39d07360caa198c28706612c6e1cd839f162f119416a42418aea037c1204b1399623092584c13902e10e9e1c8837f09ee0e9c4bf853c960717cc2ab468f8d1e10b2580c02702950d962b4836495f70d545564af788ca0b62575c46f05b52b9e3238dfa95cb036c1b641f583ea058a390c4091d6d199617782908a0f141c2ce46638a523b3a06ec18901ba08ea1d9c0ad03961c840a141c58cc60ecc0a0863d1aca19840e24663838e198c3328643027d07160e381c50772001c0c047358bc6099c32a853c8e43198431e46f79b320a52372c3f316bd199e05686668d970fcc33dc01f0285199e26d83228cb33cec37846578bc614f413586558d12) (ReplayFast.packedGroup 6 0xf1457f80d91d8a0464074836b065e0d3443f8e570a8621d243fc87f119a22f2481c90311b923e62dc8f7911f134de2f083ab1c9e1b8407d8f4691f30a8c47c8f151a8601cc5494c2b88c22d8e24683dc95272c242e38fc5128f05e40b8802d1f6123e678a81e301a20a8c47c821b119a234a47cc21b1e2a078c06882a3119a0ab247bc36f1b6623da477cc2b1525234e46981c11b8123362f08f591da9230e2e785cd1f8e37cc0b241ef8376287a068cf150b723de406889471109034678a85b91ef221cc25082a30b8e03447f58fed11860344106821b0b723de478a88731fda3fac53288cd0bb6128c750811f093e0a8c03683ab0dbe1b6c370866b0ace355404b803d02e605240f78aff0996064a0f7c5c109220364761823f02f6070c0d681ef13e1236e75e8e00919b291c0dd8aa481a33c542dc8f7910e6128415185c70ece22d43b280d1118705e40b8802d02ca01cc7e240d18ece1d945328905094623bc03e85b91ef2236c2f48253023e127c1c885c10922171c106821b118602d403982d911d20e047008fef0db61b9c14c86ad0c161a245ee80d104ce23e4121836d119a08fc763832c94cb17047dd848b01de376a529c5e116c523d61528bb891a73fc452942a38b723de4151457b8e361bac2bd853885bb07347d7823e85473c542278d4308920a8c20782dd1171230655181bf14290b76227840f08c20c3425842bd8a2208445a542b38c5e3962151c8d3081e108c78a85c70892113c6a1887303c623ec46082a31f1a0acc2e38f77039e0304549850f0bc2047c2e085c71eca0b7436f831d0e3613bc278853885670f745cc8fbc8547230478a844f03c621cc46982a3042a084c7f88a648547113c0f188fb08462e0c549844f18ca0acc66d86cb0c7a35a4151831a8567171c15e82b302de3f1c1a742a38b8e0bdc69b82a51f8e338464180270545230678a844f03c623ec08f88731a861124469840f0846124446088f5042a23644678c2f08fa11c46b988dc91eb3c5422781e310e623ec2118b8311ea0ad45dc48c1889e078c47d8449081e108c460818f08c212c47fa85c7170623d46478d37054a3f1c6708c83033e3d4a460cd43081e22e62e08fbd190d0ab645c82ad11813ce67f98f391feb085410988b89fe7236c442820f11853fc60df89e09fdf176c5d04fed905206ec3f24feb904e06ec3f14fe98bc6177c46c4fe78ec206f43a84d738b9e17042e685b90b8e064c2ce813b09fe129c2358d729b8306ec4f742ad837a228a01dc2ad0075234e22788d2990f3fa40c948d3881e3f9c4698f150b7237b44398073041a108c47d85e10246321c5b18a92943b28740dd8a80990f171c6438feb104606fc3e64c878b8e07040dd87df1fd5234e78a85b91bda234c0f14903916e06f448148d39e2a16e46f6887300e605a40b6840f1b822364467844911a623ec71188dd052e0c3423e84b108c2321a469c751041a108c2e38b8311a63fae15a8ec69b833c541068dc09fd304ec57f8d8307b937062dc8ded10e601cc2078423056a370447d8fe7861a12c423584610325370608e85e30b8e2e0c7b286df0e3637045dc88f49b8336647f5874d1d8d34ee502847d14292a8654988f591ea22b2480c1bd119d23ee48088fa95272a840df81bb15252e0e2f0811f0a1e02dc5c18540920324040e08fec9543282c0e08a3491f73fa447d48f591a606f447a4a9b837624aa4a4ca3f03762a724a3c949037624ba480ca9b037628f2439c87312022a840dd8a42920334ec6e048739fce24020f1c94703c621e40de88729fdb06fc5074feb8a82366428788bc928f251c44181bb12593fa645881bd11ad3f9e69d88da81ff064c139805f01fe3f427f2c2a700753f8e03e81ac953f175c54f4f1580963c527f0c1cd01b93f7e06c81d5047d3f761fd848e9fb713fc0e781dc9fb3019c7e14fd790ce209c0de87e29fab178c1334f159e2a132c78a8fd388c20c447da84b099eb30c467a8fcf85c633ca0f7c0b503dd3f3620b82ae9697178c5a54f159e2a3f347e780391f7d3f462e0823f1f853f3e0b98fcd856a3c52643cc751a120fcc6434fc999de12ec6764f9b880e2c2a78ac5b90b9e17342e08fc902e6371418c83111f660b041408f9b02723ef41ee4a6594ca3c527e5c13b03253f262dc85cf0b9a17045da831906223ef42584fc7806a3ec2643cc17190e31d27e2cb8100253f0e235818c9f83049c03a80a49c37040470d4fb387823eca7dfc17302f2086c7d84fbd88d6064a7ddc4ff1ba13b1e7be8ec69f7304ec0ca4c37986e105c1604fb7847e06327dac40f083205ca7d9c3c309613ec62e785c10b9a16e47d8405d88d20b6202dc05d00b6045a7d8cdc502c93ebe08482069f5b175c7d5c3811c010cee18f833a9f533df44294fa789ee3d9a6c1c1d11b053e9627f84ee96c73d942878b629f47088c28a4fa197ba3e7e35986869caf05247738e570cdd3e7609183aa9f370f341e984b09ecf02d42888f669f33081c10280bd02c13e5e2878f029f2b140c2a94f93823e0e9a7c8c0d91f1f073411f4f8d827204f4102497f92fe14fa615c0c11b9e30aa7c5c5c10b72167219dcee506761b0c3634f89881e114a253c4ab094d3e1e2eb84f70a7937d66fa80c69b7f03646df4f8599de336c1778c2c9f070b1468f4f81829e087c76f4f7f829e)))) (q (q (ReplayFast.packedGroup 6 0x167407784ff1bb52a3e2f28b3494d7140c5a64935842224d2532c5b90b8e3e52531cd091a6a0cdc6944a4f89da0cba46cc8d9149b01d40cd4a398b8216e42d04a07842629324b0c2131ecd25262f2811f1c2d14c62f1853104d524de092811d0f091cf64b0873d042a24da4a3c5c10b8e3e9246cc8bf11b124ce2f3826a9203308c6578cbb18ae23fe17188fd87e6366a47bc211042a24ca478c5e70985236624588d891df330c6578cbb15f63302476ce11098123660258fd291ab398c6fe48d3993a331429b8cc891a3179470b410f821e0e92466c1250bd20eac3518e20897f179c25f48c984363e3459e48c385060a0416048c18306064a45ec4ad117a13fc61548bf8106012c7e048bd8b8216e42ce80ef09fe30fa45cc1831d851cf64b08a628d173ecc47c466d8bc236145a1465b88d20c0c16a45cf8b9e1734235818d1fb2018c08b4655940e070446042a38712384a01cc2a3099600e40cd45318caa14fa156c13b03210536013814c854700e478a85b91bda21cc0f182a30a620ab408d8f650dbe1c6c2f085b91bda350c0cd81910276196c0748213119a15f62118d988a6314c401c8a6b033514c62dc8ded05463c5401c887303c623ec3368a0702361704248819b032211c439e8fd9177a15f410a8a6d0a620dbc1ba836b152d14c62b085e10722380436d86dd1e061c4c29885888afb3c542dc8ded007221cc0f182a3023623ec3368a070e7a06447ec8bbd0afa03a40cd8f6d11f115f62f085c109223a942be8e0106de0dd41b58ad88afb144412885e107221b7c36d86e70e361bac78186890a7a29b42be868a8e7b00e40c8813b03363c542dc8ded03c621cc6a185c11b063e445cc88cd01d119b62dc8ded0382230408d8f650db606fc0e085e1072216e46f685c10922066c2388461185e108c46680e91f2227d4781850f11dd0ab671188fa85473c542dc8ded03c6350c43980390336064409d82a30cb603a415688fb02563afc1c68fd901d9196e2e785c10b9a16e410d8fdb18562e646e28f32855b047c1c884711fd2350c2e085b90922094428882ad0cb613fc6c18de10b3e23dc465465b97322332156c11f185e108c46642a38072064409d819b1e2a16e46f681e31a8621cc481866d11f6196c074873d05462364465811d04860ab232dc12b0072066c23081910b9e17042e6821b1f2206347ec8063022e23e458783f503ba07f479942a38b723c546f6887303c600e433688fb178e240c0c8813b03363fa46a1849101d23fd412885110e7a196c47c83f51172090c15148b991a223547c38393117a1c6239ec5c11fbe360c5cc89468cdb16e46f68903033617043368f910e7a2364465821504862f8c478473d8b7237b448185c1033619b47c8865b0ac2093c0c8813b0e7a0f1447c473d8b8e086c5c0811f072211c47f48d4309222e647df803d120230bc7d686db17fa14cc375466d81d223e41fa88cc8cb7350446242ad8a22084c5a58423054702d41098a4e835b105c25840e991a60ab201cc8c3062a00e2068c3891c5d00e62dc8ded01a23c5401c89451536220201ccf15054601cc06885b91bda06b401c821b152500e678a80d10b7237b40d6873d1186128c03982a30b82124401c865b031e122c7618947041a03a40248013103e06ec3ed40e981d2235c47688ff117e232408e83970a22090c781867f1fa9196e01c8f1501a216e46f681ad11861284024807311720f2400941ad8ebe1f740dd88208073230c26582a302e6352409c88c314ca3c5446184a3054603442dc8ded0e7a127c248865b0cda23f401c40e98bc62a7a01cccd10b7237b403985c10922171c7df8173032600c47e380391f8603a46c181ad065e0d4247ec07b00f22892336ca51037627b20d6c173029205e410681ad141e28945208a391466178c1cb8ea28cb722c447688bf00fa06b60b98193029205ec61981ad0cb619b239ec94911f90ace05a873d1b32052438f82b302e5240648088a89187034478a85b91bda23ec7118f1501a216e46f688fb0256350c03982a3118629ae47c830d1f65293e72e8e4d1c8d230e549821b0b9e17340c9813b1f8603640098dbb02e63ed446149e596e627945474a07918206ec52249e5837628b24a1c8d111e206f445548f988c2123a068c5b91ef2034245ec6eb1e06157c535454382463d92068c2a311f2128c2a18943024603442f0806d07561b846aa88bd007a05e245ec123012e22f403d8079140e0854492494381a223e42a182a300da128c10681230bc20eac3708d55117a00f40b981390db61ab424f8cd10722124410d8fbf1a923f1c0188a6513ca03a452782510a222334375894b0abe250a527ca4b13c229345ee8a4e81d3173c2e085cd01b60dac074811693cb01b409185e107561b846aa88bd007a05cc7e386df0e361b6c1c88491049a06ec6eb89e50a222334375853d0afa24c24f2c5c10b9a12444f189f313ca090c75589df058a036476289eb01d20daa45ec123012e34dc03d8079124921d609283aa8a87150c06882a31e2a01cc5498179128e0a1c14187430ea600f4331821510e921fe12188ea90eb3b243ad454380e623e406882a31e2a086c2a1804910ea004c3a088cd0e9921d63a788cd0e85150e26581731f7e00c401a800f0436127c251807305b2083425085e10b8217342e38c870326) (q (ReplayFast.packedGroup 6 0x39ce19b833917ae0d745f3439d873a39ca369c4e703a5158e1e2848e86b707045cc40f1858a158c06a8bd306b61b4c07886b105f93f6e12880b50c691b0e084823e867b380419e86c30db938e603d8e389c1f01ec7078b529d0b148c0e7820a86b73804742835a9ac70b846b142278bee089c1374fd98bf609ba476c8ed1bfd3f4e094826d044224420e3c4d9045a071a7e8c5030aa93f1e28f8556965b06fc24c85e5165a38427dfc811101a004a3bec77d0ef2004a744c0cb023a3a220e4c0ad03913ef619b86e49f77119416d4e43823a390a223c43b088e0f727dcc0c3022d09c64cd827113693ed65278f0903b933767ce8fb88c830fcc1f38cdc80df006c0a1864100dd3ece1fa8fb1091d065e57581969f630f2c1e184529f5f0f3c1e384529f4b0f441e484529f3b0f5c1e4848e9f030f541e3848e837304ec0dc4f779772230c46c4f6d8a3e081a2bfcddb09a50916123806f048a15fc0908d8c9ed3047409088809ecf2d8c2ce448388b2120a7b2c0930df13d667a78f3c805f00bc6788ce7066e0a5c66d432389ae0c8a7a3c5fb09a53ca670886a31c8d1ce61bc87389e3f14741a444c78b1a131c7ea4f15898e09a276fc2190a293b5606f8575047d3b261e483db0a113b161fb850887730a141fd83b89ca339441334e418ad20db22b8c0df1c8115b62b6857107b90c861f783208a43104429083dc95ab13dc56a4003872e0e4c0014e0785362bf21dcc46507b90b3e00e83b91b120a4202cc3970726016422f82ce8d3b17cc72442cb85362efa001c69d1ad21a9434682cb00060a421dcc39707260ee25c2c33917d10e161c9839107090c8619b82931c0e0e4c1ca84d7064118060308012870b16041c242c9872e0e4c22b82c885370e5c1ca829a8773015416540d3804a0a7202bcd6500ae060406986008393136c0e442cd8be209ba0f0c3330ded071622b82cc827f078409f81c50c7a0ee45c24ebf84b2147c2e94ebd8a16171c0f98149036d38fe2428e3e95d701ac5754eab8a4a0d3a751cd75010a0b62750c4e909ca174a1a8c5210ba613a41a84085810a06d2705c41502c5137e26f84dd0ba52e5e2af83790b1101f603e8e0a972b2e5c5ca81169cc7146c28c83dc9cb3122c77e4b63890e2d8a72bc451044a05e2727c5f7044609ba726c4970985389e0908e269b03048403d85e7092e3602724c51d0a9d389e713809a9c8f07044994e43816e178c1358e178d0618b43c04e159c2a24ca6fbc4391bed38462f28f9c85a70b4c1854df7888a15926fac2151bf937ce1be8b7a969b13ec5a64dd78a3a0d3a4f2cdd712ee22740dd89a6928727944a1441b8836174a6ebcdd7038206f44444dd792d606fc4474dc18bea0ec26d9ceff0026379401681b69b3726a444f81c113b106e609c81b89b0b04841344d839c4e02626b9c46d05a935262e085b509a534de21a84410ac934d62da85bf0a9d34ce28185a291ab049446a443f887e10cc2b24d29886e110c2b2428d851a2fc237cc02509760f8437c4d2781ee0bf265ac3fd091d31160358012986f17942ed8aa288d733e46938c471a3a34cc683825f05c60cdc53c441988d61062615c51f1f01301e1098f1e96e712747214a9f8ade360a532c5691ed123662948ede9187107c72444bf88d2301a1c5c8c3186d09c60de896c835b29340d688d9097e2994246838b052e02841888a9f0b3209c42e381911aea14d43928b4399ca082247fcd05188a0b8c68d48f180ea0ab21c5c8d9035a12fc53282711bd6028418881911aea0e2c392853599c6319461688ff19b50e2e18881ad014206446ba85b9062e2a7c2e0859f097e37ac1b7848b11b229942468271007a171c10480af071614d44808b81129223c477c811f1be90e2e2e085b90b3e12fc24588d914ca12347c482710716327254fc8d9035a011c54f81af185514d62e387250e563e3410281cf187d12fe46c81ad0a6a12945b98e7f0b82171c2458dd10326066c28184bf00be04245a14535835a14d4050819a996311a416a4c2b814206424a3ccf311fa319a29acda5035a0afc29a45cf80d6064229ac8d90b8e29ac1148cb1041a14d41c5ccb51772171c535836f035a0c5c230803d11b20284051831103221064794838b0656251c2e787bf0f5e1ecc764876c8b9f0ab42468c3f0b9e23c461589488a6b2364658836f08e2083418b84910a6932d615b81ac928f073c4a34cb18b8216e40ed859e96e700b454f41ad80ea06b4265819a952f020c05244bf996a08a2207c4bf1265043e2f2810e835b01d40cd840f14ca2364230848d1f1237ac66881ac92932a5c4d248f1922e24340de89068e232dcc4994535929226944e9891511e2179c08e85350e2125265bd890d1292269a207c8d91962103c37f85c10b721674230840f062212c4668c0831f8132c603a819b0b8e29ac230807503220c4420c8da503aa01d470d88d90b8e082c1144419883232c265ac1d70415321e487899b041e2602615c0af1855315620b8307096130ae08f8df6897f386425f4b9996e638a25c0c9d9134e085448b4b739c3223c25a5c22d076509c609682709687075c7e88192967b243c4db821513352cd63928c9c835b0b0418881ac95b31efc3cc82110f452a7e20c8160953731541f883f319692a5e4e981bd12e92a4e3db8793037a1e8a077c5c10b72) (ReplayFast.packedGroup 6 0xdec1428d23058a0c3440a4277870e0bca0fbc1ad1c6d03c613b80831eca0a14301881500ea32f43ff80f114ca20740fb834310220dbc1c68bd310421b3c1b2c6db063220943ba811f075107de13b860301e23ef47b282770c062054078848b104a125c40885e51fd903c61b28f8104ee180c0fb881d105a0d9441285d91eca205424b8083197a1ffc03a834306de20440788317104107de13b860306ca049c03a8a970106096c14083cf050a0a1c1cd8ae501b6045c2e08811117e3e0415f81b703ee36bc3958c2886cb0c6413b434385020a1439b881083f307e40b142fd9aae37fa17ac1291da509de17a827685f70bec43085e510d10bee2ef85e110b90be60948ed885eb36ac7358f6506350bce142828706c909de13b8821062a3fa213bc7531eca205440883d9078e0a041418285050e048c7f8836f0a0e20742b887ff04ee0bcc41685db0ac2380436e871305ea0be417d88291032142427b858905c233fa17dcfe908963fa413b8f65102a0bd417c85b11fe20dbc3a9812305e620b42ed8e010dba1c4c36f86c9050e0a14283881d0ae21ffc17d87ed06863d4217dc51f05f90bd67f8836f0ea63d9440a812305e620b42ed8e010dba1c4c36d8287050a141c40e85710ffe3fa41cb8f030a160bd441482fb1036145c3f6844b05fb17cc17e84711be10bf62b0858909e2169a17dc50b1ef90bd614182870a22143c3f6866310350bce143850705172f0c40e42779fe20dbc3a981231eca205403d82770b520bf435686db074909de3a98f65102a20447f8836f00f6048c354827705ea11c4283881d1fd20a1c70086db0d5a0bf42d8828b178620b2145c287050a0dbc57288190b6a37c4211844b1bb220a213bcf65102a1d4c03d881102463fc41b786a90a0e20747f4873f05020a141438a6515ca20b440c855b0b6a176c70086db0dba1ab438982fb05fa102c24d827708e20bbc6f88cad057e024c6074277896609dc142828705e61624145833709ee13d43748d190de6133c2148d168a0f3fc41d08fe906a6141c245838e8d531aa435586ad0dc22d3c17e45078ea6048c4088fe90a0e37c422787a29fe33d9440a8811050a351440e8373058a346a283c3731eca20542ea85b51c0222e436d85070ffd3fbe27b8b969fd33d947f4831a9fdb3d9440a8287178636e440e87ff06e603c27f4ce23102220b47c0882508fa20541428fcd1f0620727e6c3891a893d467a8881a9f7b388c4104f65895e3d927b3cd4510393d961418285011a0c2a3c9c74703761e4a7afc281050e3a727a8c51d1ef93a766928d05066e34ba6a2c0db1d39210614182850922125c18588409a7b023469e46779a8a37b2304c6770c1110ce1e083cd086615fa34ec44b0d392cce28782151dca2ccc29e4f2b88fa043a78dc2191fb12e1e5c389b49e2307044d24efb8b2e164c2e94e738a0a15526d6cea1065d2f365e688909afb17e47094c4b97ce274a621c1cd041530e61218efa980f17d42ab435f86be15da5fcc38106fa27225f9c96b16e626725f6c3c1091d2f9e44d81bf12e92f5e23084630ba52f364cd81bb12d92ea61bf89b8973b1e7c3a281bb0f212e4e48381bf10e11b6636c8272858f0f041634b879336070444849999352266412189dc96cb17ac2ab4b4588c2119c712405d9d3601746ba81b29647061c0c94b1990e224340e0891695ff13ec28083dc95d33a6c6ba4a1d8382267a4a0c979037e227a404ca1d11cd1c56621833718951c0e2048b1889f31c5427c424787a6091a36cc103036d19e6641819f191d190e47e8c648c77129401c461f911e0844445405f8336017c0c946179fa625022e2c48b032513662cc8f1688bb16647ee445b89463f321fcc5f50a3a155a1f6c083036d0d3628e834c849714a47af423184623c42123c1871211091600a8f6483db2bac70682d680cb019418282d683c30d846b941cb829e06da0e3c4f103b9029e05a80a7180d05f610781bd0e2104ce45081c1135502a60998b8701522ea46be8b9282672d140998b9d16ca08b40548ba9050200842e282570b7a37ac5f982971afa0fb422c8d5b07820f241fc8f6717f22fb426c85830812202430b413f8cf2091a099c0a91752095c12d813300362c8c57f83c3052d04ce12d8257177a2f3409f8bf308ae04ca09fc0a91bd62ea2099c27d01522ea4010813307da050c323813f17f2136431d84091e562fb209fc0a91ab62ea2054c0a9168a3c6c5c3801f07e6095c12d8b9d027e05f40a186450d2a071c5b28bbd179a0b8c14841c7828618f46b2822d076636b45eb8feb179904fe5a28f1b170e2e747f48bf30152007c0108113022a04140868b23031e2d94116813f03b62e520becbe7168a02a400f83f30b8a0434176814303c219145eb861f1e123c4c1b58f5116c902a65a28bf90e062e7400f86d90c8a187c7f48bf304ae096c0548b65177a119c0c68bcd009e0b8c03840a9803e1b6432286430cf2187c31e86611aca3c6c5c384d915d200841258053045a071c61c817d039607ac0f6845b08ba068c054824496770fd4267848e8e072d145918b9d1fd22fcc0c78b651e362e1c26c801f07e61b64116863d0c860ecc6b2870317ae36b45e684651e5a3c947398b3b17cd3c6e78d8bd703b23ef45fc4fe99fd2138a7f5c35d1e113fa612d8257177a2f3417088fd1689))) (q (q (ReplayFast.packedGroup 6 0x1c1213bc28101e21f4c0df8275995e23f462b402f905e0e5c3aa81f70bde09dc41a802f1b520a2a017c285050e09340e08cc119760d5c6b7401185f60a0c14082c106ca1144211800f00221794017883d023209d417986df0e3615041068353042a1df21a9c2cd05150bce2f288751bf20a2a13ac2fb005e0a0c14082c106ca114441e85e50846003c00882751ce21df213ac83f02321b7c38d853909ee20c20fbc499092e1f4c7b2882e8233142c2878f7d106500be17d85e505060a04160836508a2108c01781191df21b843858275097a07dc23e886e83ef0a0c14082c106ca114401782fb08460a1c0fb8bc310b107de08c8ef90db61ab40fb87e5165a2f743b38311108d07de08c8ef90dc21c2c2f28275098a1b6c36783a11eca0d4c0fb884717a6201a13ac499092e211c7b287e482330dbc1c0837310de0bcc42c402f85f60a14017871f0c2a3dcc77c8e7106e61e3c5328782805f0bec2f2836505060a04160842307b20f1c1ea83cf0232142c2d885110a1e3df43f8884906fa3be4370870b097a11f442a802f041a0b3414582150efd00be143853f09e2086c017411985f6179414182810582108c2a0820d070e3dcc43a8f011df20a2c08c837d04ea17c4428438785060a04160842305f6179429c84f10a820e8436d86e10e160e1c1be8f5f0b4e12dc1c780eb1bf20a2c2d4825f0ae213022d4cfcf186112de141828105820f5414384b714c62f0c59d44b7896e15c22d3c281050a0a1c68083371a2915c614082850a0f32bc1708cba870f1b8438586db05f6179414182810582108c2a0820d0a72141c2b8838705c212dc657438785f60a0c14082c106ca113c21184bd092e12541c38f81182e344c684802500320fbc14f860505250e1e1c3810b108112de17d85e507220a04142828705c212dc5d386eb0ab62b922b8c28305020b0421182fb0bca14e42a0820d0a0e1b8438586db07220a1c2b882e1174e340c65784b70dd60d5c425457185060a04160842305f617942a0820d06ca114426084bd0922126424b85710b4e0c443ea80f107da3cfc0a787ee8b4f17941d083530e9515c617d83a105060a041608365089e0a1404881c106360a2c185810304d9141e17d828305020a146098d011a1e32ec01283ef0c720704205cdb505150bee141828105820d94227845108460a14143883b10d215c4205876306220c5c42282fb10ba169c42b8373058a0e8c6098d011a2a343c36f80250e36141c29c45a785060a041608365089e108c228840b0ec60c5c42e82fb10d215c441d828514ca21ac7b9884f0dbe13dc765450787de0cdc31c440b90760a14205885d061a21142838cbb058a3f3442b450790d2141c3f080f10b4e08543c445a781e2178c2b885410e3e1c6431786690b4e1e2442980b70f01169e14182870cc63df41a587f7015e044475e45718a16143c7d44507812206746d58d4288170244434883b05060a1414383a10246150c18d86e11eca35543f0807908160a2c28380390616040c088826d0696083452988528a0f0a041428caf19760b8c04c440b81220a041428d3f179632bc1718cba86ef142c2878f7d0eb50d4e141828701e207043b3875f024a3c0436f871b1e7e1d3c331875b06a61d0a1b2c28305020b041b2840b1f5e393c14583770f32083c3b6437785060a041608faf0a3e1edc141828105823ebc10684291f020ddc6848cc7182e31d468983f30382126e01283b6885317ac7ca440b85060a0416083650896102c78d872a881708347ec8ad886cb108c141828706ca0c5418c844b0f661d1c3df81230bc2150c52986df0f5e1c6c3318d990f310d962118faf0f6e393c145840b0e8e0d940908f29061a1eca205c7b705160c4418b87ad0f66125c0928c2f08e229321bbc7ab08fa1f0a1b2c7ad16621d1a0a6c40d02990d4e10a8a528687053c0b7428b8686003c00883111f7e0d4c416828705160ddc40a8821068603c43e7837317ba1ab41b24377862e0d0e1a9882d1f7a0d4c416840b05e620741a1806d01e20ddc41287cf0ea6003c0088b5706e63efa205c34300da0ddc412875301e21f3c1b7840b16ae20821a1c353105a0d0c410838d01e20ddc6a18281050a2c4c408440b86a60e34416434386860d4c4168287051603c43e78377104a1d4c1b78dff0db6159c6d3817b06a620b4408860f1cf61ffa1a1c753024603c43e78377104a12646a1834308e223421bbc00f00220ddc7df4387850a0a1c72043778ea620641428353105a299440e848b070e0ddc1a9882d0bda03c43e785a10ad61ffc18786af10290e1e1c38829050a0d4c4168a65103a0ddc07887cf071a20842f081230a0e38021c3c353105a122c2818f8b1cb21e8a1a9c353070e20841b783751ecd0d4e2058471070e20842ed80f10f9e0d4c6a28343103a01b403a875302462d5c70088250db61ab4214881088172044205882501e21f3c1a98d45103a126c283c6db0d5a10a65ee830f10290d4e2bc838708520d4c1c7449b870e3dcc4104429850a0a1c40e857101d603c40088632881715e42598f8103360e1c410842906de01d4205442989660e1c41085791a8a20741ba840b1f0201d41a1440b81e21f3c24c84b30ea6350c091810e870f0c541c388110af220947c0847d05020a140758c48870f20442bc8d7d104a3e0423e8fcd103a) (ReplayFast.packedGroup 6 0x1e7a1ecc3d507b21e7a1ffc0750ea10f661ec8863055a01b42f481b900ea2f843b443d987aa163c1ff86810e260f6425b87b08b1f06e40ce88f117390ffe71087b087b317742a0813b07b2138c2c743d98ac21e6a1d9c4db07fe0eca1eac3d50b5204f41ec81dc8b5308842d445c5825239f22d4ce6b1b561ec40dc813b0e8a1ed43e081bf0246126425b8b571c12043a25bc3810f4d102e2ed83aa8373102c09c813b1a1a102c0dc84b70b520c6a2bec139041a08943b988271a7239c401e86df02e61c6c2be45a9827204ec62645a780f6389a2b8c125021d071609081c48a7f090c6c241b9811a12bc0dc44b7881604e409d8c4d1dfe16e4709838d08633e747e5440b886212dc3ed840b06de35f225bc40b06de10c43e8838106e61f9c3ec85ed091615a42d0440b8a821f24218840b0f9a04ec478874902420c543ed85e91c021b74389819308e2122c61c87e6886310c425b840b0f9a1f7c29f85710ede047409d8f290b4d15c609e8570886314fc09e84310ae308340ee44318fce15043e4856108161f3412187df0bce10c43b787d7023a1c8c34087130b1e0e0c3e8453f88161f3429f87e70ae2090c2a087c88ae31f7c29f87e709e2102c3e685e7027615043e484310ac2162c39886890ae21c8c09085a78e9215ee03a81908ae3102c3e6813d027208343b78ec9041e03c43e24541827a04ec038453f8fbe140c3f1876f08161f3408e821511e21d2479484b79c461f6a23dc13b0b8910c623e87d08817102c1108790881704f40ee82cd07b3393c76443d58276369473f8f9d03250f3e2f18e26878f049410d822514b62b0c06486df1ce1032605a862d01910e1e1108db486a7125c1a943778996134426f436587e60f9462c435b8a361082132c5dd164209921abcc21195a0bbc65f4355938a287444a43538bce2ca21a0c3f5091d0c9608e8e150f010a4e1f782928647048c5f242fb8be63cc2179c5e911a90a3e2f9844d0aa10a2e2e0859e850f17d47bd42858bb6380207ac31f068203d470242778a2209da141c5bf0b3d0a0661c8e031bc509de1098f9283930e5c0e4423b842a047472341f78246377a0fac6b30cfa0b146938e2c8393127432c41c5892e0d6a0b6c5dd0b1105162af85dd0b19046628f8eec81e3147c102407181b208ea00dc39507260c92008c1310036015472f400f989203c468082e91869001e47f81191a020b9c61a4005850a003c0088c6d00e2306c00282df01d631c2002c01100e2306c1428c6d001e0a041438007000a03ac63881451b9205b435d86bd0d4a31d4791818f18a1001e00880711836003c140828701d631c46e48145050a31b4147868d1ad61adc0b68f23000e31440e2818f18e905b61438c6f050a31b40a286670646317c0ec8c7680e30a140088c6d00aa003c171801d02da01c4147416d850a00446368055001e0b8c00e828718de0f541408dc9066e31c463b816d052201c634b862100e105b61f583e518ea31cc2cc8b3a8023003c1408285050e1b9436586450c7e1a546af8bbb05e605b447f81f705020a140788c4907e60f641ea859915ea2cec7c0852d002212cc218416d85e6007c1f98285050e03ac67b8d1b1a4a3d7c17081d91a5a33540c783b3045a324a078c2e101e1004668e82e3188d003e1408caf050231a4008803d02da003c6d58dcb025a3b7476d82190f7e1e643b68d390f65003e140828b04ee0a0466d82870502340c1418cfd0022003c1e782fb033a0afc68383e7028218f46ac86611602321458a81f503be072466942fb85161e4c18c8a9282db0a04634828319fa004417d8cdb02ce05b41108c851a0e0a2c20683e7028218f431f8d591abe2c040de842c85f70834205828104ef097c6794145850a0a1c636835518dd050e63682e31835046616f82ed187903c61778c3c8087073410282030b7e1b0a017c2e3184500961f58e6880230a0c14082c106ca0bec008802f0232010c078828b004a06fc6d587dc804b010c145828305020b041b2844f05f600440178451084600940a1830d062e14543b383770eae083424b8d4e82870a04142875f1b4a3e0403a8c48804b0a0c14082c106ca0bec0088025005d010e141828105820d9422782fb002200bc08c81c100863e041a9847d10ca0c5c3b5404385f60a0c14082c106ca00440178119038209dc1a9802588f6010c67e8c11004a0edc634404385060a141708c131a1e009400c8043028a18fc0a18c6c86a70bec141828105820d94008802f0232070460b8d131a12009400c8043028a18fc63a83f3028509de17d828305020b041b28011005e04640de81c1050a09dc67e8d011822009463480170086184c6b28d590e1a2c046488c85031e05a42d4825f19b509de141828105820d9417d8011005e04640e0835305060a04160836505f60044017828518da302463582df004a31c42cc827718ee0fbc31c435385f60a0c14082c106ca004401781190382007c1f9814316be191430c827705e6305466c8d1085e70a1414382df0666345213bc28305020b041b282fb002200bc14282870b3203ac0fbc71505c6169c690411987aa0a041428287195e330465d857105be331c6618b3b0b32315c6648a9b16d900be2278451084620e441e81f7061a0c5c2ef8119105e1d541cb802f1f0220fc13b824d0382131466387090af6)) (q (ReplayFast.packedGroup 6 0x10841468751085a1bec323875702822bba3abcbf116a21d4421686fb0c8e2fc479e8b488ea70b9c59384cf17e22d4416f84b30ea60aec59c83e7162210b23a9c2df0ea61d565e082b117591d4e267800d07ae0a6416083fd07ba063c26a8bf116a209f45b4813508be2d2458383e71dc63cf23a8c3e307ce2d521ebc75107960f4c1eb86508ea316ec39787510ea62f5416f8bb28ea70bac1728ba28ea30f0c1eb83d3057215fa397c39b073e35345fb82f1164d146628d85190b8e194477e467d87022dea07ac72f0cfa1cb436480f48e9f145c7ad474d848637ea3a5c3811bf51d2628284fd07b91d1e0dd897489f3230c5dc401f87e6007c19b84f88e8b0e046e647438bb211f4757461b8c363c4a3a0c12301311cfe23e87108e6f02d405b841a8e5700dc5c54575888a10e41ee40df81be15d47c7471f87020ea200bcf91039a14c400b428d8292371420a828c81f7022c00940cd81f6033214fc1231bdd09e613c829e893b12747f141f586f6125c0fa470d8bb211f475847098b8e16e42a8469f87023caa20dc69f0299105e20b841a8d7b35c458046bb863e2cca002c00518891ade0028afe8d5f00145b14433800a10ca355c0051d3d1aa600288bc848f00141234447800a111a300c0050c0115b6002856c8a430014290457f800a15fa352c0051b65035e00280d68d2f00146944695800a37da21fc005087d19a60028e628ccf00146f24661800a391232cc0051a6d19460028e3e81df00140774645800a232231cc0051f89129e00284a68c6f00145cd462f800a300a040c0050101189e0028bfe8c43001461f4619800a3a3a307c0051bb516a600289088b4b0014313458f800a16922bec0050ca115960028d928a8300144c3453f800a1592298c0051aa1138e0028d528027001400943dd800a0f7225bc37b092e11f42ec855f03ea1cbc2c440859aea07b4658808481e304f409c821d01e111ee12582288503177414041f3824207ca23bc5dd0a7d10c62ee8c38859f0b8c167440f824a3ca21ffc1c11b010f6e2f48874839712940e543d9824a3da21eac1211c8d0f1e28c8b4c864717a461b42b3800a06740dc8de4855b084c159422f8246236a0d2c5dd1ee904de09a81368347022c7f241a1841e3972053ce0d1d65005e2df820a801b068447880a71bf200340dc8017037606fc41140179fce06e2006c13b032611c40c8800d037204e46458c7f034a005c3b087511732029c0928e230eb9005e05381a30246048400b41a38272003463f813b191601b405381a3045e17942f38016845f029c41185e91c46216a0d1c1b9034606940068d8b17c2208a006c8f1014e11ec00641f3837609aa006c0a71bf200320f5c5e50645005e711881e801b003405381b9033a04e4711801711f62794584817303d6086c01e81e31fae34e407441eb814e04f4281822503b90726738821301921b7a00bc017014e388c00681eb103e07243cf8b09043615f43f541eb814e388c09e813b1bba04e40f98b0902e6083410d803d096e24cc341862d045e04f409c813b191a3254640822d03d6200c7668770845f1fcc794874c83e7029c09e813b1bba323464a822d0f35005e0538e23001a208c3da885b0bd2029c09e81390f0e005c0ba81dd007a140c43382151d11005e3c38125041a086c6fe822f0fe9003609e80a7037206741ed800d03e617ac2818de103ba0894197804d13ca04f409d8c0b18ae323464a8cc11992005c1f88b4a83e7108c05381b9027a04ec7d28e23096e07cc0ee820d055a0f1c24c81bd07a90f1e09e81dd041a06e442d8761109a1e1c0dd8df3078d07ce0538e2308460ab405384f11c4612dc21181b903e606ec0de876087ab138c20741f3837207cc29882150f0a1d045968786855b06e440f8751165a208a0f9c1b910be1d945968866839317a42f085e51046393c43341a188f6029e05383d903422c2422784308343083410d822503920ab41ea81f3048617742a081a087ab06e43fd878d10da04742f180750ed206ec1e4c22f04d507260e487fb0f1a21b408e8fd5045f032434141c98276064c23882ad0bba07cc39186830d0208bc38981c90b1508be09e813b0ab6158411e877101921fa20e4c2ad03e615040e441f38242047403a8740839317740d081f303921fe20f9c7230d0618b40e48e5b0f15072627b82ad00da06e403a875900f206ec23b41a18ee21fa44028fa71001029e1ec83d5014e16a409d8193034208941e483d71612113424741a187aa209c1ea877307aa0ab41ff83d510560684218858f101906862eb85610276064c238872f0b1613dc40b40a787aa0ab441583d90372094c05385410ffa158403a84310ea2183c4068079041a089410d8773104e1fac05a811b0bae14442c7866f03e62ec40d0822f1d0207241c888130626207a2c7c11b0c2a3eb418a881e814f0f541ec80a70b1e16a62a087fc814f0ab41ea83ff07aa06e4129813d00f216a42a087fd045a08cc2188b6f0c1e089410d8773104e1fac08d80a68b5315041ea813b027a32245ae82ad00da04e43fe822f0862183c2d4803d0c27113c0b9460f827a2c240ee844d1d9116a60dc807904a6086c3b987eb023607ac31b80948b1f04f409c813b18f208b463d44b7926e207c08f877287b30f6418a843087b315041ec84b70f82090c3cd44b787aa) (ReplayFast.packedGroup 6 0x37b23f2c1910912119c00682190ee61f923ffc00d0fc6148c29386511de900be65d802f195d117e6318c1905c6318213ccd9d19b5009e013845f04f11fe66bb804d0fc6075473b46bb8bc61aea07ac37901e91c362eb87f8826b047409a457d88c615f21bdc37b0e191aa677f86aa8c4f003435442478786091a2d4c00d0c4d15be00685a8847b15bc11e46198be218623fec0490ff70034009439b82920e6a3fcc2131f4d05f62ef8ed6826b12640be4057826a015a2b8c4970ae11fde7c680128feb122400686510c1e10823f2c229063235dc006804d0f5a00a40168d790fc91fce5418a8509ee29e23f8c0e101ca2e523f7c07300251fb64cf8895037625c23f5cee91dea148c3284161801605823f4c9c7133e085448847e7934a275410a89148fcb310c31944c78bae131a3f1cf8d0cc11dbe22781788e7b1cf43b747698a322c0a194c3290d6e3c2a0cac76903291f864d98e3b13351f7e00680808fbb17cc2a847db890a1d4a3bfc77f123508f60e8823c8fb315842ee8e508faf341c6858c3518d20f8c037479f823e24f2219c5ed0866134c24f879e8fab019c0c647858be61e123e9c1911aea001a3e8c0811f810dd605483748f0b1e1426947cf8bb63a2a2d2c5a51a351a5e34b827c8c87190c66d40a38146027c08b439d873a09f23e6c5f3086501a603482d684af095c0e946f7995e1bdc62b47c998ae1b9465742d581520b523e2c56904f909a65a082688f0b127c25087848e1333b46328c2d19060f9c5bc84091e9d13e624f84a10e110e6e010839a849713e412547c381ae163a3e0c915134a083c4c1439f873e163a3dfca79119a2aba3dbc9dd123626ac4e687b5842a390a3d9c4df0a11149648789b713663bcc4d8435186a23aac1ee42a98a4a0aa23d8c9b7121e260469c89b28b3b003435b859c8f5f13dc4cf47ad8a6208a21e0c3c1079a14221f9c25907ba1dcc1f98f988c1b266c4d989ad0c1a25b23d5c5f308663bd42698551093e1d220a3cc171a6231d40a38d128a5303042948c428f4f13ac0ee40c38a3a030a3d1cef516051e7e35b8d9e8f370204602479992aa1cac47b893c8e571cac7a14793816a3c8461947919d6a35e23c7c77304151bfe24d86fe8f1b26542b089d68f1702a413e477d85be347a223c5c70b72154a14ac56f0ae6111a12bc25704fa0a543be41138b96044c1a747898cd2153a17dc51b02c9096e33482fa822b02a412d40a5820a0454052425b8ee609f20b1c21d0e921542018c25b036606d401881628f0f002c35247858e92367a3c1c6ed05811e0628f821d16c91dfe107898882c70e6c0b14373951629e41b98a8c8efb15bc1ee439d873a14941ee47658eca2a92154c2a908410686474887b119e068445d476f94a21dbc54e4775823e21e220bc25b082e35fa395c72b0426292a3b9c5270a460f72236c46d04f914ae1e9852a8ee3119c1ee476f84262512047c063011d1db64f8820f125d1dae05481168ed335d400747678bda19642ce476594aa084c4a541f9883a07e23b1c00d01df17b407784d28ec3052401083f303fe17241ee475f8a0617ac2ce475d8b7e16d42a8475b91d2238427b88ea865319a4194475986160c6a3abc1671c611a3e1f2868e8eab086c79a47098e921c223a9cb030aaa0fec33447518b02161c655472f950e083c53044e389c60d2a13fc27b04fe32da1f8c1bb12e504de1f884d7026d0dae2b6836a802309ec01380108e57083c10a8a5c8dd317cc2268df08d4739c43518df48da7090452745218a423b1a31cc0350062045a30cc56b0b3d181e11285548ba7086c31c42d985b20b5c23683688afb15f41a045d1856e0d3a083c1070e5517360838e8c882f041c20b4377820e0dda2e4c10717ad170e0838dac8b77041c77d458f820e3ee22b2c1070da50d46083835080b7041c02d4545820e3a8226fc10709bd139e0838ebe8937041c5da43f3820e139a1ebc1070c310ece0838e6c873f041c6dd439b820e37121ccc1070b1d0dd60838d908653041c2b242d5820e151214ac1070c0d09f608385d2822f041c08b419f8cd2154a083c27d057e067c5f5810701d62c9a00fc4d7003d09f65838b4907320e7c14a832906ea2fc418d84cf17ee0b5447e8b2705c209f21bac3f307320e7c5a88f3d0c7e357c5ad831a86530e641cf8bad0eaa0ae45f8831b1e7a0f9c25982498c7e357c1244295960e2d240488295175a1d5415c814717e10a560488b0716920fcc14a849b16b10b9e1e2845285ab0bbc47e422d845a0eca0cfc2e7033e0e641cd82d515762b041bc8aae85cf0dbc2e185bb07360e7c2d08b1f162e37ac5d68bdb15f62f4216ac2d506fe0dc455e42d5956a0dd4556428d816e3bc213ec39b073e2cfa0cfc19f04fa2f420cfc2df175a0ae413e8bd105be2eb40cf82b11781067e0cf82bb160d067e5f8819f073e0e6418d8091028e2d2213ecb1b0e5d067e0cf839f07360f5c16a8bd0833f067c16f82e50b9a16ec5d982b909a5067e16f82e704fa12cc2e885cd0b8616ec2e484cf17e22d443a983cd033e0aec15b8b1d08420a3459c818f0ea22edc0988b61085a117c37986e909ae0ca45d2419f964e2fc45a8819f15e62cbc1f38f58833f2fc42e685c90eae2d640a484210562063c57c8b3916c20f9c0cf814a8eaf2fc45a885d10b9a170c2dd85c90532))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c38d81951fb21c9459e87e70d86169436cc05f0fc516962f0844108460034285853909e21d9c0758bf90b491b0e6ba81928d3301cc3f1464f935206ec4bc4641998e208465782eb01d6330a313c2b90c3f336c306ccef0c8610742e6c2eb0d3111b625287f488d312943544345868a36f222fc61f113d10767c2864287db0b8468d43c790e2227c10a888e877b39841ee439f9f3235b21adc75f0b7e10a21abc11d1265057e2a486ed06920d2c20e8ea882bb3ddc0ae88c302be02fc755435189322342191ca731502090c562430594fe29c41218ac0825b0f9c381404d99ea251a014c1cd0d86310a002c2bf000a01d40028029009a3c3c182404d8052001418285cb0b7a076c2a7402d9d86074a015c99f05e6270a014c02900ea0012014c005005209541824029864600b40968725000a0134014802b0fe100b6026802d005600340ea822910021fac3fc4323800a0c8c182833f84b21c945b84323800a08a412c830581c203942e6412d809a00b40158d7704121ffc09642f98bea3f1a16dc11305b509e60bd8bde84db0e24775425f878e0d5a100cb93122d06b62f887c4822711a423640a3841a1552037ce2b06a1001615d800480cf16bc72940478bd6167a002c19b000a011c28a82cd0e1200f417c826f1dba16dc2dc8d7700ce01bc2328f171fba0f140ee881d0d4a074c1f6880680df0adc02380050e1209b4081826f0b723b7428a875880cf011c0028709059a3b7413785b905f23ecc28a830480bb0adc3ac404f82260e72023c19b000a1c2415f827900ba0c440fd805d062e0c8c384800d056e011c002860d0322119c027872517021f9c12c8bb9105a17941c881dd039a004c0c280670146001c67a820106de097c0d683a3135225ac4c589ab13421b6c24c8f96809f017415f804701220014306845f001a004c027864100de30b2191c82900b907ee6ba819080bb1c246bb832313ca07ec6e9805c83f71c2415f800503f609e6401855483f70c8c002860d03f609e2191c2bf000a1834384802f064639cc2aa85031e2d0c8e3068005005e35dc57b8fbb064618cc06f8b348647374c74d43059aee1834384862711a61a9431987bd0f7225e44ec89dd113e24644ea80b902361c7a0cfc5eb033d07ee38487250ff204b62e38814813f017440d400583360adc0fd8219044609543068709060a02440238603025a36947828fb319ba06443138467013e123c00283df0026013c033839f067e1f5c19182e31836307461d81410c9e0ef2191cc6d00de30f2182c35b03f608641118709007a35dc3c38af7032236ac325830506461b623c3cd7706b60adc0fd821904461c2401e8dab063634f436cc8070c660fb640c8be7172634e4738888b0f2e1e5405c896686b718341ad8820878f208c6598c2686b7183441381fb0e1208643068d77032236ac18d802f1f760c0c18283230c66075476a432388ce06dc36c8bed1b8d07ee0cd870903f6200c3c3800d056e0874106803d057e367c40a8047062e20441ad83ed06460f1c357478790521e1a413c8270321208e17088228f0f18343c38820905717d418d4787857e35dc0fd860d0e121e1c0ea86331daa3eec01747879006367c35241fb8f0e1834415804706220c5c0ca87090452003412c820d0c1a00f40c88d750026061403380a3000e07ec19181ad835a16ea416c25907f6189c2ca85910ee606b413e482b8e121e1c114880183aa20023c3c787105306443068827862235d40174825995e315c40b86e490470ba460f4821995e308c1778cc68eff1dfc4d547f78a3e1fda40fc98d1336090c4dc481d9aee374c3f1481b95d63b545de4819930a274c69c8916900320044f248139fd60d22306c60d033513be2e385c109de129a400cd77009a1a942e38e7685cf0f341734333866634aa191c94906462ff44008907037a245a400c9a5121a0c8c5fe47e58dee267c71d89c28def26444cf82431391183637b860d10260be438482bf0aaa39cc28187e51fba119c40047e58c1a204c38482f90fc9205e6648caf0672330a409c60d0e12200c40948159aee1a944f248138dee1834111821d0e12204c02382bf013e367c13881b7168a07e46e38a6b17d9204e37b860d04461c245c348118c5e3c12401c5030c4d1ec60c88467068104d650b8ab114f2295c09a894e8c1b18343d888031db91ec6306880304de16dc6bb8dd30fc61ec2406c1bf12cd201e4a089d88db317c46e986d8900b18840db48038c1a08643d8c60d1b5600f43d8480184e22d1471281ad091d1fd675c862e8f0f08a46bb87f9009a16fc2e38fdf0f0e18ca306c2bb0c1a2cf4321460d8fea0c5c30647f58e121f965c386f7857609d2313cfdd08ce06422b1c3d30ac518361148259041a1c2400686f707f60644233877308ce05ec1fd8fdd0b2a164427f827d035a189c2538b870c191bde00687e5090e08a4246877304b21c240c887f9035a16ec15d800d100233246618caf06721bda3f2c7f5001a1c240c887e5100309c40c2804700251fd63848b870fcb064413a846719691e26461841f014d1e1600687848e13066c0c88319056e35dc02282bf08ce122400684d10e121e241bb86691ba61fd2384c1910fca3f6418c82bf10021c942598dd30e1120062448467063200343b987f99ba61fe20a1c6e502851f963f2822909a2) (q (ReplayFast.packedGroup 6 0x1141bac225000909ee711804500960dd4139831b095e12ac3ab800500720034246831b094e135418182f71202063c013cc57197232bc6628c8119763234098827b07ca102401343759c4601140258273063600140068375009211ac300830a88d7003407d437582ce0644094828b83121ff2025c04b000909ce15b8044835b0e5c76840d192f6276c0df88a0808f19544814045808e0c5c02281ad0682118c1fa88f906ea01140d6834108c6119c02383f51e2e03442b1800d1f6605a41238b0f032236ac139894301d60cbc477427381d60cbc19941ad9c46011e0d68075008a011c1fa88f91e2e003412ac2b504471c0c18d41ad808a011c3d8407f84ea11ac27b8942808f01fc2f88273008e369408180450442088c12a83f51b463e242098411035a1e4418d404780fe17c412a80450a42011c2c886fe808f011403f85210b2617c429f84130516011c30c8da502520c6a023c3f51baa15f42a580468b27148403f85f104aa01142c9849b0446368a290c22100ff121c02283f50a42334403a8fc1001a0294620807f1a8e18cc2c98597093639d41b245218a4207546df45218a42003402286030a961a5402380eb008a003429086030d2a152c023819108de0c6c15a8d3d0f29180e00683f51ac2368c7c48413063604a403987ad0346004a094ce9b032218cc301812881d323ec43981e30a6a03a2290c04507ea121c006843d0d5e11440b4800d08460c6c15a8e9b0dee01cc290820d09fe1e6c3d3c0eb10491e6e47d887315422e0c0f146f782d20c6c74d82b508a20644319860300c60c2c30bc0391201180e5748bbc8af700e44a1833301520cd2094c063061501160228dab0251130e2d7810e83630acc0d8447b82a2004a094c0450252180c0ea80751b4216d40c8847f1882119c0318fb6836700340d9818f0f3504a6022821902510c26406898482530b0418d82a7054a0c24022800d04aa04a43e143078bbe130a105c65511d506be4ae887d0382185a044c1c114f101160ed8307062e06bc0228173011227940c7857b1f3a05cc0398ca501c63b0c00b8d350451038e07588170ded02260d78045031e15ec7ce8d670362022400940458f4e082c2bd82c7035e0c1c0c8846702561e0c07182c108f6002c022810688f70b0418683ad055e392423d420b8af61e9c0d78f9d032206140ea86a90b8e367c11487ad04151e9e0d781728e2b230c16041af835e1c523c1c0ed1b6e1f520d7c7bd0f0606bc3d347c598ce1b9467941af8f7a08a40ac81ae8f7b05440d787a78c8206420d7c1af0c5d1e6e0c88797830a004a2bdce23060f15ec0c7830702761e6a3b3c1730e2b1d541604307863615ec0c782c11e4e0a9c18387970c5e1d52049c7670e2a0b8c0498c128f2f05cc74d879593ca24021dcc563058e0fec1dc88f906151e46796830a8af715ec0c8800d05820c6c15387ee8f1f1eb43c782288b3f16442ca84ff0b3d1d563aa88c286d736f419583cd06d5187630e8f1286130c241604783843a1e0a2e4c5c905811c0e07d830a8da7126437840fb810e03ea2e4c5c918aa09f2145c5b905150a0e2db82828b3f0e6c35744e981ce038c08b435f8b2613a41af42658486099223dc1d508f5160624d8da28a7f0034246853f0b3d13ae275837d06e229f22a2c53104150cd62a28dbc86673a74199833906690cce1998d0a890312044994577956a29e41218a6e89d72a5453f436781b60d9a240ce19098111ae63b88fd1a150e762df85c70b960e721f9cc1b18d20b8c6364335866a340a1e0c6d31e310ef649d824312ad0a46148848086db15b41b643b393662ea44d7436587661c0c1d983bc86c3361c616419586322f32017c797005e00343ed819484d32a1452f820f12ad08162ee826882ef228444782431119044e6558ca90b02329a05fc1130dc500ee05f803a82830cdc64d41018f4e189a017c3f3063200341b2810102ee3f64392848509121dcc10281cf0ca2100c30781cd04122cf424588d904b2077c25983c70d32134413e857719ca36f41e08361005e11ac3b383e5028210b21f9c79502030d940068fd902de1c9408084350882132426684850ca20fcc3b9811509d61e423b2c5db0ec91d9e608809318690cfe12a833e8cf3222c44f8871113614d608f81c886cb12cc3cb83650cf21d9c1878d750a690d9625983648ecf1e5c25987bd06ca19e66068c8319b633b433c876686cb326463e8ca118a60d947ae47bd831e06523dcc89b111e22843a6888c8f2f133c0ca409f80d6027a0cac1950f2900ee045803a832b05bc0ca46bd8d7a2daa3cac17702011a461c087ce85231a44148476787ca052a30fcec3048235ca210c5bf08410e2e38c8538820304040ca82c11bd2230c252862e82030c540ca8ef516060c64160830f0532187c3cb88d90412040408880bd179235e41c583c7167a1f9c26981230baa0eac36d86e10d5a35545f98767195e331c17787948f2f3f6439247958e823a0c03c896e82831bcc37d8d590c8e0504627872118111e1e006853f1ba116962d2887087e30fc44d047678b4a08543274195862a0652384c4df1d891c0e0c583dc8c4f074c0ee4195889606522d2c90d0376241a0cacfd90c4e0c3c15c8b3d0b4a0654320c0a90731141e2838cc68b4b189c7ec8b3d05720c3c18c83c70fce1904234864f0a86) (ReplayFast.packedGroup 6 0xbc0a4802100560ddc328402b886a107c160401783b600460cf80170916004200bc01700560134027828b07e60642027c02b048e113c026817103ba12240a4802109a2132c12a8564809b005c015824703aa0c5402680dd0ff901360ea802b0442005c0b381850092091c22784850912003406b87fd1bd601cc2e7819100c6013426884cb056e013c0768ce5011e0414037404f836a039c02780a90f8501362448637061e0adc026838f06661f143e98576809b0db42108ae48057001400bc247062a091c00b876f002e07741238fd9090a12240cf800d009a08ac0e681d10ca2183c20184350126063c120802b0dc60574198872518ca33c46478ce3026e339a049cfd90e4a0d8433c404d8912013421a84cd099237ac09e404d9bd600bc1608de91186132c3174017809a091c0068017089e05cc049818f047a194420f8deb0581024e123824b002f091c2428489033e0034049804d048e067c0068191031239ac54f8229002619440ad8016809b091c026844f02e6190402682470497113c244800d032205cc14b82af0ecd013612384850912067c006804d01270754735864100e61e3a026c247099e067c1238e6b0452075410682590322091c0cf846d1bd6092c40d86330582002c22d84d11202013419a87e50a4a024c0bb415d82ba0aa212dc88b112a226c44788a1113e117c2888125074d04f60ee802f16fe04f42b2425582ae04f2123c011033f00340cf8489090a096a0cfc0cb001a091c243848d033d091e1398eeb0aaa111c006827b08720fd4006824704a909ce006827304f71224242844b0cd21f72139c2c70ac603ac2aa83f502760642123c46506523c5a104c3e7162210ba0b1c4510aa903c6078816280bb017439741398272167a0ffcd750c3d07f610e87f6839f003440241b588c60d7a0d9c3d10f9906c60068246830b086c002413b82761dc2064c2130191058e28f8162827b04f43b0417f8bd616720b0c4eb06e5050600c868e822b0fd4080c43d07b9038e2e88179056a0d3a047c08f078a36f202ec215140d00de3b68a128067014c7898db102fd007e1a381168023032c00f8515002200cc3928037031e07746f5864101d60f040d889e518a6326464f8ce90dc900de00f8515002200cc39280370c4e04042b185ef1ddd00de0c88515030606ca019c011003e1454019818f03ba37ac32080eb039a06c434c89e5194a0a0c0714033803e04ac00681dd0322119c019838d06d61e0a019c01f002200146f582c71f660964186805d11b20b041398037006613a410485b71c2501760c881dd039e07340fe841903fe1fd40b04011803e04ac00683f30022388c0c8856307be062431340118322119c0ee8259039a073c08a863300221f540318341022e07f40b8402b856618840da401f80ba0b342bc8deb03ba061401581cf09da1c9400f402b830a017416684871bd60034357839913ca0ce45328fb504f61c946518c99028200aa13dc52704f6240219cccdf06710e660ee8db906d6189a19cc2cd13ca0e643928627194632640158e7b067211bc64f43999e5e149c5de819104f7190434c418583ba01740068011079a073c54f83f3032209ec0c282af07310fce320807307331ff40b7427b8c66002c0b28171057e05ba008c1dd0d5e2e4421e817902e2055c1cc8011032101766da8563001a2e441f9819100ba06140c180130c4e01ae75c81590b8e1f8a02ec56317220fcc6f5806b0f2a01ac2b18b9107e60644233834103ba17fc6f5827b07be05c4008806303fa13a42308e2f0b820172230cfb50a920ccc2bd87c887e737ac006864101ca01cc07083d7002605bc0838fb3058101ae0ee8deb1e2e0fd41f98191177a01ac0e683df0e4a06ca1f9c64102e227943d343e5837e23121efc7fd04f50e762db839c82c3189c319816104110dae0e7836a86eb241c4bc821512d50dae24686210fe906ce4f28c9c834701240aa80bd034504560d98e951eae3a5c2df85c708ce112408a401f98ca33c466d801f19cd0cf63b98644855f061423d427b8f6205e2139c2c1061a0aba111c8e903822b0a105c5df0979074e0ab817083673a540a781850cc1050e4758a8503822b1209ac2bb057205ca099c13313b504a61588bb881d300341588222819737ac003408f8656036c1b5407f86fe0cf2022c1510c5d009e1588758800f011415f827b000e11847ee8d9f000e118413d82c7008a00140b38273184a01fc0c78fdd011e1a2c01c82f71992331462b8cb9195e009c3e484f315e1023e6b387fc80ff0114002827b000e1184163804b0322192c03f800502ce0c341f284b080ff0c6c2578616800f01141ba800680230a2c0e9400783b601140028049001a004c0398045000a0124008862f03aa012c006801301ba08840b3827304f6158c0c88129013e0c6c48081d50322027c03f832f0712001a008c045000a082c0ea8045000a059c0c8809f120209ec0c88467091e0f7c0ea8045000a059c04f822104360124139804b007a11c410680e9011e00440268191026a060c2bb401183aa0fcc0a18cfd19a630d46818c851a0202b4008408f8636064419983af011e00341a484e30a16061443981e3008e032c6bd8f86811f064400681b301ae023c054858e81d30c3474d80e887cb1ff40c281b0841701cc3fe407f90e601fc105427b84f6))) (q (q (ReplayFast.packedGroup 6 0x25c00281ef99a200e204bc097007217cc0c7c4a5048d025e7278b86807300e47358039012e0e1c4da4097831e025c4b6418f814a06fc4488097870e00e601c827c8127122c77a839a807300e449e83190072248c0dd887a80730c6413881950672046c01c818f089e004418a8d4901260c3c20586db0dc2159c6aa8097037607bc7258a1704ee090c4f18f9113ed025e08d8a83140a29e453b827700f2292c10d8f3302f2052401e849d1c66025a1ccc319089e004477a4039832a09c401c848b0bda113c2694339832a09c401c839f0a1616dc19c848b021a134a19cc31911d223844678215023a0034475875b074e1cd4472839901b20ce4123439f84e20c6447488e1119e085408e800d032a00e418a88e5073623ac5f1824304ee0e9c46388bb0a1e086c7b088e2873702a424585ed0d2e134a1ccc8cf118e388c43f4271832a0894006827104fb029413e4271889a1da2078c22501e106560ca8270871b08941fc437793c63dac50c41ef83de23a2078c00d0a3e03c21b9c2530da50dae5dc8f610eaa14a2045c219130214d4487405d80ba022c4ac4365882a0e7a1b1c63b1e8d057e0af878886bf02ec44e434786aa11a43f642d385ba001a0d5c49903550a161dd829683f3172c0fc413986fe0a12043c08705a5042e09c83a102150a461f58290868b084c3c940a580ea029219fc51b0aad0bee2fa855705f20bea19cc443086e0d9219ac44d044a13e2199c03d084605e2142c11f050906265ba853a8203112408040a5809602940c441918322123a198c07500210cbe19785e70bba2b12197ca810bb22a12194cf2506ba0f4c197431f85de050218ec30116550b9e1ae865b065e170c1e2859709a23c5a0c7ca2103762a120c5c4ef0615044e089818f031502f605e820285cb0c2444541418032050213ecf451e9220220c4cc411c36062200fc01f04f90b7618c801084930f9c1248f3c828312ec1f08141076a0a42166c3e1085a1bf432442c78c72382a09fc13f0ca50b0e34c8b42855f0fb469641fd9c3e369a0b3c1b70552003471182a70b4628e40b381d9050601d4039864101ca038400983d7020e00bc0fe42a99bd6356c143410d836e043414342a781d60a0a086c28303b6043214ac0990e8204e2086c3f302190a0e0cd81b7801a004402587d0821b043403a8011021a0a0c03a81b71c4603ac51c850307ee114c2098dd503b207f618d800d01f60c2c04fc09f032506de086812781d6168a086c10d07ea066a086c19b0506043422984111f120b9c7d882b903fa0044093845d172216ea093c04b036d04360cd8011001a066c2438669057207f42f58283024e154c2f5800d0b3216442a080ed021a126a145c187006102560908094850717b4245800d0cb20a0c2d042878b460a0e075819a84f70c5c00842739e261c042414117868a045a12dcdbd066503762cc80dc84b3301c73986688187139c061425588fa331a125c2c51c39055e0a481a681e3010c16e857302ae16d414a80f0848f004426942418bb60a3211fc51f050d08f62ec847d1c9908b624b873e81f3143c2af831f1dca1b1c36486d10dde03e470241b38e221a1c31486b31cca02620c0cfa103e50206006808100ea0c6423f819b0576001a081c459030103be0778a7f023a2542077c1250f3d02ee18c80ef0176227a077c319112a03bc18c83150a5a352473587630206096c7c887b881df0c64296820d1fb20f1a05dc3190176225c00685f30366134c24f87490d3902ee18c800d017603bc45040bb863208f42bc80bb09a63d1c1168870847b352418c85f30366134c6f884a3093e2224449823d11420c5444d85db11222fe41d186df0db61b243568e6f17ba0b0c44c8ae5063a1d3c078888a847b003421940bb8632129444482530b7212444508d4901760c6430a831511363dcc44840bb913e143c2eb83950cde1bc42b0888d0c22036444f8f911116117c11f80bb1e1908b618c85d50bf217cc44d83c7051908ae27b897f1e9907f6245800683f318e40fc41cf8da21c1a0dbc127188203b20dac00d0fa10626093818901d9067e1728d0083230ff4003418f8b0a1d44667418b9996160c66641898fbe13a20b3c5bd1d250596175877c80d30d8c034415d992633dc66a8d2d18e2349422c822c82170f64085413987b204e408d88d682b7274c4d9847d13ad054e448889d08fa228209ec18b032504e61ec810b128904de0088192822b053c74d410b82461dd2082c07d0e52237a081c89b06fe2282073c417036d03761fd87b2812729fc47281bb1435022e49a893e8043250c02384f710e5005e1c88395072e2b3a008c0110042005c2cc83fb027213fc0e7856f0216040c0c780ec802f0044010848707f6003400b808b0d6e19a421c8b648117005c0108011001a024c04540d782f205c4024839b02c9024e243813909fe04540b8408b8042005c1668011091600344f28d5b0b221654245833f0b0200141fd82cd090e2cd43b985c88057054c0b840218022008458783fb0ac60b1c09d8191001a01cc0758eeb002600ac18d406f80e607f2031c93d12a6070443d404d85720132015c08b054e0ee2010c0110042112c26684c901521c22010c02b002e121400883fb001a05c40a480210ea60ddc284404f8bae1622015c017002200346f580050055013615d81788057) (ReplayFast.packedGroup 6 0xff415d83970722004418883171c36210c00b839d069d06ce0548bfb06620ff415d839707260e44008831105620c5c70d8c4110862b4400b8dcf06da375c19386af15922b5456940a9815206ca0e4c2e3179d06ce1cb839100220c4418b8ac881530cc45fd8b7d17562e14592833700560b8c5e780a917b106c6302829a835b1d1c4d241a187d61992069c397072a034a0cfc2e105910646188801082cb05940cf8d08831f0abc68240bf8dc60f2c371852b017d05fe5488adb00922b2a0b9c3d51f3e2d4a0b4c1211b05050e2fc84d2814702941aa409782e6025c0518e4f0fd9028e0b981b9012e02940b489430a32028c581822502e5028e04b80a502e6393c3f6844d1285025e4938173012e08340bf8a09041e279c28f80a3085228c2051c0a30846063c51680a5115605fc5048927012e25c40b9820f13ce03c44fd84770d0a1c2c0a184c0814705cc493809702fe282410789e70f0228c40c78a2d0bce25c405288ab01e227ec12184770ac21a0438980a309e2050c2c540a382e6028c04b418f82e6025c493817f1412083c4f3851f12e208340dc844d051e0cd427e8efd03a619420bfc1730bee025c106826e812f025c0b48a08812f05fc05288ab124e046c04b82630d021c4c0b985f51c460a8c18a8a31142e28a41bd8a2c82ff249c05288ab1456046c04b82630d0e18541ed41519e762d4a04bc09714560544516830d144602940bf88aa812f0544516818f0d0e185405288ab124e046c0b98dff06de0044699809682a305cc05288ab02a20c3c511807b1c4e00f472b897082a309740b985e902a1063e12e80a51156249c08d817306ae09ac6fe8a2d02a317745158a3102a215ac245875e83130a5c160417382e6063c5048189014a25c42278221193a00441b1418f82e6063c18a8a2a831f28bc05288ab024205cc0dc8927031e150c36f80110732032402f85d313cd063e4938a2f014a09743f686a2831308340b98a2f124e08547ec8a0882e705cc493417f8092285a0b9ca17145e28b40b48a09042a0294455840f145601241868a2282d708346da4169870e25c20a8ca0913f6090c7118a30812f28c438f8a168107020c04b414388fa285a054c0a905cd007e054801e822f02a408b40dd8152037209bc0a9058d02fe05480be820f02a416d40af815218e202dc0a900b5024e05483d68117070446640898152038400980e5020d018e29787ce809304840e0849700f606cc1ea40398ad61d7a015c08b00c600ac01c844f009100e61068039011204dc0498e9b14ee0e5c0d88063021a2a142118a830bae0ce452582510a22050c5408191092e23045348561015d050e0a88062815f1fcc0c4409380c6022c0b4816b0455018e0b98089026e024c0318a82812700e42528049044a022a031c137011200e425280a5119e024c54285c1117229a42b0824f095e29dc1cb832f0922050c52585110dde018c08d80c88127022409b808b0072388c6dc82a914fe29a41c8824f012601245408007041a22fc2f288cf024605cc2e384910b72170425684af09523e2c51c86f502fe29dc278836f14fa2a0c03d866d1bfe2e8406a8a7b0db61b9c14c86350d9e02bc7b1835882e700e4022808a828700e479b808a8127003425280928113022c01c800d011212940a1810d0125050e01c808b02863cdc01c80890116050c0a781cb022206c40068290828700e40b98d4b011212940a186a5045505ce01c80890632063c045844f0111050e01c8089001a050c3338d7882a3113c0454143811605240b48143041a00e404484a5063200ac09b8247034217542fc812104ce1a0c33581510242370a0a8cabf12a230cc52c414384c2022c0b480390112129418c802b026e091c2fc8e35060a050c1de81c914ea090c563414394be090c5244089805604dc0458049014a018c08e82230112086c1a28150811304dc01c808b00560124052821b02a202240a481b11d36088c2f18063023a08346cc82bd055a1c640868341028623040d681c1064502262118149026e0294044808b026e00ac02480a500c6088c2f1811d041a086c0b9803d02a202d42888ef709e213dc0658287028500ae0458225011600e40158048835b22ec46388e911ce237c28881ac8673086c045429188860cf213ec225005702a40068519089a1ba42f984a50aa2137c015865082a309f445d4049814a012209bc3870115012601c8049030e04da024c039011608ac006804902a205c2024c167001a0d0402f8049002505460a88797026d09f652581c114b508ae045816f045600e4045800d02a209f400986671d3109f6254816702f20d04138427785ba09c6320819a84571dbc04540899562022447041ef80222302022c0450d51022e002808b045607bc6da8b86812f00147e0408b845600e4002808b19a22e1a045c0971b56022c4d9422b9cd608ac18a8039012e14b459e85ed1372266c2da88b904e22632115c319002208aa138c2430fc108ae01c830f094a134c15c82bf096608ac1388cef181a336c00c829108aa115c7518ce284e3025c2968b3c845702a401c84a509a610d4220800d0456137c59183dc845700e425284d3056a10d42208423062a025c4d989af041a0c64296810b0452294c1158bb90f0e2ae204bc097136e09c413b844b170d09de72789b684e3012c0f74097936e)) (q (ReplayFast.packedGroup 6 0x3a0c2c382fc827b0254080893d12a200644ab819f12a600ac09e894d0ae207ae1bf894e827b01b404a8951033e254c706892303d601d443d41019b6a08844874095921e0246048838712790246048831710f5024600c819f0122004412e895712a61de4015819b032601b40bd8261048624ec4608a9f027a248c08080791b4e2f7c32e820d0c5205e401e809484c301b40cf830d0455095e06c81cd0e75093e7068922833f39ac127820d048e067a127c93d062a254401582f2848f0ae4122410580560412122c2bb046e00ac6ad88d302f226da11bc2b91ab61552117c88d131607044cb41b38366262a0f6c1d50ced06e62f9882a82fb04840e081458bba3c540a2415f805e008a07fc5b901fd05067b9847d02f9012e05c8e108047008c60682bf0576336c117860c8047008c02581b70281008e01182b919d9050666d8cef0b9a190a025c1b7004633b415c841c8047108c0dc80231f923272011c423009606e4677803d06660d7c1b08237066632740dc8cef0046320c211803d19b60b040a082e105d6230c6718ceb00c23c9c0f6835d02bd06e6211822e8047102464e802319de0f8458586fb0c8e3654632402398ca008c1f381b9076d08de6768c0d18ca3cf431f8d5f056233847cd8c9c845f0044025c075009633b46068c2d045e336c0db8cef063e3272117cc2d19da012c6068015012206dc1588cef19c21be464e41af814a06ba115c93d12a621ec71c894c8447178c2ee8ae283f7190435541d382261eda0b2c3b302bb2fe44eb8383138501766968d2f07d20572026c91b1dc2245a017c319001a074c0088399005e017c2e9402f83a60c3c18c8315002207ec1068fd9005e006479c87990e7a01740cd822300f601b40bc804d0d8600f40b2822e844717a43b241fb85ba00bc10687a283a70834017800d03a60b743d541d385ba07241068277005e3bd436c41cb923608544d5402f889e083400282b904ee00ba0e4c20d1b6a1c920aac0b71e8102f60aa80bc806f00dc2158f1c835b06b444d41b9812200420d9c90b041e25f2083c4bf020d06c678f84e11ee1068616e844b0f0905a62f18168833f00ac13a4197801a1fba0c7c00d0c1e095a083c78b0ada041a00bc0170055059e6ab8e1082770034307410d833a06e4310400180020dca07cc00101f104260008d8c81fb00047ed40f380023c0a073c001046d037600080fc81a7000430540cb800218d2056c0010b650216000873280b3000437540198032076c0b3402d836e04343b1401f8a06006200ece0d0109006e6f380e68033059c00c819b0916032c1434019836e049a00bc165031d000e2a8875d0a3e00b2000c0dd056a00045df801d0006005c5a38bd903b22e2436586bf0035005e5a3801d09c2034c0018019002e2fbc5f480ad003e2fd41fd8af50a5a1b2c733863d080635ac09d805916cd005e00188fd002e0b7c1758bcf063a2fd206ec001177d034e5828001056e2efa054c00d01110096006812b01d60ec404485b71d8d007e0128d89033d0006001800117de0a6c3508b470c8e19ea000c00117ea0cc400b4001857e02a45d58b0500020fac0698d690d1a1c5c175801f17b202b600b8be906522f3a001c0a9175500061cb839507d60b840cf80031ad60a7434680008153356c00e401f803e006c00e81d91711007e35c869b01a60a6c58282bf17dd005e00b80ad164a07240d94017802e007c5e38196802f005c00f81a1072e0e445548017003e068418080a903620e445dc8a5881530c041818017003e06840d8801d072202a47848087106e037428e8ec681bb0e4455f801d09e203cc2d5896112a102a61808017003e06840d8801d09e20e4c07985ab07220d2478f834b0b7e04241b48adf12c2257a00fc19103f5005e0e9801d1fd6005c00f831301522fd42cc84651fb902a65928bd9168e2e2400d8ae70d81007e00b801d015a2c941c983950722007c55b8add05de0b441878222803f005c1808303039600747f580ad164a13c407985ab0722204c78f85b701ba2fd4177895114b2258455f4017803a3fac00f80171aea204c78f84dd15ea066200fc01703c201a405483af075a0e24032865b003d02a600e80ad164a0e5c1c88aa905de02a45fa41cb803a3fac0e58549002f0e5c1c98395159a0e2400b422388ba2fd20e5c01d1fd60c0433180ad164a0e541c8830d06222adc00881ca83a7076400e41cb85de2fd20d0c0ad164a0bbc1768c00815b2eac59280ad168e0ac40d086a101a62efa0d0c2b91e962fba056c2b905620aec5868aed15fa0a6c5c686a081530fec16e84d88037136c056801a803b007415d82b9015235a415881a11c0e2c320d0c01d015235a415882b901a60b2c5e240a9803a18f415d80a917f62c145fa8d97168d007600e8bab03422fa45be82eb00550076075801d164906c61ca8391156d0076054801d17e906860548bf4803b007415882b905762efc0e98bee803b2eac0d882b5177e00740d0868d1ad206c415f80d3160906c65f78bab003a072c0d841d3960a09145be41b1977e06c40d041cb83962fec1f782cf03a602a45fd839707262e145fa8bcf06ba0bbc1808aa683a72fec1f782cf003a02a41cb839305261a4c5fa8bcf0dae0bbc1c2830117d20d7455341cb97f600741908bd8836700ac5be40a9866202a40d984650562) (ReplayFast.packedGroup 6 0x1ca2058c0b101660022080c21b004503ee26187ce81d3106c24e40c38efe090c0d940698a3a06c2032c1e100d20b5c32d80650ed6002c061406788fa019a073c179005d01de02980770461037e03c81bf053d027e04f89f507ca027c53640dd8daa0cb40ee40d581ba19740d540cf88fa0e0447640af801a10fc16a40a9844a008a03bc47d027e040a021c0a914f2010c0908077041a26bc0158225043602545598a570bc60f22054c9af044201de6da80770129021e04387fc80ef008c53c8077036e26bc10a820f1566295c1ad80f10aee040203bc077135e114417c8023041e295a03bc017156501c62788606808702944704035806a261402180e9005d010e48b8035130a02d40218e4f134e3a9c0678917014a227408d8e170e4500d602180cf138a00d44e9837f05ea269c6fd820d17022714067803513a60dfc02180a51c9e147c4d38ec113ca095c0508997050211c4037c06f033500d602180cf014a227448b811b001a3b7c4d385dd006a265c2b080a900e208345c0851f1dda13c427e85050b1a1c9c39886750d1236144f2810d00ee039c06a89cf03f62f1a038c0cf0ac23b7c4d385dd014a227448b811b138a1c8c34087130b1a0694278802f043a046201acedf134e010c06780a5113a245c08d89c504ae037c4f289cf06f2051401a84f7192e08740174043819e245c4e280a5113a02bc4d385dd0486265c07d825701be07344bb89e5139e01c403c837902f6041c01a81f30d0619fc36485670352069c2d8814902aa14a44e540359f2216fc0e68257041a2e040218207006a0d9417d4107814a227403c80cf122e27144e9813916f61b6c106856702ae010a07dc0cf015e269c1218997138a029475380fb13a60dfc5bd81ef13c903ee06780af134e090c4cb89b501f600bc2fa827b020e0c341518583137a07fc7c189ce820f033c05789a70486265c4da80fb005e17d475380d91d222a7c2ee80a5113a00342ba830d04b20a8c4de81ff139e06041628d2112ee075c39d40fb8a5a0042057c0cf014a227448b811b138a393c01782f5130a084c75280ae81d3033c052889d122e046c38689c4819f00644ed40bf9d7611da057cdab13a502a602d89b48143002c0ac87e2813f35044ff81bb1195027616e808f800e066a044c6c30a0d01d62b0826480bb083c011405b80320dbc052815d00ba01d41c188a102560c544ed8dc1135600bc0e5805a80eb01740ae80a506de267c44a8eeb0fd20c544e28049061a26ea02ec0cf02b900ee01d851480b7012418689c08077001c2e24017842a008a009c2150091004639282290045001e320805b0442016c09a800700e6017402d800d01d60384072820d03b6004400981270126184c18d8e9b00760664412400780b604d418680eb1afa001c02e86c3002e006410681db0226205c0bf405d814206d202dc07500e6003402d808f00ba39ac11481d50022190477a854480bb023c039800d01d6039402e812f076208a42db81d50c82151202ec05b00e60014006805d01120b0202ec31b1ab60ac4154809d00e600347638191011e016c00280eb03aa19042a2818904520f0c1e28e9b1b7a059402e81ed03190276039831b011e03940708005001a03ac2db85bf0b8e07e404f801308d60274074803b173e02fa04fc0e101ca01cc18d800d0a6211ac3b5408f800a016c0758eeb0342023c18d82c11ab606dc6cf846b061619040ea809e811f01cc054405b80b615342a3854b034203ac7758073001a0ad422284391d8e075418d8107011e03ec0c5405b85720b4c02d807301ca03847358ded1f6216e4057813703aa1aa433b8b76815f086402dc2b900e60394070800d01d6076c11487ad0022004c093805b015e3a1412d834703a5016e00680e51772030402d808882ff2ad40bf88f2833300ac55088fb008e078c4a1837d0e3904960478366822f179c1114097814a025a080c02b0f7d03e61bc80f88187030c3c5409d89ca045a040c6cd000101b62f6848b0b3500be01789d51b5601b404189b70202027444f89a9005e2754036808113b2277423e81c5061a26fa080c06d010226a401789d5123204744ec89dd08fa179c4cc830d137e08b472687250e1e037c0fa89d0813b00bc18b89d4810300bc71189d480cf019c5cc406d805e0c544ea402f80da26a4080801913ba00bc4bc81990e8a26da017c06d13520494080802f13b200644ee84990d3e26da036c081113e048c080802f13b200644ee80111232066c03689b7070211f434f809d18b623b424a80411ccd040601787bb010637b42dc8081100e07ec1414081810236d2041c9d91352366c0de808312f100be00c89dd063239ac44f89a9136e04043278199005e1d2a0ccc999027b0acc65e4101803227744db8e6b135200bc33e40ef8bb63eaa05cc4fd0a0a16a204ac01912ae040449e822b027a090c49d81831246066404a80ef12a2067c4a987770ef60ea405c80a510f504f60cc813d012a0404077893d12a2067c4a9802b0ae225340878499049d066600c8957012a07ac4a8413d88e204f40cc422b812a040449e89510056233209ec101127a067c4a9801912ae1764036813d00ea21ec115826117c2093a130c06d027a00644ab819f12a601d4115887b012a25442c38b57049d08ae43d8101012a254400c8957033e254c015894d0456)))) (q (q (ReplayFast.packedGroup 6 0xc5454080951c460a8c542832f008629f40aa855f0101006e74881e2801b002418a8a8100a229ec0358a4b0a2e094422885f5022601a414c80a7030629a40068a770036125c5a985030d622a1419780ac80d311440348225048901a6004805114f601ac525851708a217d4089802b05820c3401e8a77012a01ec08d809b0c4a1b24151804302aa29f202bc43b067d014602880c10012015c2fa834d0546293c7b6821f1335015e0898009012a046c7118a8500a2077c0158a830bae266c0298a81061a2ee453b829900f6125c70782ff007a010435a86ad0cbe18ac3828099098a10940688a05020a2cdc30e8eb680a70c540044051933600240488e2300a211441c640518226046c0218a8514961c34541400d861a00264cd811300120c3c53b802b14fe048c00686e11aaa317401e86db0d5a113c0288a8304fa28145b98299058208941234051822600241878a77005629fc091800d0dc2355462e8095007e3a0c00a86db0d5a159c36f871b00f612cc0db880b101e17840288b3700fa2dcc029840d0206335c166812d18e9014604a811300120c3c53b802b14fe048c00686e11aaa317422784b3036e28146638cc507c2052c7838c81029e292a006c11314fe150c00640099336015c5028a7f15021794089812300560eac37086e71aaa02a4541845100d203dc04d803d1efe044c04a8a7f1502179409183ab0dc23554015899b0dce02a4541806901ee026c01f81ff00a200540368a7b0dbe19ac36480571016203c5258e3d0e9e0a6405580090c9a2c04773820d046e021a054c09500da29ec53f8a810bca14b4054872b051902a64cd8057140a045408c406d9336025402b8a0514fe046474d81150292292c78380b915050036541811314fe048c780840b074a2a04542836f001a01b42b4816080d304640348a7b022629fc0918a811e021b7c3648057140a02a414c8e3d022a292a054c057140a0bdc08a809500d229ec05b811314fe048c5408f010dbe1b24318867100ae292c71e86bd1dce083411b80c7010f114473c4069812a015c5028a7f0226048c057807b14ee12bc4cd80a908a20a94106823702c60b040438068815f03f45258c2b1335015e540811314fe202c407802b012a00b624c807904a6048c780802d06a22cb404786db0dce00fc02085671b4e1ca422c8053015e015c30d40af81fa034c39080b10c99003627d8501027602bc16e800c80d7087c11f403b871200ea005c00b00d5020e018808281a3086c1a140bb8bae03e2050c25303ce07a406a408f82ce1d02016c1f71c2100a606880e3036e043477a8d49011e083401687630326017c0bd80ff0216051c0ef80bb014207b40dd818500523f0c0a181ad1ce21b6c120830f0ace1ab44ce80e917e5061606880e3011e051c0c28714828f038c018808f01a2043411480ff836e066c02f81931dea17ec7a38f1b094203fc7e181d703a210040c7410d83e6074c6d581ef0062079407182190a6a0802085c031005d0346071809d08460064068802b03a636ac01881e501c6083401a814103dd023e15c808f1cd600140db802d0562006401580d1006a06fc23e8146811f0ae407181b703a60064018805f032608346a482291f223f0c0a181ad025202840f68241011d038e6da815f03a502b62b080ac8147006450a402d814625d40d28031005e00b473581f30a6a0bd4184402d805a02844b581a5014625d40918031032a016c07786df0c5a241c1ba82411cb61d34047896706d625a2016c02d03a5028e6d5831503a502864d5897b037604da047c3f1034d00c60d080311c9e074a018c03100ff06dc047401b8a9e34d46cf851d003500c6018851f01c613f4282810d014218ba018c1fb01c614140ee807f0dda00c474d81b880ff00140ee82c1051201fa018ce870aae00c40c381d480ff077474381fb00fe17d417c828b03f101fe727810b01c6068405181dd1fa204cc74384f1004600d42ec807f0fea1f020fdcdaf03bb07740ec80e3836e09c407141579e22055a0eec28303ba0fdc27e810d03f5038e22386a88197016c4cd40a584a601e4065400d801a038a04fc0a5013d00860528020824b00340924207814a08ba082c0a5020906e605281b883f700340fd41ad814a06b2100c0a505c904ce052813283ff029414a41f9801a0962085c0a50215054e0528152804f02940134047814a011a0f9c0a50401034605280d083df029462541ed814a16920bbc0a502ed07ae05283c683cb029440341e3801a1d220f0c00d0ae9076e0528b1883ab003433441d3814a27920e2c0a503c506f605288fa836b02947aa4093801a024a0d9c00d0a6106c6052887c8357029444141a9814a22920d3c0a5112d06960528888833f02944484199814a223a0c8c0a5111906360528876831702944574189814a228a0c0c0a5116d05fe05288a882f30294453415d814a22c20acc0a5110d055e052889a829b02944564145814a22d209fc0a5110104e60528884826f02944504135814a2412097c0a51165049e05288788233029418d4113814a233a088c0a511b9042605288ea820f34ec50840e38be615fa05cc51d08a2089430380e3022202e205dc2dd0175040e12985670d8a01f420d814d0e6e3b9432680d301560022076c12b01b60e2475680b381da1904161408580f20214084865f03ca) (q (ReplayFast.packedGroup 6 0x11e035804a802f005c523402180de005c50a80470d4624c200bc02100ca05fc0258021028a026c38f86df070e05e40308017007d01860a2804b043600fc06481888043012c1c3802114260274025840f0116083401b82431402010e0e68fe1017a1fea010c02100de010c05486a30155010e03780610042048c2bc80971ede0dfc02180fa80c3008409186a3012a0e0423e80cf0cfa14dc07d402180960e1c01080b10156085402585431c96090436f8243014e18b404f8e5b1ed6021a010c1b70096070403686df0e360084211806f03360184320817080df0e1c025406d824603bc01540218382176c2bc804b0a861b8438583870042012c1c385790a7216c4021820a80c7176c2b0806301e50196091811f007d012e01481b7198e00d400c897b08fa25b2020c4971ab900e600687c1190e030c3a2877e805b025c5058f6f0676284a013c0350f4a067c016896c803b0034106801d01761c940f587e903820a0c070807301d6190407280b30366080c29181d90082096a00ec725036e2ee415581970335003e0608cc6801b00d400789a51c4626ac065800d1346266c23e8389036e34b2006c00d133e003c4d28e23135600e401a84f7096e0c344ce400f81960064006800f135600d40cc8dff0dc21c2c3a1804b003a25aa007c9ab00ca268c01a81991bfe1b8438586db0d5a0e840db899b049611f43a1899d12d602342578d2d004e03ac0074065801a012e4d58035033237fc370870b024600e423e874312d62ebc4c585610f5e1f3a01cc199121a046c01a899b00b600e44d2804b135611f404188ed01f60f8c34f849509261e743d083bf09ea267a01cc035009626ac01c898b1336016c01780830bea0a8c18689a3133a2f4c0e7823c8097007c0174039807200bc025826d1349012e0258039807226ac032806c807306dc01c802e80db00342bc8035134a267c4d18371036e11f41c78d2c80cb268c04180351c4626ac4cd830d133a0116022823c80971e743d08199006a2ebc025896a80c3284c490853512d6086c4f0404f83fa3842022c1f50e1d00fe01f801902b100fe0568095008a04fc2f2847d070200fc7278139036213dc1d186df0dba1c6c389804f0b5a05ac29e40459c4605646d5803f815a025423e803f036e33ea01fc1b7024e090c0c680ad012a095409e80b0802b01ec24b85e70382048412686870cfe1a1431486b30e16317417f8e4d007e101c23c8473077e10bc2ae86f300b235a428982a080030ea436d85670c2a1b9c24c810f151e17945ab80df1b4e1ca400a8077046608d40528001008a031429982170ce61c82029c227006100ce1ea86870d66387422b8015006501465278d8f0655011624c8079037e094c050808480830ae4029400b801601ba01ec03d00ca011400c806d00a2037408e8041026a0184563830d15ae31742d38623041a083c3568a67049603b4570405180da01140db8cc7007a0c340284041808201b60228019036e00f40328dab0102252c0ac89650bce0c344ad83ff0b4e246c2118211127209c479940519b56011400c807d02220034544811b00a2317431186ad0496387454c83891ac501061868045003206dc01e80410212014404440418032019406e8045023a085413586830c5a03341e7403d80ca36ac0228019007a01440db8cc7158e003404a810900da0c3408e82150476010455586830cfe01ec0b983530cd6159c0b4842704e62cdc05b8ab91ea604a46198a5e816f0854024c0b7064900f601e80651b56011400c8049158e003404a810900da047410a830d155605cc2ac835280930c340db803d009201140688023000e2082068cdab0032083406981ca809300f40328dab003204d40308aa515ae0124017820d01a501966d58045025600642fa81b707620a8c186806501a203dc07a803d001a04240368aab1372114403582c104d20a640b940f780a2091c11289b881a317d4151812b07620c3403281b71b56011400c80d100a2141a068c00d021203440368aab07fe169c211820d05f209a207ac0eb04bd03a611280d384e205ba022cdab0032011c069812b008a16e415383b081cf07840fc401d95d60072021c043020d027e021809e806b010c01a402180860082071c043040d03760218116809b010c02640d5808606ba069c04302650346021832e818f010c0ad40c18086054a013c043004d011e02180468177010c5c040838086020a05cc04303b502c602181c4815f010c0de40ad808606aa055c043142102a6021892c814f010c51a409d8086290a04dc043025d026602189fe8123010c51e4087808627ba040c04312c501f60218aa280db010c562406980862912030c04315c5014602881b7198d01466ad805100d201841748cbb19920a14158827f198232e426b807d00da315a03ec2bb181501b6098840707c23cf412484750c79018615c8061184501a615c8cc480a30ae402880619ab6014a028c0511845014e00382bb0aaa234c073405185e2330a021c09d02bd00163fe8004801b266c004c0091c46014c03481130012024408d800d00a22a045418a850bae29ec021806d14fa0e2406d8bc7024a001c5c7806101ba1e643fd81a305b101b62eb850f02aa02ec07a8b970d8a12d41c540698fe6003600485f5001a089402b400d80a229ec004806b1496145c2fa800d140a) (ReplayFast.packedGroup 5 0xbc24c83070bb21c1c389803b12263fbc7e940058096005c7678007012e0014509801b002e388c50a817902361c344f0804b00120e0c10d805f00a228342a4802c8037001c4904017802e006c2bc80208037001c03780a2802f001c0378a0e800f005c003801b00ae24aa00bc017000e006c4974017812e005c27b800704ba012c01f80b10242009432b851102022472012c25d000e00fc00b84f70036014c025820d006e03b4494837902fa090c02140179c4624c4003c007002e388c0c080530036291c11d86830c5a08540258e5b020227ca00bc0070036006400b40078036015c0038a1b0036015c003815d00a6016411d868304ba0854057811d002628940248a3311ea03244f64007812e014c02e81c1023a012c0238007042a13dc3da86570a220404012405f8096086c076402593d627a45e380730049001e029805d0382047400d825d009628ec09580db178e01cc3208007143e024c0ba80ed08fa108c01b8480808f014c02e81c10036097402f8047006e0f54342870b061a289c11e8a1e808f006c02981c10096086c0308a3700d2010e021804680d302fc39c40618096086c02981c11ed6363c02381c30486182423b405f86f2014c02e81c1023a179c10a823b09ee1ed403a86810cae011c3898511172e11f41bb804a80bb047400d80530bce012c0a28215012e13dc02e818b0abe1aec1bc84c7029a090c0d48f6b02fe062423e80c90e5a2e5a02ecbc7000e1c34076818880b3015c51f4017802e290202bc019002d006e00f8021003e012c2288053003624c449580710bea0254151830d125212dc492401b8096089402c805d009608942fa805708a201ac303801f036e014c4f9801b19f611f44f1401b8486011c06c801a80b3012c00f8a4108a2181c278822500a6017c0e081210a5a179c1268023041e27b407880470ac2090c23b820519f2319c33f84b50412101402c405f803e017c010815c80bf012c03585f508a208946d780d6802b0054020405380a6006403440538152014c04e82150046012c0548053012e027404d812104361c34043405380960894029804b00be08fc043405f80ba02a2029c5790122008600b8005836e012c074805f0009005e0108016808f011c5008019004227f46d580471402006401089fd123e02640d489f513ee004c18689f8808f011c00f8a02808f27dc04c804713fa06a4091852d0f961f1c1c0847d00a61a7c06780fb092612541f1809709ea0efa029c053013d011e0258fa31c46280c1128097123e06a44fa8121013e02644fb847d0706011c4ef820f016a0d5c38886830d0216c42d7866b0e2607c40b681c3038d))) (q (q (ReplayFast.packedGroup 4 0xd411d86870cfe18a42b380110006001c0178019033a002c09e800d006a08ec342870b0d021c4c34386b30c5219fc10a811d0036016c009847d0862263a00dc675006a00340e085e70f521e944d6881f131a01ec24b8e1d18ba01047268e3901e6015422b84270066143411c86a6802306dc00680051b4e38cc5e5400b861a0002001c02f000e003401a823b0d0e1acc0e0800100321edc186801102a22702000c00d003200d400e8001033e006c6438003103e022a001c02b000e095c00b4001800e003408e801d00b6006400f82150106373401a802500020014017820f041a06dc001800b0071000e02d8035153e036412b818311721cec4c4855b0b6a11f406787cf084613c40014025800e003400c811d003a007c10a8083004306dc007401f806a016c1d486e70d1206dc00683d5126637ec01488c102ed00760db8019006a031c0ab8cc68037003401a819f081e26ca00bc9b30f52009a003c01d005e005c003801b122a01940db8e550032242c48d8561012a0134663869109ee035200ece4f002f007400f80b9036e005a00ec0b9001a006c48a809500b600745bd401b9b5606dc05c8e23002f01346634009818e331a003c007036e001401f8079070e00a401a8915011e38cc02740078bfa3de47d18e23000a00a401a804d1236) (ReplayFast.packedGroup 3 0xc4eb80071c9e36d401782190a6a2622001cdab0003001c01a800d023a0004001803100160044009800f1c521a1438580310a5a00d43d287a9061a00544d640138022000400185f50062003400c803504860a8c1868013103e264c022898e8027000c00081b7001a002c01a80d9027a2a7c748800501ce064c1068278802300f4000400f806a016c033400b800606dc00c8031001d000e0088003036e002c00c8137000e00340178215023a23040cf80c102ee038c02d87d88023002c0018019026e001c006802f042a047401a89330d021c4c0cf80c100b610c409e81908017000c00c80290041000e003800d005e)) (q (ReplayFast.packedGroup 2 0x140058003036a06dc01a81c90a6a102c4be89810db6016c23e8141198e12e403140058012002c0038003036a000401a8e55000a00a424c869f002d00260008e4f0006001c00c80010016270c01780350bb206d427b80090f1a36d410c8165018e260c2c480c90e5900260db8e5500520022005c0190002) (ReplayFast.packedGroup 1 0x182bf036e01fc0698000800706dc002820d04e2000a002c07f0045000e0b8800180020bd40018e4f0001000e0048007005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23774 : (runProg 6 (evenMask 217) (s23774,get4 s23774 0) p23774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h74 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u90 (R u78 (R u74 Z491 74) 78) 90)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4486 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1383,Z5452,Z1383,Z1383⟩,⟨(R Z2593 u82 82),Z6695,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3317⟩,⟨⟨(R u79 Z331 79),(R Z4747 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5722 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2776 u22 22),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3615⟩,⟨⟨(R u79 Z743 79),Z4901,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2004 104),Z6006,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3002,(R (R Z7743 u44 44) u108 108),Z3002,Z3002⟩,Z3817⟩,⟨⟨(R Z1048 u22 22),(R (R Z5238 u20 20) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2362,(R Z6406 u94 94),Z2362,Z2362⟩,Z3194,(R Z4100 u76 76)⟩⟩,⟨⟨⟨Z88,Z4540,Z88,Z88⟩,⟨(R u90 Z1431 90),(R Z5480 u102 102),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2645,(R Z6951 u88 88),Z2645,Z2645⟩,Z3380⟩,⟨⟨(R u104 Z392 104),(R Z4783 u20 20),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1789 u36 36),Z5750,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2837 127),(R Z7509 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3651⟩,⟨⟨(R u15 Z766 15),(R Z4955 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,Z6078,Z2104,Z2104⟩,⟨(R u127 Z3056 127),(R (R Z7811 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3864⟩,⟨⟨Z1136,(R Z5262 u20 20),Z1136,Z1136⟩,⟨Z2454,Z6538,Z2454,Z2454⟩,(R Z3227 u94 94),(R Z4211 u20 20)⟩⟩,⟨⟨⟨Z152,(R Z4624 u106 106),Z152,Z152⟩,⟨(R Z1497 u94 94),Z5505,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2685 100),Z7014,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3491⟩,⟨⟨(R u79 Z557 79),Z4835,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5813 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2882 u40 40),(R (R (R Z7552 u44 44) u88 88) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩,Z3706⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z5005 u76 76) u106 106),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2212 u44 44),(R Z6210 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3096 u44 44),(R Z3974 u76 76)⟩,⟨⟨Z1202,(R Z5291 u20 20),Z1202,Z1202⟩,⟨(R u113 Z2525 113),(R (R Z6584 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3254 127),(R Z4250 u20 20)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1620,Z5630,Z1620,Z1620⟩,⟨(R u113 Z2727 113),(R Z7228 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩,⟨⟨(R u78 (R u74 Z702 74) 78),(R (R Z4869 u102 102) u106 106),(R u78 (R u74 Z702 74) 78),(R u78 (R u74 Z702 74) 78)⟩,⟨Z1930,Z5868,Z1930,Z1930⟩,⟨(R u113 Z2946 113),(R (R Z7655 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3761⟩,⟨⟨Z966,(R Z5052 u76 76),Z966,Z966⟩,⟨Z2329,Z6312,Z2329,Z2329⟩,(R u63 Z3128 63),Z4038⟩,⟨⟨Z1343,Z5432,Z1343,Z1343⟩,⟨(R u49 Z2542 49),Z6662,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u63 Z3270 63),Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4511,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1392,(R Z5457 u106 106),Z1392,Z1392⟩,⟨(R u49 Z2598 49),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3324⟩,⟨⟨(R u79 Z343 79),(R Z4769 u20 20),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1712,Z5731,Z1712,Z1712⟩,⟨(R u86 Z2792 86),(R Z7398 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3619⟩,⟨⟨(R u79 Z747 79),(R (R Z4924 u20 20) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 Z2010 104),Z6014,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3012 u106 106),(R (R Z7761 u44 44) u108 108),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3828⟩,⟨⟨(R u86 Z1057 86),(R Z5246 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u78 Z2378 78),(R (R Z6431 u44 44) u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3198,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4548,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1445 u76 76),(R Z5489 u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R Z2668 u36 36),Z6972,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3397⟩,⟨⟨(R u1 Z423 1),(R Z4804 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u100 Z1799 100),(R Z5792 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2847 127),(R (R Z7520 u88 88) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3671⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4961 u76 76),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z2130 u106 106),Z6098,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z7835 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3874⟩,⟨⟨Z1153,(R Z5266 u20 20),Z1153,Z1153⟩,⟨(R Z2478 u40 40),(R (R Z6550 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3234 63),(R (R Z4219 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4652 u106 106),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R Z5589 u102 102),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u100 Z2689 100),(R (R Z7029 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3498⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4845,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨Z1892,(R Z5819 u106 106),Z1892,Z1892⟩,⟨Z2886,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2886,Z2886⟩,Z3719⟩,⟨⟨Z917,(R Z5010 u76 76),Z917,Z917⟩,⟨(R Z2236 u108 108),(R (R (R Z6216 u44 44) u82 82) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3108,Z3990⟩,⟨⟨(R Z1259 u26 26),(R (R Z5297 u20 20) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),Z6598,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u127 Z3258 127),Z4322⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4724,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1630,(R Z5654 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2738 113),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3572⟩,⟨⟨(R u78 Z712 78),(R Z4874 u102 102),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1934,(R (R Z5935 u44 44) u108 108),Z1934,Z1934⟩,⟨(R u113 Z2955 113),Z7677,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3765⟩,⟨⟨Z1005,(R Z5210 u20 20),Z1005,Z1005⟩,⟨Z2344,(R (R Z6332 u44 44) u108 108),Z2344,Z2344⟩,(R u127 Z3153 127),Z4046⟩,⟨⟨Z1351,Z5437,Z1351,Z1351⟩,⟨(R u49 Z2546 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u63 Z3274 63),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4520 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1401,Z5461,Z1401,Z1401⟩,⟨(R u113 Z2622 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3341⟩,⟨⟨Z353,(R (R Z4775 u20 20) u102 102),Z353,Z353⟩,⟨(R Z1735 u36 36),(R Z5737 u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2806,(R (R Z7448 u44 44) u108 108),Z2806,Z2806⟩,Z3635⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4930 u20 20) u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6026,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3025 63),(R (R Z7787 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3832⟩,⟨⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R Z5251 u20 20) u106 106),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6442,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3208,(R Z4194 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4596 u102 102) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1454,(R Z5493 u106 106),Z1454,Z1454⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R (R Z6987 u44 44) u94 94) u108 108),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3439⟩,⟨⟨(R u15 Z513 15),Z4809,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5799 u102 102) u106 106),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2855,(R Z7527 u88 88),Z2855,Z2855⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4965 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2135 u73 73),(R Z6182 u82 82),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3075,(R (R Z7846 u44 44) u108 108),Z3075,Z3075⟩,Z3879⟩,⟨⟨(R Z1176 u88 88),(R (R Z5279 u20 20) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2503 u108 108),Z6562,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u63 Z3241 63),(R Z4238 u20 20)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4672 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5604,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2693 100),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3521⟩,⟨⟨Z618,(R Z4852 u106 106),Z618,Z618⟩,⟨Z1911,Z5828,Z1911,Z1911⟩,⟨(R u104 Z2899 104),(R (R Z7573 u44 44) u108 108),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3735⟩,⟨⟨Z949,(R (R Z5025 u76 76) u102 102),Z949,Z949⟩,⟨Z2241,(R Z6226 u82 82),Z2241,Z2241⟩,Z3119,Z4006⟩,⟨⟨(R u90 Z1268 90),(R Z5305 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2533 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3262 127),(R Z4334 u102 102)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4734 u20 20) u76 76),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1655 u94 94),(R Z5676 u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2753,(R (R (R Z7283 u44 44) u82 82) u108 108),Z2753,Z2753⟩,Z3579⟩,⟨⟨(R u15 Z728 15),(R Z4886 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1944,Z5970,Z1944,Z1944⟩,⟨Z2965,(R (R Z7681 u44 44) u108 108),Z2965,Z2965⟩,Z3774⟩,⟨⟨(R (R Z1018 u82 82) u88 88),(R (R Z5215 u20 20) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2349,(R Z6354 u88 88),Z2349,Z2349⟩,(R u127 Z3164 127),(R Z4074 u76 76)⟩,⟨⟨Z1364,Z5441,Z1364,Z1364⟩,⟨(R u49 Z2550 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,(R u127 Z3294 127),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4528 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1421 90),(R Z5475 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2633 113),(R Z6905 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3357⟩,⟨⟨(R Z377 u40 40),(R Z4779 u20 20),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u63 Z2815 63),(R Z7502 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3642⟩,⟨⟨Z758,(R (R Z4935 u20 20) u76 76),Z758,Z758⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6046 u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3045 127),Z7806,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3858⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5256 u20 20),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6486,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3220,(R Z4204 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4608 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1471,Z5499,Z1471,Z1471⟩,⟨(R u100 Z2681 100),Z6999,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3465⟩,⟨⟨(R u15 Z524 15),Z4827,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5806 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2866,(R (R (R Z7534 u44 44) u88 88) u108 108),Z2866,Z2866⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4990 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2153,(R Z6196 u82 82),Z2153,Z2153⟩,(R Z3092 u44 44),Z3884⟩,⟨⟨Z1181,(R (R Z5284 u20 20) u102 102),Z1181,Z1181⟩,⟨(R u49 Z2518 49),Z6570,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3250 127),(R Z4245 u20 20)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5621 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z7212 u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4856,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1920 u102 102),(R Z5844 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z7644,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3756⟩,⟨⟨Z960,(R Z5034 u76 76),Z960,Z960⟩,⟨Z2318,(R (R Z6276 u44 44) u108 108),Z2318,Z2318⟩,(R Z3123 u108 108),(R Z4022 u106 106)⟩,⟨⟨(R u90 (R u74 Z1324 74) 90),(R Z5310 u20 20),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u113 Z2537 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u63 Z3266 63),Z4350⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z4740 u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5718 u102 102) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R Z7293 u88 88),Z2764,Z2764⟩,Z3602⟩,⟨⟨(R u15 Z733 15),Z4896,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1989,Z5992,Z1989,Z1989⟩,⟨(R Z2990 u26 26),(R (R (R Z7724 u44 44) u94 94) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3799⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R Z5220 u20 20),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2354,(R Z6378 u88 88),Z2354,Z2354⟩,Z3177,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z1376,Z5446,Z1376,Z1376⟩,⟨(R u113 Z2570 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u127 Z3298 127),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1388,Z5453,Z1388,Z1388⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,Z3318⟩,⟨⟨(R u79 Z334 79),(R Z4748 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2778 u22 22),(R (R Z7338 u44 44) u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3616⟩,⟨⟨(R u79 Z744 79),Z4902,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2006 104),(R (R Z6010 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u90 Z3004 90),(R (R Z7754 u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3823⟩,⟨⟨(R u86 Z1051 86),(R Z5243 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2365,Z6410,Z2365,Z2365⟩,Z3195,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4542,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1433 90),(R Z5481 u106 106),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2647,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2647,Z2647⟩,Z3392⟩,⟨⟨(R u104 Z397 104),Z4800,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1791,Z5751,Z1791,Z1791⟩,⟨(R u127 Z2840 127),(R Z7511 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3661⟩,⟨⟨(R u15 Z767 15),(R (R Z4957 u76 76) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2108,(R (R Z6082 u44 44) u108 108),Z2108,Z2108⟩,⟨(R u127 Z3057 127),Z7813,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3866⟩,⟨⟨Z1141,(R Z5263 u20 20),Z1141,Z1141⟩,⟨(R (R Z2475 u40 40) u44 44),Z6540,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R Z3228 u94 94),(R Z4212 u20 20)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4634,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1504,Z5506,Z1504,Z1504⟩,⟨Z2686,(R (R Z7022 u44 44) u108 108),Z2686,Z2686⟩,Z3493⟩,⟨⟨(R (R Z562 u73 73) u76 76),Z4836,(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,⟨Z1871,(R Z5814 u102 102),Z1871,Z1871⟩,⟨(R Z2883 u40 40),(R (R (R Z7557 u44 44) u88 88) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3708⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5007 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2214 u44 44),(R Z6212 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3097 u44 44),(R Z3976 u76 76)⟩,⟨⟨Z1235,(R (R Z5294 u20 20) u106 106),Z1235,Z1235⟩,⟨(R u113 Z2526 113),Z6586,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3255 127),(R Z4252 u20 20)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4718,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1627,Z5648,Z1627,Z1627⟩,⟨(R u113 Z2731 113),(R Z7230 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3557⟩,⟨⟨(R u78 (R u74 Z704 74) 78),(R Z4870 u102 102),(R u78 (R u74 Z704 74) 78),(R u78 (R u74 Z704 74) 78)⟩,⟨Z1931,Z5872,Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R (R Z7662 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3762⟩,⟨⟨Z967,(R Z5055 u76 76),Z967,Z967⟩,⟨Z2330,Z6314,Z2330,Z2330⟩,(R u63 Z3140 63),Z4040⟩,⟨⟨Z1345,(R Z5434 u102 102),Z1345,Z1345⟩,⟨(R u49 Z2543 49),Z6666,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u63 Z3271 63),Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4517 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1393,Z5458,Z1393,Z1393⟩,⟨(R u49 Z2606 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3325⟩,⟨⟨(R u79 Z344 79),(R Z4771 u20 20),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1729,(R Z5733 u106 106),Z1729,Z1729⟩,⟨(R u86 Z2794 86),(R (R Z7400 u88 88) u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3620⟩,⟨⟨(R u79 Z748 79),(R (R Z4925 u20 20) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6018,Z2029,Z2029⟩,⟨Z3018,(R (R Z7762 u44 44) u108 108),Z3018,Z3018⟩,Z3829⟩,⟨⟨(R u86 Z1058 86),(R Z5247 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u78 Z2384 78),(R (R Z6432 u44 44) u108 108),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3199,(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4550,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1447,(R Z5490 u106 106),Z1447,Z1447⟩,⟨(R Z2669 u20 20),Z6974,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3399⟩,⟨⟨(R u1 Z424 1),(R Z4806 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u100 Z1800 100),(R Z5795 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2849 127),(R (R Z7521 u88 88) u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3675⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4962 u76 76),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R (R Z2131 u73 73) u106 106),(R Z6174 u82 82),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨Z3068,(R (R Z7836 u44 44) u108 108),Z3068,Z3068⟩,Z3875⟩,⟨⟨Z1154,(R Z5267 u20 20),Z1154,Z1154⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6551 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3235 63),(R (R Z4220 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4656 u106 106),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1553,(R Z5599 u102 102),Z1553,Z1553⟩,⟨(R u100 Z2690 100),(R (R Z7030 u44 44) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3501⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4846,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨Z1893,(R Z5822 u106 106),Z1893,Z1893⟩,⟨(R u104 Z2888 104),(R Z7562 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3721⟩,⟨⟨(R Z940 u20 20),(R Z5011 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2237 u108 108),(R Z6218 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3112,Z3992⟩,⟨⟨(R Z1260 u26 26),(R Z5300 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),Z6608,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3259 127),Z4323⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4728,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1631,Z5658,Z1631,Z1631⟩,⟨(R u113 Z2739 113),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩,⟨⟨(R u78 (R u74 Z715 74) 78),(R Z4875 u102 102),(R u78 (R u74 Z715 74) 78),(R u78 (R u74 Z715 74) 78)⟩,⟨Z1941,(R Z5962 u82 82),Z1941,Z1941⟩,⟨(R u113 Z2956 113),(R (R Z7678 u44 44) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3767⟩,⟨⟨Z1006,(R Z5211 u20 20),Z1006,Z1006⟩,⟨Z2345,Z6334,Z2345,Z2345⟩,(R u127 Z3154 127),Z4048⟩,⟨⟨Z1355,Z5438,Z1355,Z1355⟩,⟨(R u49 Z2547 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3291 127),Z4426⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4522,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1404,Z5462,Z1404,Z1404⟩,⟨(R u113 Z2623 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3351⟩,⟨⟨Z365,(R Z4776 u20 20),Z365,Z365⟩,⟨(R Z1736 u36 36),Z5740,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2808 63),(R (R Z7479 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3637⟩,⟨⟨(R u79 Z752 79),(R (R Z4932 u20 20) u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z2064 104),(R Z6034 u82 82),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u63 Z3030 63),(R (R Z7789 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3847⟩,⟨⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R Z5253 u20 20),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6454,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3211,(R Z4196 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4600 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1455,Z5495,Z1455,Z1455⟩,⟨Z2678,Z6993,Z2678,Z2678⟩,Z3460⟩,⟨⟨(R u15 Z517 15),Z4810,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u100 Z1847 100),(R (R Z5800 u102 102) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2859,(R Z7529 u88 88),Z2859,Z2859⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4982 u76 76) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,(R Z6184 u82 82),Z2141,Z2141⟩,⟨Z3080,(R (R Z7847 u44 44) u108 108),Z3080,Z3080⟩,Z3880⟩,⟨⟨(R Z1177 u88 88),(R (R Z5281 u20 20) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2511 49),Z6564,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3247 63),(R Z4240 u20 20)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4684,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5605,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2695,(R (R Z7203 u82 82) u88 88),Z2695,Z2695⟩,Z3522⟩,⟨⟨(R u15 Z630 15),Z4853,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨(R Z2907 u88 88),(R (R Z7592 u44 44) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3738⟩,⟨⟨Z950,(R (R Z5026 u76 76) u102 102),Z950,Z950⟩,⟨Z2295,(R Z6230 u82 82),Z2295,Z2295⟩,(R Z3120 u108 108),Z4008⟩,⟨⟨(R Z1287 u73 73),(R Z5307 u20 20),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u113 Z2534 113),Z6622,(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3263 127),(R Z4336 u102 102)⟩⟩,⟨⟨⟨(R u86 (R u78 Z281 78) 86),(R Z4736 u76 76),(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5677 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2755,(R (R (R Z7284 u44 44) u82 82) u108 108),Z2755,Z2755⟩,Z3581⟩,⟨⟨(R u15 Z730 15),(R Z4888 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1945 u40 40),(R Z5976 u88 88),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2968,(R (R (R Z7692 u44 44) u94 94) u108 108),Z2968,Z2968⟩,Z3793⟩,⟨⟨(R (R Z1019 u82 82) u88 88),(R Z5216 u20 20),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2350,(R Z6362 u88 88),Z2350,Z2350⟩,(R u127 Z3165 127),(R Z4078 u76 76)⟩,⟨⟨Z1366,Z5442,Z1366,Z1366⟩,⟨(R u49 Z2551 49),(R (R Z6682 u44 44) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,(R u127 Z3295 127),Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4532,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1422 90),(R Z5477 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2634 113),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3372⟩,⟨⟨(R Z378 u40 40),(R Z4780 u20 20),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R Z1786 u36 36),Z5747,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2820 63),(R Z7506 u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3644⟩,⟨⟨(R u15 Z763 15),(R (R Z4936 u20 20) u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6050,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3049 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3860⟩,⟨⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R Z5259 u20 20) u102 102),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6498 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3224,(R Z4206 u20 20)⟩⟩,⟨⟨⟨Z139,(R Z4612 u102 102),Z139,Z139⟩,⟨(R Z1494 u94 94),Z5501,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2682,(R (R Z7004 u44 44) u108 108),Z2682,Z2682⟩,Z3467⟩,⟨⟨(R u15 Z531 15),(R Z4829 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5807 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2872,(R (R (R Z7541 u44 44) u88 88) u108 108),Z2872,Z2872⟩,Z3701⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4993 u76 76) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z6198 u82 82),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,Z3093,Z3885⟩,⟨⟨Z1190,(R (R Z5285 u20 20) u106 106),Z1190,Z1190⟩,⟨(R u49 Z2521 49),Z6578,(R u49 Z2521 49),(R u49 Z2521 49)⟩,(R u127 Z3251 127),(R Z4246 u20 20)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5622 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2713 49),(R (R Z7213 u82 82) u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3540⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4857,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1922 u102 102),(R Z5851 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2932 49),(R (R Z7647 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩,⟨⟨Z963,(R Z5035 u76 76),Z963,Z963⟩,⟨Z2319,(R Z6294 u88 88),Z2319,Z2319⟩,Z3124,Z4028⟩,⟨⟨(R u90 (R u74 Z1330 74) 90),(R Z5311 u20 20),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨(R u113 Z2538 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R u63 Z3267 63),Z4354⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z4742 u76 76) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2765,(R Z7307 u88 88),Z2765,Z2765⟩,Z3604⟩,⟨⟨(R u15 Z735 15),Z4898,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1999 u40 40),Z5994,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2992,(R (R (R Z7725 u44 44) u94 94) u108 108),Z2992,Z2992⟩,Z3800⟩,⟨⟨Z1023,(R Z5221 u20 20),Z1023,Z1023⟩,⟨Z2356,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2356,Z2356⟩,Z3182,(R (R Z4087 u76 76) u102 102)⟩,⟨⟨Z1377,(R Z5447 u106 106),Z1377,Z1377⟩,⟨(R u113 Z2572 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u127 Z3299 127),Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1389,(R Z5455 u102 102),Z1389,Z1389⟩,⟨(R u49 Z2596 49),Z6706,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3320⟩,⟨⟨(R u79 Z340 79),(R Z4749 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u86 Z2783 86),(R (R Z7357 u44 44) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3617⟩,⟨⟨(R u79 Z745 79),Z4903,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2007 104),(R (R Z6011 u44 44) u108 108),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z3006 90),(R (R Z7759 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3826⟩,⟨⟨(R u86 Z1052 86),(R Z5244 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2369,Z6414,Z2369,Z2369⟩,Z3196,(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4544,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u90 Z1435 90),Z5484,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2652,(R Z6955 u88 88),Z2652,Z2652⟩,Z3394⟩,⟨⟨(R Z400 u88 88),Z4801,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u100 Z1796 100),Z5752,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3665⟩,⟨⟨(R u15 Z768 15),(R Z4958 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2109,(R (R Z6083 u44 44) u108 108),Z2109,Z2109⟩,⟨(R u127 Z3061 127),(R (R Z7833 u44 44) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3868⟩,⟨⟨Z1142,(R Z5264 u20 20),Z1142,Z1142⟩,⟨(R (R Z2476 u40 40) u44 44),Z6548,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R Z3229 u94 94),(R (R Z4217 u20 20) u102 102)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4640,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),Z5507,(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u100 Z2687 100),(R (R Z7027 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3495⟩,⟨⟨Z573,Z4838,Z573,Z573⟩,⟨Z1873,(R Z5815 u102 102),Z1873,Z1873⟩,⟨(R Z2884 u40 40),(R (R (R Z7558 u44 44) u88 88) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3716⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5008 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2231,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2231,Z2231⟩,Z3099,(R Z3982 u20 20)⟩,⟨⟨(R Z1256 u26 26),(R (R Z5295 u20 20) u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2527 113),Z6591,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3256 127),Z4318⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4720,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1628,Z5650,Z1628,Z1628⟩,⟨(R u113 Z2732 113),(R (R (R Z7233 u44 44) u82 82) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3559⟩,⟨⟨(R u78 (R u74 Z708 74) 78),(R Z4872 u102 102),(R u78 (R u74 Z708 74) 78),(R u78 (R u74 Z708 74) 78)⟩,⟨Z1932,(R Z5887 u82 82),Z1932,Z1932⟩,⟨(R u113 Z2952 113),Z7665,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3763⟩,⟨⟨Z969,(R Z5056 u76 76),Z969,Z969⟩,⟨Z2342,(R (R Z6330 u44 44) u108 108),Z2342,Z2342⟩,(R u127 Z3151 127),Z4042⟩,⟨⟨Z1349,Z5435,Z1349,Z1349⟩,⟨(R u49 Z2544 49),Z6670,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u63 Z3272 63),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4518 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1394,Z5459,Z1394,Z1394⟩,⟨(R u49 Z2610 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3326⟩,⟨⟨(R u79 Z346 79),(R Z4772 u20 20),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1733 u36 36),(R Z5734 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u86 Z2797 86),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3632⟩,⟨⟨(R u79 Z749 79),(R (R Z4926 u20 20) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6019,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3019 63),Z7764,(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3830⟩,⟨⟨Z1075,(R (R Z5249 u20 20) u102 102),Z1075,Z1075⟩,⟨(R u78 Z2390 78),Z6434,(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3200,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4552,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1452,(R Z5491 u106 106),Z1452,Z1452⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6977 u44 44) u108 108),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3434⟩,⟨⟨(R u1 Z426 1),Z4807,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1809,(R (R Z5797 u102 102) u106 106),Z1809,Z1809⟩,⟨(R u127 Z2850 127),(R Z7523 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3680⟩,⟨⟨(R u79 Z792 79),(R Z4963 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z2133 u73 73) u106 106),(R (R Z6178 u82 82) u88 88),(R (R Z2133 u73 73) u106 106),(R (R Z2133 u73 73) u106 106)⟩,⟨Z3071,(R (R Z7844 u44 44) u108 108),Z3071,Z3071⟩,Z3876⟩,⟨⟨Z1155,(R (R Z5277 u20 20) u102 102),Z1155,Z1155⟩,⟨(R u104 Z2494 104),(R (R Z6552 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,(R u63 Z3237 63),(R Z4224 u20 20)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R Z4662 u106 106),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5600,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2691,Z7032,Z2691,Z2691⟩,Z3505⟩,⟨⟨(R Z590 u44 44),Z4847,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1896,Z5823,Z1896,Z1896⟩,⟨Z2896,(R Z7563 u88 88),Z2896,Z2896⟩,Z3722⟩,⟨⟨(R Z941 u20 20),(R (R Z5021 u76 76) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2238 u108 108),(R Z6220 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3115,Z3998⟩,⟨⟨(R u90 Z1262 90),(R Z5302 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2531 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3260 127),Z4326⟩⟩,⟨⟨⟨Z247,Z4730,Z247,Z247⟩,⟨(R (R Z1653 u88 88) u94 94),Z5660,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u113 Z2743 113),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3577⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4879,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1942,(R Z5963 u82 82),Z1942,Z1942⟩,⟨(R u113 Z2958 113),(R (R Z7679 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3769⟩,⟨⟨Z1016,(R (R Z5213 u20 20) u102 102),Z1016,Z1016⟩,⟨Z2347,(R Z6350 u88 88),Z2347,Z2347⟩,(R u127 Z3162 127),(R (R Z4056 u20 20) u76 76)⟩,⟨⟨Z1356,Z5439,Z1356,Z1356⟩,⟨(R u49 Z2548 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,(R u127 Z3292 127),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1413,Z5463,Z1413,Z1413⟩,⟨(R u113 Z2624 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3352⟩,⟨⟨Z374,(R (R Z4777 u20 20) u106 106),Z374,Z374⟩,⟨Z1737,Z5743,Z1737,Z1737⟩,⟨(R u63 Z2811 63),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3639⟩,⟨⟨(R u79 Z754 79),(R (R Z4933 u20 20) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6036 u82 82),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3031 63),(R (R Z7803 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3848⟩,⟨⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5254 u20 20),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6474 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3214,(R Z4201 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4604 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1456,Z5496,Z1456,Z1456⟩,⟨(R u100 Z2679 100),(R (R Z6996 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3463⟩,⟨⟨(R u15 Z518 15),Z4811,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z5801 u102 102) u106 106),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2860,(R Z7530 u88 88),Z2860,Z2860⟩,Z3688⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4983 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,(R (R Z6190 u82 82) u94 94),Z2142,Z2142⟩,⟨Z3082,(R (R Z7848 u44 44) u108 108),Z3082,Z3082⟩,Z3881⟩,⟨⟨(R Z1179 u88 88),(R (R Z5282 u20 20) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2514 49),Z6566,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3248 127),(R Z4242 u20 20)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4692,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5607,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R (R Z7205 u82 82) u88 88),Z2700,Z2700⟩,Z3524⟩,⟨⟨(R u15 Z634 15),Z4854,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1918 u102 102),Z5834,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2912,(R (R Z7623 u44 44) u108 108),Z2912,Z2912⟩,Z3739⟩,⟨⟨Z951,(R (R Z5027 u76 76) u102 102),Z951,Z951⟩,⟨Z2300,(R Z6232 u82 82),Z2300,Z2300⟩,(R Z3121 u108 108),(R Z4016 u102 102)⟩,⟨⟨(R u90 (R u74 Z1317 74) 90),(R Z5308 u20 20),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u113 Z2535 113),Z6624,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3264,Z4340⟩⟩,⟨⟨⟨(R u86 (R u78 Z287 78) 86),(R Z4738 u76 76),(R u86 (R u78 Z287 78) 86),(R u86 (R u78 Z287 78) 86)⟩,⟨(R Z1657 u88 88),(R Z5678 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2756,(R (R (R Z7285 u44 44) u82 82) u108 108),Z2756,Z2756⟩,Z3589⟩,⟨⟨(R u15 Z731 15),Z4891,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1948 u40 40),Z5978,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2971,(R (R (R Z7707 u44 44) u94 94) u108 108),Z2971,Z2971⟩,Z3794⟩,⟨⟨(R Z1020 u82 82),(R Z5218 u20 20),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2351,(R Z6366 u88 88),Z2351,Z2351⟩,(R u127 Z3166 127),(R Z4080 u76 76)⟩,⟨⟨Z1369,Z5443,Z1369,Z1369⟩,⟨(R u113 Z2568 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,(R u127 Z3296 127),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1424 90),(R Z5478 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2635 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3375⟩,⟨⟨(R Z379 u40 40),(R Z4781 u20 20),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1787 u36 36),Z5748,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2826 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3645⟩,⟨⟨(R u15 Z764 15),(R Z4953 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,Z6064,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z7809 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3861⟩,⟨⟨Z1129,(R Z5260 u20 20),Z1129,Z1129⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R Z3225 u94 94),(R Z4209 u20 20)⟩⟩,⟨⟨⟨Z141,(R Z4616 u102 102),Z141,Z141⟩,⟨(R Z1495 u94 94),Z5503,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2683 100),(R (R Z7011 u44 44) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3488⟩,⟨⟨(R u79 Z555 79),Z4832,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1860 100),(R Z5810 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2880 u40 40),(R Z7542 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5003 u76 76) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z6202 u82 82),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,(R Z3094 u44 44),Z3886⟩,⟨⟨Z1191,(R Z5289 u20 20),Z1191,Z1191⟩,⟨(R u49 Z2522 49),(R (R Z6582 u44 44) u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,(R u127 Z3252 127),(R Z4247 u20 20)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4712,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1606,(R Z5623 u102 102),Z1606,Z1606⟩,⟨(R u49 Z2718 49),(R (R Z7214 u82 82) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3542⟩,⟨⟨(R u79 Z658 79),Z4858,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z7649,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩,⟨⟨Z964,(R (R Z5039 u76 76) u106 106),Z964,Z964⟩,⟨Z2326,(R Z6295 u88 88),Z2326,Z2326⟩,(R u63 Z3125 63),Z4034⟩,⟨⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z5312 u20 20),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨(R u113 Z2540 113),Z6658,(R u113 Z2540 113),(R u113 Z2540 113)⟩,(R u63 Z3268 63),Z4356⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z4744 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2767,(R Z7308 u88 88),Z2767,Z2767⟩,Z3613⟩,⟨⟨(R u15 Z741 15),Z4899,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2001 u40 40),Z5995,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u90 Z2995 90),(R (R Z7736 u44 44) u108 108),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3811⟩,⟨⟨(R Z1044 u22 22),(R Z5235 u20 20),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2359,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2359,Z2359⟩,Z3184,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R u113 Z2573 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,(R u127 Z3300 127),Z4470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4508,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1390,Z5456,Z1390,Z1390⟩,⟨(R u49 Z2597 49),Z6710,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3322⟩,⟨⟨(R u79 Z341 79),(R Z4750 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2788 86),(R (R Z7390 u44 44) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3618⟩,⟨⟨(R u79 Z746 79),(R (R Z4922 u20 20) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2009 104),(R (R Z6012 u44 44) u108 108),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z3009 90),(R (R Z7760 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3827⟩,⟨⟨(R u86 Z1053 86),(R Z5245 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2377,(R (R Z6430 u44 44) u108 108),Z2377,Z2377⟩,Z3197,(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4546,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1438,Z5486,Z1438,Z1438⟩,⟨Z2658,(R Z6957 u88 88),Z2658,Z2658⟩,Z3395⟩,⟨⟨(R u1 Z420 1),Z4802,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u100 Z1798 100),(R Z5791 u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2846 127),(R (R Z7518 u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3668⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4959 u76 76) u106 106),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z2121,(R (R Z6084 u44 44) u108 108),Z2121,Z2121⟩,⟨(R u127 Z3062 127),(R (R Z7834 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3873⟩,⟨⟨Z1150,(R Z5265 u20 20),Z1150,Z1150⟩,⟨(R Z2477 u44 44),(R (R Z6549 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3233 63),(R (R Z4218 u20 20) u102 102)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4644,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),Z5508,(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨Z2688,(R (R Z7028 u44 44) u108 108),Z2688,Z2688⟩,Z3496⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4840 u102 102),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1874,(R Z5816 u102 102),Z1874,Z1874⟩,⟨(R Z2885 u40 40),(R (R (R Z7559 u44 44) u88 88) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩,Z3718⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5009 u76 76),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2235,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2235,Z2235⟩,Z3106,(R Z3984 u20 20)⟩,⟨⟨(R Z1257 u26 26),(R (R Z5296 u20 20) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2528 113),Z6594,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3257 127),Z4321⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4722,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1629,Z5652,Z1629,Z1629⟩,⟨(R u113 Z2733 113),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩,⟨⟨(R u78 (R u74 Z710 74) 78),(R Z4873 u102 102),(R u78 (R u74 Z710 74) 78),(R u78 (R u74 Z710 74) 78)⟩,⟨Z1933,Z5919,Z1933,Z1933⟩,⟨(R u113 Z2953 113),(R (R Z7673 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3764⟩,⟨⟨Z1004,(R Z5209 u20 20),Z1004,Z1004⟩,⟨Z2343,(R (R Z6331 u44 44) u108 108),Z2343,Z2343⟩,(R u127 Z3152 127),Z4044⟩,⟨⟨Z1350,(R Z5436 u106 106),Z1350,Z1350⟩,⟨(R u49 Z2545 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R u63 Z3273 63),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4519 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u113 Z2621 113),Z6840,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3335⟩,⟨⟨Z349,(R Z4773 u20 20),Z349,Z349⟩,⟨(R Z1734 u36 36),(R Z5735 u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2800 u102 102),(R (R Z7429 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3633⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4928 u20 20) u76 76) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6022,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3024 63),(R (R Z7771 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3831⟩,⟨⟨(R u86 Z1112 86),(R Z5250 u20 20),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6438,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,Z3201,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4592 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1453,(R Z5492 u106 106),Z1453,Z1453⟩,⟨(R (R Z2671 u20 20) u36 36),Z6980,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3437⟩,⟨⟨Z512,Z4808,Z512,Z512⟩,⟨Z1817,(R (R Z5798 u102 102) u106 106),Z1817,Z1817⟩,⟨(R u127 Z2852 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3682⟩,⟨⟨(R u79 Z794 79),(R Z4964 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z2134 u73 73) u106 106),(R (R Z6180 u82 82) u88 88),(R (R Z2134 u73 73) u106 106),(R (R Z2134 u73 73) u106 106)⟩,⟨Z3073,(R (R Z7845 u44 44) u108 108),Z3073,Z3073⟩,Z3878⟩,⟨⟨Z1168,(R (R (R Z5278 u20 20) u102 102) u106 106),Z1168,Z1168⟩,⟨(R u104 Z2495 104),Z6558,(R u104 Z2495 104),(R u104 Z2495 104)⟩,(R u63 Z3238 63),(R Z4232 u20 20)⟩⟩,⟨⟨⟨Z194,(R Z4664 u106 106),Z194,Z194⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5603,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2692 100),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3517⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4850 u102 102),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨Z1897,Z5824,Z1897,Z1897⟩,⟨(R u104 Z2897 104),(R Z7566 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3733⟩,⟨⟨Z948,(R (R (R Z5022 u76 76) u102 102) u106 106),Z948,Z948⟩,⟨(R Z2240 u108 108),(R Z6222 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3118 u108 108),Z4000⟩,⟨⟨(R u90 Z1265 90),(R Z5304 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2532 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3261 127),Z4328⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4732,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R Z1654 u88 88) u94 94),(R (R Z5673 u102 102) u106 106),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2745 113),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3578⟩,⟨⟨(R u15 Z727 15),Z4881,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1943,(R Z5964 u82 82),Z1943,Z1943⟩,⟨Z2961,(R (R Z7680 u44 44) u108 108),Z2961,Z2961⟩,Z3773⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z5214 u20 20),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2348,(R Z6351 u88 88),Z2348,Z2348⟩,(R u127 Z3163 127),(R Z4062 u76 76)⟩,⟨⟨Z1362,Z5440,Z1362,Z1362⟩,⟨(R u49 Z2549 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3293 127),Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4526 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5474 u102 102) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2632 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3355⟩,⟨⟨(R Z375 u40 40),(R Z4778 u20 20),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5744,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R u63 Z2814 63),(R (R Z7501 u88 88) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3641⟩,⟨⟨(R u79 Z757 79),(R (R Z4934 u20 20) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6042,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3037 63),Z7805,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3854⟩,⟨⟨(R (R (R u86 Z1126 86) u88 88) u94 94),(R Z5255 u20 20),(R (R (R u86 Z1126 86) u88 88) u94 94),(R (R (R u86 Z1126 86) u88 88) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6476 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3217,(R Z4203 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4606 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1470,Z5497,Z1470,Z1470⟩,⟨Z2680,Z6997,Z2680,Z2680⟩,Z3464⟩,⟨⟨(R u15 Z519 15),Z4812,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5803 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2863,(R Z7533 u88 88),Z2863,Z2863⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4987 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2144,(R Z6194 u82 82),Z2144,Z2144⟩,Z3086,Z3883⟩,⟨⟨(R Z1180 u88 88),(R (R Z5283 u20 20) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3249 127),(R Z4244 u20 20)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4700,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5618 u102 102) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3525⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4855,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1919 u102 102),Z5837,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),(R (R (R Z7638 u44 44) u94 94) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩,⟨⟨Z952,(R (R Z5028 u76 76) u102 102),Z952,Z952⟩,⟨Z2312,(R (R Z6274 u44 44) u108 108),Z2312,Z2312⟩,(R Z3122 u108 108),Z4020⟩,⟨⟨(R u90 Z1318 90),(R Z5309 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u113 Z2536 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u63 Z3265 63),(R Z4342 u106 106)⟩⟩,⟨⟨⟨Z300,(R Z4739 u76 76),Z300,Z300⟩,⟨Z1659,(R Z5717 u102 102),Z1659,Z1659⟩,⟨Z2761,(R (R (R Z7286 u44 44) u82 82) u108 108),Z2761,Z2761⟩,Z3591⟩,⟨⟨(R u15 Z732 15),Z4895,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1977,Z5990,Z1977,Z1977⟩,⟨Z2977,(R (R (R Z7723 u44 44) u94 94) u108 108),Z2977,Z2977⟩,Z3795⟩,⟨⟨(R Z1021 u88 88),(R Z5219 u20 20),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2353,(R Z6370 u88 88),Z2353,Z2353⟩,Z3175,(R (R Z4085 u76 76) u102 102)⟩,⟨⟨Z1375,(R Z5445 u102 102),Z1375,Z1375⟩,⟨(R u113 Z2569 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u127 Z3297 127),Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4538,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1429,(R Z5479 u102 102),Z1429,Z1429⟩,⟨(R u113 Z2636 113),(R Z6949 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3378⟩,⟨⟨(R u104 Z386 104),(R Z4782 u20 20),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1788 u36 36),Z5749,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2834 127),(R Z7508 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3649⟩,⟨⟨(R u15 Z765 15),(R Z4954 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,Z6066,Z2084,Z2084⟩,⟨(R u127 Z3051 127),(R (R Z7810 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3863⟩,⟨⟨Z1130,(R (R Z5261 u20 20) u106 106),Z1130,Z1130⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6534,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R Z3226 u94 94),(R Z4210 u20 20)⟩⟩,⟨⟨⟨Z146,(R Z4620 u102 102),Z146,Z146⟩,⟨(R Z1496 u94 94),Z5504,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2684,Z7012,Z2684,Z2684⟩,Z3489⟩,⟨⟨(R u79 Z556 79),Z4834,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5812 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2881,(R Z7544 u88 88),Z2881,Z2881⟩,Z3704⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5004 u76 76),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2189,(R Z6204 u82 82),Z2189,Z2189⟩,(R Z3095 u44 44),Z3930⟩,⟨⟨Z1192,(R Z5290 u20 20),Z1192,Z1192⟩,⟨(R u49 Z2524 49),(R (R Z6583 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3253 127),(R Z4248 u20 20)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4714,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1617,(R Z5624 u102 102),Z1617,Z1617⟩,⟨(R u49 Z2719 49),(R (R (R Z7222 u44 44) u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3543⟩,⟨⟨(R u79 Z660 79),(R Z4868 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1929,Z5864,Z1929,Z1929⟩,⟨(R u113 Z2943 113),Z7650,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩,⟨⟨Z965,(R Z5047 u76 76),Z965,Z965⟩,⟨Z2327,Z6310,Z2327,Z2327⟩,(R u63 Z3127 63),Z4036⟩,⟨⟨Z1341,Z5431,Z1341,Z1341⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,(R u63 Z3269 63),Z4358⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z4745 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5721 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R (R Z7309 u88 88) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3614⟩,⟨⟨(R u79 Z742 79),Z4900,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2002 u40 40),Z5998,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u90 Z2998 90),Z7740,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3813⟩,⟨⟨(R Z1046 u22 22),(R Z5236 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2360,(R Z6386 u88 88),Z2360,Z2360⟩,Z3190,(R Z4098 u76 76)⟩,⟨⟨Z1382,Z5451,Z1382,Z1382⟩,⟨(R u113 Z2575 113),Z6694,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3316,Z4472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23774 ok23774)
